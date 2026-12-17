using System.IO.Compression;
using System.Runtime.InteropServices;

namespace Nethermind.PQ.Ethereum.LeanVm;

/// <summary>
/// Verifies leanVM aggregate proofs (leanSTARK) of leanXMSS and leanSPHINCS signatures.
/// For leanSPHINCS-only aggregates pass an empty leanXMSS list.
/// </summary>
/// <remarks>
/// <para>
/// A port of the verifier of leanVM (github.com/leanEthereum/leanVM, <c>crates/verifier</c> and the verification of
/// <c>crates/aggregation</c>) at commit 1dc25498, protocol version 11. The bundled aggregation program is checked
/// against its pinned Fiat-Shamir IV on first use.
/// </para>
/// <para>
/// leanVM v11 encodes leanXMSS keys as <c>root || P</c>. The standalone ethereum/lean-xmss format uses
/// <c>P || root</c> and different domain separation. Use the prover's original claims.
/// leanSPHINCS keys are <c>PK.seed || root</c>.
/// </para>
/// <para>
/// The proof is untrusted input: every count is bounded before it is used, and any malformed proof gives
/// <see langword="false"/>. The verifier needs no hardware intrinsics; it uses a carry-less multiply where the
/// processor has one.
/// </para>
/// </remarks>
public static class LeanVmAggregate
{
    /// <summary>The leanVM protocol version whose proofs this verifies (<c>PROTOCOL_VERSION</c>).</summary>
    public const uint ProtocolVersion = 11;

    /// <summary>The size of one claim: a 40-byte public key, then the 40-byte message it signed.</summary>
    public const int ClaimSize = 80;

    /// <summary>The variables of the deferred bytecode claim's point: the log size of the aggregation program's stacked bytecode.</summary>
    internal const int BytecodeVariables = 23;

    /// <summary>
    /// Verifies that <paramref name="proof"/> proves exactly these claims, with no LeanDA blob commitment.
    /// </summary>
    /// <param name="proof">The aggregate's bytes, as the leanVM bindings' <c>Aggregate.ToBytes</c> gives them.</param>
    /// <param name="leanXmssClaims">The leanXMSS claims, each a public key then a message, in any order; a repeated claim counts once.</param>
    /// <param name="leanSphincsClaims">The leanSPHINCS claims, in the same form.</param>
    /// <returns>Whether the proof is valid for these claims.</returns>
    /// <exception cref="ArgumentException">A claim list is not a whole number of <see cref="ClaimSize"/>-byte claims.</exception>
    public static bool Verify(ReadOnlySpan<byte> proof, ReadOnlySpan<byte> leanXmssClaims, ReadOnlySpan<byte> leanSphincsClaims) =>
        Verify(proof, leanXmssClaims, leanSphincsClaims, out _);

    /// <inheritdoc cref="Verify(ReadOnlySpan{byte}, ReadOnlySpan{byte}, ReadOnlySpan{byte})"/>
    /// <param name="proof">The aggregate's bytes.</param>
    /// <param name="leanXmssClaims">The leanXMSS claims.</param>
    /// <param name="leanSphincsClaims">The leanSPHINCS claims.</param>
    /// <param name="error">Why the proof was rejected, or <see cref="LeanVmVerifierError.None"/>.</param>
    public static bool Verify(ReadOnlySpan<byte> proof, ReadOnlySpan<byte> leanXmssClaims, ReadOnlySpan<byte> leanSphincsClaims, out LeanVmVerifierError error)
    {
        byte[] xmss = SortedClaims(leanXmssClaims, nameof(leanXmssClaims));
        byte[] sphincs = SortedClaims(leanSphincsClaims, nameof(leanSphincsClaims));
        error = VerifySorted(AggregationGuest.Bytecode, proof, xmss, sphincs);
        return error == LeanVmVerifierError.None;
    }

    /// <summary>Loads and checks the aggregation program now rather than at the first verification, which otherwise
    /// takes a fraction of a second longer.</summary>
    public static void Prepare() => _ = AggregationGuest.Bytecode;

    /// <summary>Verifies against the claims as sorted, deduplicated lists and a given program.</summary>
    private static LeanVmVerifierError VerifySorted(LeanVmBytecode bytecode, ReadOnlySpan<byte> proof, ReadOnlySpan<byte> xmss, Span<byte> sphincs)
    {
        const int deferredSize = (BytecodeVariables + 1) * 24;
        if (proof.Length < deferredSize) return LeanVmVerifierError.Malformed;
        ReadOnlySpan<E> deferred = MemoryMarshal.Cast<byte, E>(proof[..deferredSize]);
        Span<byte> preimage = stackalloc byte[128 + deferredSize];
        bytecode.FiatShamirIv.WriteTo(preimage);
        LeanVmHash.Hash(xmss).WriteTo(preimage[32..]);
        // The guest hashes root || P, while leanSPHINCS keys serialize as P || root.
        for (int i = 0; i < sphincs.Length; i += ClaimSize)
        {
            Span<byte> seed = sphincs.Slice(i, 20);
            Span<byte> root = sphincs.Slice(i + 20, 20);
            seed.CopyTo(preimage[96..]);
            root.CopyTo(seed);
            preimage.Slice(96, 20).CopyTo(root);
        }
        LeanVmHash.Hash(sphincs).WriteTo(preimage[64..]);
        preimage[96..128].Clear(); // No LeanDA commitment.
        proof[..deferredSize].CopyTo(preimage[128..]);

        try
        {
            LeanVmVerifier.VerifyExecution(bytecode, LeanVmHash.Hash(preimage), proof[deferredSize..]);
            // Only a valid VM proof can request a second pass over the bytecode.
            ReadOnlySpan<E> point = deferred[..BytecodeVariables];
            E value = point.ContainsAnyExcept(E.Zero) ? bytecode.Evaluate(point) : new E(bytecode.FirstWord, 0);
            return value == deferred[^1] ? LeanVmVerifierError.None : LeanVmVerifierError.BytecodeValue;
        }
        catch (LeanVmRejection rejection)
        {
            return rejection.Error;
        }
    }

    /// <summary>The claims strictly sorted by public key then message, as a proof lists them.</summary>
    private static byte[] SortedClaims(ReadOnlySpan<byte> claims, string parameter)
    {
        if (claims.Length % ClaimSize != 0) throw new ArgumentException($"Claims are {ClaimSize} bytes each.", parameter);
        byte[][] list = new byte[claims.Length / ClaimSize][];
        for (int i = 0; i < list.Length; i++) list[i] = claims.Slice(ClaimSize * i, ClaimSize).ToArray();
        Array.Sort(list, static (a, b) => a.AsSpan().SequenceCompareTo(b));
        byte[] sorted = new byte[claims.Length];
        int count = 0;
        for (int i = 0; i < list.Length; i++)
        {
            if (i > 0 && list[i].AsSpan().SequenceEqual(list[i - 1])) continue;
            list[i].CopyTo(sorted, ClaimSize * count++);
        }
        return count == list.Length ? sorted : sorted[..(ClaimSize * count)];
    }
}

/// <summary>
/// The aggregation program every node of an aggregation tree proves (leanVM's <c>guests/lean_ethereum.py</c>, compiled
/// by <c>unified_guest</c>), embedded as stacked bytecode and prepared on first use.
/// </summary>
internal static class AggregationGuest
{
    internal const string ResourceName = "Nethermind.PQ.Ethereum.LeanVm.AggregationGuest.bin.br";

    /// <summary>The program's Fiat-Shamir IV at the pinned commit.</summary>
    public static readonly Digest ExpectedIv = Digest.FromBytes(Convert.FromHexString("4a773ab2eb614bae6919521209687c20ce80485e47c70c7d7f0166c9465fed4c"));

    private static readonly Lazy<LeanVmBytecode> Loaded = new(Load, LazyThreadSafetyMode.ExecutionAndPublication);

    public static LeanVmBytecode Bytecode => Loaded.Value;

    private static ulong[] ReadWords()
    {
        using Stream stream = typeof(AggregationGuest).Assembly.GetManifestResourceStream(ResourceName)
            ?? throw new InvalidOperationException($"The resource {ResourceName} is missing.");
        using BrotliStream decoder = new(stream, CompressionMode.Decompress);
        ulong[] words = new ulong[1 << LeanVmAggregate.BytecodeVariables];
        decoder.ReadExactly(MemoryMarshal.AsBytes(words.AsSpan()));
        if (decoder.ReadByte() != -1) throw new InvalidDataException("Oversized aggregation program.");
        return words;
    }

    private static LeanVmBytecode Load()
    {
        ulong[] words = ReadWords();
        LeanVmBytecode? bytecode = LeanVmBytecode.Create(words.Length, i => words[i]);
        if (bytecode is null || bytecode.FiatShamirIv != ExpectedIv)
            throw new InvalidOperationException("The embedded leanVM aggregation program does not match its pinned Fiat-Shamir IV.");
        return bytecode;
    }
}
