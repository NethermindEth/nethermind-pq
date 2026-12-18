using System.Buffers.Binary;
using System.Runtime.InteropServices;
using Nethermind.PQ.Ethereum.LeanVm;

/// <summary>Reads leanVM fixtures and optionally verifies them with the same revision of the Rust C bindings.</summary>
internal static partial class LeanVmReference
{
    internal static (byte[] Xmss, byte[] Sphincs) ReadClaims(ReadOnlySpan<byte> bytes)
    {
        const int size = LeanVmAggregate.ClaimSize;
        int xmssCount = (int)BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        byte[] xmss = bytes.Slice(8, size * xmssCount).ToArray();
        bytes = bytes[(8 + size * xmssCount)..];
        int sphincsCount = (int)BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        if (bytes.Length != 9 + size * sphincsCount || bytes[^1] != 0) throw new InvalidDataException("Expected claims without a LeanDA commitment.");
        return (xmss, bytes.Slice(8, size * sphincsCount).ToArray());
    }

    private const string Library = "lean_pq_native";

    [LibraryImport(Library, EntryPoint = "lpq_abi_4")]
    private static partial void AbiMarker();

    [LibraryImport(Library, EntryPoint = "lpq_protocol_version")]
    private static partial uint ProtocolVersion();

    [LibraryImport(Library, EntryPoint = "lpq_setup")]
    private static partial int Setup(nuint threads);

    [LibraryImport(Library, EntryPoint = "lpq_aggregate_from_bytes")]
    private static unsafe partial int FromBytes(byte* proof, nuint length, byte* xmss, nuint xmssCount,
        byte* sphincs, nuint sphincsCount, out nint aggregate);

    [LibraryImport(Library, EntryPoint = "lpq_aggregate_destroy")]
    private static partial void Destroy(nint aggregate);

    public static bool Available()
    {
        try
        {
            AbiMarker();
            if (ProtocolVersion() != LeanVmAggregate.ProtocolVersion || Setup(0) != 0)
                throw new InvalidOperationException($"The native leanVM verifier must use protocol version {LeanVmAggregate.ProtocolVersion}.");
            return true;
        }
        catch (DllNotFoundException)
        {
            return false;
        }
    }

    internal static bool Accepted(int status) => status switch
    {
        0 => true, // LPQ_OK
        1 => false, // LPQ_ERROR
        2 => throw new InvalidOperationException("The native leanVM verifier panicked."),
        _ => throw new InvalidOperationException($"Unknown native leanVM verifier status {status}."),
    };

    public static unsafe bool Verify(ReadOnlySpan<byte> proof, ReadOnlySpan<byte> xmss, ReadOnlySpan<byte> sphincs)
    {
        const int size = LeanVmAggregate.ClaimSize;
        fixed (byte* p = proof, x = xmss, s = sphincs)
        {
            int status = FromBytes(p, (nuint)proof.Length, x, (nuint)(xmss.Length / size),
                s, (nuint)(sphincs.Length / size), out nint aggregate);
            if (!Accepted(status)) return false;
            Destroy(aggregate);
            return true;
        }
    }
}
