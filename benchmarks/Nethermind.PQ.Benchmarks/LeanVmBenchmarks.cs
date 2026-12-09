using System.Buffers.Binary;
using Ethereum.PostQuantum;
using Nethermind.PQ.Ethereum.LeanVm;

/// <summary>
/// leanVM aggregate verification against leanVM's own verifier (Rust, through its .NET bindings Ethereum.LeanPq), on
/// the fixed aggregates of the tests that benchmarks/native/leanvm_bench.rs writes and also times.
/// </summary>
internal static class LeanVmBenchmarks
{
    internal static void Run()
    {
        long before = GC.GetAllocatedBytesForCurrentThread();
        LeanVmAggregate.Prepare();
        long prepared = GC.GetAllocatedBytesForCurrentThread() - before;
        bool native = !BenchmarkOptions.NoNative && NativeAvailable();
        if (!native && BenchmarkOptions.RequireNative) throw new InvalidOperationException("The Ethereum.LeanPq native library is missing.");

        Bench.Header("leanVM aggregates: microseconds per verification, and bytes allocated by one",
            "this", "leanVM (Rust)", "bytes this allocates");
        foreach ((string name, string file) in new[] { ("leaf of three leanSPHINCS claims", "LeanVmLeaf"), ("node over two leaves", "LeanVmRoot") })
        {
            byte[] proof = File.ReadAllBytes(Path.Combine(AppContext.BaseDirectory, "Data", file + ".proof"));
            (byte[] xmss, byte[] sphincs) = ReadClaims(File.ReadAllBytes(Path.Combine(AppContext.BaseDirectory, "Data", file + ".claims")));
            if (!LeanVmAggregate.Verify(proof, xmss, sphincs)) throw new InvalidOperationException($"{file} does not verify.");
            Action? rust = null;
            if (native)
            {
                SignatureClaim[] xmssClaims = Claims(xmss), sphincsClaims = Claims(sphincs);
                rust = () => Aggregate.FromBytes(proof, xmssClaims, sphincsClaims).Dispose();
            }
            if (!BenchmarkOptions.Matches(name)) continue;
            double managed = Bench.Time(() => LeanVmAggregate.Verify(proof, xmss, sphincs));
            double other = Bench.Time(rust);
            long start = GC.GetAllocatedBytesForCurrentThread();
            LeanVmAggregate.Verify(proof, xmss, sphincs);
            long allocated = GC.GetAllocatedBytesForCurrentThread() - start;
            Console.WriteLine(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"{name},{managed:F3},{other:F3},{allocated}"));
        }
        Console.WriteLine(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"program preparation (bytes allocated, once per process),NaN,NaN,{prepared}"));
    }

    private static bool NativeAvailable()
    {
        try
        {
            return LeanPq.ProtocolVersion == LeanVmAggregate.ProtocolVersion;
        }
        catch (Exception e) when (e is DllNotFoundException or EntryPointNotFoundException or BadImageFormatException or TypeInitializationException)
        {
            return false;
        }
    }

    private static SignatureClaim[] Claims(byte[] records)
    {
        SignatureClaim[] claims = new SignatureClaim[records.Length / LeanVmAggregate.ClaimSize];
        for (int i = 0; i < claims.Length; i++) claims[i] = new(records.AsSpan(64 * i, 32), records.AsSpan(64 * i + 32, 32));
        return claims;
    }

    /// <summary>Claims in the form of leanVM's <c>AggregateClaims::to_bytes</c>, with no DA root.</summary>
    private static (byte[] Xmss, byte[] Sphincs) ReadClaims(ReadOnlySpan<byte> bytes)
    {
        int xmssCount = (int)BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        byte[] xmss = bytes.Slice(8, 64 * xmssCount).ToArray();
        bytes = bytes[(8 + 64 * xmssCount)..];
        int sphincsCount = (int)BinaryPrimitives.ReadUInt64LittleEndian(bytes);
        return (xmss, bytes.Slice(8, 64 * sphincsCount).ToArray());
    }
}
