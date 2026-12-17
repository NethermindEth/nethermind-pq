using Nethermind.PQ.Ethereum.LeanVm;

/// <summary>
/// leanVM aggregate verification against leanVM's own verifier (Rust, through its C bindings), on
/// the fixed aggregates of the tests that benchmarks/native/leanvm_bench.rs writes and also times.
/// </summary>
internal static class LeanVmBenchmarks
{
    internal static void Run()
    {
        long before = GC.GetAllocatedBytesForCurrentThread();
        LeanVmAggregate.Prepare();
        long prepared = GC.GetAllocatedBytesForCurrentThread() - before;
        bool native = !BenchmarkOptions.NoNative && LeanVmReference.Available();
        if (!native && BenchmarkOptions.RequireNative) throw new InvalidOperationException("The lean_pq_native library is missing.");

        Bench.Header("leanVM aggregates: microseconds per verification, and bytes allocated by one",
            "this", "leanVM (Rust)", "bytes this allocates");
        foreach ((string name, string file) in new[] { ("leaf of three leanSPHINCS claims", "LeanVmLeaf"), ("node over two leaves", "LeanVmRoot") })
        {
            byte[] proof = File.ReadAllBytes(Path.Combine(AppContext.BaseDirectory, "Data", file + ".proof"));
            (byte[] xmss, byte[] sphincs) = LeanVmReference.ReadClaims(File.ReadAllBytes(Path.Combine(AppContext.BaseDirectory, "Data", file + ".claims")));
            if (!LeanVmAggregate.Verify(proof, xmss, sphincs)) throw new InvalidOperationException($"{file} does not verify.");
            void VerifyNative()
            {
                if (!LeanVmReference.Verify(proof, xmss, sphincs))
                    throw new InvalidOperationException($"The native leanVM verifier rejected {file}.");
            }

            if (!BenchmarkOptions.Matches(name)) continue;
            double managed = Bench.Time(() => LeanVmAggregate.Verify(proof, xmss, sphincs));
            double other = Bench.Time(native ? VerifyNative : null);
            long start = GC.GetAllocatedBytesForCurrentThread();
            LeanVmAggregate.Verify(proof, xmss, sphincs);
            long allocated = GC.GetAllocatedBytesForCurrentThread() - start;
            Console.WriteLine(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"{name},{managed:F3},{other:F3},{allocated}"));
        }
        Console.WriteLine(string.Create(System.Globalization.CultureInfo.InvariantCulture, $"program preparation (bytes allocated, once per process),NaN,NaN,{prepared}"));
    }
}
