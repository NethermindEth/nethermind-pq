using Nethermind.PQ.Ethereum.LeanSphincs;

/// <summary>leanSPHINCS of ethereum/lean-sphincs (<see cref="LeanSphincsN18"/>), standard profile.</summary>
internal static class LeanSphincsN18Benchmarks
{
    internal static void Run()
    {
        byte[] seed = Enumerable.Range(0x80, 32).Select(i => (byte)i).ToArray();
        byte[][] messages = Enumerable.Range(0, 64).Select(i => Enumerable.Repeat((byte)i, LeanSphincsN18.MessageSize).ToArray()).ToArray();
        int all = Environment.ProcessorCount;
        using LeanSphincsN18PrivateKey key = LeanSphincsN18PrivateKey.FromSeed(seed);
        byte[] publicKey = key.PublicKey.ToArray();
        byte[][] signatures = messages.Select(m => { byte[] s = new byte[LeanSphincsN18.SignatureSize]; key.Sign(m, s); return s; }).ToArray();
        byte[] scratch = new byte[LeanSphincsN18.SignatureSize];
        int nextSign = 0, nextSignAll = 0, nextVerify = 0;

        Bench.Header("leanSPHINCS n18 (ethereum/lean-sphincs), standard profile: microseconds per call", "this, one thread", $"this, {all} threads");
        Bench.Row("key generation",
            () => LeanSphincsN18PrivateKey.FromSeed(seed).Dispose(),
            () => LeanSphincsN18PrivateKey.FromSeed(seed, LeanSphincsN18Profile.Standard, all).Dispose());
        Bench.Row("signing",
            () => key.Sign(messages[nextSign++ & 63], scratch),
            () => key.Sign(messages[nextSignAll++ & 63], scratch, all));
        Bench.Row("verification",
            () => LeanSphincsN18.Verify(publicKey, messages[nextVerify & 63], signatures[nextVerify++ & 63]),
            null);
    }
}
