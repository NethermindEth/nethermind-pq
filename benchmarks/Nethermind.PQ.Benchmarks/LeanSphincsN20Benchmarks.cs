using Nethermind.PQ.Ethereum.LeanSphincs;

/// <summary>leanSPHINCS of ethereum/lean-sphincs (<see cref="LeanSphincsN20"/>), standard profile.</summary>
internal static class LeanSphincsN20Benchmarks
{
    internal static void Run()
    {
        byte[] seed = Enumerable.Range(0x80, 32).Select(i => (byte)i).ToArray();
        byte[][] messages = Enumerable.Range(0, 64).Select(i => Enumerable.Repeat((byte)i, LeanSphincsN20.MessageSize).ToArray()).ToArray();
        int all = Environment.ProcessorCount;
        using LeanSphincsN20PrivateKey key = LeanSphincsN20PrivateKey.FromSeed(seed);
        byte[] publicKey = key.PublicKey.ToArray();
        byte[][] signatures = messages.Select(m => { byte[] s = new byte[LeanSphincsN20.SignatureSize]; key.Sign(m, s); return s; }).ToArray();
        byte[] scratch = new byte[LeanSphincsN20.SignatureSize];
        int nextSign = 0, nextSignAll = 0, nextVerify = 0;

        Bench.Header("leanSPHINCS n20 (ethereum/lean-sphincs), standard profile: microseconds per call", "this, one thread", $"this, {all} threads");
        Bench.Row("key generation",
            () => LeanSphincsN20PrivateKey.FromSeed(seed).Dispose(),
            () => LeanSphincsN20PrivateKey.FromSeed(seed, LeanSphincsN20Profile.Standard, all).Dispose());
        Bench.Row("signing",
            () => key.Sign(messages[nextSign++ & 63], scratch),
            () => key.Sign(messages[nextSignAll++ & 63], scratch, all));
        Bench.Row("verification",
            () => LeanSphincsN20.Verify(publicKey, messages[nextVerify & 63], signatures[nextVerify++ & 63]),
            null);
    }
}
