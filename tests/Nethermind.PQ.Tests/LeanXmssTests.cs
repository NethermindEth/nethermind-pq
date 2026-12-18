using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text.Json;
using Nethermind.PQ.Ethereum.LeanXmss;
using Nethermind.PQ.Hashing;

internal static class LeanXmssTests
{
    private static readonly byte[] Seed = Enumerable.Range(0, 32).Select(i => (byte)i).ToArray();
    private static readonly byte[] Message = Enumerable.Range(0, 40).Select(i => (byte)i).ToArray();

    internal static void Run()
    {
        Check.Equal(40, LeanXmss.PublicKeySize);
        Check.Equal(40, LeanXmss.MessageSize);
        Check.Equal(2264, LeanXmss.SignatureSize);
        RegistrationProofs();
        KnownAnswers();
        InvalidInputs();
        State();
    }

    // EIP-8483 proof of possession, execution-specs #4183 at 69d2b689. These include index zero,
    // a non-palindromic index and the last leaf. The signed digest has eight trailing zero bytes.
    private static void RegistrationProofs()
    {
        using JsonDocument document = JsonDocument.Parse(Check.ReadVerifiedData("leanxmss_pop_chain_1.json",
            "abce2b35a01781ab6ffb84ade9b2ab88908a2f4860abaaf23021c247e2ae179a"));
        JsonElement proofs = document.RootElement.GetProperty("proofs");
        Check.Equal(5, proofs.GetArrayLength());
        Check.Equal("0x1", document.RootElement.GetProperty("chainId").GetString() ?? "");
        byte[] domain = new byte[32], chainId = new byte[32];
        Keccak.Keccak256("leanXMSS registration proof of possession v1"u8, domain);
        chainId[^1] = 1;
        var cases = new List<(byte[] Key, byte[] Message, byte[] Signature)>();
        foreach (JsonElement proof in proofs.EnumerateArray())
        {
            byte[] Field(string name) => Convert.FromHexString(proof.GetProperty(name).GetString().AsSpan(2));
            byte[] key = Field("xmssPubkey"), signature = Field("signature");
            byte[] message = new byte[40];
            Keccak.Keccak256([.. domain, .. chainId, .. Field("blsPubkey"), .. key], message);
            Check.True(LeanXmss.Verify(key, message, signature), "registration proof");
            cases.Add((key, message, signature));
            Check.True(!LeanXmss.Verify([.. key[20..], .. key[..20]], message, signature), "reversed key halves");
            message[^1] ^= 1;
            Check.True(!LeanXmss.Verify(key, message, signature), "changed padding");
            message[^1] ^= 1;
        }

        // Exercise all tail sizes and the transition to parallel processing, with both shared
        // and individual messages. A broken verifier that skips a lane must fail the check.
        const int max = 25;
        foreach (bool shared in new[] { false, true })
        {
            byte[] keys = new byte[max * LeanXmss.PublicKeySize], signatures = new byte[max * LeanXmss.SignatureSize];
            byte[] messages = new byte[(shared ? 1 : max) * LeanXmss.MessageSize];
            bool[] expected = new bool[max];
            for (int i = 0; i < max; i++)
            {
                (byte[] key, byte[] message, byte[] signature) = cases[shared ? 0 : i % cases.Count];
                key.CopyTo(keys, i * LeanXmss.PublicKeySize);
                message.CopyTo(messages, shared ? 0 : i * LeanXmss.MessageSize);
                int start = i * LeanXmss.SignatureSize;
                signature.CopyTo(signatures, start);
                if (i % 3 == 1) signatures[start + 3] ^= 1;
                if (i % 3 == 2) signatures[start + 100] ^= 1;
                expected[i] = i % 3 == 0;
            }
            foreach (int threads in new[] { 1, 3, 0 })
            for (int count = 0; count <= max; count++)
            {
                bool[] results = expected.Take(count).Select(v => !v).ToArray();
                LeanXmss.VerifyBatch(keys.AsSpan(0, count * LeanXmss.PublicKeySize),
                    messages.AsSpan(0, (shared ? 1 : count) * LeanXmss.MessageSize),
                    signatures.AsSpan(0, count * LeanXmss.SignatureSize), results, threads);
                Check.True(results.AsSpan().SequenceEqual(expected.AsSpan(0, count)), $"batch {count}, shared {shared}, threads {threads}");
            }
        }
    }

    // SHA-256 of every byte signed by ethereum/lean-xmss 627950c6 evm/xmss.py
    // sign(keygen_range(bytes(range(32)), first, last)[1], index, bytes(range(40))).
    private static void KnownAnswers()
    {
        CheckRange(Seed, Message, 0, 0, "821bbca4ed0efd18550461bc185a7b25b16d941d62f80c42a05a07d2486d5a4dee5161cb68981f8b",
            (0, "7de333bccc685cc15d6cc37dd7f310f261436d6358830f6c9e73ec265161aafc"));
        CheckRange(Seed, Message, 2046, 3074, "f910cacc04bb54dc79411446248a533b332b378442461c138ba086d6ad8cd667e8e92801773e0f0d",
            (2046, "d5e394e17185e68cae7ad8ed3f54e6142aa45e07bf86e27e384a9a0b2c961479"),
            (2249, "4b585900e7cf0081f25b724bb58138e4805209e94bc77f27f3350174bf77a931"),
            (3074, "001bbfb4718d4c4beb35de8f358b4bad88cc075f716b7d9834a81aca2f0ade3b"));
        CheckRange(Seed, Message, 0xfffffff1, uint.MaxValue, "8d3f3ce747082f874104f4980e6b55673a1f8bbd931d52545b948e0762f1d96aba7bf82f9fffd669",
            (uint.MaxValue, "43a58edc5bf6e6a01c36da9025f2985873ba6377562a41d082b5292549f4c6a3"));
        CheckRange(Seed, Message, 0xa5c37e19, 0xa5c37e19, "44b829fb7a4063249c4f83a3649f5c179cb741377b145a71641bc8ecd819a3e55ba9bd42635884bd",
            (0xa5c37e19, "8514122376baf8e2ec664b84bdb5e980d2c148d8f649a639af6113a5975f1563"));

        // ethereum/lean-xmss a9649307, formal/Tests/Spec.lean. Only test vectors reuse a seed across prunings.
        byte[] seed = Enumerable.Range(0x80, 32).Select(i => (byte)i).ToArray();
        CheckRange(seed, [], 0, 0, "255db9e33e72e8089cb82d9296dda482e3f1b9f0871addc4c96f3ef8181d5d73ebcb99af86277dd3");
        CheckRange(seed, [], 0, 1, "4ab7f8a8d1618a9c21d8cb9e10e5c2bb57d271c258c2ba91516bda6bc9329884730ec3efd8810670");
        CheckRange(seed, Check.FromHex("2122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243440002c260"),
            0, 3, "4c1a7c5edb74460dfbabe25dc4b0c846959f05a0bc30d92237a971a89e6baeaa0cb07caaa0e1d23d",
            (3, "26679882ca669c586cc2a51c9bff96d53948c892075ee8ec8e12452dbdd87fcb"));
        CheckRange(seed, Enumerable.Range(0x21, 40).Select(i => (byte)i).ToArray(),
            0, 1023, "249b3f5c33cb7304617e77b817102e1ce1ee13220e61665e8237e574498b7d1612dcaaa81ca3b79e",
            (235, "74eb7b2f9246acb2a931bf9ed8e2e261b8d3dddc2bdd94cae2cb0c19038d0027"));
    }

    private static void CheckRange(ReadOnlySpan<byte> seed, ReadOnlySpan<byte> message, uint first, uint last,
        string expected, params (uint Index, string Hash)[] cases)
    {
        foreach (int threads in new[] { 1, 0 })
        {
            using LeanXmssPrivateKey key = LeanXmssPrivateKey.FromSeed(seed, first, last, maxDegreeOfParallelism: threads);
            Check.Equal(Check.FromHex(expected), key.PublicKey, "public key");
            foreach ((uint index, string hash) in cases)
            {
                byte[] signature = new byte[LeanXmss.SignatureSize + 1];
                signature[^1] = 73;
                message.CopyTo(signature.AsSpan(2));
                key.Sign(index, signature.AsSpan(2, message.Length), signature);
                Check.Equal((byte)73, signature[^1]);
                Check.Equal(hash, Convert.ToHexStringLower(SHA256.HashData(signature.AsSpan(0, LeanXmss.SignatureSize))));
                Check.Equal(index, BinaryPrimitives.ReadUInt32BigEndian(signature));
                Check.True(LeanXmss.Verify(key.PublicKey, message, signature.AsSpan(0, LeanXmss.SignatureSize)));
            }
        }
    }

    private static void InvalidInputs()
    {
        using LeanXmssPrivateKey key = LeanXmssPrivateKey.FromSeed(Seed, 0, 0);
        byte[] pk = key.PublicKey.ToArray(), signature = new byte[LeanXmss.SignatureSize];
        key.Sign(0, Message, signature);
        foreach (int length in new[] { 0, 32, 36, 39, 41 })
        {
            Check.True(!LeanXmss.Verify(new byte[length], Message, signature));
            Check.True(!LeanXmss.Verify(pk, new byte[length], signature));
            Check.Throws<ArgumentException>(() => LeanXmss.VerifyBatch(new byte[length], Message, signature, new bool[1]));
            Check.Throws<ArgumentException>(() => LeanXmss.VerifyBatch(pk, new byte[length], signature, new bool[1]));
        }
        foreach (int length in new[] { 0, 2263, 2265, 2404 })
        {
            Check.True(!LeanXmss.Verify(pk, Message, new byte[length]));
            Check.Throws<ArgumentException>(() => LeanXmss.VerifyBatch(pk, Message, new byte[length], new bool[1]));
        }
        for (int i = 0; i < signature.Length; i++)
        {
            signature[i] ^= 1;
            Check.True(!LeanXmss.Verify(pk, Message, signature), $"changed signature byte {i}");
            signature[i] ^= 1;
        }

        // Valid paths and openings for digests with sums 159 and 161. Only the sum check rejects them.
        string[] wrongSums = System.Text.Encoding.ASCII.GetString(Check.ReadVerifiedData("LeanXmssWrongSums.txt",
            "36cc831036fd8fedf52a8c4a01b193c9f368ad0c9ee14c2ee428c06757bd4df8")).Split('\n', StringSplitOptions.RemoveEmptyEntries);
        Check.Equal(2, wrongSums.Length);
        foreach (string line in wrongSums)
        {
            byte[] wrong = Convert.FromHexString(line);
            Check.Equal(LeanXmss.SignatureSize, wrong.Length);
            Check.True(!LeanXmss.Verify(pk, Message, wrong));
            bool[] results = [true, false];
            LeanXmss.VerifyBatch([.. pk, .. pk], Message, [.. wrong, .. signature], results);
            Check.True(!results[0] && results[1]);
        }
    }

    private static void State()
    {
        Check.Throws<ArgumentException>(() => LeanXmssPrivateKey.FromSeed(new byte[31], 0, 0));
        Check.Throws<ArgumentOutOfRangeException>(() => LeanXmssPrivateKey.FromSeed(Seed, 5, 4));
        Check.Throws<ArgumentOutOfRangeException>(() => LeanXmssPrivateKey.FromSeed(Seed, 5, 7, 4));
        Check.Throws<ArgumentOutOfRangeException>(() => LeanXmssPrivateKey.FromSeed(Seed, 5, 7, 9));
        using LeanXmssPrivateKey key = LeanXmssPrivateKey.Generate(5, 7);
        byte[] seed = new byte[32], signature = new byte[LeanXmss.SignatureSize], again = new byte[LeanXmss.SignatureSize];
        key.ExportSeed(seed);
        Check.Throws<ArgumentOutOfRangeException>(() => key.Sign(4, Message, signature));
        Check.Throws<ArgumentOutOfRangeException>(() => key.Sign(8, Message, signature));
        Check.Throws<ArgumentException>(() => key.Sign(6, new byte[39], signature));
        Check.Throws<ArgumentException>(() => key.Sign(6, Message, new byte[2263]));
        Check.Equal(4L, key.LastIndex);
        key.Sign(6, Message, signature);
        key.Sign(6, Message, again);
        Check.Equal(signature, again);
        Check.Equal(6L, key.LastIndex);
        Check.Throws<InvalidOperationException>(() => key.Sign(6, new byte[40], signature));
        Check.Throws<InvalidOperationException>(() => key.Sign(5, Message, signature));
        using LeanXmssPrivateKey restored = LeanXmssPrivateKey.FromSeed(seed, 5, 7, key.LastIndex + 1);
        Check.Equal(key.PublicKey, restored.PublicKey);
        Check.Throws<InvalidOperationException>(() => restored.Sign(6, new byte[40], signature));
        restored.Sign(7, Message, signature);
        Check.True(LeanXmss.Verify(key.PublicKey, Message, signature));
        using LeanXmssPrivateKey exhausted = LeanXmssPrivateKey.FromSeed(seed, uint.MaxValue, uint.MaxValue, 1L << 32);
        Check.Throws<InvalidOperationException>(() => exhausted.Sign(uint.MaxValue, new byte[40], signature));
        key.Dispose();
        Check.Throws<ObjectDisposedException>(() => key.Sign(7, Message, signature));
        Check.Throws<ObjectDisposedException>(() => key.ExportSeed(seed));

        using LeanXmssPrivateKey shared = LeanXmssPrivateKey.Generate(0, 0);
        bool[] signed = new bool[2];
        Parallel.For(0, 2, i =>
        {
            try
            {
                shared.Sign(0, i == 0 ? Message : new byte[40], i == 0 ? signature : again);
                signed[i] = true;
            }
            catch (InvalidOperationException) { }
        });
        Check.True(signed[0] != signed[1], "exactly one message can use the leaf");
        Check.True(LeanXmss.Verify(shared.PublicKey, signed[0] ? Message : new byte[40], signed[0] ? signature : again));
    }
}
