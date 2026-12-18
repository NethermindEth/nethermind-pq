namespace Nethermind.PQ.Ethereum.LeanSphincs;

/// <summary>
/// The two pruning profiles of leanSPHINCS (<see cref="LeanSphincsN20"/>): the signer keeps the first 2^b leaves of the
/// top tree. The profile is part of the key: one seed gives a different public key under each profile.
/// </summary>
public enum LeanSphincsN20Profile
{
    /// <summary>b = 10: 130,687 signing requests per key; key generation of about 0.63 million permutations.</summary>
    Standard = 10,

    /// <summary>b = 20: 33,981,680 signing requests per key; key generation of about 644 million permutations.</summary>
    Automated = 20,
}

/// <summary>
/// leanSPHINCS as specified by ethereum/lean-sphincs (formal/Scheme/Spec.lean at commit b8baf1b): the stateless
/// hash-based signature with the structure of SLH-DSA (FORS under a hypertree) on Keccak-256 and SHAKE256, with
/// WOTS+C one-time keys, n = 20, layers of heights 5, 5 and 20 (bottom first), FORS with k = 17 trees of height 10 and
/// WOTS+C with 40 chains of 16 positions whose digits sum to 375. Messages are 40 bytes.
/// </summary>
/// <remarks>
/// This is not the parameter set of <see cref="LeanSphincs"/>, which follows the earlier leanVM draft (n = 16).
/// Create a key with <see cref="LeanSphincsN20PrivateKey.Generate"/> or <see cref="LeanSphincsN20PrivateKey.FromSeed"/>,
/// sign with <see cref="LeanSphincsN20PrivateKey.Sign"/> and verify with <see cref="Verify"/>.
/// </remarks>
public static class LeanSphincsN20
{
    /// <summary>The size of the secret seed, which with the profile is the whole secret key, in bytes.</summary>
    public const int SeedSize = 32;

    /// <summary>The size of a public key (P then the root) in bytes: 40.</summary>
    public const int PublicKeySize = 2 * LeanSphincsN20Core.N;

    /// <summary>The size of a message in bytes.</summary>
    public const int MessageSize = 40;

    /// <summary>The size of a signature in bytes: 6,772.</summary>
    public const int SignatureSize = LeanSphincsN20Core.SignatureSize;

    /// <summary>
    /// The number of signing requests one key may serve under a profile, repeats and requests that return no signature
    /// included, at the 159-bit level the specification proves.
    /// </summary>
    public static long SignatureLimit(LeanSphincsN20Profile profile) => profile switch
    {
        LeanSphincsN20Profile.Standard => 130_687,
        LeanSphincsN20Profile.Automated => 33_981_680,
        _ => throw new ArgumentOutOfRangeException(nameof(profile)),
    };

    /// <summary>Verifies a signature. Returns false for a wrong signature and for inputs of the wrong length.</summary>
    /// <param name="publicKey">The 40-byte public key.</param>
    /// <param name="message">The 40-byte message.</param>
    /// <param name="signature">The 6,772-byte signature.</param>
    /// <remarks>At most 920 Keccak-f[1600] permutations, in at most 900 Keccak-256 calls.</remarks>
    public static bool Verify(ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> message, ReadOnlySpan<byte> signature) =>
        LeanSphincsN20Core.Verify(publicKey, message, signature);
}
