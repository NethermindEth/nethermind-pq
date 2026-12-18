using System.Security.Cryptography;
using static Nethermind.PQ.Ethereum.LeanXmss.LeanXmssCore;

namespace Nethermind.PQ.Ethereum.LeanXmss;

/// <summary>A stateful leanXMSS signing key for an inclusive range of leaf indices.</summary>
/// <remarks>
/// <para>The full tree spans 0 through <see cref="uint.MaxValue"/>. Generating it hashes all 2^32 one-time keys.
/// A smaller range uses the reference signer's pruned tree. Both limits enter key derivation and must be saved
/// with the seed. Use a fresh, independent seed for every new key, even when extending a range.</para>
/// <para>Never sign two messages at one index. Persist the next unused index before releasing a signature and
/// restore it when importing the seed. The in-memory check alone cannot protect against restarts or other signers.</para>
/// </remarks>
public sealed class LeanXmssPrivateKey : IDisposable
{
    private const int Cached = 10;
    private const uint BlockMask = (1u << Cached) - 1;

    private readonly byte[] _seed;
    private readonly byte[] _prf = new byte[LeanXmss.SeedSize];
    private readonly byte[] _publicKey = new byte[LeanXmss.PublicKeySize];
    private readonly Lock _gate = new();
    private readonly byte[] _lastMessage = new byte[LeanXmss.MessageSize];
    private long _lastIndex;
    private bool _canRepeat;
    private TreeLevels? _upper;
    private TreeLevels? _lower;
    private uint _block;

    /// <summary>The first leaf belonging to this key.</summary>
    public uint FirstIndex { get; }

    /// <summary>The last leaf belonging to this key, inclusive.</summary>
    public uint FinalIndex { get; }

    /// <summary>The 40-byte public key, public parameter followed by root.</summary>
    public ReadOnlySpan<byte> PublicKey => _publicKey;

    /// <summary>The last signed index, initially one below the first unused index.</summary>
    public long LastIndex { get { lock (_gate) return _lastIndex; } }

    private LeanXmssPrivateKey(ReadOnlySpan<byte> seed, uint firstIndex, uint lastIndex, long firstUnusedIndex, int maxDegreeOfParallelism)
    {
        if (seed.Length != LeanXmss.SeedSize) throw new ArgumentException("A seed is 32 bytes.", nameof(seed));
        ArgumentOutOfRangeException.ThrowIfLessThan(lastIndex, firstIndex);
        ArgumentOutOfRangeException.ThrowIfLessThan(firstUnusedIndex, firstIndex);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(firstUnusedIndex, (long)lastIndex + 1);
        FirstIndex = firstIndex;
        FinalIndex = lastIndex;
        _lastIndex = firstUnusedIndex - 1;
        _seed = seed.ToArray();
        try
        {
            Derive(_seed, firstIndex, lastIndex, _publicKey.AsSpan(0, N), _prf);
            BuildKey(maxDegreeOfParallelism <= 0 ? Environment.ProcessorCount : maxDegreeOfParallelism);
        }
        catch
        {
            Dispose();
            throw;
        }
    }

    /// <summary>Generates a key for indices firstIndex through lastIndex from operating system randomness.</summary>
    public static LeanXmssPrivateKey Generate(uint firstIndex, uint lastIndex, int maxDegreeOfParallelism = 1)
    {
        Span<byte> seed = stackalloc byte[LeanXmss.SeedSize];
        RandomNumberGenerator.Fill(seed);
        try { return new LeanXmssPrivateKey(seed, firstIndex, lastIndex, firstIndex, maxDegreeOfParallelism); }
        finally { CryptographicOperations.ZeroMemory(seed); }
    }

    /// <summary>Derives a key from a 32-byte seed and its inclusive leaf range.</summary>
    /// <param name="seed">A fresh uniformly random seed, or the original seed when restoring this key.</param>
    /// <param name="firstIndex">First leaf of this key, unchanged across restores.</param>
    /// <param name="lastIndex">Last leaf of this key, unchanged across restores.</param>
    /// <param name="firstUnusedIndex">Lowest index still available. Omit only for a new key.</param>
    /// <param name="maxDegreeOfParallelism">Threads for key generation. Zero or less uses all processors.</param>
    public static LeanXmssPrivateKey FromSeed(ReadOnlySpan<byte> seed, uint firstIndex, uint lastIndex,
        long? firstUnusedIndex = null, int maxDegreeOfParallelism = 1) =>
        new(seed, firstIndex, lastIndex, firstUnusedIndex ?? firstIndex, maxDegreeOfParallelism);

    /// <summary>Copies the 32-byte seed. Also persist the original range and the next unused index.</summary>
    public void ExportSeed(Span<byte> destination)
    {
        lock (_gate)
        {
            ObjectDisposedException.ThrowIf(_upper is null, this);
            _seed.CopyTo(destination);
        }
    }

    /// <summary>Signs a 40-byte message under the one-time key at index, writing a 2,264-byte signature.</summary>
    /// <exception cref="InvalidOperationException">This or a higher index was used. Only an exact retry is allowed.</exception>
    public void Sign(uint index, ReadOnlySpan<byte> message, Span<byte> signature)
    {
        if (message.Length != LeanXmss.MessageSize) throw new ArgumentException("A message is 40 bytes.", nameof(message));
        if (signature.Length < LeanXmss.SignatureSize) throw new ArgumentException("A signature is 2,264 bytes.", nameof(signature));
        ArgumentOutOfRangeException.ThrowIfLessThan(index, FirstIndex);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(index, FinalIndex);
        lock (_gate)
        {
            ObjectDisposedException.ThrowIf(_upper is null, this);
            if (index < _lastIndex || (index == _lastIndex && (!_canRepeat || !message.SequenceEqual(_lastMessage))))
                throw new InvalidOperationException("This index or a higher one has already signed.");

            // Snapshot before writing any output. The caller's message may overlap the signature.
            if (index != _lastIndex)
            {
                _lastIndex = index;
                message.CopyTo(_lastMessage);
                _canRepeat = true;
            }

            uint block = index >> Cached;
            if (_lower is null || _block != block)
            {
                TreeLevels scratch = _lower ?? NewBlock();
                _lower = null;
                _lower = BuildBlock(scratch, block, 1);
                _block = block;
            }
            LeanXmssCore.Sign(_publicKey, _seed, _prf, index, _lastMessage, signature);
            _lower.CopyPath(index, signature[PathOffset..]);
            _upper.CopyPath(block, signature[(PathOffset + Cached * N)..]);
        }
    }

    /// <summary>Clears the secret material and releases the tree cache.</summary>
    public void Dispose()
    {
        lock (_gate)
        {
            CryptographicOperations.ZeroMemory(_seed);
            CryptographicOperations.ZeroMemory(_prf);
            CryptographicOperations.ZeroMemory(_lastMessage);
            _upper = _lower = null;
        }
    }

    private static TreeLevels NewBlock() => new(0, Cached, 0, BlockMask);

    // Keep levels 10 through 32 and one 1,024-leaf block below them. Each worker can reuse its
    // block scratch across the whole key, including a full-height tree.
    private void BuildKey(int threads)
    {
        uint first = FirstIndex >> Cached, last = FinalIndex >> Cached;
        TreeLevels upper = new(Cached, Height, first, last);
        if (first == last)
        {
            _block = first;
            _lower = BuildBlock(NewBlock(), first, threads);
            _lower.Root.CopyTo(upper.LeafAt((int)(first & 1)));
        }
        else
        {
            Parallel.For(0, (int)(last - first + 1), new ParallelOptions { MaxDegreeOfParallelism = threads },
                NewBlock, (i, _, scratch) =>
                {
                    BuildBlock(scratch, first + (uint)i, 1).Root.CopyTo(upper.LeafAt(i + (int)(first & 1)));
                    return scratch;
                }, static _ => { });
        }
        upper.Build(_publicKey.AsSpan(0, N), _seed, first, last);
        upper.Root.CopyTo(_publicKey.AsSpan(N));
        _upper = upper;
    }

    private TreeLevels BuildBlock(TreeLevels block, uint number, int threads)
    {
        uint first = Math.Max(FirstIndex, number << Cached);
        uint last = Math.Min(FinalIndex, (number << Cached) | BlockMask);
        int count = (int)(last - first + 1);
        void Fill(int i) => Leaf(_publicKey.AsSpan(0, N), _seed, first + (uint)i, block.LeafAt(i + (int)(first & 1)));
        if (threads == 1)
        {
            for (int i = 0; i < count; i++) Fill(i);
        }
        else Parallel.For(0, count, new ParallelOptions { MaxDegreeOfParallelism = threads }, Fill);
        block.Build(_publicKey.AsSpan(0, N), _seed, first, last);
        return block;
    }

    // Each level starts at an even node and ends at an odd one. At most one missing sibling on
    // either boundary needs a surrogate. The root is a single node.
    private sealed class TreeLevels
    {
        private readonly byte[][] _levels;
        private readonly int _bottom;
        private uint _first;

        internal TreeLevels(int bottom, int top, uint first, uint last)
        {
            _bottom = bottom;
            _levels = new byte[top - bottom + 1][];
            for (int i = 0; i < _levels.Length - 1; i++)
            {
                _levels[i] = new byte[((last | 1) - (first & ~1u) + 1) * N];
                first >>= 1;
                last >>= 1;
            }
            _levels[^1] = new byte[N];
        }

        internal Span<byte> LeafAt(int offset) => _levels[0].AsSpan(offset * N, N);
        internal ReadOnlySpan<byte> Root => _levels[^1];

        internal void Build(ReadOnlySpan<byte> parameter, ReadOnlySpan<byte> seed, uint first, uint last)
        {
            _first = first;
            for (int i = 0; i < _levels.Length - 1; i++)
            {
                Span<byte> level = _levels[i];
                int pairs = (int)((last >> 1) - (first >> 1) + 1);
                if ((first & 1) != 0) MissingNode(parameter, seed, _bottom + i, first - 1, level[..N]);
                if ((last & 1) == 0) MissingNode(parameter, seed, _bottom + i, last + 1, level.Slice((pairs * 2 - 1) * N, N));
                first >>= 1;
                last >>= 1;
                int offset = i == _levels.Length - 2 ? 0 : (int)(first & 1);
                for (int j = 0; j < pairs; j++)
                    Node(parameter, _bottom + i + 1, first + (uint)j, level.Slice(j * 2 * N, 2 * N),
                        _levels[i + 1].AsSpan((j + offset) * N, N));
            }
        }

        internal void CopyPath(uint index, Span<byte> path)
        {
            for (int i = 0; i < _levels.Length - 1; i++)
            {
                uint sibling = ((index >> i) ^ 1) - ((_first >> i) & ~1u);
                _levels[i].AsSpan((int)sibling * N, N).CopyTo(path[(i * N)..]);
            }
        }
    }
}
