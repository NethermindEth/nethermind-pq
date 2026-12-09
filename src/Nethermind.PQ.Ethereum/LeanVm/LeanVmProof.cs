using System.Buffers.Binary;
using Nethermind.PQ.Hashing;

namespace Nethermind.PQ.Ethereum.LeanVm;

/// <summary>One query's opening: its position and the leaf image, its zero prefix included (<c>merkle.rs</c>;
/// <c>formal/Statement/Verifier/Transcript.lean</c>).</summary>
internal sealed class MerklePath(ulong leafIndex, K[] leaf)
{
    public readonly ulong LeafIndex = leafIndex;
    public readonly K[] Leaf = leaf;
}

/// <summary>One commitment's openings: the tree's height, each query's path in the order the verifier samples them,
/// and the root every path climbs to.</summary>
/// <remarks>The Rust verifier recomputes each path's root from its siblings; the decoder hashes the pruned tree once,
/// each node from the children a path lists, so one root is every path's.</remarks>
internal sealed record MerklePhase(int Height, MerklePath[] Paths, Digest Root);

/// <summary>
/// A leanVM execution proof: the scalar stream, and the Merkle openings, one phase per commitment opened
/// (<c>transcript.rs</c>, <c>wire.rs</c>).
/// </summary>
internal sealed class LeanVmProof(E[] stream, MerklePhase[] phases)
{
    /// <summary>The most phases a proof, queries a phase, leaf words and tree height may have (<c>wire.rs</c>): hostile
    /// bytes unprune to a bounded size.</summary>
    public const int MaxPhases = 8;
    public const int MaxQueries = 256;
    public const int MaxLeafWords = 64;
    public const int MaxHeight = 32;

    public readonly E[] Stream = stream;
    public readonly MerklePhase[] Phases = phases;

    /// <summary>
    /// The proof <paramref name="bytes"/> encode, or null unless they are exactly one proof's encoding. Nothing is
    /// verified; every count is bounded before anything is allocated for it.
    /// </summary>
    /// <remarks>
    /// Every count and size is a little-endian <c>u32</c>, every word a little-endian <c>u64</c>: the stream's length
    /// and its elements as two words each; the number of phases, then each phase pruned: its queries' count and
    /// positions in sampling order; the tree's height, the leaf width and the row width; the leaf at each distinct
    /// position, ascending, as its last row-width words; then the siblings no other path's node gives, bottom level
    /// first and left to right within a level (<c>Proof::to_bytes</c>).
    /// </remarks>
    public static LeanVmProof? FromBytes(ReadOnlySpan<byte> bytes) => FromBytes(bytes, KeccakF1600.VectorWidth > 1);

    /// <inheritdoc cref="FromBytes(ReadOnlySpan{byte})"/>
    /// <param name="bytes">The encoding.</param>
    /// <param name="batched">Whether to hash the trees' nodes eight at a time where full groups of eight are left.</param>
    internal static LeanVmProof? FromBytes(ReadOnlySpan<byte> bytes, bool batched)
    {
        Reader input = new(bytes);
        if (!input.U32(out uint length) || !input.Words((long)length * 2, out K[]? words)) return null;
        E[] stream = new E[length];
        for (int i = 0; i < stream.Length; i++) stream[i] = new E(words[2 * i].Value, words[2 * i + 1].Value);
        if (!input.U32(out uint count) || count > MaxPhases) return null;
        MerklePhase[] phases = new MerklePhase[count];
        for (int phase = 0; phase < phases.Length; phase++)
        {
            if (ReadPhase(ref input, batched) is not { } read) return null;
            phases[phase] = read;
        }
        return input.IsEmpty ? new LeanVmProof(stream, phases) : null;
    }

    /// <summary>Unprunes a phase back into its paths, hashing the nodes they share up to the root they all climb to.
    /// Nothing is authenticated here: the verifier checks that root. What is refused is anything but the one encoding
    /// of a phase within the bounds.</summary>
    private static MerklePhase? ReadPhase(ref Reader input, bool batched)
    {
        if (!input.U32(out uint count) || count > MaxQueries) return null;
        ulong[] queries = new ulong[count];
        for (int i = 0; i < queries.Length; i++)
        {
            if (!input.U32(out uint query)) return null;
            queries[i] = query;
        }
        if (!input.U32(out uint height) || !input.U32(out uint leafWords) || !input.U32(out uint rowWords)) return null;
        ulong[] positions = (ulong[])queries.Clone();
        Array.Sort(positions);
        int distinct = 0;
        for (int i = 0; i < positions.Length; i++)
            if (i == 0 || positions[i] != positions[distinct - 1]) positions[distinct++] = positions[i];
        Array.Resize(ref positions, distinct);
        if (!(height <= MaxHeight && leafWords <= MaxLeafWords && rowWords <= leafWords && distinct > 0 && (positions[^1] >> (int)height) == 0))
            return null;

        K[][] leaves = new K[distinct][];
        for (int i = 0; i < distinct; i++)
        {
            if (!input.Words(rowWords, out K[]? row)) return null;
            K[] leaf = new K[leafWords];
            row.CopyTo(leaf, (int)(leafWords - rowWords));
            leaves[i] = leaf;
        }
        // The rows start where the zero words every leaf starts with end.
        if (rowWords > 0)
        {
            bool allZero = true;
            foreach (K[] leaf in leaves) allZero &= leaf[leafWords - rowWords].Value == 0;
            if (allZero) return null;
        }

        // A leaf's hash is that of its words, little-endian.
        int leafBytes = 8 * (int)leafWords;
        byte[] images = new byte[distinct * leafBytes];
        for (int i = 0; i < distinct; i++)
            for (int w = 0; w < leafWords; w++)
                BinaryPrimitives.WriteUInt64LittleEndian(images.AsSpan(i * leafBytes + 8 * w), leaves[i][w].Value);
        Digest[] nodes = new Digest[distinct];
        LeanVmHash.HashEach(images, leafBytes, nodes, batched);

        // Level by level, the nodes the paths climb through, ascending; each level's parents hashed together.
        ulong[] indices = (ulong[])positions.Clone();
        int nodeCount = distinct;
        ulong[] parentIndices = new ulong[distinct];
        Digest[] parents = new Digest[distinct];
        byte[] pairs = new byte[64 * distinct];
        for (int level = 0; level < height; level++)
        {
            int parentCount = 0;
            for (int i = 0; i < nodeCount; i++)
            {
                ulong p = indices[i];
                Digest sibling;
                if ((p & 1) == 0 && i + 1 < nodeCount && indices[i + 1] == (p ^ 1)) sibling = nodes[i + 1];
                // Both children give the same parent; the left one, met first, sets it.
                else if ((p & 1) == 1 && i > 0 && indices[i - 1] == (p ^ 1)) continue;
                else if (!input.Hash(out sibling)) return null;
                parentIndices[parentCount] = p >> 1;
                ((p & 1) == 0 ? nodes[i] : sibling).WriteTo(pairs.AsSpan(64 * parentCount));
                ((p & 1) == 0 ? sibling : nodes[i]).WriteTo(pairs.AsSpan(64 * parentCount + 32));
                parentCount++;
            }
            LeanVmHash.HashEach(pairs.AsSpan(0, 64 * parentCount), 64, parents.AsSpan(0, parentCount), batched);
            (indices, parentIndices) = (parentIndices, indices);
            (nodes, parents) = (parents, nodes);
            nodeCount = parentCount;
        }

        // Every position is below 2^height, so the last level is the root alone.
        MerklePath[] paths = new MerklePath[distinct];
        for (int i = 0; i < distinct; i++) paths[i] = new MerklePath(positions[i], leaves[i]);
        MerklePath[] result = new MerklePath[count];
        for (int q = 0; q < result.Length; q++) result[q] = paths[Array.BinarySearch(positions, queries[q])];
        return new MerklePhase((int)height, result, nodes[0]);
    }

    /// <summary>Bytes being decoded, each read refused past their end.</summary>
    private ref struct Reader(ReadOnlySpan<byte> bytes)
    {
        private ReadOnlySpan<byte> _rest = bytes;

        public readonly bool IsEmpty => _rest.IsEmpty;

        public bool U32(out uint value)
        {
            if (_rest.Length < 4)
            {
                value = 0;
                return false;
            }
            value = BinaryPrimitives.ReadUInt32LittleEndian(_rest);
            _rest = _rest[4..];
            return true;
        }

        public bool Hash(out Digest value)
        {
            if (_rest.Length < 32)
            {
                value = default;
                return false;
            }
            value = Digest.FromBytes(_rest);
            _rest = _rest[32..];
            return true;
        }

        public bool Words(long count, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out K[]? words)
        {
            if (count < 0 || count > _rest.Length / 8)
            {
                words = null;
                return false;
            }
            words = new K[count];
            for (int i = 0; i < words.Length; i++) words[i] = new K(BinaryPrimitives.ReadUInt64LittleEndian(_rest[(8 * i)..]));
            _rest = _rest[(int)(8 * count)..];
            return true;
        }
    }
}
