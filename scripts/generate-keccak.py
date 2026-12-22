"""Generate src/Nethermind.PQ/Hashing/KeccakF1600.cs, and the round metadata of the leanVM verifier's Keccak GKR in
src/Nethermind.PQ.Ethereum/LeanVm/LeanVmHash.KeccakRounds.cs.

    python scripts/generate-keccak.py

The permutations (one state in general registers, two states in Arm64 Neon registers, four states in AVX2 registers,
eight states in AVX-512 registers) have the same round, so the round is written once here and printed for each. The
rotation amounts and the lane moves of the rho and pi steps are computed from their definition in FIPS 202, not typed
in. The AVX2 code keeps its lanes in aligned memory (body_memory); the others keep them in local variables (body).
"""
from pathlib import Path

TARGET = Path(__file__).resolve().parent.parent / "src" / "Nethermind.PQ" / "Hashing" / "KeccakF1600.cs"
LEANVM_TARGET = Path(__file__).resolve().parent.parent / "src" / "Nethermind.PQ.Ethereum" / "LeanVm" / "LeanVmHash.KeccakRounds.cs"

# FIPS 202, 3.2.2: rotation amounts.
ROT = [[0] * 5 for _ in range(5)]
x, y = 1, 0
for t in range(24):
    ROT[x][y] = ((t + 1) * (t + 2) // 2) % 64
    x, y = y, (2 * x + 3 * y) % 5

# FIPS 202, 3.2.3 after 3.2.2: B[y, 2x + 3y] = rol(A[x, y], ROT[x, y]). Lane index is x + 5y.
SOURCE = {}
for x in range(5):
    for y in range(5):
        SOURCE[y + 5 * ((2 * x + 3 * y) % 5)] = (x + 5 * y, x, ROT[x][y])

# FIPS 202, 3.2.5: round constants from the LFSR.
def round_constants():
    out, r = [], 1
    for _ in range(24):
        rc = 0
        for j in range(7):
            if r & 1:
                rc ^= 1 << ((1 << j) - 1)
            r = ((r << 1) ^ (0x71 if r & 0x80 else 0)) & 0xFF
        out.append(rc)
    return out


class Scalar:
    name, type_ = "Scalar", "ulong"
    def xor(self, a, b): return f"{a} ^ {b}"
    def xor5(self, a): return " ^ ".join(a)
    def rol(self, a, n): return f"BitOperations.RotateLeft({a}, {n})"
    def xor_rol(self, a, d, n): return f"BitOperations.RotateLeft({a} ^ {d}, {n})" if n else f"{a} ^ {d}"
    def chi(self, a, b, c): return f"{a} ^ (~{b} & {c})"
    def constant(self): return "Unsafe.Add(ref constants, round)"
    def theta_d(self, x): return self.xor(f"c{(x + 4) % 5}", self.rol(f"c{(x + 1) % 5}", 1))


class Avx2(Scalar):
    name, type_ = "Avx2", "Vector256<ulong>"
    def rol(self, a, n):
        # A rotation by whole bytes is one byte shuffle; the other amounts are two shifts and an OR.
        if n == 8:
            return f"Avx2.Shuffle({a}.AsByte(), Vector256.Create(0x0605040302010007UL, 0x0E0D0C0B0A09080FUL, 0x0605040302010007UL, 0x0E0D0C0B0A09080FUL).AsByte()).AsUInt64()"
        if n == 56:
            return f"Avx2.Shuffle({a}.AsByte(), Vector256.Create(0x0007060504030201UL, 0x080F0E0D0C0B0A09UL, 0x0007060504030201UL, 0x080F0E0D0C0B0A09UL).AsByte()).AsUInt64()"
        return f"Avx2.Or(Avx2.ShiftLeftLogical({a}, {n}), Avx2.ShiftRightLogical({a}, {64 - n}))"
    two_steps = True
    def chi(self, a, b, c): return f"{a} ^ Avx2.AndNot({b}, {c})"
    def constant(self): return "Vector256.Create(Unsafe.Add(ref constants, round))"


class Avx512(Scalar):
    two_steps = False
    name, type_ = "Avx512", "Vector512<ulong>"
    def xor5(self, a):
        return f"Avx512F.TernaryLogic(Avx512F.TernaryLogic({a[0]}, {a[1]}, {a[2]}, 0x96), {a[3]}, {a[4]}, 0x96)"
    def rol(self, a, n): return f"Avx512F.RotateLeft({a}, {n})"
    def xor_rol(self, a, d, n): return f"Avx512F.RotateLeft({a} ^ {d}, {n})" if n else f"{a} ^ {d}"
    def chi(self, a, b, c): return f"Avx512F.TernaryLogic({a}, {b}, {c}, 0xD2)"
    def constant(self): return "Vector512.Create(Unsafe.Add(ref constants, round))"


class Neon(Scalar):
    """Two states per 128-bit register with the base Arm64 instructions: a rotation is a shift and a shift-and-insert."""
    name, type_ = "Neon", "Vector128<ulong>"
    two_steps = True
    def rol(self, a, n): return f"AdvSimd.ShiftRightAndInsert(AdvSimd.ShiftLeftLogical({a}, {n}), {a}, {64 - n})"
    def chi(self, a, b, c): return f"{a} ^ Vector128.AndNot({c}, {b})"
    def constant(self): return "Vector128.Create(Unsafe.Add(ref constants, round))"


class NeonSha3(Neon):
    """Two states per 128-bit register with the SHA3 extension of Armv8.2: three-way XOR (EOR3), XOR and rotate (XAR,
    RAX1) and the chi step (BCAX) are one instruction each."""
    name, two_steps = "NeonSha3", False
    def xor5(self, a): return f"Sha3.Xor(Sha3.Xor({a[0]}, {a[1]}, {a[2]}), {a[3]}, {a[4]})"
    def xor_rol(self, a, d, n): return f"Sha3.XorRotateRight({a}, {d}, {64 - n})" if n else f"{a} ^ {d}"
    def chi(self, a, b, c): return f"Sha3.BitwiseClearXor({a}, {c}, {b})"
    def theta_d(self, x): return f"Sha3.BitwiseRotateLeftBy1AndXor(c{(x + 4) % 5}, c{(x + 1) % 5})"


def rounds(k, indent, count=24):
    pad = " " * indent
    out = [f"{pad}for (nint round = 0; round < {count}; round++)", f"{pad}{{"]
    p = pad + "    "
    for x in range(5):
        out.append(f"{p}{k.type_} c{x} = {k.xor5([f'a{x + 5 * y}' for y in range(5)])};")
    for x in range(5):
        out.append(f"{p}{k.type_} d{x} = {k.theta_d(x)};")
    for dest in range(25):
        src, column, rot = SOURCE[dest]
        if getattr(k, "two_steps", False) and rot:
            out.append(f"{p}{k.type_} t{dest} = {k.xor(f'a{src}', f'd{column}')};")
            out.append(f"{p}{k.type_} b{dest} = {k.rol(f't{dest}', rot)};")
        else:
            out.append(f"{p}{k.type_} b{dest} = {k.xor_rol(f'a{src}', f'd{column}', rot)};")
    for row in range(5):
        for x in range(5):
            i = 5 * row
            out.append(f"{p}a{i + x} = {k.chi(f'b{i + x}', f'b{i + (x + 1) % 5}', f'b{i + (x + 2) % 5}')};")
    out.append(f"{p}a0 ^= {k.constant()};")
    out.append(f"{pad}}}")
    return out


def last_round(k, indent, lanes):
    """The last round when only the first lanes of the result are wanted: one row of B, a few chi."""
    p = " " * indent
    out = []
    for x in range(5):
        out.append(f"{p}{k.type_} c{x} = {k.xor5([f'a{x + 5 * y}' for y in range(5)])};")
    for x in range(5):
        out.append(f"{p}{k.type_} d{x} = {k.theta_d(x)};")
    for dest in range(5):
        src, column, rot = SOURCE[dest]
        if getattr(k, "two_steps", False) and rot:
            out.append(f"{p}{k.type_} t{dest} = {k.xor(f'a{src}', f'd{column}')};")
            out.append(f"{p}{k.type_} b{dest} = {k.rol(f't{dest}', rot)};")
        else:
            out.append(f"{p}{k.type_} b{dest} = {k.xor_rol(f'a{src}', f'd{column}', rot)};")
    for x in range(lanes):
        out.append(f"{p}a{x} = {k.chi(f'b{x}', f'b{(x + 1) % 5}', f'b{(x + 2) % 5}')};")
    out.append(f"{p}a0 ^= {k.constant().replace('round', '23')};")
    return out


def body(k, load, store, lanes=None):
    out = ["        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);"]
    for i in range(25):
        out.append(f"        {k.type_} a{i} = {load(i)};")
    if lanes is None:
        out += rounds(k, 8)
    else:
        out += rounds(k, 8, 23)
        out.append("        {")
        out += last_round(k, 12, lanes)
        out.append("        }")
    for i in range(25 if lanes is None else lanes):
        out.append(f"        {store(i, f'a{i}')};")
    return out


def memory_round(k, src, dst, constant, indent, parity=True, lanes=None):
    """One round from the buffer src to the buffer dst, or to the caller's state when dst is None (with lanes, only
    the first lanes of the result). Every lane is read from memory once and written to memory once, row by row.

    On entry c0 to c4 hold the column parities of src. With parity, they hold those of dst on exit: every new lane
    is added to the parity of its column when it is stored, so the theta step of the next round reads nothing.
    Sixteen values are alive at the most (five d, five c, five b, one t), which is the number of registers."""
    p = " " * indent
    def load(i): return f"Vector256.Load({src} + {4 * i})"
    out = []
    for x in range(5):
        out.append(f"{p}d{x} = {k.xor(f'c{(x + 4) % 5}', k.rol(f'c{(x + 1) % 5}', 1))};")
    for row in range(5 if lanes is None else 1):
        for x in range(5):
            s, column, rot = SOURCE[5 * row + x]
            if rot:
                out.append(f"{p}t = {k.xor(load(s), f'd{column}')};")
                out.append(f"{p}b{x} = {k.rol('t', rot)};")
            else:
                out.append(f"{p}b{x} = {k.xor(load(s), f'd{column}')};")
        for x in range(5 if lanes is None else lanes):
            value = k.chi(f"b{x}", f"b{(x + 1) % 5}", f"b{(x + 2) % 5}")
            if row == 0 and x == 0:
                value = f"{value} ^ {constant}"
            store = f"StoreUnsafe(ref state, {8 * (5 * row + x)})" if dst is None else f"Store({dst} + {4 * (5 * row + x)})"
            if not parity:
                out.append(f"{p}({value}).{store};")
            elif row == 0:
                out.append(f"{p}c{x} = {value};")
                out.append(f"{p}c{x}.{store};")
            else:
                out.append(f"{p}t = {value};")
                out.append(f"{p}t.{store};")
                out.append(f"{p}c{x} ^= t;")
    return out


def body_memory(k, lanes=None):
    """Four states in AVX2 registers with the state in memory: two buffers of 25 lanes, aligned to 32 bytes, and
    rounds that go from one to the other and back. The first copy of the state into a buffer also gives the column
    parities of the first round, and the last round writes to the caller's state."""
    out = [
        "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);",
        "        ulong* raw = stackalloc ulong[2 * 100 + 4];",
        "        ulong* a = (ulong*)(((nuint)raw + 31) & ~(nuint)31);",
        "        ulong* b = a + 100;",
        f"        {k.type_} c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, b0, b1, b2, b3, b4, t;",
    ]
    for i in range(25):
        if i < 5:
            out.append(f"        c{i} = Vector256.LoadUnsafe(ref state, {8 * i});")
            out.append(f"        c{i}.Store(a + {4 * i});")
        else:
            out.append(f"        t = Vector256.LoadUnsafe(ref state, {8 * i});")
            out.append(f"        t.Store(a + {4 * i});")
            out.append(f"        c{i % 5} ^= t;")
    out.append("        for (nint round = 0; round < 22; round += 2)")
    out.append("        {")
    out += memory_round(k, "a", "b", "Vector256.Create(Unsafe.Add(ref constants, round))", 12)
    out += memory_round(k, "b", "a", "Vector256.Create(Unsafe.Add(ref constants, round + 1))", 12)
    out.append("        }")
    out += memory_round(k, "a", "b", "Vector256.Create(Unsafe.Add(ref constants, 22))", 8)
    out += memory_round(k, "b", None, "Vector256.Create(Unsafe.Add(ref constants, 23))", 8, False, lanes)
    return out


def main():
    rc = round_constants()
    assert rc[0] == 1 and rc[1] == 0x8082 and rc[23] == 0x8000000080008008, "round constants"
    assert SOURCE[1] == (6, 1, 44) and SOURCE[24] == (21, 1, 2) and SOURCE[10] == (1, 1, 1), "rho and pi"
    lines = [
        "// Generated by scripts/generate-keccak.py. Do not edit by hand.",
        "using System.Numerics;",
        "using System.Runtime.CompilerServices;",
        "using System.Runtime.InteropServices;",
        "using System.Runtime.Intrinsics;",
        "using System.Runtime.Intrinsics.Arm;",
        "using System.Runtime.Intrinsics.X86;",
        "",
        "namespace Nethermind.PQ.Hashing;",
        "",
        "/// <summary>",
        "/// The Keccak-f[1600] permutation of FIPS 202, for one state and for eight states at once.",
        "/// </summary>",
        "/// <remarks>",
        "/// A state is 25 lanes of 64 bits; lane x + 5y holds the bits of column x and row y, least significant bit first.",
        "/// Eight states are kept lane by lane: element 8 * lane + k is that lane of state k, so one lane of all eight",
        "/// states is one 512-bit register. With AVX-512 the eight states cost little more than one; with AVX2 they are",
        "/// done as two groups of four; on Arm64 as four groups of two; without vectors, one after another.",
        "/// </remarks>",
        "public static class KeccakF1600",
        "{",
        "    /// <summary>The number of 64-bit lanes in one state.</summary>",
        "    public const int Lanes = 25;",
        "",
        "    /// <summary>The number of states that <see cref=\"PermuteX8\"/> permutes.</summary>",
        "    public const int Width = 8;",
        "",
        "    /// <summary>The number of states that one vector instruction handles on this machine: 8, 4, 2 or 1.</summary>",
        "    public static int VectorWidth => Avx512F.IsSupported ? 8 : Avx2.IsSupported ? 4 : AdvSimd.Arm64.IsSupported ? 2 : 1;",
        "",
        "    private static ReadOnlySpan<ulong> RoundConstants =>",
        "    [",
    ]
    for i in range(0, 24, 4):
        lines.append("        " + ", ".join(f"0x{v:016X}UL" for v in rc[i:i + 4]) + ",")
    lines += [
        "    ];",
        "",
        "    /// <summary>Permutes one state of 25 lanes, with the fastest code for one state on this machine.</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void Permute(ref ulong state) => KeccakF1600Single.Permute(ref state);",
        "",
        "    /// <summary>One state with the plain code of this class, in general registers (the code that the eight-state scalar path runs eight times).</summary>",
        "    internal static void PermutePlain(ref ulong state) => PermuteScalar(ref state, 1);",
        "",
        "    /// <summary>Permutes eight states of 25 lanes each, kept lane by lane (200 elements).</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void PermuteX8(ref ulong state)",
        "    {",
        "        if (Avx512F.IsSupported) PermuteX8Avx512(ref state);",
        "        else if (Avx2.IsSupported) PermuteX8Avx2(ref state);",
        "        else if (AdvSimd.Arm64.IsSupported) PermuteX8Neon(ref state);",
        "        else PermuteX8Scalar(ref state);",
        "    }",
        "",
        "    /// <summary>",
        "    /// Permutes eight states but produces only lanes 0 to 3 of each result, the first 32 bytes of a sponge's",
        "    /// output; the other lanes of the states keep their old values. A hash with a short result does not need",
        "    /// the rest, and the last round is then a fifth of the work.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void PermuteX8First4(ref ulong state)",
        "    {",
        "        if (Avx512F.IsSupported) PermuteX8First4Avx512(ref state);",
        "        else if (Avx2.IsSupported) PermuteX8First4Avx2(ref state);",
        "        else if (AdvSimd.Arm64.IsSupported) PermuteX8First4Neon(ref state);",
        "        else PermuteX8First4Scalar(ref state);",
        "    }",
        "",
        "    /// <summary>Permutes one state but produces only lanes 0 to 3 of the result; see <see cref=\"PermuteX8First4\"/>.</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void PermuteFirst4(ref ulong state) => KeccakF1600Single.PermuteFirst4(ref state);",
        "",
        "    /// <summary>The plain code of this class for <see cref=\"PermuteFirst4\"/>, in general registers.</summary>",
        "    internal static void PermuteFirst4Plain(ref ulong state) => PermuteFirst4Scalar(ref state, 1);",
        "",
        "    internal static void PermuteX8First4Scalar(ref ulong state)",
        "    {",
        "        for (nint k = 0; k < Width; k++) PermuteFirst4Scalar(ref Unsafe.Add(ref state, k), Width);",
        "    }",
        "",
        "    internal static void PermuteX8First4Avx2(ref ulong state)",
        "    {",
        "        PermuteX4First4Avx2(ref state);",
        "        PermuteX4First4Avx2(ref Unsafe.Add(ref state, 4));",
        "    }",
        "",
        "    internal static void PermuteX8First4Neon(ref ulong state)",
        "    {",
        "#if NET11_0_OR_GREATER",
        "        if (Sha3.IsSupported)",
        "        {",
        "            for (nint k = 0; k < Width; k += 2) PermuteX2First4NeonSha3(ref Unsafe.Add(ref state, k));",
        "            return;",
        "        }",
        "#endif",
        "        PermuteX8First4NeonBase(ref state);",
        "    }",
        "",
        "    internal static void PermuteX8First4NeonBase(ref ulong state)",
        "    {",
        "        for (nint k = 0; k < Width; k += 2) PermuteX2First4Neon(ref Unsafe.Add(ref state, k));",
        "    }",
        "",
        "    /// <summary>",
        "    /// <see cref=\"PermuteX8\"/> with Arm64 Neon instructions, two states at a time, with the SHA3 extension when the",
        "    /// processor has it. The caller checks <see cref=\"AdvSimd.Arm64.IsSupported\"/> first.",
        "    /// </summary>",
        "    public static void PermuteX8Neon(ref ulong state)",
        "    {",
        "#if NET11_0_OR_GREATER",
        "        if (Sha3.IsSupported)",
        "        {",
        "            for (nint k = 0; k < Width; k += 2) PermuteX2NeonSha3(ref Unsafe.Add(ref state, k));",
        "            return;",
        "        }",
        "#endif",
        "        PermuteX8NeonBase(ref state);",
        "    }",
        "",
        "    /// <summary><see cref=\"PermuteX8Neon\"/> without the SHA3 extension, on every Arm64 processor.</summary>",
        "    internal static void PermuteX8NeonBase(ref ulong state)",
        "    {",
        "        for (nint k = 0; k < Width; k += 2) PermuteX2Neon(ref Unsafe.Add(ref state, k));",
        "    }",
        "",
        "    /// <summary>",
        "    /// <see cref=\"PermuteX8\"/> without vector instructions: the path of a machine that has neither AVX-512, AVX2",
        "    /// nor Arm64 Neon. It runs on every machine; a caller picks it to test or to time its own code on that path.",
        "    /// </summary>",
        "    public static void PermuteX8Scalar(ref ulong state)",
        "    {",
        "        for (nint k = 0; k < Width; k++) PermuteScalar(ref Unsafe.Add(ref state, k), Width);",
        "    }",
        "",
        "    /// <summary>",
        "    /// <see cref=\"PermuteX8\"/> with AVX2 instructions, four states at a time: the path of a machine without",
        "    /// AVX-512. The caller checks <see cref=\"Avx2.IsSupported\"/> first.",
        "    /// </summary>",
        "    public static void PermuteX8Avx2(ref ulong state)",
        "    {",
        "        PermuteX4Avx2(ref state);",
        "        PermuteX4Avx2(ref Unsafe.Add(ref state, 4));",
        "    }",
        "",
        "    /// <summary>Permutes one state whose lanes are <paramref name=\"stride\"/> elements apart.</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static void PermuteScalar(ref ulong state, nint stride)",
        "    {",
    ]
    lines += body(Scalar(), lambda i: f"Unsafe.Add(ref state, {i} * stride)",
                  lambda i, v: f"Unsafe.Add(ref state, {i} * stride) = {v}")
    lines += [
        "    }",
        "",
        "    /// <summary>Permutes four states: lane i of state k is element 8 * i + k, for k below four.</summary>",
        "    /// <remarks>",
        "    /// The lanes stay in two buffers aligned to 32 bytes, and a round goes from one to the other. Sixteen registers",
        "    /// cannot hold 25 lanes, and what the compiler keeps on its own stack is not aligned: with the lanes in local",
        "    /// variables the time depended on where the caller's stack frame happened to lie, by up to a quarter.",
        "    /// </remarks>",
        "    [SkipLocalsInit]",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static unsafe void PermuteX4Avx2(ref ulong state)",
        "    {",
    ]
    lines += body_memory(Avx2())
    lines += [
        "    }",
        "",
        "    /// <summary>",
        "    /// <see cref=\"PermuteX8\"/> with AVX-512 instructions, eight states in one register per lane. The caller checks",
        "    /// <see cref=\"Avx512F.IsSupported\"/> first.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    public static void PermuteX8Avx512(ref ulong state)",
        "    {",
    ]
    lines += body(Avx512(), lambda i: f"Vector512.LoadUnsafe(ref state, {8 * i})",
                  lambda i, v: f"{v}.StoreUnsafe(ref state, {8 * i})")
    lines += [
        "    }",
        "",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static void PermuteFirst4Scalar(ref ulong state, nint stride)",
        "    {",
    ]
    lines += body(Scalar(), lambda i: f"Unsafe.Add(ref state, {i} * stride)",
                  lambda i, v: f"Unsafe.Add(ref state, {i} * stride) = {v}", 4)
    lines += [
        "    }",
        "",
        "    [SkipLocalsInit]",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    private static unsafe void PermuteX4First4Avx2(ref ulong state)",
        "    {",
    ]
    lines += body_memory(Avx2(), 4)
    lines += [
        "    }",
        "",
        "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
        "    internal static void PermuteX8First4Avx512(ref ulong state)",
        "    {",
    ]
    lines += body(Avx512(), lambda i: f"Vector512.LoadUnsafe(ref state, {8 * i})",
                  lambda i, v: f"{v}.StoreUnsafe(ref state, {8 * i})", 4)
    lines += ["    }"]
    neon_load = lambda i: f"Vector128.LoadUnsafe(ref state, {8 * i})"
    neon_store = lambda i, v: f"{v}.StoreUnsafe(ref state, {8 * i})"
    for k, guard in ((Neon(), False), (NeonSha3(), True)):
        for lanes, label in ((None, ""), (4, "First4")):
            summary = (f"Permutes two states: lane i of state k is element 8 * i + k, for k below two."
                       if lanes is None else f"<see cref=\"PermuteX2{k.name}\"/> producing only lanes 0 to 3.")
            lines += [""]
            if guard:
                lines += ["#if NET11_0_OR_GREATER"]
            lines += [
                f"    /// <summary>{summary}</summary>",
                "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
                f"    private static void PermuteX2{label}{k.name}(ref ulong state)",
                "    {",
            ]
            lines += body(k, neon_load, neon_store, lanes)
            lines += ["    }"]
            if guard:
                lines += ["#endif"]
    lines += ["}", ""]
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {TARGET} ({len(lines)} lines)")
    write_leanvm_rounds(rc)


def write_leanvm_rounds(rc):
    """The same constants, rotations and lane moves for the leanVM verifier, which reads them one round at a time."""
    rho = [0] * 25
    pi = [0] * 25
    for dest, (src, _, rot) in SOURCE.items():
        rho[src] = rot
        pi[src] = dest
    lines = [
        "// Generated by scripts/generate-keccak.py. Do not edit by hand.",
        "namespace Nethermind.PQ.Ethereum.LeanVm;",
        "",
        "internal static partial class LeanVmHash",
        "{",
        "    public const int Rounds = 24;",
        "",
        "    /// <summary>Each round's iota constant (FIPS 202, 3.2.5).</summary>",
        "    public static ReadOnlySpan<ulong> RoundConstants =>",
        "    [",
    ]
    for i in range(0, 24, 4):
        lines.append("        " + ", ".join(f"0x{v:016X}UL" for v in rc[i:i + 4]) + ",")
    lines += [
        "    ];",
        "",
        "    /// <summary>The rho rotation of lane <c>x + 5y</c> (FIPS 202, 3.2.2).</summary>",
        "    public static ReadOnlySpan<int> Rho => [" + ", ".join(str(v) for v in rho) + "];",
        "",
        "    /// <summary>Where pi moves lane <c>x + 5y</c> (FIPS 202, 3.2.3).</summary>",
        "    public static ReadOnlySpan<int> Pi => [" + ", ".join(str(v) for v in pi) + "];",
        "}",
        "",
    ]
    LEANVM_TARGET.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    print(f"wrote {LEANVM_TARGET} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
