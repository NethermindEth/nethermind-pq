"""Generate src/Nethermind.PQ/Hashing/KeccakF1600Single.cs.

    python scripts/generate-keccak-single.py

Every design is written as a list of operations, run here on random states against a plain Keccak-f[1600] written
from FIPS 202 (so the lane-move and rotation tables are checked before any C# exists), and then printed as C#. The
one-lane-per-register designs (LaneKit, Sha3LaneKit) print the round of the eight-state code and are checked by the
tests only.
"""
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "src" / "Nethermind.PQ" / "Hashing" / "KeccakF1600Single.cs"
M = (1 << 64) - 1

# FIPS 202, 3.2.2: rotation amounts ROT[x][y].
ROT = [[0] * 5 for _ in range(5)]
_x, _y = 1, 0
for _t in range(24):
    ROT[_x][_y] = ((_t + 1) * (_t + 2) // 2) % 64
    _x, _y = _y, (2 * _x + 3 * _y) % 5

# FIPS 202, 3.2.3: B[y, 2x + 3y] = rol(A[x, y]); SOURCE[lane of B] = (lane of A, column x, rotation).
SOURCE = {}
for _x in range(5):
    for _y in range(5):
        SOURCE[_y + 5 * ((2 * _x + 3 * _y) % 5)] = (_x + 5 * _y, _x, ROT[_x][_y])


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


RC = round_constants()


def rol(v, n):
    n %= 64
    return ((v << n) | (v >> (64 - n))) & M if n else v


def reference(a):
    """Keccak-f[1600] straight from FIPS 202, 3.2.1 to 3.2.5 (theta, rho, pi, chi, iota)."""
    a = list(a)
    for r in range(24):
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [a[i] ^ d[i % 5] for i in range(25)]
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                b[y + 5 * ((2 * x + 3 * y) % 5)] = rol(a[x + 5 * y], ROT[x][y])
        a = [b[i] ^ (~b[5 * (i // 5) + (i + 1) % 5] & b[5 * (i // 5) + (i + 2) % 5] & M) for i in range(25)]
        a[0] ^= RC[r]
    return a


# ---------------------------------------------------------------------------------------------------------------
# Vector designs: five 512-bit registers P0..P4, register y holds row (plane) y: lane x is A[x, y], lanes 5 to 7 are
# zero and stay zero (every table below sends zero to them), which lets a permutation pick "nothing" from lane 5.
# Operations: ("tern", d, a, b, c, imm), ("perm", d, src, table), ("perm2", d, lo, table, hi), ("rolv", d, src, table),
# ("rol", d, src, n), ("xor", d, a, b), ("rc", d, src) for iota.
# ---------------------------------------------------------------------------------------------------------------

Z = 5  # a lane that is zero in every register


def tern(imm, a, b, c):
    out = 0
    for bit in range(64):
        i = (((a >> bit) & 1) << 2) | (((b >> bit) & 1) << 1) | ((c >> bit) & 1)
        out |= ((imm >> i) & 1) << bit
    return out


class Design:
    def __init__(self, name, summary):
        self.name, self.summary = name, summary
        self.tables = {}  # name -> 8 values
        self.ops = []

    def table(self, name, values):
        values = list(values) + [Z if "rho" not in name.lower() else 0] * (8 - len(values))
        if name in self.tables:
            assert self.tables[name] == values, name
        self.tables[name] = values
        return name

    def op(self, *o):
        self.ops.append(o)

    def run(self, planes, rc):
        regs = {f"p{y}": list(planes[y]) for y in range(5)}
        for o in self.ops:
            kind, d = o[0], o[1]
            if kind == "tern":
                _, _, a, b, c, imm = o
                regs[d] = [tern(imm, regs[a][i], regs[b][i], regs[c][i]) for i in range(8)]
            elif kind == "perm":
                _, _, s, t = o
                regs[d] = [regs[s][self.tables[t][i] & 7] for i in range(8)]
            elif kind == "perm2":
                _, _, lo, t, hi = o
                both = regs[lo] + regs[hi]
                regs[d] = [both[self.tables[t][i] & 15] for i in range(8)]
            elif kind == "rolv":
                _, _, s, t = o
                regs[d] = [rol(regs[s][i], self.tables[t][i]) for i in range(8)]
            elif kind == "rol":
                _, _, s, n = o
                regs[d] = [rol(v, n) for v in regs[s]]
            elif kind == "xor":
                _, _, a, b = o
                regs[d] = [regs[a][i] ^ regs[b][i] for i in range(8)]
            elif kind == "mov":
                regs[d] = list(regs[o[2]])
            elif kind == "rc":
                _, _, s = o
                regs[d] = [regs[s][0] ^ rc] + regs[s][1:]
            else:
                raise ValueError(kind)
        return [regs[f"p{y}"] for y in range(5)]


SH1 = [1, 2, 3, 4, 0]
SH2 = [2, 3, 4, 0, 1]


GATHER = "pairs"


def gather_pi(d, src, p):
    """Output row p of pi: lane c is lane (3p + c) mod 5 of register c. Three permutations and one XOR."""
    if GATHER == "single":
        for c in range(5):
            idx = [Z] * 5
            idx[c] = (3 * p + c) % 5
            d.op("perm", f"g{c}_{p}", src[c], d.table(f"pis{c}_{p}", idx))
        d.op("tern", f"s_{p}", f"g0_{p}", f"g1_{p}", f"g2_{p}", 0x96)
        d.op("tern", f"t_{p}", f"s_{p}", f"g3_{p}", f"g4_{p}", 0x96)
        return f"t_{p}"
    i01 = d.table(f"pi01_{p}", [(3 * p) % 5, 8 + (3 * p + 1) % 5, Z, Z, Z])
    i23 = d.table(f"pi23_{p}", [Z, Z, (3 * p + 2) % 5, 8 + (3 * p + 3) % 5, Z])
    i4 = d.table(f"pi4_{p}", [Z, Z, Z, Z, (3 * p + 4) % 5])
    d.op("perm2", f"g1_{p}", src[0], i01, src[1])
    d.op("perm2", f"g2_{p}", src[2], i23, src[3])
    d.op("perm", f"g3_{p}", src[4], i4)
    d.op("tern", f"t_{p}", f"g1_{p}", f"g2_{p}", f"g3_{p}", 0x96)
    return f"t_{p}"


def chi_iota(d, b, p):
    d.table("sh1", SH1)
    d.table("sh2", SH2)
    d.op("perm", f"b1_{p}", b, "sh1")
    d.op("perm", f"b2_{p}", b, "sh2")
    first = b
    if p == 0:
        d.op("rc", "bi", b)
        first = "bi"
    d.op("tern", f"n{p}", first, f"b1_{p}", f"b2_{p}", 0xD2)
    if p == 4:
        for y in range(5):
            d.op("mov", f"p{y}", f"n{y}")


def design_planes():
    """XKCP's layout: theta with two permutations of the column parities, rho, pi by gathering, chi."""
    d = Design("Planes", "theta with two lane rotations of the parity, rho with RotateLeftVariable, pi by "
                         "three permutations per row, chi with two lane rotations and one TernaryLogic per row")
    d.op("tern", "c0", "p1", "p2", "p3", 0x96)
    d.op("tern", "c", "c0", "p4", "p0", 0x96)
    d.op("perm", "cm", "c", d.table("prev", [4, 0, 1, 2, 3]))
    d.op("perm", "cp0", "c", d.table("next", [1, 2, 3, 4, 0]))
    d.op("rol", "cp", "cp0", 1)
    for y in range(5):
        d.op("tern", f"q{y}", f"p{y}", "cm", "cp", 0x96)
        d.op("rolv", f"r{y}", f"q{y}", d.table(f"rho{y}", [ROT[x][y] for x in range(5)]))
    for p in range(5):
        t = gather_pi(d, [f"r{y}" for y in range(5)], p)
        chi_iota(d, t, p)
    return d


def design_fused(late_rotate):
    """Theta folded into pi: each output row takes its D lanes straight from the parity by its own permutation."""
    if late_rotate:
        d = Design("FusedLateRho", "pi gathers each output row from the unrotated input rows (three permutations), theta "
                                   "is added to it by two permutations of the column parity, rho is one variable "
                                   "rotation of the output row, chi two lane rotations and one TernaryLogic (the design "
                                   "of Permute)")
    else:
        d = Design("Fused", "rho first, pi by gathering, and theta added to each output row by two permutations of "
                            "the parity, so that theta and pi run side by side; chi as in Planes")
    d.op("tern", "c0", "p1", "p2", "p3", 0x96)
    d.op("tern", "c", "c0", "p4", "p0", 0x96)
    if late_rotate:
        d.op("rol", "cr", "c", 1)
        src = [f"p{y}" for y in range(5)]
    else:
        for y in range(5):
            d.op("rolv", f"r{y}", f"p{y}", d.table(f"rho{y}", [ROT[x][y] for x in range(5)]))
        src = [f"r{y}" for y in range(5)]
    for p in range(5):
        t = gather_pi(d, src, p)
        xs = [(3 * p + c) % 5 for c in range(5)]
        dm = d.table(f"dm{p}", [(x - 1) % 5 for x in xs])
        dp = d.table(f"dp{p}", [(x + 1) % 5 for x in xs])
        rho = d.table(f"rhop{p}", [ROT[x][c] for c, x in enumerate(xs)])
        if late_rotate:
            d.op("perm", f"e1_{p}", "c", dm)
            d.op("perm", f"e2_{p}", "cr", dp)
            d.op("tern", f"u_{p}", t, f"e1_{p}", f"e2_{p}", 0x96)
            d.op("rolv", f"b_{p}", f"u_{p}", rho)
        else:
            d.op("perm", f"f1_{p}", "c", dm)
            d.op("perm", f"f2_{p}", "c", dp)
            d.op("rolv", f"e1_{p}", f"f1_{p}", rho)
            d.op("rolv", f"e2_{p}", f"f2_{p}", d.table(f"rhoq{p}", [(ROT[x][c] + 1) % 64 for c, x in enumerate(xs)]))
            d.op("tern", f"b_{p}", t, f"e1_{p}", f"e2_{p}", 0x96)
        chi_iota(d, f"b_{p}", p)
    return d


def check_design(d):
    rng = random.Random(1)
    for trial in range(20):
        a = [rng.getrandbits(64) for _ in range(25)] if trial else [0] * 25
        planes = [a[5 * y:5 * y + 5] + [0, 0, 0] for y in range(5)]
        for r in range(24):
            planes = d.run(planes, RC[r])
            assert all(planes[y][5:] == [0, 0, 0] for y in range(5)), d.name
        got = [planes[y][x] for y in range(5) for x in range(5)]
        assert got == reference(a), d.name


def permute_imm(imm, order):
    """The TernaryLogic immediate for the operands taken in the given order (a permutation of 0, 1, 2)."""
    out = 0
    for j in range(8):
        new_bits = [(j >> 2) & 1, (j >> 1) & 1, j & 1]
        old = [0, 0, 0]
        for k in range(3):
            old[order[k]] = new_bits[k]
        out |= ((imm >> ((old[0] << 2) | (old[1] << 1) | old[2])) & 1) << j
    return out


def iteration_ops(d, per_iter):
    """The operations of one loop turn of per_iter rounds, with names made unique; rows go p -> z -> p ..."""
    ops = []
    for k in range(per_iter):
        src = "p" if k % 2 == 0 else "z"
        dst = "p" if (k % 2 == 1 or per_iter == 1) else "z"
        rows = {f"p{y}" for y in range(5)}

        def rn(x, k=k, src=src, dst=dst):
            if not isinstance(x, str) or x in d.tables:
                return x
            if x in rows:
                return f"{src}{x[1:]}"
            if x[0] == "n" and x[1:].isdigit():
                return f"{dst}{x[1:]}"
            return f"{x}_{k}" if per_iter > 1 else x
        for o in d.ops:
            if o[0] == "mov":
                continue
            o2 = (o[0], rn(o[1])) + tuple(rn(x) for x in o[2:])
            if o[0] == "rc":
                o2 = o2 + (k,)
            ops.append(o2)
    if per_iter == 1:
        ops = [tuple(f"n{x[1:]}" if isinstance(x, str) and x[0] == "p" and x[1:].isdigit() and i == 1 else x
                     for i, x in enumerate(o)) for o in ops]
        ops += [("mov", f"p{y}", f"n{y}") for y in range(5)]
    return ops


def reorder_terns(ops, persistent):
    """Put first in each TernaryLogic an operand that dies there, so that the destructive form needs no copy."""
    last = {}
    for i, o in enumerate(ops):
        for x in o[2:]:
            if isinstance(x, str):
                last[x] = i
    out = []
    for i, o in enumerate(ops):
        if o[0] == "tern":
            args = list(o[2:5])
            for first in range(3):
                if last.get(args[first]) == i and args[first] not in persistent:
                    order = [first] + [k for k in range(3) if k != first]
                    o = ("tern", o[1], args[order[0]], args[order[1]], args[order[2]], permute_imm(o[5], order))
                    break
        out.append(o)
    return out


def emit_vector(d, per_iter=1, inline=False, reorder=False, name=None):
    """C# for a vector design: loads, a loop of 24 / per_iter turns, stores."""
    name = name or f"PermuteAvx512{d.name}"
    out = [f"    /// <summary>One state in five 512-bit registers, one row each: {d.summary}.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {"]
    out += load_planes()

    def table_expr(t):
        v = d.tables[t]
        return "Vector512.Create(" + ", ".join(f"{x}UL" for x in v) + ")"

    ops = iteration_ops(d, per_iter)
    if reorder:
        ops = reorder_terns(ops, {f"p{y}" for y in range(5)} | {f"z{y}" for y in range(5)} if per_iter == 1 else set())
    used = []
    for o in ops:
        for t in o[2:]:
            if isinstance(t, str) and t in d.tables and t not in used:
                used.append(t)
    if not inline:
        for t in used:
            out.append(f"        Vector512<ulong> {t} = {table_expr(t)};")
    if per_iter > 1:
        out.append("        Vector512<ulong> " + ", ".join(f"z{y}" for y in range(5)) + ";")
    out.append("        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);")
    out.append(f"        for (nint round = 0; round < 24; round += {per_iter})")
    out.append("        {")
    out += [" " * 12 + line for line in vector_lines(ops, table_expr if inline else (lambda t: t))]
    out.append("        }")
    out += store_planes()
    out.append("    }")
    return out


def sliced_last_round(d, keep):
    """The operations of one round that the given outputs depend on, nothing else."""
    ops = [o for o in iteration_ops(d, 1) if o[0] != "mov"]
    needed, out = set(keep), []
    for o in reversed(ops):
        if o[1] in needed:
            out.append(o)
            needed.update(x for x in o[2:] if isinstance(x, str) and x not in d.tables)
    return out[::-1]


def emit_round_loop(d, count, indent):
    pad = " " * indent
    out = [f"{pad}for (nint round = 0; round < {count}; round++)", f"{pad}{{"]
    out += [pad + "    " + line for line in vector_lines(iteration_ops(d, 1), lambda t: t)]
    out.append(f"{pad}}}")
    return out


def table_locals(d, ops):
    used = []
    for o in ops:
        for t in o[2:]:
            if isinstance(t, str) and t in d.tables and t not in used:
                used.append(t)
    return [f"        Vector512<ulong> {t} = Vector512.Create(" + ", ".join(f"{x}UL" for x in d.tables[t]) + ");"
            for t in used]


def emit_first(d, name):
    """23 rounds, then of the last round only what lanes 0 to 3 of the result need (one row of five)."""
    last = sliced_last_round(d, ["n0"])
    out = ["    /// <summary>As the design of <see cref=\"Permute\"/>, but only lanes 0 to 3 of the result are made "
           "and written: the last round computes one row instead of five.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {"]
    out += load_planes()
    out += table_locals(d, iteration_ops(d, 1))
    out.append("        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);")
    out += emit_round_loop(d, 23, 8)
    out.append("        {")
    out.append("            nint round = 23;")
    out += ["            " + line for line in vector_lines(last, lambda t: t)]
    out.append("            n0.GetLower().StoreUnsafe(ref state);")
    out.append("        }")
    out.append("    }")
    return out


def emit_absorb(d, name):
    """A sponge over whole lanes at rate 17: the state stays in registers from one block to the next."""
    out = ["    /// <summary>For each of <paramref name=\"count\"/> blocks of 17 lanes: XOR the block into lanes 0 to 16, "
           "then permute; the state stays in registers between blocks.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state, ref ulong lanes, int count)", "    {"]
    out += load_planes()
    out += table_locals(d, iteration_ops(d, 1))
    out += [
        "        Vector512<ulong> down1 = Vector512.Create(1UL, 2, 3, 4, 5, 8, 8, 8);",
        "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);",
        "        for (int block = 0; block < count; block++)",
        "        {",
        "            ref ulong input = ref Unsafe.Add(ref lanes, 17 * block);",
        "            // Lanes 0 to 16 of the block, without reading past it: row 2 comes from lanes 9 to 16, moved down.",
        "            p0 ^= Vector512.LoadUnsafe(ref input, 0) & low5;",
        "            p1 ^= Vector512.LoadUnsafe(ref input, 5) & low5;",
        "            p2 ^= Avx512F.PermuteVar8x64x2(Vector512.LoadUnsafe(ref input, 9), down1, Vector512<ulong>.Zero);",
        "            p3 ^= Vector128.LoadUnsafe(ref input, 15).ToVector256().ToVector512();",
    ]
    out += emit_round_loop(d, 24, 12)
    out.append("        }")
    out += store_planes()
    out.append("    }")
    return out


def vector_lines(ops, table):
    lines = []
    declared = {f"p{y}" for y in range(5)} | {f"z{y}" for y in range(5)}

    def dst(n):
        if n in declared:
            return n
        declared.add(n)
        return f"Vector512<ulong> {n}"

    for o in ops:
        kind, n = o[0], o[1]
        if kind == "tern":
            _, _, a, b, c, imm = o
            e = f"Avx512F.TernaryLogic({a}, {b}, {c}, 0x{imm:02X})"
        elif kind == "perm":
            e = f"Avx512F.PermuteVar8x64({o[2]}, {table(o[3])})"
        elif kind == "perm2":
            e = f"Avx512F.PermuteVar8x64x2({o[2]}, {table(o[3])}, {o[4]})"
        elif kind == "rolv":
            e = f"Avx512F.RotateLeftVariable({o[2]}, {table(o[3])})"
        elif kind == "rol":
            e = f"Avx512F.RotateLeft({o[2]}, {o[3]})"
        elif kind == "xor":
            e = f"{o[2]} ^ {o[3]}"
        elif kind == "rc":
            k = o[3] if len(o) > 3 else 0
            e = f"{o[2]} ^ Vector512.CreateScalar(Unsafe.Add(ref constants, round{f' + {k}' if k else ''}))"
        elif kind == "mov":
            e = o[2]
        lines.append(f"{dst(n)} = {e};")
    return lines


def load_planes():
    return [
        "        Vector512<ulong> low5 = Vector512.Create(~0UL, ~0UL, ~0UL, ~0UL, ~0UL, 0, 0, 0);",
        "        Vector512<ulong> p0 = Vector512.LoadUnsafe(ref state, 0) & low5;",
        "        Vector512<ulong> p1 = Vector512.LoadUnsafe(ref state, 5) & low5;",
        "        Vector512<ulong> p2 = Vector512.LoadUnsafe(ref state, 10) & low5;",
        "        Vector512<ulong> p3 = Vector512.LoadUnsafe(ref state, 15) & low5;",
        "        // Lanes 17 to 24: row 4 is in lanes 3 to 7; move it down and zero the rest.",
        "        Vector512<ulong> p4 = Avx512F.PermuteVar8x64x2(Vector512.LoadUnsafe(ref state, 17),"
        " Vector512.Create(3UL, 4, 5, 6, 7, 8, 8, 8), Vector512<ulong>.Zero);",
    ]


def store_planes():
    return [
        "        // Each store writes three zero lanes past its row, which the next store overwrites; the last one",
        "        // ends at lane 24: lanes 2 to 4 of row 3, then row 4.",
        "        p0.StoreUnsafe(ref state, 0);",
        "        p1.StoreUnsafe(ref state, 5);",
        "        p2.StoreUnsafe(ref state, 10);",
        "        p3.StoreUnsafe(ref state, 15);",
        "        Avx512F.PermuteVar8x64x2(p3, Vector512.Create(2UL, 3, 4, 8, 9, 10, 11, 12), p4).StoreUnsafe(ref state, 17);",
    ]


# ---------------------------------------------------------------------------------------------------------------
# Scalar designs.
# ---------------------------------------------------------------------------------------------------------------

def chi_formulas():
    """For lane complementing: the cheapest expression of b0 ^ (~b1 & b2) on stored values s_i = b_i ^ f_i, giving
    stored output s = a ^ f. Costs: and, or, andn, xor one operation each; a NOT one more."""
    forms = []
    ops = {
        "and": (lambda u, v: u & v, "{u} & {v}"),
        "or": (lambda u, v: u | v, "({u} | {v})"),
    }
    for name, (f, text) in ops.items():
        for n1 in (0, 1):
            for n2 in (0, 1):
                for nout in (0, 1):
                    cost = 2 + nout
                    # ~u & v and u & ~v are one andn
                    if name == "and" and n1 + n2 == 1:
                        nots = 0
                    else:
                        nots = n1 + n2
                    cost += nots
                    forms.append((cost, name, n1, n2, nout, f, text))
    return forms


def pick_chi(f0, f1, f2, fo):
    best = None
    for cost, name, n1, n2, nout, f, text in chi_formulas():
        ok = True
        for bits in range(8):
            b0, b1, b2 = (bits >> 2) & 1, (bits >> 1) & 1, bits & 1
            s0, s1, s2 = b0 ^ f0, b1 ^ f1, b2 ^ f2
            u, v = s1 ^ n1, s2 ^ n2
            val = s0 ^ (f(u, v) & 1) ^ nout
            if val != ((b0 ^ ((1 - b1) & b2)) ^ fo):
                ok = False
                break
        if ok and (best is None or cost < best[0]):
            best = (cost, name, n1, n2, nout)
    assert best, (f0, f1, f2, fo)
    return best


def chi_text(s0, s1, s2, form):
    cost, name, n1, n2, nout = form
    if name == "and":
        if n1 and not n2:
            inner = f"(~{s1} & {s2})"
        elif n2 and not n1:
            inner = f"({s1} & ~{s2})"
        elif n1 and n2:
            inner = f"(~{s1} & ~{s2})"
        else:
            inner = f"({s1} & {s2})"
    else:
        u = f"~{s1}" if n1 else s1
        v = f"~{s2}" if n2 else s2
        inner = f"({u} | {v})"
    e = f"{s0} ^ {inner}"
    return f"~({e})" if nout else e


COMPLEMENTED = {1, 2, 8, 12, 17, 20}  # The Keccak team's implementation overview, section 2.2


def scalar_unrolled(complement):
    """24 rounds written out; each output row is written into the variables of its five source lanes (which die
    there), so no copies are needed and only one row of B is live at a time."""
    name = "PermuteScalarComplemented" if complement else "PermuteScalarUnrolled"
    summary = ("24 rounds written out, lanes 1, 2, 8, 12, 17, 20 kept complemented so that chi needs fewer NOTs"
               if complement else "24 rounds written out, rows computed in place")
    out = [f"    /// <summary>One state in general registers: {summary}.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {"]
    flags = [(i in COMPLEMENTED) if complement else False for i in range(25)]
    for i in range(25):
        out.append(f"        ulong v{i} = {'~' if flags[i] else ''}Unsafe.Add(ref state, {i});")
    out.append("        ulong c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, b0, b1, b2, b3, b4;")
    where = list(range(25))  # where[lane] = variable holding it
    nots = 0
    for r in range(24):
        out.append(f"        // round {r}")
        cf = []
        for x in range(5):
            out.append(f"        c{x} = " + " ^ ".join(f"v{where[x + 5 * y]}" for y in range(5)) + ";")
            cf.append(sum(flags[x + 5 * y] for y in range(5)) & 1)
        df = []
        for x in range(5):
            out.append(f"        d{x} = c{(x + 4) % 5} ^ BitOperations.RotateLeft(c{(x + 1) % 5}, 1);")
            df.append(cf[(x + 4) % 5] ^ cf[(x + 1) % 5])
        new_where = [None] * 25
        new_flags = [None] * 25
        for row in range(5):
            bf = []
            for x in range(5):
                src, col, rot = SOURCE[5 * row + x]
                e = f"v{where[src]} ^ d{col}"
                out.append(f"        b{x} = " + (f"BitOperations.RotateLeft({e}, {rot});" if rot else f"{e};"))
                bf.append(flags[src] ^ df[col])
            for x in range(5):
                lane = 5 * row + x
                var = where[SOURCE[lane][0]]
                fo = (lane in COMPLEMENTED) if complement else 0
                form = pick_chi(bf[x], bf[(x + 1) % 5], bf[(x + 2) % 5], fo)
                nots += form[0] - 2
                e = chi_text(f"b{x}", f"b{(x + 1) % 5}", f"b{(x + 2) % 5}", form)
                if lane == 0:
                    e = f"{e} ^ 0x{RC[r]:016X}UL"
                out.append(f"        v{var} = {e};")
                new_where[lane] = var
                new_flags[lane] = fo
        where, flags = new_where, [bool(f) for f in new_flags]
    for i in range(25):
        out.append(f"        Unsafe.Add(ref state, {i}) = {'~' if flags[i] else ''}v{where[i]};")
    out.append("    }")
    return out, nots // 24


def scalar_two_round():
    """A loop of twelve, each turn two rounds: A into E and E back into A, so the loop ends without moving lanes."""
    out = ["    /// <summary>One state in general registers: a loop of two rounds, A into E and E back into A.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           "    internal static void PermuteScalarTwoRound(ref ulong state)", "    {",
           "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);"]
    for i in range(25):
        out.append(f"        ulong a{i} = Unsafe.Add(ref state, {i});")
    out.append("        ulong " + ", ".join(f"e{i}" for i in range(25)) + ";")
    out.append("        ulong c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, b0, b1, b2, b3, b4;")
    out.append("        for (nint round = 0; round < 24; round += 2)")
    out.append("        {")
    for half, (s, t) in enumerate((("a", "e"), ("e", "a"))):
        for x in range(5):
            out.append(f"            c{x} = " + " ^ ".join(f"{s}{x + 5 * y}" for y in range(5)) + ";")
        for x in range(5):
            out.append(f"            d{x} = c{(x + 4) % 5} ^ BitOperations.RotateLeft(c{(x + 1) % 5}, 1);")
        for row in range(5):
            for x in range(5):
                src, col, rot = SOURCE[5 * row + x]
                e = f"{s}{src} ^ d{col}"
                out.append(f"            b{x} = " + (f"BitOperations.RotateLeft({e}, {rot});" if rot else f"{e};"))
            for x in range(5):
                e = f"b{x} ^ (~b{(x + 1) % 5} & b{(x + 2) % 5})"
                if row == 0 and x == 0:
                    e += f" ^ Unsafe.Add(ref constants, round + {half})"
                out.append(f"            {t}{5 * row + x} = {e};")
    out.append("        }")
    for i in range(25):
        out.append(f"        Unsafe.Add(ref state, {i}) = a{i};")
    out.append("    }")
    return out


def scalar_memory():
    """The lanes stay in memory (the state and a 25-lane buffer on the stack); each round reads one and writes the
    other, so the JIT keeps only D, one row of B and the parity in registers."""
    out = ["    /// <summary>One state in memory: each round reads the lanes it needs and writes its rows, alternating "
           "between the state and a buffer on the stack, as OpenSSL's x86-64 code does.</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization), SkipLocalsInit]",
           "    internal static void PermuteScalarMemory(ref ulong state)", "    {",
           "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);",
           "        Span<ulong> buffer = stackalloc ulong[25];",
           "        ref ulong a = ref state;",
           "        ref ulong e = ref MemoryMarshal.GetReference(buffer);",
           "        ulong c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, b0, b1, b2, b3, b4;",
           "        for (nint round = 0; round < 24; round += 2)",
           "        {"]
    for half, (s, t) in enumerate((("a", "e"), ("e", "a"))):
        L = lambda arr, i: f"Unsafe.Add(ref {arr}, {i})"
        for x in range(5):
            out.append(f"            c{x} = " + " ^ ".join(L(s, x + 5 * y) for y in range(5)) + ";")
        for x in range(5):
            out.append(f"            d{x} = c{(x + 4) % 5} ^ BitOperations.RotateLeft(c{(x + 1) % 5}, 1);")
        for row in range(5):
            for x in range(5):
                src, col, rot = SOURCE[5 * row + x]
                e = f"{L(s, src)} ^ d{col}"
                out.append(f"            b{x} = " + (f"BitOperations.RotateLeft({e}, {rot});" if rot else f"{e};"))
            for x in range(5):
                e = f"b{x} ^ (~b{(x + 1) % 5} & b{(x + 2) % 5})"
                if row == 0 and x == 0:
                    e += f" ^ Unsafe.Add(ref constants, round + {half})"
                out.append(f"            {L(t, 5 * row + x)} = {e};")
    out.append("        }")
    out.append("    }")
    return out


class LaneKit:
    """One lane per 128-bit register: the eight-state code with one state, no lane moves at all."""
    type_ = "Vector128<ulong>"
    def load(self, i): return f"Vector128.CreateScalarUnsafe(Unsafe.Add(ref state, {i}))"
    def store(self, i, v): return f"Unsafe.Add(ref state, {i}) = {v}.ToScalar()"
    def xor5(self, a): return f"Avx512F.VL.TernaryLogic(Avx512F.VL.TernaryLogic({a[0]}, {a[1]}, {a[2]}, 0x96), {a[3]}, {a[4]}, 0x96)"
    def d(self, cm, cp): return f"{cm} ^ Avx512F.VL.RotateLeft({cp}, 1)"
    def b(self, a, d, rot): return f"Avx512F.VL.RotateLeft({a} ^ {d}, {rot})" if rot else f"{a} ^ {d}"
    def chi(self, b0, b1, b2): return f"Avx512F.VL.TernaryLogic({b0}, {b1}, {b2}, 0xD2)"
    def rc(self, e): return f"{e} ^ Vector128.CreateScalarUnsafe({{rc}})"


class Sha3LaneKit(LaneKit):
    """One lane per 128-bit register with the Arm64 SHA3 extension: EOR3, RAX1, XAR and BCAX."""
    def xor5(self, a): return f"Sha3.Xor(Sha3.Xor({a[0]}, {a[1]}, {a[2]}), {a[3]}, {a[4]})"
    def d(self, cm, cp): return f"Sha3.BitwiseRotateLeftBy1AndXor({cm}, {cp})"
    def b(self, a, d, rot): return f"Sha3.XorRotateRight({a}, {d}, {64 - rot})" if rot else f"{a} ^ {d}"
    def chi(self, b0, b1, b2): return f"Sha3.BitwiseClearXor({b0}, {b2}, {b1})"


def lanes_unrolled(k, name, summary):
    out = [f"    /// <summary>{summary}</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {"]
    for i in range(25):
        out.append(f"        {k.type_} v{i} = {k.load(i)};")
    out.append(f"        {k.type_} " + ", ".join(f"c{x}" for x in range(5)) + ", " + ", ".join(f"d{x}" for x in range(5)) + ", " + ", ".join(f"b{x}" for x in range(5)) + ";")
    where = list(range(25))
    for r in range(24):
        for x in range(5):
            out.append(f"        c{x} = {k.xor5([f'v{where[x + 5 * y]}' for y in range(5)])};")
        for x in range(5):
            out.append(f"        d{x} = {k.d(f'c{(x + 4) % 5}', f'c{(x + 1) % 5}')};")
        nw = [None] * 25
        for row in range(5):
            for x in range(5):
                src, col, rot = SOURCE[5 * row + x]
                out.append(f"        b{x} = {k.b(f'v{where[src]}', f'd{col}', rot)};")
            for x in range(5):
                lane = 5 * row + x
                var = where[SOURCE[lane][0]]
                e = k.chi(f"b{x}", f"b{(x + 1) % 5}", f"b{(x + 2) % 5}")
                if lane == 0:
                    e = k.rc(e).replace("{rc}", f"0x{RC[r]:016X}UL")
                out.append(f"        v{var} = {e};")
                nw[lane] = var
        where = nw
    for i in range(25):
        out.append(f"        {k.store(i, f'v{where[i]}')};")
    out.append("    }")
    return out


def lanes_round(k, s_, t, rc, pad, rows=5, lanes=5):
    """One round from the lane variables s_ to t; with fewer rows or lanes, only that part of the result."""
    out = []
    for x in range(5):
        out.append(f"{pad}c{x} = {k.xor5([f'{s_}{x + 5 * y}' for y in range(5)])};")
    for x in range(5):
        out.append(f"{pad}d{x} = {k.d(f'c{(x + 4) % 5}', f'c{(x + 1) % 5}')};")
    for row in range(rows):
        for x in range(5):
            src, col, rot = SOURCE[5 * row + x]
            out.append(f"{pad}b{x} = {k.b(f'{s_}{src}', f'd{col}', rot)};")
        for x in range(lanes):
            e = k.chi(f"b{x}", f"b{(x + 1) % 5}", f"b{(x + 2) % 5}")
            if row == 0 and x == 0:
                e = k.rc(e).replace("{rc}", rc)
            out.append(f"{pad}{t}{5 * row + x} = {e};")
    return out


def lanes_locals(k):
    out = [f"        {k.type_} a{i} = {k.load(i)};" for i in range(25)]
    out.append(f"        {k.type_} " + ", ".join(f"e{i}" for i in range(25)) + ";")
    out.append(f"        {k.type_} " + ", ".join(f"c{x}" for x in range(5)) + ", " + ", ".join(f"d{x}" for x in range(5)) + ", " + ", ".join(f"b{x}" for x in range(5)) + ";")
    return out


def lanes_loop(k, count, indent):
    pad = " " * indent
    out = [f"{pad}for (nint round = 0; round < {count}; round += 2)", f"{pad}{{"]
    for half, (s_, t) in enumerate((("a", "e"), ("e", "a"))):
        out += lanes_round(k, s_, t, f"Unsafe.Add(ref constants, round + {half})", pad + "    ")
    out.append(f"{pad}}}")
    return out


def lanes_two_round(k, name, summary):
    out = [f"    /// <summary>{summary}</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {",
           "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);"]
    out += lanes_locals(k)
    out += lanes_loop(k, 24, 8)
    for i in range(25):
        out.append(f"        {k.store(i, f'a{i}')};")
    out.append("    }")
    return out


def lanes_first4(k, name, summary):
    """22 rounds in the loop, round 22 whole, and of round 23 only lanes 0 to 3; lanes 4 to 24 are not written."""
    out = [f"    /// <summary>{summary}</summary>",
           "    [MethodImpl(MethodImplOptions.AggressiveOptimization)]",
           f"    internal static void {name}(ref ulong state)", "    {",
           "        ref ulong constants = ref MemoryMarshal.GetReference(RoundConstants);"]
    out += lanes_locals(k)
    out += lanes_loop(k, 22, 8)
    out += lanes_round(k, "a", "e", "Unsafe.Add(ref constants, 22)", "        ")
    out += lanes_round(k, "e", "a", "Unsafe.Add(ref constants, 23)", "        ", rows=1, lanes=4)
    for i in range(4):
        out.append(f"        {k.store(i, f'a{i}')};")
    out.append("    }")
    return out


def check_scalar_model():
    """The in-place renaming and the complemented chi formulas, run on the reference rounds."""
    rng = random.Random(2)
    for complement in (False, True):
        a = [rng.getrandbits(64) for _ in range(25)]
        flags = [(i in COMPLEMENTED) and complement for i in range(25)]
        v = [a[i] ^ (M if flags[i] else 0) for i in range(25)]
        where = list(range(25))
        for r in range(24):
            c, cf = [], []
            for x in range(5):
                c.append(v[where[x]] ^ v[where[x + 5]] ^ v[where[x + 10]] ^ v[where[x + 15]] ^ v[where[x + 20]])
                cf.append(sum(flags[x + 5 * y] for y in range(5)) & 1)
            d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
            df = [cf[(x - 1) % 5] ^ cf[(x + 1) % 5] for x in range(5)]
            nw, nf = [None] * 25, [None] * 25
            for row in range(5):
                b, bf = [], []
                for x in range(5):
                    src, col, rot = SOURCE[5 * row + x]
                    b.append(rol(v[where[src]] ^ d[col], rot))
                    bf.append(flags[src] ^ df[col])
                vals = []
                for x in range(5):
                    lane = 5 * row + x
                    fo = int(lane in COMPLEMENTED) if complement else 0
                    cost, name, n1, n2, nout = pick_chi(bf[x], bf[(x + 1) % 5], bf[(x + 2) % 5], fo)
                    u = b[(x + 1) % 5] ^ (M if n1 else 0)
                    w = b[(x + 2) % 5] ^ (M if n2 else 0)
                    val = b[x] ^ ((u & w) if name == "and" else (u | w)) ^ (M if nout else 0)
                    if lane == 0:
                        val ^= RC[r]
                    vals.append((lane, val, fo))
                for lane, val, fo in vals:
                    var = where[SOURCE[lane][0]]
                    v[var] = val
                    nw[lane], nf[lane] = var, bool(fo)
            where, flags = nw, nf
        got = [v[where[i]] ^ (M if flags[i] else 0) for i in range(25)]
        assert got == reference(a), complement


# ---------------------------------------------------------------------------------------------------------------

def main():
    """Writes the kept designs; with --all also the ones that lost (for measuring them again)."""
    everything = "--all" in sys.argv
    assert RC[0] == 1 and RC[23] == 0x8000000080008008
    assert SOURCE[1] == (6, 1, 44) and SOURCE[24] == (21, 1, 2)
    planes, fused, late = design_planes(), design_fused(False), design_fused(True)
    for d in (planes, fused, late):
        check_design(d)
    check_scalar_model()
    unrolled, _ = scalar_unrolled(False)
    complemented, nots = scalar_unrolled(True)
    print(f"designs checked; complemented chi: {nots} NOTs per round", file=sys.stderr)

    lines = [
        "// Generated by scripts/generate-keccak-single.py. Do not edit by hand.",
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
        "/// Keccak-f[1600] of FIPS 202 for one state at a time, for the hashes that form a chain (a sponge over a long",
        "/// input, a Merkle path), where the eight-state <see cref=\"KeccakF1600.PermuteX8\"/> has nothing to fill its",
        "/// other lanes with.",
        "/// </summary>",
        "/// <remarks>",
        "/// The layout is that of <see cref=\"KeccakF1600\"/>: 25 lanes, lane x + 5y holding column x of row y.",
        "/// With AVX-512 each row is one 512-bit register (lanes 5 to 7 kept zero); pi takes each output row from the",
        "/// five input rows with three permutations, theta is added to each output row by two permutations of the",
        "/// column parity (so theta and pi run side by side), rho is one variable rotation per output row, and chi is",
        "/// two lane rotations and one TernaryLogic per row. On Arm64 with the SHA3 extension (.NET 11) each lane is kept",
        "/// in one 128-bit register. Otherwise the state is permuted in general registers, each round reading its lanes",
        "/// from memory and writing its rows to a second buffer; on Arm64, which has the registers, all 25 lanes stay in",
        "/// local variables instead.",
        "/// No branch or memory index depends on the state, so the time does not depend on the data.",
        "/// </remarks>",
        "public static class KeccakF1600Single",
        "{",
        "    /// <summary>The number of lanes that <see cref=\"Absorb17\"/> takes per block: the rate of SHA3-256 and Keccak-256.</summary>",
        "    public const int Rate17 = 17;",
        "",
        "    /// <summary>True when this class uses vector instructions here: AVX-512, or Arm64 SHA3 on .NET 11.</summary>",
        "    public static bool IsAccelerated =>",
        "#if NET11_0_OR_GREATER",
        "        Sha3.IsSupported ||",
        "#endif",
        "        Avx512F.IsSupported;",
        "",
        "    private static ReadOnlySpan<ulong> RoundConstants =>",
        "    [",
    ]
    for i in range(0, 24, 4):
        lines.append("        " + ", ".join(f"0x{v:016X}UL" for v in RC[i:i + 4]) + ",")
    lines += [
        "    ];",
        "",
        "    /// <summary>Permutes one state of 25 lanes. <see cref=\"KeccakF1600.Permute\"/> calls this.</summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void Permute(ref ulong state)",
        "    {",
        "        if (Avx512F.IsSupported) PermuteAvx512FusedLateRho(ref state);",
        "#if NET11_0_OR_GREATER",
        "        else if (Sha3.IsSupported) PermuteLanesSha3(ref state);",
        "#endif",
        "        else PermuteFallback(ref state);",
        "    }",
        "",
        "    /// <summary>",
        "    /// Permutes one state but produces only lanes 0 to 3 of the result (the first 32 bytes of a sponge's output);",
        "    /// lanes 4 to 24 keep their old values. The last round then computes one row instead of five.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void PermuteFirst4(ref ulong state)",
        "    {",
        "        if (Avx512F.IsSupported) PermuteFirst4Avx512(ref state);",
        "#if NET11_0_OR_GREATER",
        "        else if (Sha3.IsSupported) PermuteFirst4LanesSha3(ref state);",
        "#endif",
        "        else PermuteFirst4Fallback(ref state);",
        "    }",
        "",
        "    /// <summary>",
        "    /// A sponge over whole lanes at rate 17 (136 bytes): for each of <paramref name=\"count\"/> blocks of 17 lanes",
        "    /// at <paramref name=\"lanes\"/>, XOR the block into lanes 0 to 16 of the state and permute. Padding is the",
        "    /// caller's. With AVX-512 the state stays in registers from one block to the next.",
        "    /// </summary>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    public static void Absorb17(ref ulong state, ref ulong lanes, int count)",
        "    {",
        "        if (count <= 0) return;",
        "        if (Avx512F.IsSupported) Absorb17Avx512(ref state, ref lanes, count);",
        "#if NET11_0_OR_GREATER",
        "        else if (Sha3.IsSupported) Absorb17LanesSha3(ref state, ref lanes, count);",
        "#endif",
        "        else Absorb17Fallback(ref state, ref lanes, count);",
        "    }",
        "",
        "    /// <summary>The path of <see cref=\"PermuteFirst4\"/> for machines without AVX-512 or Arm64 SHA3.</summary>",
        "    internal static void PermuteFirst4Fallback(ref ulong state) => KeccakF1600.PermuteFirst4Plain(ref state);",
        "",
        "    /// <summary>The path of <see cref=\"Absorb17\"/> for machines without AVX-512 or Arm64 SHA3.</summary>",
        "    internal static void Absorb17Fallback(ref ulong state, ref ulong lanes, int count)",
        "    {",
        "        for (int block = 0; block < count; block++)",
        "        {",
        "            ref ulong input = ref Unsafe.Add(ref lanes, Rate17 * block);",
        "            for (int i = 0; i < Rate17; i++) Unsafe.Add(ref state, i) ^= Unsafe.Add(ref input, i);",
        "            PermuteFallback(ref state);",
        "        }",
        "    }",
        "",
        "    /// <summary>The path of <see cref=\"Permute\"/> for machines without AVX-512 or Arm64 SHA3.</summary>",
        "    /// <remarks>Arm64 has the registers to keep all 25 lanes in locals; x86 has 15, so it keeps them in memory.</remarks>",
        "    [MethodImpl(MethodImplOptions.AggressiveInlining)]",
        "    internal static void PermuteFallback(ref ulong state)",
        "    {",
        "        if (RuntimeInformation.ProcessArchitecture == Architecture.Arm64) PermuteScalarTwoRound(ref state);",
        "        else PermuteScalarMemory(ref state);",
        "    }",
        "",
    ]
    for d in (late, fused, planes):
        lines += emit_vector(d) + [""]
    lines += emit_first(late, "PermuteFirst4Avx512") + [""]
    lines += emit_absorb(late, "Absorb17Avx512") + [""]
    lines += lanes_two_round(LaneKit(), "PermuteLanesTwoRound", "One lane per 128-bit register (no lane moves at all, as in the eight-state code), a loop of two rounds.") + [""]
    lines += ["#if NET11_0_OR_GREATER"]
    lines += lanes_two_round(Sha3LaneKit(), "PermuteLanesSha3", "One lane per 128-bit register with the Arm64 SHA3 extension, a loop of two rounds.")
    lines += [""] + lanes_first4(Sha3LaneKit(), "PermuteFirst4LanesSha3", "<see cref=\"PermuteLanesSha3\"/>, but only lanes 0 to 3 of the result are made and written.")
    lines += [
        "",
        "    /// <summary><see cref=\"Absorb17\"/> with <see cref=\"PermuteLanesSha3\"/>.</summary>",
        "    internal static void Absorb17LanesSha3(ref ulong state, ref ulong lanes, int count)",
        "    {",
        "        for (int block = 0; block < count; block++)",
        "        {",
        "            ref ulong input = ref Unsafe.Add(ref lanes, Rate17 * block);",
        "            for (int i = 0; i < Rate17; i++) Unsafe.Add(ref state, i) ^= Unsafe.Add(ref input, i);",
        "            PermuteLanesSha3(ref state);",
        "        }",
        "    }",
    ]
    lines += ["#endif", ""]
    lines += scalar_two_round() + [""] + scalar_memory()
    if everything:
        lines += [""] + lanes_unrolled(LaneKit(), "PermuteLanesUnrolled", "One lane per 128-bit register, 24 rounds written out, rows in place.")
        lines += [""] + unrolled + [""] + complemented
    lines.append("}")
    TARGET.write_text("\n".join(lines) + "\n", newline="\n")
    print(f"wrote {TARGET}", file=sys.stderr)


if __name__ == "__main__":
    main()
