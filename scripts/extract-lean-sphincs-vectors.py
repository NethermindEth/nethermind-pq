#!/usr/bin/env python3
"""Writes tests/Nethermind.PQ.Tests/Data/LeanSphincsN18Vectors.txt from the Lean, Python and Solidity vectors of
ethereum/lean-sphincs at e03316d, one `name = hex` line each.

    python3 scripts/extract-lean-sphincs-vectors.py <lean-sphincs checkout> <zero-seed vector file>

The second file holds two lines, the public key and the signature of `evm/sphincs.py` for the seed 0^32,
the standard profile and the message 00 01 ... 23. Generate it in the upstream evm directory with:

    python3 -c "import sphincs as s; pk, sk = s.keygen(bytes(32), s.STANDARD); print(pk.hex()); print(s.sign(sk, bytes(range(s.MSG_LEN))).hex())" > zero.txt
"""

import os
import re
import sys

if len(sys.argv) != 3:
    sys.exit(__doc__)

source = open(os.path.join(sys.argv[1], "formal", "Tests", "Spec.lean"), encoding="utf-8").read()
out = []
# `def name : Bytes := hex "..."` or `hex ("..." ++ "..." ...)`
for name, body in re.findall(r'^def (\w+) : Bytes := hex \(?((?:\s*"[0-9a-f]*"(?:\s*\+\+)?)+)\)?', source, re.M):
    out.append((name, "".join(re.findall(r'"([0-9a-f]*)"', body))))
surrogates = re.search(r'def surrogates : List Bytes := \[(.*?)\]', source, re.S).group(1)
out.append(("surrogates", "".join(re.findall(r'"([0-9a-f]*)"', surrogates))))
for name, value in re.findall(r'#guard run \(wotsPk P seed 2 0 (\d+)\) = hex "([0-9a-f]*)"', source):
    out.append((f"wotsPk{name}", value))
with open(sys.argv[2], encoding="ascii") as f:
    fields = f.read().split()
if len(fields) != 2:
    sys.exit("Provide both the zero-seed public key and signature.")
pk, sig = fields
if not re.fullmatch(r"[0-9a-fA-F]{72}", pk) or not re.fullmatch(r"[0-9a-fA-F]{11292}", sig):
    sys.exit("Expected a 36-byte public key and 5,646-byte signature in hex.")
out += [("zeroPublicKey", pk), ("zeroSignature", sig)]
solidity = open(os.path.join(sys.argv[1], "evm", "test", "LeanSphincs.t.sol"), encoding="utf-8").read()
counter = re.search(
    r'check\("python_counter_fedcc3cc", 0x([0-9a-f]{36})0{28}, 0x([0-9a-f]{36})0{28}, '
    r'0x([0-9a-f]{64}), 0x([0-9a-f]{8})0{56},\s+hex"([0-9a-f]{11292})"\)', solidity)
if not counter or counter[5][2 * 3186:2 * 3190] != "fedcc3cc":
    sys.exit("Expected the Solidity vector with WOTS counter fedcc3cc.")
out += [("counterPublicKey", counter[1] + counter[2]), ("counterMessage", counter[3] + counter[4]), ("counterSignature", counter[5])]
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests", "Nethermind.PQ.Tests", "Data", "LeanSphincsN18Vectors.txt")
with open(path, "w") as f:
    for name, value in out:
        f.write(f"{name} = {value}\n")
print("\n".join(f"{n}: {len(v) // 2} bytes" for n, v in out))
