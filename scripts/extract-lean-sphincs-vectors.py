#!/usr/bin/env python3
"""Writes tests/Nethermind.PQ.Tests/Data/LeanSphincsN20Vectors.txt from the Lean, Python and Solidity vectors of
ethereum/lean-sphincs at d06a1ad, and LeanSphincsN20Solidity.bin with the Solidity cases.

    python3 scripts/extract-lean-sphincs-vectors.py <lean-sphincs checkout> <zero-seed vector file>

The second file holds two lines, the public key and the signature of `evm/sphincs.py` for the seed 0^32,
the standard profile and the message 00 01 ... 27. Generate it from the upstream evm directory.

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
if not re.fullmatch(r"[0-9a-fA-F]{80}", pk) or not re.fullmatch(r"[0-9a-fA-F]{13544}", sig):
    sys.exit("Expected a 40-byte public key and 6,772-byte signature in hex.")
out += [("zeroPublicKey", pk), ("zeroSignature", sig)]
solidity = open(os.path.join(sys.argv[1], "evm", "test", "LeanSphincs.t.sol"), encoding="utf-8").read()
# Fixed-width records, with the ten accepted cases first. Pin the complete file in the tests.
accepted, rejected = [], []
counter = None
for name, body in re.findall(r'function test_python_(\w+)\(\).*?\{(.*?)\}', solidity, re.S):
    fields = body
    if 'pythonKey0_0()' in body:
        helper = re.search(r'function pythonKey0_0\(\).*?\{(.*?)\}', solidity, re.S)
        if not helper:
            sys.exit("Missing Solidity vector helper pythonKey0_0.")
        fields = helper[1]
    values = re.findall(r'hex"([0-9a-f]+)"', fields)
    if len(values) != 3:
        sys.exit(f"Expected three hex byte strings for {name}. Use ethereum/lean-sphincs at d06a1ad for the Solidity layout.")
    key, message, signature = values
    if (len(key), len(message), len(signature)) != (80, 80, 13544):
        sys.exit(f"Wrong field length for {name}.")
    record = bytes.fromhex(key + message + signature)
    if 'refused(' in body:
        rejected.append(record)
    elif 'check(' in body:
        accepted.append(record)
        if name == "counter_fedcc9c1":
            counter = key, message, signature
    else:
        sys.exit(f"Unknown verdict for {name}.")
if (len(accepted), len(rejected)) != (10, 27):
    sys.exit("Unexpected Solidity vector count.")
if not counter or counter[2][2 * 3760:2 * 3764] != "fedcc9c1":
    sys.exit("Expected the Solidity vector with WOTS counter fedcc9c1.")
out += [("counterPublicKey", counter[0]), ("counterMessage", counter[1]), ("counterSignature", counter[2])]
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests", "Nethermind.PQ.Tests", "Data", "LeanSphincsN20Vectors.txt")
with open(os.path.join(os.path.dirname(path), "LeanSphincsN20Solidity.bin"), "wb") as f:
    f.write(b"".join(accepted + rejected))
with open(path, "w") as f:
    for name, value in out:
        f.write(f"{name} = {value}\n")
print("\n".join(f"{n}: {len(v) // 2} bytes" for n, v in out))
