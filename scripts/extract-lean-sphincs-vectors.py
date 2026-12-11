#!/usr/bin/env python3
"""Writes tests/Nethermind.PQ.Tests/Data/LeanSphincsN18Vectors.txt: the hex vectors of formal/Tests/Spec.lean of
ethereum/lean-sphincs, one `name = hex` line each, in the order of that file.

    python3 scripts/extract-lean-sphincs-vectors.py <lean-sphincs checkout> [zero-seed vector file]

The optional second file holds two lines, the public key and the signature of `evm/sphincs.py` for the seed 0^32,
the standard profile and the message 00 01 ... 23 (the `__main__` of that file); they become `zeroPublicKey` and
`zeroSignature`."""

import os
import re
import sys

source = open(os.path.join(sys.argv[1], "formal", "Tests", "Spec.lean")).read()
out = []
# `def name : Bytes := hex "..."` or `hex ("..." ++ "..." ...)`
for name, body in re.findall(r'^def (\w+) : Bytes := hex \(?((?:\s*"[0-9a-f]*"(?:\s*\+\+)?)+)\)?', source, re.M):
    out.append((name, "".join(re.findall(r'"([0-9a-f]*)"', body))))
surrogates = re.search(r'def surrogates : List Bytes := \[(.*?)\]', source, re.S).group(1)
out.append(("surrogates", "".join(re.findall(r'"([0-9a-f]*)"', surrogates))))
for name, value in re.findall(r'#guard run \(wotsPk P seed 2 0 (\d+)\) = hex "([0-9a-f]*)"', source):
    out.append((f"wotsPk{name}", value))
if len(sys.argv) > 2:
    pk, sig = open(sys.argv[2]).read().split()
    out += [("zeroPublicKey", pk), ("zeroSignature", sig)]
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests", "Nethermind.PQ.Tests", "Data", "LeanSphincsN18Vectors.txt")
with open(path, "w") as f:
    for name, value in out:
        f.write(f"{name} = {value}\n")
print("\n".join(f"{n}: {len(v) // 2} bytes" for n, v in out))
