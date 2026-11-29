#!/usr/bin/env python3
# Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Compare LNSym's results (pvmdiff gen) with sail-arm's C emulator (harness.sail).

usage: pvmdiff-compare.py lnsym.txt sail.txt insts.txt
Each line is `T <i> PC=.. NZCV=.. X0=.. .. X30=.. M0=.. M1=..` or, for LNSym, `T <i> ERR`.
A test passes when every field agrees; an LNSym error passes only when sail-arm did not advance
to PC + 4 (it took an exception). Exits 1 on any mismatch."""
import sys

def parse(path):
    out = {}
    for line in open(path):
        parts = line.split()
        if len(parts) < 3 or parts[0] != "T":
            continue
        i = int(parts[1])
        if parts[2] == "ERR":
            out[i] = "ERR"
            continue
        out[i] = {k: int(v, 16) for k, v in (p.split("=") for p in parts[2:])}
    return out

def main(lnsym_path, sail_path, insts_path):
    ln, sa = parse(lnsym_path), parse(sail_path)
    insts = [l.strip() for l in open(insts_path)]
    try:
        inputs = [l.strip() for l in open(lnsym_path + ".inputs")]
    except OSError:
        inputs = [""] * len(insts)
    bad = 0
    for i in sorted(ln):
        if i not in sa:
            print(f"test {i} ({insts[i]}): missing from sail output"); bad += 1; continue
        a, b = ln[i], sa[i]
        if a == "ERR":
            if b["PC"] == 0x1004:
                print(f"MISMATCH test {i} ({insts[i]}): LNSym error, sail-arm executed normally"); print(f"  inputs: {inputs[i]}"); bad += 1
            continue
        diffs = [k for k in a if a[k] != b.get(k)]
        if diffs:
            bad += 1
            print(f"MISMATCH test {i} ({insts[i]}): " + ", ".join(f"{k} lnsym={a[k]:#x} sail={b.get(k, 0):#x}" for k in diffs))
            print(f"  inputs: {inputs[i]}")
    n = len(ln)
    print(f"{n - bad}/{n} tests agree")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:4]))
