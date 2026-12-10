#!/usr/bin/env python3
"""Route D: audit a certification manifest against its cube list: every cube id exactly once, A field equal to the cube's
A, solver UNSAT and cake VERIFIED on every row; totals. Exit status 0 only if everything holds.
Usage: audit.py CUBES.txt MANIFEST.jsonl
"""
import sys, json, hashlib, collections

cubes = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]
R = [json.loads(l) for l in open(sys.argv[2])]
ids = [c[0] for c in cubes]
spec = {c[0]: c for c in cubes}
cnt = collections.Counter(r["id"] for r in R)
missing = [i for i in ids if cnt[i] == 0]
extra = [i for i in cnt if i not in spec]
dups = [i for i, n in cnt.items() if n > 1]
bad = [r["id"] for r in R if not (r["solver"] == "UNSAT" and r.get("cake") == "VERIFIED")]
amis = [r["id"] for r in R if r["id"] in spec and sorted(int(x) for x in spec[r["id"]][1].split(",")) != r["A"]]
rmis = [r["id"] for r in R if r["id"] in spec and int(spec[r["id"]][3]) != r["r"]]
tot = sum(r["solve_s"] + r.get("trim_s", 0) + r.get("cake_s", 0) for r in R)
pb = sum(r.get("proof_bytes", 0) for r in R)
ok = not (missing or extra or dups or bad or amis or rmis)
print(f"cube list: {len(ids)} cubes (sha256 {hashlib.sha256(open(sys.argv[1], 'rb').read()).hexdigest()})")
print(f"manifest:  {len(R)} rows (sha256 {hashlib.sha256(open(sys.argv[2], 'rb').read()).hexdigest()})")
print(f"missing {len(missing)}, extra {len(extra)}, duplicated {len(dups)}, not UNSAT+VERIFIED {len(bad)},"
      f" A mismatch {len(amis)}, r mismatch {len(rmis)}")
print(f"verdict counts: {dict(collections.Counter((r['solver'], r.get('cake')) for r in R))}")
print(f"total solve+trim+cake seconds {tot:.0f}; trimmed LRAT {pb / 1e6:.1f} MB; max proof"
      f" {max(r.get('proof_bytes', 0) for r in R) / 1e6:.1f} MB; max solve {max(r['solve_s'] for r in R):.1f} s")
print("AUDIT", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
