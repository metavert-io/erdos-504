#!/usr/bin/env python3
"""Route D: cake_lpr certificates for the forbidden sets' refutations (Lemma 4 criterion as a CNF).

For a family S_0..S_{k-1}: variable z[p,q,x] for index pairs p < q and x in D(p,q) = S_q & (S_p + M);
  ALO: OR_x z[p,q,x]                                   for every pair
  TRI: not z[u,v,x] or not z[v,w,y] or not z[u,w,t]    for every u < v < w and x, y, t with the circular gaps of
                                                       {x, y, t + M} not all <= M.
A choice satisfying Lemma 4's conditions satisfies every clause (one true z per pair), so UNSAT => no such choice =>
not TB-realisable (Lemma 4). Pipeline: cadical --lrat -> lrat-trim -> cake_lpr, verdict line matched exactly.

Usage: forbcert.py FORBMASKS.txt OUTDIR WORKERS [only_line_numbers_file]
"""
import sys, os, json, time, hashlib, subprocess
from itertools import combinations
from multiprocessing import Pool

CADICAL = os.environ.get("CADICAL", "cadical")        # tools: on PATH, or absolute paths in these variables
LRAT_TRIM = os.environ.get("LRAT_TRIM", "lrat-trim")
CAKE_LPR = os.environ.get("CAKE_LPR", "cake_lpr")
M, L = 15, 30


def rot(S, r):
    r %= L
    return ((S << r) | (S >> (L - r))) & ((1 << L) - 1) if r else S


def gaps_ok(a, b, c):
    t = sorted((a, b, c))
    return t[1] - t[0] <= M and t[2] - t[1] <= M and L - (t[2] - t[0]) <= M


def cnf(fam):
    k = len(fam)
    var = {}
    D = {}
    for p, q in combinations(range(k), 2):
        D[(p, q)] = [x for x in range(L) if (fam[q] & rot(fam[p], M)) >> x & 1]
        for x in D[(p, q)]:
            var[(p, q, x)] = len(var) + 1
    cl = [[var[(p, q, x)] for x in D[(p, q)]] for p, q in combinations(range(k), 2)]
    for u, v, w in combinations(range(k), 3):
        for x in D[(u, v)]:
            for y in D[(v, w)]:
                for t in D[(u, w)]:
                    if not gaps_ok(x, y, (t + M) % L):
                        cl.append([-var[(u, v, x)], -var[(v, w, y)], -var[(u, w, t)]])
    return len(var), cl


def one(job):
    ln, fam, outdir = job
    base = os.path.join(outdir, f"f{ln}")
    nv, cl = cnf(fam)
    with open(base + ".cnf", "w") as f:
        f.write(f"p cnf {nv} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl))
    h = hashlib.sha256(open(base + ".cnf", "rb").read()).hexdigest()
    p = subprocess.run(["nice", "-n", "10", CADICAL, "-q", "--lrat", base + ".cnf", base + ".lrat"],
                       capture_output=True, text=True)
    v = "UNSAT" if "s UNSATISFIABLE" in p.stdout else ("SAT" if "s SATISFIABLE" in p.stdout else "ERR")
    cake = "NA"
    if v == "UNSAT":
        subprocess.run(["nice", "-n", "10", LRAT_TRIM, "-q", base + ".cnf", base + ".lrat", base + ".trim.lrat"],
                       capture_output=True)
        q = subprocess.run(["nice", "-n", "10", CAKE_LPR, base + ".cnf", base + ".trim.lrat"],
                           capture_output=True, text=True)
        cake = "VERIFIED" if any(x.strip() == "s VERIFIED UNSAT" for x in q.stdout.splitlines()) else "FAIL"
    for ext in (".cnf", ".lrat", ".trim.lrat"):
        if os.path.exists(base + ext):
            os.remove(base + ext)
    return {"line": ln, "k": len(fam), "vars": nv, "clauses": len(cl), "cnf_sha256": h, "solver": v, "cake": cake}


if __name__ == "__main__":
    src, outdir, W = sys.argv[1], sys.argv[2], int(sys.argv[3])
    only = None
    if len(sys.argv) > 4:
        only = {int(x) for x in open(sys.argv[4]).read().split()}
    os.makedirs(outdir, exist_ok=True)
    man = os.path.join(outdir, "MANIFEST.jsonl")
    done = set()
    if os.path.exists(man):
        done = {json.loads(l)["line"] for l in open(man)}
    jobs = []
    for ln, line in enumerate(open(src)):
        t = [int(x) for x in line.split()]
        if (only is None or ln in only) and ln not in done:
            jobs.append((ln, t[1:], outdir))
    print(f"{len(done)} done, {len(jobs)} to run", flush=True)
    t0 = time.time()
    with Pool(W) as pool, open(man, "a") as f:
        for r in pool.imap_unordered(one, jobs, chunksize=4):
            f.write(json.dumps(r) + "\n")
            if r["cake"] != "VERIFIED":
                print("NOT VERIFIED:", r, flush=True)
    print(f"finished in {time.time() - t0:.0f} s", flush=True)
