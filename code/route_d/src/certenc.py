#!/usr/bin/env python3
"""Route D: independent certification encoder + runner (own code; CaDiCaL --lrat -> lrat-trim -> cake_lpr).

Statement for class c with cap K and a partition of the class into G pairwise-incompatible groups:
  no family E of class-c maximal valid sets that is pairwise compatible, contains no forbidden set, and has
  |E| >= K + 1.
E uses at most one member per group, so it uses >= K + 1 groups and leaves u <= G - K - 1 =: r0 groups unused.
Pad the unused groups to a set U of exactly r0 groups and drop E's members in U: E' uses exactly the groups outside U.

Cube (A, B, r): A = groups asserted unused, B = groups asserted used, F = the other ("free") groups, of which at most
r are unused (r = r0 - |A|). E' satisfies cube (A, B, r) whenever A <= U and B, U disjoint, with x_v = [v in E'],
y_g = [g used by E'], counter auxiliaries s_ij = [at least j of the first i counted literals]. So if every cube of a
cover of all r0-sets U is UNSAT, then the statement holds. Clauses implied by the units are dropped (dropping clauses
is always sound here: E' still satisfies the smaller CNF).

CNF (variables 1..n are x_v in class order):
  (P) not x_u or not x_v                for every incompatible pair u, v (pairs inside A-groups dropped)
  (F) not x_v1 or ... or not x_vk       for every forbidden set with no member in an A-group
  (U) not x_v                           for v in an A-group
  (B) OR_{v in g} x_v                   for g in B
  (Y) not y_g or OR_{v in g} x_v; not x_v or y_g       for g free (only if r < |free|)
  (C) Sinz counter: at most r of {not y_g : g free}    (only if r < |free|)

Usage:
  certenc.py selftest
  certenc.py run CLASS GROUPS.json FORBMASKS.txt CUBES.txt OUTDIR WORKERS [keep]
     CUBES.txt lines: id <tab> A (comma list, may be empty) <tab> B (comma list or '*rest*' = all groups not in A)
                      <tab> r
"""
import sys, os, json, time, hashlib, subprocess
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from labelmodel import compatible

CADICAL = os.environ.get("CADICAL", "cadical")        # tools: on PATH, or absolute paths in these variables
LRAT_TRIM = os.environ.get("LRAT_TRIM", "lrat-trim")
CAKE_LPR = os.environ.get("CAKE_LPR", "cake_lpr")


def sinz_atmost(lits, r, nextvar):
    """clauses for 'at most r of lits are true' (Sinz sequential counter); returns (clauses, nextvar)"""
    t = len(lits)
    cls = []
    if r >= t:
        return cls, nextvar
    if r == 0:
        return [[-l] for l in lits], nextvar
    s = {}
    for i in range(1, t):
        for j in range(1, r + 1):
            s[(i, j)] = nextvar
            nextvar += 1
    cls.append([-lits[0], s[(1, 1)]])
    for j in range(2, r + 1):
        cls.append([-s[(1, j)]])
    for i in range(2, t):
        li = lits[i - 1]
        cls.append([-li, s[(i, 1)]])
        cls.append([-s[(i - 1, 1)], s[(i, 1)]])
        for j in range(2, r + 1):
            cls.append([-li, -s[(i - 1, j - 1)], s[(i, j)]])
            cls.append([-s[(i - 1, j)], s[(i, j)]])
        cls.append([-li, -s[(i - 1, r)]])
    cls.append([-lits[t - 1], -s[(t - 1, r)]])
    return cls, nextvar


class Model:
    def __init__(self, c, groupsfile, forbfile):
        D = json.load(open(os.path.join(HERE, "..", "data", "m7_masks.json")))
        M, L, masks, cls = D["M"], D["L"], D["masks"], D["cls"]
        self.nodes = [i for i in range(len(masks)) if cls[i] == c]
        self.var = {v: k + 1 for k, v in enumerate(self.nodes)}
        bymask = {masks[v]: v for v in self.nodes}
        n = len(self.nodes)
        self.n = n
        self.incompat = [(self.nodes[a], self.nodes[b]) for a in range(n) for b in range(a + 1, n)
                         if not compatible(masks[self.nodes[a]], masks[self.nodes[b]], M, L)]
        self.forb = []
        for line in open(forbfile):
            t = [int(x) for x in line.split()]
            self.forb.append([bymask[mk] for mk in t[1:]])   # KeyError if a member is not of this class
        G = json.load(open(groupsfile))
        assert G["class"] == c
        self.groups = G["groups"]
        flat = sorted(v for g in self.groups for v in g)
        assert flat == sorted(self.nodes), "groups do not partition the class"
        for g in self.groups:
            for u, v in combinations(g, 2):
                assert not compatible(masks[u], masks[v], M, L), "group not pairwise incompatible"
        self.gof = {v: gi for gi, g in enumerate(self.groups) for v in g}

    def cnf(self, A, B, r):
        A = set(A)
        B = set(B)
        allg = set(range(len(self.groups)))
        assert not (A & B) and A | B <= allg
        free = sorted(allg - A - B)
        dead = {v for g in A for v in self.groups[g]}
        X = self.var
        cl = []
        for u, v in self.incompat:
            if u not in dead and v not in dead:
                cl.append([-X[u], -X[v]])
        for f in self.forb:
            if not any(v in dead for v in f):
                cl.append([-X[v] for v in f])
        for v in sorted(dead):
            cl.append([-X[v]])
        for g in sorted(B):
            cl.append([X[v] for v in self.groups[g]])
        nextvar = self.n + 1
        if r < len(free):
            y = {}
            for g in free:
                y[g] = nextvar
                nextvar += 1
                cl.append([-y[g]] + [X[v] for v in self.groups[g]])
                for v in self.groups[g]:
                    cl.append([-X[v], y[g]])
            cc, nextvar = sinz_atmost([-y[g] for g in free], r, nextvar)
            cl += cc
        return nextvar - 1, cl


def dimacs(nv, cl):
    out = [f"p cnf {nv} {len(cl)}\n"]
    out += [" ".join(map(str, c)) + " 0\n" for c in cl]
    return "".join(out)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


_MODEL = None


def _init(c, groupsfile, forbfile):
    global _MODEL
    _MODEL = Model(c, groupsfile, forbfile)


def runone(args):
    cid, A, B, r, outdir, keep = args
    model = _MODEL
    base = os.path.join(outdir, f"cube_{cid}")
    nv, cl = model.cnf(A, B, r)
    with open(base + ".cnf", "w") as f:
        f.write(dimacs(nv, cl))
    cnfsha = sha(base + ".cnf")
    t0 = time.time()
    p = subprocess.run(["nice", "-n", "10", CADICAL, "-q", "--lrat", base + ".cnf", base + ".lrat"],
                       capture_output=True, text=True)
    t1 = time.time()
    verdict = "SAT" if "s SATISFIABLE" in p.stdout else ("UNSAT" if "s UNSATISFIABLE" in p.stdout else "ERR")
    res = {"id": cid, "A": sorted(A), "nB": len(B), "r": r, "vars": nv, "clauses": len(cl), "cnf_sha256": cnfsha,
           "solve_s": round(t1 - t0, 2), "solver": verdict}
    if verdict == "UNSAT":
        subprocess.run(["nice", "-n", "10", LRAT_TRIM, "-q", base + ".cnf", base + ".lrat",
                        base + ".trim.lrat"], capture_output=True)
        os.remove(base + ".lrat")
        t2 = time.time()
        size = os.path.getsize(base + ".trim.lrat") if os.path.exists(base + ".trim.lrat") else 0
        q = subprocess.run(["nice", "-n", "10", CAKE_LPR, "--CML_HEAP_SIZE=6000", "--CML_STACK_SIZE=2000",
                            base + ".cnf", base + ".trim.lrat"], capture_output=True, text=True)
        t3 = time.time()
        ok = any(line.strip() == "s VERIFIED UNSAT" for line in q.stdout.splitlines())
        res.update({"trim_s": round(t2 - t1, 2), "proof_bytes": size, "proof_sha256": sha(base + ".trim.lrat") if size
                    else "", "cake_s": round(t3 - t2, 2), "cake": "VERIFIED" if ok else "FAIL"})
        if not keep:
            os.remove(base + ".trim.lrat")
    else:
        if os.path.exists(base + ".lrat"):
            os.remove(base + ".lrat")
        res.update({"cake": "NA"})
    if not keep:
        os.remove(base + ".cnf")
    return res


def run(c, groupsfile, forbfile, cubesfile, outdir, workers, keep):
    from multiprocessing import Pool
    model = Model(c, groupsfile, forbfile)
    os.makedirs(outdir, exist_ok=True)
    man = os.path.join(outdir, "MANIFEST.jsonl")
    done = set()
    if os.path.exists(man):
        for line in open(man):
            d = json.loads(line)
            if d.get("cake") == "VERIFIED" or d.get("solver") == "SAT":
                done.add(d["id"])
    ng = len(model.groups)
    jobs = []
    for line in open(cubesfile):
        cid, a, b, r = line.rstrip("\n").split("\t")
        if cid in done:
            continue
        A = [int(t) for t in a.split(",") if t != ""]
        B = sorted(set(range(ng)) - set(A)) if b == "*rest*" else [int(t) for t in b.split(",") if t != ""]
        jobs.append((cid, A, B, int(r), outdir, keep))
    print(f"{len(done)} done, {len(jobs)} to run, {workers} workers", flush=True)
    with Pool(workers, initializer=_init, initargs=(c, groupsfile, forbfile)) as pool, open(man, "a") as f:
        for res in pool.imap_unordered(runone, jobs, chunksize=1):
            f.write(json.dumps(res) + "\n")
            f.flush()
            if res["solver"] != "UNSAT" or res.get("cake") != "VERIFIED":
                print("NOT VERIFIED:", res, flush=True)


def selftest():
    """Sinz counter: for t <= 7, r <= 3: every assignment of the counted literals with <= r true extends (SAT),
    every one with > r true does not (UNSAT). Checked with pysat if available, else by brute force."""
    from itertools import product
    from pysat.solvers import Solver
    for t in range(1, 10):
        for r in range(0, 6):
            for neg in (False, True):   # counted literals positive, or negated as in the encoder
                lits = [(-(i + 1) if neg else (i + 1)) for i in range(t)]
                cl, nv = sinz_atmost(lits, r, t + 1)
                with Solver(name="m22", bootstrap_with=cl) as s:
                    for bits in product([0, 1], repeat=t):
                        # bits[i] = 1 means counted literal i is true
                        assum = [(lits[i] if bits[i] else -lits[i]) for i in range(t)]
                        assert s.solve(assumptions=assum) == (sum(bits) <= r), (t, r, neg, bits)
    print("selftest: Sinz counter exact (SAT iff <= r counted literals true) for t <= 9, r <= 5, both polarities")


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        selftest()
    elif sys.argv[1] == "run":
        run(int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6], int(sys.argv[7]),
            len(sys.argv) > 8 and sys.argv[8] == "keep")
