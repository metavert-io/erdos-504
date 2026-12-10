#!/usr/bin/env python3
"""Route D controls for the residue refuter (resrefute.c):
  A. direct definition (direct.py) on every forbidden triple: must be non-realisable;
  B. random pairwise-compatible families (class 3 and 5, sizes 3..K): residue verdict vs direct verdict;
     a residue REFUTED family that is directly realisable would be a bug (the lemma says it cannot happen);
  C. drop-one-member subfamilies of every forbidden set of size >= 4: residue verdicts (shows the refuter does not
     refute everything; minimal cores should become FEASIBLE).
Usage: controls.py A|B|C ...
"""
import sys, json, random, subprocess, time
from itertools import combinations

HERE = __file__.rsplit("/", 1)[0]
sys.path.insert(0, HERE)
from direct import realisable
from labelmodel import compatible

D = json.load(open(HERE + "/../data/m7_masks.json"))
M, L, masks, cls = D["M"], D["L"], D["masks"], D["cls"]


def resverdicts(fams):
    inp = "".join(" ".join([str(len(f))] + [str(x) for x in f]) + "\n" for f in fams)
    out = subprocess.run([HERE + "/resrefute", str(M)], input=inp, capture_output=True, text=True).stdout
    v = [line.split("\t")[2] for line in out.strip().split("\n")]
    assert len(v) == len(fams)
    return v


def load(path):
    return [[int(t) for t in line.split()[1:]] for line in open(path)]


def A():
    t0 = time.time()
    bad = 0
    n = 0
    for path in (HERE + "/../data/c3_forb_masks.txt", HERE + "/../data/c5_forb_masks.txt"):
        for f in load(path):
            if len(f) == 3:
                n += 1
                if realisable(f, M) is not None:
                    bad += 1
                    print("REALISABLE forbidden triple!", f)
    print(f"A: direct definition on {n} forbidden triples: realisable = {bad}  ({time.time() - t0:.0f} s)")


def random_clique(nodes, adj, k, rng):
    for _ in range(200):
        fam = [rng.choice(nodes)]
        cand = set(adj[fam[0]])
        while len(fam) < k and cand:
            v = rng.choice(sorted(cand))
            fam.append(v)
            cand &= adj[v]
        if len(fam) == k:
            return fam
    return None


def B(per_size, kmax, seed):
    rng = random.Random(seed)
    for c in (3, 5):
        nodes = [i for i in range(len(masks)) if cls[i] == c]
        adj = {v: {w for w in nodes if w != v and compatible(masks[v], masks[w], M, L)} for v in nodes}
        for k in range(3, kmax + 1):
            fams = []
            for _ in range(per_size):
                f = random_clique(nodes, adj, k, rng)
                if f:
                    fams.append([masks[i] for i in f])
            rv = resverdicts(fams)
            t0 = time.time()
            stats = {}
            for f, r in zip(fams, rv):
                d = realisable(f, M) is not None
                key = (r, "REAL" if d else "NONREAL")
                stats[key] = stats.get(key, 0) + 1
                if r == "REFUTED" and d:
                    print("BUG: residue-refuted but directly realisable:", f)
            print(f"B: class {c} k={k}: {len(fams)} random compatible families; (residue, direct) -> {stats}"
                  f"  ({time.time() - t0:.0f} s direct)")
            sys.stdout.flush()


def C():
    for path in (HERE + "/../data/c3_forb_masks.txt", HERE + "/../data/c5_forb_masks.txt"):
        fams = [f for f in load(path) if len(f) >= 4]
        subs = []
        for f in fams:
            for i in range(len(f)):
                subs.append(f[:i] + f[i + 1:])
        rv = resverdicts(subs)
        pos = 0
        all_feas = 0
        for f in fams:
            vs = rv[pos:pos + len(f)]
            pos += len(f)
            if all(v == "FEASIBLE" for v in vs):
                all_feas += 1
        from collections import Counter
        print(f"C: {path.rsplit('/', 1)[1]}: {len(fams)} sets of size >= 4, {len(subs)} drop-one subfamilies:"
              f" {dict(Counter(rv))}; sets all of whose drop-one subfamilies are FEASIBLE (minimal): {all_feas}")


if __name__ == "__main__":
    if sys.argv[1] == "A":
        A()
    elif sys.argv[1] == "B":
        B(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif sys.argv[1] == "C":
        C()


def Dk(k, limit):
    """direct definition on forbidden sets of size k (class 5), up to `limit` of them"""
    t0 = time.time()
    n = bad = 0
    for f in load(HERE + "/../data/c5_forb_masks.txt"):
        if len(f) == k:
            n += 1
            if realisable(f, M) is not None:
                bad += 1
                print("REALISABLE forbidden set!", f)
            if n >= limit:
                break
    print(f"D: direct definition on {n} class-5 forbidden sets of size {k}: realisable = {bad} ({time.time() - t0:.0f} s)")


if __name__ == "__main__" and sys.argv[1] == "D":
    Dk(int(sys.argv[2]), int(sys.argv[3]))
