#!/usr/bin/env python3
"""Route D: (1) class 1 and class 7 caps in the bare label model (exhaustive, no solver);
(2) validate the forbidden-set files (indices, classes, distinctness, compatibility, dihedral orbits) and write them
as mask lists for the C refuter.

Usage: prep.py MASKS.json FORBFILE CLASS OUT.txt     (validate + convert one forbidden-set file)
       prep.py MASKS.json caps17                     (class 1 / class 7 clique numbers)
"""
import sys, json
from collections import Counter
from itertools import combinations

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from labelmodel import rot, neg, runs, compatible

D = json.load(open(sys.argv[1]))
M, L, masks, cls = D["M"], D["L"], D["masks"], D["cls"]


def maxclique(nodes, adj):
    best = []

    def rec(R, P):
        nonlocal best
        if len(R) + len(P) <= len(best):
            return
        if not P:
            best = list(R)
            return
        for i, v in enumerate(P):
            if len(R) + len(P) - i <= len(best):
                return
            rec(R + [v], [w for w in P[i + 1:] if w in adj[v]])

    rec([], list(nodes))
    return best


def caps17():
    for c, cap in ((1, 15), (7, 3)):
        nodes = [i for i in range(len(masks)) if cls[i] == c]
        adj = {v: {w for w in nodes if w != v and compatible(masks[v], masks[w], M, L)} for v in nodes}
        # self-compatibility must fail (valid sets are never compatible with themselves): distinctness of families
        assert all(not compatible(masks[v], masks[v], M, L) for v in nodes)
        q = maxclique(nodes, adj)
        assert all(w in adj[v] for v, w in combinations(q, 2))
        deg = Counter(len(nodes) - 1 - len(adj[v]) for v in nodes)
        print(f"class {c}: {len(nodes)} masks; incompatibility degrees {dict(deg)}; max clique = {len(q)} (cap {cap})")
        assert len(q) == cap
        if c == 1:
            # the structure behind the cap: each class-1 mask is incompatible exactly with its rotations by +1 and -1,
            # so the incompatibility graph is one cycle through all 30 masks (its largest independent set has 15)
            at = {masks[v]: v for v in nodes}
            rot_ok = all({w for w in nodes if w != v and w not in adj[v]}
                         == {at[rot(masks[v], 1, L)], at[rot(masks[v], L - 1, L)]} for v in nodes)
            seen, todo = {nodes[0]}, [nodes[0]]
            while todo:
                v = todo.pop()
                for w in nodes:
                    if w != v and w not in adj[v] and w not in seen:
                        seen.add(w)
                        todo.append(w)
            print(f"  class 1: each mask is incompatible exactly with its rotations by +1 and -1: {rot_ok}; "
                  f"one cycle through all {len(nodes)} masks: {rot_ok and len(seen) == len(nodes)}")
            assert rot_ok and len(seen) == len(nodes)
    # the whole-model clique number is not needed; record sum of caps
    print("sum of caps 15 + 85 + 57 + 3 =", 15 + 85 + 57 + 3, "= 2^7 + 2^5 =", 2 ** 7 + 2 ** 5)


def canon(fs):
    """dihedral canonical form of a family (set of masks): min over the 2L images of the sorted tuple"""
    best = None
    for r in range(L):
        for s in (False, True):
            img = tuple(sorted(rot(neg(S, L) if s else S, r, L) for S in fs))
            if best is None or img < best:
                best = img
    return best


def convert(forbfile, c, out):
    sets = []
    with open(forbfile) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            idx = [int(t) for t in line.split()]
            sets.append(idx)
    sizes = Counter(len(s) for s in sets)
    print(forbfile, ":", len(sets), "sets; sizes", dict(sorted(sizes.items())))
    bad_class = sum(1 for s in sets if any(cls[i] != c for i in s))
    dup_member = sum(1 for s in sets if len(set(s)) != len(s))
    dup_set = len(sets) - len({frozenset(s) for s in sets})
    incompat = sum(1 for s in sets if any(not compatible(masks[a], masks[b], M, L) for a, b in combinations(s, 2)))
    print(f"  members of wrong class: {bad_class}; sets with repeated member: {dup_member}; duplicate sets: {dup_set};"
          f" sets with an incompatible pair: {incompat}")
    assert bad_class == 0 and dup_member == 0
    orb = Counter()
    for s in sets:
        if len(s) > 3:
            orb[canon([masks[i] for i in s])] += 1
    print(f"  sets of size > 3: {sum(orb.values())} in {len(orb)} dihedral orbits")
    with open(out, "w") as g:
        for s in sets:
            g.write(" ".join([str(len(s))] + [str(masks[i]) for i in s]) + "\n")
    print("  wrote", out)


if __name__ == "__main__":
    if sys.argv[2] == "caps17":
        caps17()
    else:
        convert(sys.argv[2], int(sys.argv[3]), sys.argv[4])
