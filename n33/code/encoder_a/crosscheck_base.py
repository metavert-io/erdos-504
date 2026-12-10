#!/usr/bin/env python3
"""Cross-check the worker's skeleton graph/constraints (skel.build) against my independent g11_smt encoding.
Map skeletons as bi-infinite sequences modulo even reindexing; compare edges and forced phi-relations."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import g11_smt as Mine
import skel as W

n = 11
Vm = Mine.vertices()
Vw, edge = W.build(5, 3)

def key(seqfun):
    # canonical key: the set of (value mod 22, parity of index) over one period of 6 consecutive indices
    return frozenset(((seqfun(k)) % 22, k % 2) for k in range(6))

km = {key(lambda k, v=v: Mine.A(v, k)): i for i, v in enumerate(Vm)}
kw = {key(lambda k, a=a: W.ext(a, k, n)): i for i, a in enumerate(Vw)}
assert len(km) == 154 and len(kw) == 154 and set(km) == set(kw), 'skeleton sets differ'
w2m = {kw[k]: km[k] for k in kw}

def phi_rel_mine(i, j):
    info = Mine.shift_info(Vm[i], Vm[j])
    if info is None:
        return None
    rels = []
    for r, lst in info:
        opts = []
        for k, d in lst:
            kk = (k + 2 * r) % 3
            # as (smaller incidence, greater incidence) with incidences keyed by cell value mod 11 and parity
            ci = Mine.A(Vm[i], k); cj = Mine.A(Vm[j], k + 2 * r)
            if d == 2:
                opts.append(((j, cj % 11), (i, ci % 11)))
            else:
                opts.append(((i, ci % 11), (j, cj % 11)))
        rels.append(frozenset(opts))
    return frozenset(rels)

def phi_rel_worker(a, b):
    key_ = (min(a, b), max(a, b))
    if key_ not in edge:
        return None
    lits = edge[key_]
    if lits is None:
        return frozenset()
    i, j = key_
    opts = []
    for (sg, ig, ss, iss) in lits:
        vg = (i, j)[sg]; vs = (i, j)[ss]
        cg = Vw[vg][ig] % 11; cs = Vw[vs][iss] % 11
        opts.append(((w2m[vs], cs), (w2m[vg], cg)))
    return frozenset([frozenset(opts)])

bad = 0; nedge = 0
for a in range(154):
    for b in range(a + 1, 154):
        rw = phi_rel_worker(a, b)
        i, j = w2m[a], w2m[b]
        rm = phi_rel_mine(min(i, j), max(i, j))
        if (rw is None) != (rm is None):
            bad += 1; continue
        if rw is None:
            continue
        nedge += 1
        if rw != rm:
            bad += 1
print('edges', nedge, 'mismatches', bad)
sys.exit(1 if bad else 0)
