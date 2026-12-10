#!/usr/bin/env python3
"""Route E: self-tests of its totalizer and of its search for cyclic realisations (standard library only).

1. The totalizer (cnf.py), for n = 1, ..., 6 counted variables: for every assignment of them, every assignment of
   the auxiliary variables that satisfies its clauses (found by brute force) sets out[j] true exactly when at least j
   counted variables are true, and there is at least one such assignment.
2. The search (model.cyclic_realisation): on 4,500 random pairwise compatible families of 3 to 5 maximal valid sets
   at m = 3, 4 and 5, it finds a cyclic realisation exactly when a brute force over all residue choices does, and
   every realisation it returns passes the literal checker (model.check_realisation).
Usage: selftest.py      Ends with "ROUTE E SELFTEST OK"; an assertion error otherwise.
"""
import sys, os, itertools, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import maximal_valid_sets, word, compatible, Dset, balanced, cyclic_realisation, check_realisation
from cnf import CNF, totalizer


def totalizer_test():
    for n in range(1, 7):
        cnf = CNF(); xs = [cnf.new() for _ in range(n)]
        out = totalizer(cnf, xs)
        aux = list(range(n+1, cnf.nv+1))
        for bits in itertools.product([0, 1], repeat=n):
            sols = []
            for abits in itertools.product([0, 1], repeat=len(aux)):
                val = {v: b for v, b in zip(xs, bits)}; val.update({v: b for v, b in zip(aux, abits)})
                if all(any((val[abs(l)] == 1) == (l > 0) for l in c) for c in cnf.cl): sols.append(val)
            assert len(sols) >= 1
            s = sum(bits)
            for val in sols:
                for j in range(1, n+1): assert val[out[j]] == (1 if s >= j else 0), (n, bits, j)
        print('totalizer exact for n =', n, 'aux', len(aux), flush=True)


def brute(fam):
    k = len(fam); L = len(fam[0]); M = L//2
    pairs = [(i, j) for i in range(k) for j in range(i+1, k)]
    doms = [Dset(fam[i], fam[j]) for i, j in pairs]
    for choice in itertools.product(*doms):
        s = dict(zip(pairs, choice))
        if all(balanced(s[(i, j)], s[(j, l)], (s[(i, l)] + M) % L, L) for i, j, l in itertools.combinations(range(k), 3)):
            return True
    return False


def search_test():
    random.seed(7)
    stats = {True: 0, False: 0}; n = 0
    for m in (3, 4, 5):
        words = [word(S, m) for S in maximal_valid_sets(m)]
        tries = 0
        while tries < 1500:
            k = random.choice([3, 4, 5])
            F = random.sample(words, k)
            if not all(compatible(p, q) for p in F for q in F if p != q): continue
            # cap brute force size
            L = len(F[0]); size = 1
            for i in range(k):
                for j in range(i+1, k): size *= len(Dset(F[i], F[j]))
            if size > 3_000_000: continue
            tries += 1
            b = brute(F); r = cyclic_realisation(F)
            assert b == (r is not None), (m, F)
            if r is not None: assert check_realisation(F, r)
            stats[b] += 1; n += 1
    print('search agrees with brute force on', n, 'random compatible families; realisable/non:', stats, flush=True)
    assert n == 4500


if __name__ == '__main__':
    totalizer_test()
    search_test()
    print('ROUTE E SELFTEST OK')
