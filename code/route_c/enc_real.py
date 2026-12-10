"""SAT encoding of TB-realisability of a family (claim (B), first method).

Variables
  O[p,q] (p<q member indices): true iff p precedes q.  lit(p<q) = O[p,q] or -O[q,p].
  G[e,v] (e an unordered pair, v = 1..D-1, D = 4M): true iff l_e >= v.  G[e,0] = TRUE, G[e,D] = FALSE.
  ("l_e = v" is G[e,v] & -G[e,v+1].)
Clauses
  transitivity:  -lit(p<q) | -lit(q<r) | lit(p<r)            for all distinct p, q, r
  ladder:        -G[e,v+1] | G[e,v]
  residue:       p<q and l = v  =>  v mod L in S_q cap (S_p + M)   (one clause per bad v and direction)
  TB  (p<q<r):   l_pr >= min(l_pq, l_qr):  for v: -[p<q] -[q<r] -G[pq,v] -G[qr,v] G[pr,v]
                 l_pr <= max(l_pq, l_qr):  for v: -[p<q] -[q<r] -G[pr,v] G[pq,v] G[qr,v]
  NZ  (p<q<r):   not |l_pq - l_qr| <= 1:  for v: -[p<q] -[q<r] -(l_pq = v) -(l_qr >= v-1) (l_qr >= v+2)
  CL  (member p, others q, r):  |l_pq - l_pr| <= M always, and <= M-2 when the two pairs have the same
                 type at p, i.e. (q<p and r<p) or (p<q and p<r):  for v: -G[a,v] | G[b,v-K] both ways.
Labels range over [0, 4M): complete by the spec's remark (any two labels differ by <= 2M; shift by L).
Usage: python3 enc_real.py CORES_FILE INDEX OUT.cnf      (INDEX 1-based line of cores.txt)
"""
import itertools
import sys

import lib
from cnf import CNF, TRUE, FALSE, neg


class RealEncoding:
    def __init__(self, fam, m):
        self.fam = fam
        self.m = m
        M, L = lib.params(m)
        self.M, self.L = M, L
        N = len(fam)
        self.N = N
        D = 4 * M
        self.D = D
        f = CNF()
        self.f = f
        self.O = {}
        for p, q in itertools.combinations(range(N), 2):
            self.O[(p, q)] = f.new_var()
        self.G = {}
        for p, q in itertools.combinations(range(N), 2):
            for v in range(1, D):
                self.G[(p, q, v)] = f.new_var()
        self.build()

    def prec(self, p, q):
        """literal 'p precedes q'"""
        return self.O[(p, q)] if p < q else -self.O[(q, p)]

    def ge(self, p, q, v):
        """literal 'l{p,q} >= v'"""
        if p > q:
            p, q = q, p
        if v <= 0:
            return TRUE
        if v >= self.D:
            return FALSE
        return self.G[(p, q, v)]

    def build(self):
        f, N, M, L, D = self.f, self.N, self.M, self.L, self.D
        fam = self.fam
        # transitivity
        for p, q, r in itertools.permutations(range(N), 3):
            f.add([-self.prec(p, q), -self.prec(q, r), self.prec(p, r)], 'trans')
        # ladder
        for p, q in itertools.combinations(range(N), 2):
            for v in range(1, D - 1):
                f.add([neg(self.ge(p, q, v + 1)), self.ge(p, q, v)], 'ladder')
        # residue
        for p, q in itertools.combinations(range(N), 2):
            A_up = set(fam[q]) & lib.shift(fam[p], M, L)    # allowed if p precedes q
            A_down = set(fam[p]) & lib.shift(fam[q], M, L)  # allowed if q precedes p
            for v in range(D):
                is_v = [neg(self.ge(p, q, v)), self.ge(p, q, v + 1)]  # negation of (l = v)
                if v % L not in A_up:
                    f.add([-self.prec(p, q)] + is_v, 'res')
                if v % L not in A_down:
                    f.add([-self.prec(q, p)] + is_v, 'res')
        # TB and NZ for every ordered triple p<q<r (q middle)
        for p, q, r in itertools.permutations(range(N), 3):
            g = [-self.prec(p, q), -self.prec(q, r)]
            for v in range(1, D):
                f.add(g + [neg(self.ge(p, q, v)), neg(self.ge(q, r, v)), self.ge(p, r, v)], 'TBlo')
                f.add(g + [neg(self.ge(p, r, v)), self.ge(p, q, v), self.ge(q, r, v)], 'TBhi')
            for v in range(D):
                # forbid l_pq = v and v-1 <= l_qr <= v+1
                f.add(g + [neg(self.ge(p, q, v)), self.ge(p, q, v + 1),
                           neg(self.ge(q, r, v - 1)), self.ge(q, r, v + 2)], 'NZ')
        # CL
        for p in range(N):
            others = [x for x in range(N) if x != p]
            for q, r in itertools.combinations(others, 2):
                for K, guards in ((M, [[]]),
                                  (M - 2, [[-self.prec(q, p), -self.prec(r, p)],
                                           [-self.prec(p, q), -self.prec(p, r)]])):
                    for gd in guards:
                        for v in range(1, D):
                            # l_pq >= v  =>  l_pr >= v-K   and   l_pr >= v  =>  l_pq >= v-K
                            f.add(gd + [neg(self.ge(p, q, v)), self.ge(p, r, v - K)], 'CL')
                            f.add(gd + [neg(self.ge(p, r, v)), self.ge(p, q, v - K)], 'CL')

    def decode(self, model):
        """model: set of true literals (ints).  Returns (order, labels)."""
        N, D = self.N, self.D
        tv = set(x for x in model if x > 0)

        def val(lit):
            return (lit in tv) if lit > 0 else (-lit not in tv)
        below = {}
        for p in range(N):
            below[p] = sum(1 for q in range(N) if q != p and val(self.prec(q, p)))
        order = sorted(range(N), key=lambda p: below[p])
        labels = {}
        for p, q in itertools.combinations(range(N), 2):
            v = 0
            while v + 1 < D and val(self.G[(p, q, v + 1)]):
                v += 1
            labels[frozenset((p, q))] = v
        return order, labels


def main():
    cores = lib.read_cores(sys.argv[1])
    idx = int(sys.argv[2])
    m, fam, strs = cores[idx - 1]
    enc = RealEncoding(fam, m)
    M, L = lib.params(m)
    enc.f.write_dimacs(sys.argv[3], comments=[
        'TB-realisability of core %d of cores.txt (independent encoder enc_real.py)' % idx,
        'm=%d M=%d L=%d N=%d labels in [0,%d)' % (m, M, L, len(fam), 4 * M)] +
        ['member %d %s' % (i, s) for i, s in enumerate(strs)])
    print('%s: vars %d clauses %d' % (sys.argv[3], enc.f.nv, len(enc.f.clauses)))


if __name__ == '__main__':
    main()
