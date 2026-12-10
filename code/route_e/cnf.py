"""Route E: its own DIMACS writer (a variable pool and a clause list) and a full totalizer (both directions).

Written by the referee who wrote route E (see REPRODUCE.md, route E); no library cardinality encoder is used.
selftest.py checks the totalizer by brute force. Standard library only.
"""
class CNF:
    def __init__(self): self.nv = 0; self.cl = []
    def new(self): self.nv += 1; return self.nv
    def add(self, c): self.cl.append(list(c))
    def write(self, fn):
        with open(fn, 'w') as f:
            f.write(f'p cnf {self.nv} {len(self.cl)}\n')
            for c in self.cl: f.write(' '.join(map(str, c)) + ' 0\n')

def totalizer(cnf, lits):
    """Return list out where out[j] (j=1..n) <-> (at least j of lits true); out[0] unused (None).
    Full equivalence (both directions), built by merging unary counts."""
    n = len(lits)
    if n == 0: return [None]
    def build(ls):
        if len(ls) == 1: return [None, ls[0]]
        mid = len(ls)//2
        A = build(ls[:mid]); B = build(ls[mid:])
        a, b = len(A)-1, len(B)-1
        R = [None] + [cnf.new() for _ in range(a+b)]
        # upward: A>=i and B>=j -> R>=i+j ; downward: R>=i+j+1 -> A>=i+1 or B>=j+1
        for i in range(a+1):
            for j in range(b+1):
                if i+j >= 1:
                    c = [R[i+j]]
                    if i >= 1: c.append(-A[i])
                    if j >= 1: c.append(-B[j])
                    cnf.add(c)
                if i+j+1 <= a+b:
                    c = [-R[i+j+1]]
                    if i+1 <= a: c.append(A[i+1])
                    if j+1 <= b: c.append(B[j+1])
                    cnf.add(c)
        return R
    return build(list(lits))
