"""Tiny CNF builder with constant folding and a DIMACS writer (no library encoders)."""

TRUE = 'TRUE'
FALSE = 'FALSE'


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []
        self.tags = []
        self.trivially_unsat = False

    def new_var(self):
        self.nv += 1
        return self.nv

    def add(self, lits, tag=''):
        """lits may contain ints and the constants TRUE / FALSE (folded here)."""
        out = []
        for x in lits:
            if x is TRUE or x == TRUE:
                return  # clause satisfied
            if x is FALSE or x == FALSE:
                continue
            if not isinstance(x, int) or x == 0:
                raise ValueError('bad literal %r' % (x,))
            out.append(x)
        # remove duplicates; drop tautologies
        s = set(out)
        if any(-x in s for x in s):
            return
        out = sorted(s, key=lambda v: (abs(v), v))
        if not out:
            self.trivially_unsat = True
        self.clauses.append(out)
        self.tags.append(tag)

    def write_dimacs(self, path, comments=()):
        with open(path, 'w') as fh:
            for c in comments:
                fh.write('c %s\n' % c)
            fh.write('p cnf %d %d\n' % (self.nv, len(self.clauses)))
            for cl in self.clauses:
                fh.write(' '.join(str(x) for x in cl) + ' 0\n')


def neg(x):
    if x is TRUE or x == TRUE:
        return FALSE
    if x is FALSE or x == FALSE:
        return TRUE
    return -x
