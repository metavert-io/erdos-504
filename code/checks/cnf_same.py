#!/usr/bin/env python3
"""Two small DIMACS checks used by reproduce.sh (standard library only).

  cnf_same.py same A.cnf B.cnf
      A and B have the same "p cnf" counts and the same clauses as a multiset (the order of the clauses and of the
      literals inside a clause is ignored). Prints SAME or DIFFERENT; exit status 0 only for SAME.
  cnf_same.py model F.cnf SOLVER_OUTPUT
      the solver output says "s SATISFIABLE" and its "v" lines give a value to every variable of F that satisfies every
      clause of F. Prints MODEL OK or MODEL BAD; exit status 0 only for MODEL OK.
"""
import sys
from collections import Counter


def read_cnf(path):
    header = None
    clauses = []
    cur = []
    with open(path) as fh:
        for line in fh:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                t = line.split()
                header = (int(t[2]), int(t[3]))
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    clauses.append(tuple(sorted(cur)))
                    cur = []
                else:
                    cur.append(v)
    if cur:
        raise SystemExit('%s: last clause is not terminated by 0' % path)
    if header is None:
        raise SystemExit('%s: no "p cnf" line' % path)
    if header[1] != len(clauses):
        raise SystemExit('%s: header says %d clauses, file has %d' % (path, header[1], len(clauses)))
    return header, clauses


def same(a, b):
    ha, ca = read_cnf(a)
    hb, cb = read_cnf(b)
    ok = ha == hb and Counter(ca) == Counter(cb)
    print('%s: %s and %s (%d variables, %d clauses)' % ('SAME' if ok else 'DIFFERENT', a, b, ha[0], ha[1]))
    return ok


def model(cnf, out):
    (nv, nc), clauses = read_cnf(cnf)
    status = None
    val = {}
    with open(out) as fh:
        for line in fh:
            if line.startswith('s '):
                status = line[2:].strip()
            elif line.startswith('v '):
                for tok in line[2:].split():
                    v = int(tok)
                    if v:
                        val[abs(v)] = v > 0
    if status != 'SATISFIABLE':
        print('MODEL BAD: solver status %r' % status)
        return False
    missing = [v for v in range(1, nv + 1) if v not in val]
    bad = sum(1 for c in clauses if not any(val.get(abs(l)) == (l > 0) for l in c))
    ok = not missing and bad == 0
    print('%s: %d of %d clauses satisfied by the model (%d variables without a value)'
          % ('MODEL OK' if ok else 'MODEL BAD', nc - bad, nc, len(missing)))
    return ok


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'same':
        sys.exit(0 if same(sys.argv[2], sys.argv[3]) else 1)
    if len(sys.argv) == 4 and sys.argv[1] == 'model':
        sys.exit(0 if model(sys.argv[2], sys.argv[3]) else 1)
    sys.exit(__doc__)
