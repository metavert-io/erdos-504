"""D(6) part (D), first half: the control CNFs (k = 13, 50, 17) must be satisfiable.

Each control CNF is solved with the CaDiCaL binary (untrusted: the model is checked directly).  The
model is decoded to vertices and verified against the definitions: at least k sets, all maximal valid
(literal lib.is_maximal), all of the class (lib.set_class), pairwise compatible (lib.compatible), and
containing none of the forbidden sets of that class.  The clique is saved to control_c<c>_k<k>.json.
Usage: python3 controls_m6.py      (CADICAL = the CaDiCaL binary, default: on PATH)
"""
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import lib  # noqa: E402
import enc_class  # noqa: E402

CADICAL = os.environ.get('CADICAL', 'cadical')
M6 = 6


def solve(cnf):
    p = subprocess.run(['nice', '-n', '10', CADICAL, '-q', cnf], capture_output=True, text=True)
    status = None
    true = set()
    for line in p.stdout.splitlines():
        if line.startswith('s '):
            status = line[2:].strip()
        elif line.startswith('v '):
            true.update(int(t) for t in line[2:].split() if int(t) > 0)
    return status, true


def main():
    ok_all = True
    for cls, k, forb in ((1, 13, 'none'), (3, 50, 'c3_ge51'), (5, 17, 'c5_ge18')):
        cnf = os.path.join(HERE, 'cnf', 'c%d_k%d.cnf' % (cls, k))
        sets, V, adj, F, dropped = enc_class.build(cls, forb)
        t0 = time.time()
        status, true = solve(cnf)
        dt = time.time() - t0
        if status != 'SATISFIABLE':
            print('class %d k=%d: %s  (%.1fs)  -- control FAILED' % (cls, k, status, dt))
            ok_all = False
            continue
        chosen = [V[i - 1] for i in range(1, len(V) + 1) if i in true]
        errs = []
        if len(chosen) < k:
            errs.append('only %d chosen' % len(chosen))
        for v in chosen:
            if not lib.is_maximal(sets[v], M6):
                errs.append('vertex %d not maximal valid' % v)
            if lib.set_class(sets[v], M6)[0] != cls:
                errs.append('vertex %d not of class %d' % (v, cls))
        for a in range(len(chosen)):
            for b in range(a + 1, len(chosen)):
                if not lib.compatible(sets[chosen[a]], sets[chosen[b]], M6):
                    errs.append('%d, %d not compatible' % (chosen[a], chosen[b]))
        cs = set(chosen)
        forb_sets = [] if forb == 'none' else json.load(
            open(os.path.join(HERE, 'forb_%s.json' % forb)))['sets_my_indices']
        hits = [s for s in forb_sets if set(s) <= cs]
        if hits:
            errs.append('contains %d forbidden sets' % len(hits))
        print('class %d k=%d: SATISFIABLE (%.1fs); decoded %d sets; direct check: %s'
              % (cls, k, dt, len(chosen), 'all conditions hold' if not errs else errs[:5]))
        ok_all &= not errs
        with open('control_c%d_k%d.json' % (cls, k), 'w') as fh:
            json.dump({'class': cls, 'k': k, 'my_vertices': chosen,
                       'strings': [lib.to_string(sets[v], M6) for v in chosen]}, fh, indent=1)
    if not ok_all:
        sys.exit(1)


if __name__ == '__main__':
    main()
