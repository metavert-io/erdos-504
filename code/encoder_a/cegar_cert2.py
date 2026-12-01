"""Exact max consistent clique via SAT (CaDiCaL) + lazy acyclicity (CEGAR).
usage: cegar_cert2.py m c N [timeout_s]   (environment: ORBIT, CUBE, WIN, LEMMAA, REACH, CERT)
Symmetry: case split over rotation orbits (clique contains orbit rep i, no vertex of orbits < i).
"""
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from skel import *


def find_cycles(nodes, arcs, maxcyc=200):
    """arcs: dict x -> list of (y, lit or None). return list of cycles, each list of lits (non-None)."""
    cycles = []
    arcs = {x: list(v) for x, v in arcs.items()}
    for _ in range(maxcyc):
        color = {}
        parent = {}
        found = None
        for s0 in nodes:
            if s0 in color:
                continue
            stack = [(s0, iter(arcs.get(s0, ())))]
            color[s0] = 1
            while stack and found is None:
                x, it = stack[-1]
                adv = False
                for (y, lit) in it:
                    if color.get(y) == 1:
                        # cycle y -> ... -> x -> y
                        cyc = [(x, y, lit)]
                        cur = x
                        while cur != y:
                            px, plit = parent[cur]
                            cyc.append((px, cur, plit))
                            cur = px
                        found = cyc
                        break
                    if y not in color:
                        color[y] = 1
                        parent[y] = (x, lit)
                        stack.append((y, iter(arcs.get(y, ()))))
                        adv = True
                        break
                if found is not None:
                    break
                if not adv:
                    color[x] = 2
                    stack.pop()
            if found is not None:
                break
        if found is None:
            break
        lits = [l for (_, _, l) in found if l is not None]
        assert lits, 'cycle of internal arcs only?'
        cycles.append(lits)
        # remove one lit arc of the cycle to find other cycles
        for (a, b, l) in found:
            if l is not None:
                arcs[a] = [(y, ll) for (y, ll) in arcs[a] if ll != l]
                break
    return cycles


def solve(m, c, N, fix=None, forbid=(), tlimit=600, verbose=False, data=None):
    n = 2 * m + 1
    V, edge = data if data else build(m, c)
    nv = len(V)
    pool = IDPool()
    s = [pool.id(('s', i)) for i in range(nv)]
    clauses = []
    litarc = {}  # o var -> (x, y) meaning phi_x < phi_y ; x = (vertex, k)
    for i in range(nv):
        for j in range(i + 1, nv):
            if (i, j) not in edge:
                clauses.append([-s[i], -s[j]])
            else:
                lits = edge[(i, j)]
                if lits is None:
                    continue
                cl = [-s[i], -s[j]]
                for (sg, ig, ss, iss) in lits:
                    vg = (i, j)[sg]
                    vs = (i, j)[ss]
                    o = pool.id(('o', vs, iss, vg, ig))
                    litarc[o] = ((vs, iss), (vg, ig))
                    cl.append(o)
                clauses.append(cl)
    internal_arcs = {}
    for i, a in enumerate(V):
        for (g, sm) in internal(a, n):
            internal_arcs.setdefault((i, sm), []).append(((i, g), None))
    card = CardEnc.atleast(lits=s, bound=N, vpool=pool, encoding=EncType.seqcounter if nv < 60 else EncType.totalizer)
    extra = []
    import os
    if os.environ.get('WIN'):
        W = int(os.environ['WIN'])
        for jw in range(n):
            hit = [s[i] for i, a in enumerate(V) if any(((a[k] - jw) % n) in (0, 1) for k in range(c))]
            extra += CardEnc.atmost(lits=hit, bound=W, vpool=pool, encoding=EncType.totalizer).clauses
    if os.environ.get('LEMMAA'):
        from math import comb
        cap = 2 * comb(m, c)
        for x in range(n):
            avoid = [s[i] for i, a in enumerate(V) if all((a[k] - x) % n != 0 for k in range(c))]
            extra += CardEnc.atmost(lits=avoid, bound=cap, vpool=pool, encoding=EncType.totalizer).clauses
    if os.environ.get('REACH'):
        cell0 = [(i, k) for i, a in enumerate(V) for k in range(c) if a[k] % n == 0]
        inc = [(i, k) for i in range(nv) for k in range(c)]
        arcsx = []  # (x, y, lit or None)
        for (i, sm), lst in internal_arcs.items():
            for (y, _) in lst:
                arcsx.append(((i, sm), y, None))
        for o, (x, y) in litarc.items():
            arcsx.append((x, y, o))
        for u in cell0:
            R = {v: pool.id(('R', u, v)) for v in inc}
            for (x, y, o) in arcsx:
                if x == u:
                    extra.append([R[y]] if o is None else [-o, R[y]])
                else:
                    extra.append([-R[x], R[y]] if o is None else [-R[x], -o, R[y]])
            extra.append([-R[u]])
        print('REACH: %d cell-0 incidences, %d arcs, %d extra clauses' % (len(cell0), len(arcsx), len(extra)), flush=True)
    S = Solver(name='cadical153', bootstrap_with=clauses + card.clauses + extra, with_proof=bool(os.environ.get('CERT')))
    cert_units = []
    cert_cycles = []
    cert_cycle_arcs = []
    if fix is not None:
        S.add_clause([s[fix]])
        cert_units.append([s[fix]])
    for f in forbid:
        S.add_clause([-s[f]])
        cert_units.append([-s[f]])
    import os as _os
    cube = _os.environ.get('CUBE')
    if cube:
        for tok in cube.split(','):
            vi, sg = tok.split(':')
            S.add_clause([s[int(vi)] if sg == '+' else -s[int(vi)]])
            cert_units.append([s[int(vi)] if sg == '+' else -s[int(vi)]])
    t0 = time.time()
    it = 0
    ncl = 0
    while True:
        it += 1
        if time.time() - t0 > tlimit:
            return 'unknown', time.time() - t0, None, it
        ok = S.solve()
        if not ok:
            import os as _o
            if _o.environ.get('CERT'):
                tag = _o.environ['CERT']
                allcl = clauses + card.clauses + extra + cert_units + cert_cycles
                nvars = max(abs(l) for cl in allcl for l in cl)
                with open(tag + '.cnf', 'w') as fh:
                    fh.write('p cnf %d %d\n' % (nvars, len(allcl)))
                    for cl in allcl:
                        fh.write(' '.join(map(str, cl)) + ' 0\n')
                import pickle
                with open(tag + '.cycles.pkl', 'wb') as fh:
                    pickle.dump({'litarc': litarc, 'cycles': cert_cycle_arcs, 'cycle_clauses': cert_cycles, 'V': V}, fh)
                with open(tag + '.drat', 'w') as fh:
                    for line in S.get_proof():
                        fh.write(line + '\n')
                print('CERT: CNF %d clauses (%d cycle clauses); CaDiCaL proof written' % (len(allcl), len(cert_cycles)), flush=True)
            return 'unsat', time.time() - t0, None, it
        model = S.get_model()
        val = set(l for l in model if l > 0)
        sel = [i for i in range(nv) if s[i] in val]
        selset = set(sel)
        arcs = {}
        nodes = []
        for i in sel:
            for k in range(c):
                nodes.append((i, k))
                for a in internal_arcs.get((i, k), ()):
                    arcs.setdefault((i, k), []).append(a)
        for o, (x, y) in litarc.items():
            if o in val and x[0] in selset and y[0] in selset:
                arcs.setdefault(x, []).append((y, o))
        cyc = find_cycles(nodes, arcs)
        if not cyc:
            return 'sat', time.time() - t0, (sel, val, litarc), it
        for lits in cyc:
            cert_cycles.append([-l for l in lits])
            cert_cycle_arcs.append([litarc[l] for l in lits])
            S.add_clause([-l for l in lits])
            ncl += 1
        if verbose and it % 50 == 0:
            print('  iter', it, 'cycle clauses', ncl, 'time', round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    m, c, N = map(int, sys.argv[1:4])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 540
    n = 2 * m + 1
    t0 = time.time()
    data = build(m, c)
    V, edge = data
    orbs = orbits(V, n)
    print('m', m, 'c', c, 'N', N, 'skeletons', len(V), 'orbits', [len(o) for o in orbs], flush=True)
    tot = 'unsat'
    import os
    only = os.environ.get('ORBIT')
    for oi, o in enumerate(orbs):
        if only is not None and oi != int(only):
            continue
        forbid = [v for oj in range(oi) for v in orbs[oj]]
        remaining = tl - (time.time() - t0)
        r, dt, sol, it = solve(m, c, N, fix=o[0], forbid=forbid, tlimit=remaining, data=data, verbose=True)
        print('orbit', oi, 'rep', V[o[0]], r, 'time', round(dt, 1), 'iters', it, flush=True)
        if r == 'sat':
            tot = 'sat'
            sel = sol[0]
            for i in sel:
                print('   ', V[i])
            break
        if r == 'unknown':
            tot = 'unknown'
            break
    print('RESULT', m, c, N, tot, 'total time', round(time.time() - t0, 1))
