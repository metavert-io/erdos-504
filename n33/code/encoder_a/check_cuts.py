#!/usr/bin/env python3
"""check_cuts.py - validates encoder A's 818 recorded cycle cuts (orbit 1) against encoder B's model.

usage: check_cuts.py A_orbit1.cnf

 (1) the literal -> arc map recorded by encoder A (orbit1_cycle_cuts.json, 'litarc') is a bijection onto encoder B's
     set of pair inequalities phi(cell x) < phi(cell x + 2) (skeleton numbering is shared; A's jump index k of
     skeleton s is B's incidence (s, V[s][k] mod 11)), and A's skeleton tuples are B's tuple forms;
 (2) the cut clauses are exactly the clauses after the encoder's own clauses in A's orbit-1 CNF, and each cut is a
     clause of negated litarc literals;
 (3) for every cut, its arcs together with the internal inequalities of the skeletons involved (which hold whenever
     those skeletons are selected) contain a directed cycle, so the cut is satisfied by every genuine family.
Exits 1 on any failure; prints CUTS OK otherwise.
"""
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'encoder_b'))
import enc2

M = enc2.Model(5, 3)
H = M.H
d = json.load(open(os.path.join(HERE, 'orbit1_cycle_cuts.json')))
V = [tuple(v) for v in d['V']]
fails = []
assert V == [M.tuple_form(s) for s in range(M.S)], 'skeleton tuples differ from encoder B'
inc = lambda s, k: (s, V[s][k] % H)
barcs = set()
for f in range(M.S):
    for g in range(f + 1, M.S):
        e, disj = M.pair(f, g)
        for x in disj:
            barcs |= set(x)
lit = {int(k): (inc(*a), inc(*b)) for k, (a, b) in d['litarc'].items()}
if set(lit.values()) != barcs or len(lit) != len(barcs):
    fails.append('litarc is not a bijection onto encoder B pair arcs (%d vs %d)' % (len(lit), len(barcs)))
cuts = d['cycle_clauses']
lines = [l for l in open(sys.argv[1]).read().split('\n') if l and not l.startswith('c')]
tail = [list(map(int, l.split()[:-1])) for l in lines[-len(cuts):]]
if tail != cuts:
    fails.append('the CNF does not end with the recorded cuts')
internal = {s: M.internal_arcs(s) for s in range(M.S)}
bad = 0
for cl in cuts:
    if any(l >= 0 or -l not in lit for l in cl):
        bad += 1
        continue
    arcs = [lit[-l] for l in cl]
    sk = {u[0] for a in arcs for u in a}
    for s in sk:
        arcs += list(internal[s])
    g = {}
    for u, v in arcs:
        g.setdefault(u, []).append(v)
    # directed cycle?
    color, cyc = {}, False
    for s0 in list(g):
        if s0 in color:
            continue
        stack = [(s0, iter(g.get(s0, [])))]
        color[s0] = 1
        while stack and not cyc:
            u, it = stack[-1]
            for v in it:
                if color.get(v) == 1:
                    cyc = True
                    break
                if v not in color:
                    color[v] = 1
                    stack.append((v, iter(g.get(v, []))))
                    break
            else:
                color[u] = 2
                stack.pop()
        if cyc:
            break
    if not cyc:
        bad += 1
if bad:
    fails.append('%d cuts are not cycles' % bad)
print('%d cuts, litarc %d literals, encoder B pair arcs %d, invalid cuts %d' % (len(cuts), len(lit), len(barcs), bad))
for f in fails:
    print('FAIL:', f)
print('CUTS OK' if not fails else 'CUTS FAILED')
sys.exit(1 if fails else 0)
