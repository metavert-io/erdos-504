"""check_lift_m4.py: STOPS.md item R5 (the doubling lift to the next level fails at m = 4).

Usage: python3 -I checkers/check_lift_m4.py witnesses/lift-m4.json

The witness is a family of 6 words at m = 4. The script
  1. checks that the words are distinct maximal valid words, pairwise compatible, and that the family is TB-cyc
     (it lists all its realisations);
  2. for every gap y = 0, ..., M - 1, searches exhaustively (no SAT solver) for a lift to level m + 1 as defined in
     STOPS.md item R5: 2N points (p, 0), (p, 1); each twin pair labelled at a new slot y + 1 or y + 2 (or their
     antipodes); every other pair labelled by phi_y of a label in D(p, q), the four twin combinations independently;
     antipodal labels; every triple balanced at level m + 1; the events of every point a valid set at level m + 1.
     It checks that no gap has a lift;
  3. control: for every 5-member subfamily and every gap, the same search finds a lift, and the script re-checks each
     lift found in full: it completes every point's events to a maximal valid word at level m + 1 and checks that the
     2N words are distinct and that the labels are a realisation of them (a TB-cyc family of 2N words at level m + 1).
Standard library only; about twenty seconds.
"""

import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402
from check_clean_domino_m4 import realisations  # noqa: E402


def phi(x, y, M):
    """Insertion map Z/L -> Z/(L + 4) for the gap y (0 <= y < M): two new positions after y and after y + M."""
    L = 2 * M
    x %= L
    if x <= y:
        return x
    if x <= y + M:
        return x + 2
    return x + 4


def find_lift(words, y):
    """Return a lift (dict of labels on ordered pairs of the 2N points) at the gap y, or None."""
    N = len(words)
    L = len(words[0])
    M = L // 2
    Mp, Lp = M + 2, L + 4
    n = 2 * N
    bad = {(Mp - 1) % Lp, Mp % Lp, (Mp + 1) % Lp}
    dom = {}
    for p in range(N):
        dom[(2 * p, 2 * p + 1)] = [y + 1, y + 2, y + 1 + Mp, y + 2 + Mp]
        for q in range(p + 1, N):
            Dp = [phi(x, y, M) for x in md.D(words[p], words[q])]
            for i in (0, 1):
                for j in (0, 1):
                    dom[(2 * p + i, 2 * q + j)] = Dp
    order = [(P, R) for R in range(1, n) for P in range(R)]
    lab = {}
    ev = [[] for _ in range(n)]

    def ok_event(P, v):
        return all((v - u) % Lp not in bad for u in ev[P])

    def rec(i):
        if i == len(order):
            return True
        P, R = order[i]
        for c in dom[(P, R)]:
            cR = (c + Mp) % Lp
            if not ok_event(P, c) or not ok_event(R, cR):
                continue
            # the triangles (Q, P, R) with Q < P are completed by this label
            if not all(md.balanced(lab[(Q, P)], c, lab[(Q, R)] + Mp, Lp) for Q in range(P)):
                continue
            lab[(P, R)] = c
            ev[P].append(c)
            ev[R].append(cR)
            if rec(i + 1):
                return True
            del lab[(P, R)]
            ev[P].pop()
            ev[R].pop()
        return False

    if not rec(0):
        return None
    s = {}
    for (P, R), c in lab.items():
        s[(P, R)] = c
        s[(R, P)] = (c + Mp) % Lp
    return s


def verify_lift(words, y, s):
    """Re-check a lift from scratch and complete it to a TB-cyc family of 2N words at level m + 1."""
    N = len(words)
    L = len(words[0])
    M = L // 2
    Mp, Lp = M + 2, L + 4
    n = 2 * N
    slots = {y + 1, y + 2, y + 1 + Mp, y + 2 + Mp}
    for P in range(n):
        for Q in range(n):
            if P == Q:
                continue
            p, q = P // 2, Q // 2
            if p == q:
                if s[(P, Q)] not in slots:
                    return "twin pair %d, %d not labelled at a new slot" % (P, Q)
            else:
                allowed = {phi(x, y, M) for x in md.D(words[p], words[q])}
                if s[(P, Q)] not in allowed:
                    return "label of %d, %d is not inherited" % (P, Q)
    new_words = []
    for P in range(n):
        S = set(s[(P, Q)] for Q in range(n) if Q != P)
        if not md.is_valid_set(S, Mp):
            return "events of point %d are not valid" % P
        for x in range(Lp):
            if x not in S and md.is_valid_set(S | {x}, Mp):
                S.add(x)
        new_words.append(md.word_of_set(frozenset(S), Mp))
    try:
        md.check_family(new_words, (Mp - 1) // 2)
        md.check_realisation(new_words, s)
    except md.CheckFailure as e:
        return str(e)
    return None


def main():
    path = sys.argv[1]
    w = md.load_witness(path)
    m = w["m"]
    words = w["words"]
    M, L = md.params(m)
    rep = md.Report("R5 doubling lift, m = %d" % m)
    print("N = %d words, level m = %d (M = %d, L = %d); lifts go to level %d (L = %d)" % (len(words), m, M, L, m + 1,
                                                                                         L + 4))
    try:
        md.check_family(words, m)
        rep.check("distinct maximal valid words, pairwise compatible", True)
    except md.CheckFailure as e:
        rep.check("distinct maximal valid words, pairwise compatible", False, str(e))
        rep.finish()
    count = sum(1 for s in realisations(words) if md.check_realisation(words, s) is not None)
    rep.check("the family is TB-cyc", count > 0, "%d realisations in all" % count)
    lifted = [y for y in range(M) if find_lift(words, y) is not None]
    rep.check("no gap y in 0..%d admits a lift" % (M - 1), not lifted, "gaps with a lift: %s" % lifted)
    bad = []
    for k in range(len(words)):
        sub = words[:k] + words[k + 1:]
        for y in range(M):
            s = find_lift(sub, y)
            if s is None:
                bad.append((k, y, "no lift"))
                continue
            err = verify_lift(sub, y, s)
            if err:
                bad.append((k, y, err))
    rep.check("control: every %d-member subfamily lifts at every gap, and each lift found is a TB-cyc family of %d "
              "words at level %d" % (len(words) - 1, 2 * (len(words) - 1), m + 1), not bad, str(bad[:5]))
    rep.finish()


if __name__ == "__main__":
    main()
