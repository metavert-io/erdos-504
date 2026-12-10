"""check_averaging.py: the numbers behind STOPS.md Barrier B (section 3.2).

Usage: python3 -I checkers/check_averaging.py witnesses/averaging-m5-m8.json

For the standard extremal family at m = 5, 6, 7, 8 (10a words, one stored realisation) the script checks that the
words are distinct maximal valid words and that the labels are a realisation (so the family is a TB-cyc 10a-family),
then computes at every cut u and domino t:
  b(u)  the number of sharp turners (an F-event and a T-event among u-1, u, u+1),
  H(u)  the number of empty letter slots, 8a - (members with letter F at u) - (members with letter T at u),
  d(t)  n_F(t) - 5a,
and their averages over all L rotations (exact fractions). It checks that the realisation itself has full cuts
(H(u) = 0 somewhere) and floors or near-floors, while the rotation average has b - 2a > 0, H >= 1 and d = 0 at every
cut: the average satisfies every rotation-equivariant linear inequality valid on all TB-cyc 10a-realisations, yet has
no floor and no full cut. Standard library only; a few seconds (most of it checking 5.4 million triangles at m = 8).
"""

import os
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402


def main():
    path = sys.argv[1]
    w = md.load_witness(path)
    rep = md.Report("Barrier B averages")
    expected = {5: Fraction(12, 11), 8: Fraction(192, 17)}
    for m in (5, 6, 7, 8):
        words = w["m%d_words" % m]
        n = len(words)
        M, L = md.params(m)
        a = 2 ** (m - 3)
        print("m = %d: N = %d (10a = %d)" % (m, n, 10 * a))
        try:
            for word in words:
                md.check_word(word, m)
            s = md.labels_from_rows(w["m%d_realisation_rows" % m], n, L)
            tri = md.check_realisation(words, s)
            ok = len(set(words)) == n
        except md.CheckFailure as e:
            rep.check("TB-cyc 10a-family with a realisation", False, str(e))
            continue
        rep.check("distinct maximal valid words, a realisation, N = 10a", ok and n == 10 * a, "%d triangles" % tri)
        ev_F = [set(s[(p, q)] for q in range(n) if q != p) for p in range(n)]
        ev_T = [set((x + M) % L for x in ev_F[p]) for p in range(n)]
        b = []
        H = []
        for u in range(L):
            win = {(u - 1) % L, u, (u + 1) % L}
            b.append(sum(1 for p in range(n) if ev_F[p] & win and ev_T[p] & win))
            lF = sum(1 for wd in words if wd[u] == "F")
            lT = sum(1 for wd in words if wd[u] == "T")
            H.append(8 * a - lF - lT)
        d = [sum(1 for wd in words if md.colour(wd, t) == "F") - 5 * a for t in range(L)]
        mb = Fraction(sum(b), L) - 2 * a
        mH = Fraction(sum(H), L)
        md_ = Fraction(sum(d), L)
        rep.check("m = %d: the realisation itself has full cuts (H(u) = 0 at %d of %d cuts) and min b - 2a = %d"
                  % (m, H.count(0), L, min(b) - 2 * a), H.count(0) > 0 and min(H) >= 0 and min(b) >= n - 8 * a)
        rep.check("m = %d: rotation average b - 2a = %s > 0 (no floor), H = %s >= 1 (no full cut), d = %s"
                  % (m, mb, mH, md_), mb > 0 and mH >= 1 and md_ == 0)
        if m in expected:
            rep.check("m = %d: average b - 2a equals the value quoted in STOPS.md (%s)" % (m, expected[m]),
                      mb == expected[m])
    rep.finish()


if __name__ == "__main__":
    main()
