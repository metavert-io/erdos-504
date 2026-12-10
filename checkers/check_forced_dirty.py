"""check_forced_dirty.py: STOPS.md items R2 and R3 (the size-free clean-domino and half-domino lemmas fail for
large m).

Usage: python3 -I checkers/check_forced_dirty.py witnesses/clean-domino-m27.json   (item R2)
       python3 -I checkers/check_forced_dirty.py witnesses/half-domino-m30.json    (item R3)

The script
  1. checks that the words are distinct maximal valid words at level m;
  2. checks the shipped realisation: every label in its pair domain, antipodal labels, every triangle balanced. So the
     family is TB-cyc (all members are then pairwise compatible);
  3. for every residue t, looks for three members R, X, Y whose words fit a tight triangle at t and whose pair
     domains D(R, X), D(R, Y), D(X, Y) leave only tight labels. Then every realisation of the family (not just the
     shipped one) has a tight triangle at t: DIRTY(t) holds in every realisation;
  4. R2: checks that for every domino t, DIRTY(t) or DIRTY(t + M) is forced, so no realisation has a both-clean
     domino. R3: checks that DIRTY(t) is forced for every t in Z/L, so in every realisation both colour classes of
     every domino contain a tight triangle;
  5. cross-check: the shipped realisation is dirty at every forced residue.
Standard library only. R2 takes about a second, R3 about ten seconds (8.1 million triangles).
"""

import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402


def main():
    path = sys.argv[1]
    w = md.load_witness(path)
    item = w["item"]
    m = w["m"]
    words = w["words"]
    n = len(words)
    M, L = md.params(m)
    rep = md.Report("%s forced tight triangles, m = %d" % (item, m))
    print("N = %d words, level m = %d (M = %d, L = %d)" % (n, m, M, L))
    try:
        for word in words:
            md.check_word(word, m)
        rep.check("all %d words are maximal valid words at level %d" % (n, m), True)
    except md.CheckFailure as e:
        rep.check("all words are maximal valid words", False, str(e))
        rep.finish()
    rep.check("the words are pairwise distinct", len(set(words)) == n)
    try:
        s = md.labels_from_rows(w["realisation_rows"], n, L)
        tri = md.check_realisation(words, s)
        rep.check("the shipped labels are a realisation (labels in D, antipodal, every triangle balanced)", True,
                  "%d triangles" % tri)
    except md.CheckFailure as e:
        rep.check("the shipped labels are a realisation", False, str(e))
        rep.finish()
    forced = {}
    for t in range(L):
        trip = md.forced_tight_triangle(words, t)
        if trip is not None:
            forced[t] = trip
    if item == "R2":
        missing = [t for t in range(M) if t not in forced and (t + M) % L not in forced]
        rep.check("for every domino t, a tight triangle at t or at t + M is forced in every realisation",
                  not missing, "forced at %d of %d residues; dominoes with neither forced: %s"
                  % (len(forced), L, missing[:10]))
    elif item == "R3":
        missing = [t for t in range(L) if t not in forced]
        rep.check("for every t in Z/L a tight triangle at t is forced in every realisation (both colour classes of "
                  "every domino are dirty)", not missing,
                  "forced at %d of %d residues; missing: %s" % (len(forced), L, missing[:10]))
    else:
        rep.check("known item", False, item)
    cross = [t for t in forced if not md.is_dirty(words, s, t)]
    rep.check("cross-check: the shipped realisation is dirty at every forced residue", not cross, str(cross[:10]))
    rep.finish()


if __name__ == "__main__":
    main()
