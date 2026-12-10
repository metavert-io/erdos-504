"""selftest.py: sanity checks of model.py against facts that do not depend on this chapter.

Usage: python3 -I checkers/selftest.py

  1. the fast validity test agrees with the literal definition on every subset of Z/14 (m = 3);
  2. the numbers of maximal valid sets at m = 3, 4, 5 are 28, 78 and 198;
  3. every maximal valid word has an odd class at most m, blanks never adjacent, and no F next to a T;
  4. negative controls: a realisation with one label moved, or with a non-antipodal pair, is rejected.
Standard library only; a few seconds.
"""

import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402


def main():
    rep = md.Report("selftest")
    M, L = md.params(3)

    def literal_valid(S):
        return bool(S) and not any((x - y) % L in (M - 1, M, M + 1) for x in S for y in S)

    def literal_maximal(S):
        return literal_valid(S) and not any(literal_valid(S | {y}) for y in range(L) if y not in S)

    bad = 0
    for mask in range(1 << L):
        S = frozenset(i for i in range(L) if mask >> i & 1)
        if literal_valid(S) != md.is_valid_set(S, M) or literal_maximal(S) != md.is_maximal_valid_set(S, M):
            bad += 1
    rep.check("fast validity test = literal definition on all 2^14 subsets (m = 3)", bad == 0, "%d mismatches" % bad)

    for m, expect in ((3, 28), (4, 78), (5, 198)):
        W = md.all_maximal_valid_words(m)
        rep.check("number of maximal valid sets at m = %d is %d" % (m, expect), len(W) == expect, str(len(W)))
        Mm, Lm = md.params(m)
        shape = all(
            md.word_class(w) % 2 == 1 and md.word_class(w) <= m
            and all(not (w[i] == "." and w[(i + 1) % Lm] == ".") for i in range(Lm))
            and all({w[i], w[(i + 1) % Lm]} != {"F", "T"} for i in range(Lm))
            for w in W)
        rep.check("m = %d: classes odd and at most m; blanks isolated; no F next to T" % m, shape)

    # negative controls on a realisation of the first R1 family
    words = [".F.TTTT.F.T.FFFF.T", ".TTT.FF.T.FFF.TT.F", "FFFF.T.F.TTTT.F.T.", "T.F.T.FFFF.T.F.TTT",
             "T.FF.TT.FF.TT.FF.T", "TTT.F.TT.FFF.T.FF.", "TTTT.FFFFFFFF.TTTT", "TTTTTT.FFFFFFFF.TT",
             "TTTTTTTT.FFFFFFFF."]
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from check_clean_domino_m4 import realisations
    pairs = [(p, q) for p in range(len(words)) for q in range(p + 1, len(words))]
    allreal = [tuple(r[pq] for pq in pairs) for r in realisations(words)]
    known = set(allreal)
    s = next(realisations(words))
    Lw = len(words[0])
    Mw = Lw // 2
    md.check_realisation(words, s)
    agree = 0
    trials = 0
    for i, (p, q) in enumerate(pairs):
        for c in range(Lw):
            if c == s[(p, q)]:
                continue
            t = dict(s)
            t[(p, q)] = c
            t[(q, p)] = (c + Mw) % Lw
            trials += 1
            try:
                md.check_realisation(words, t)
                accepted = True
            except md.CheckFailure:
                accepted = False
            if accepted == (tuple(t[pq] for pq in pairs) in known):
                agree += 1
    rep.check("control: a single moved label is accepted exactly when the exhaustive search lists the result",
              agree == trials, "%d of %d moves agree; %d realisations listed" % (agree, trials, len(known)))
    t = dict(s)
    t[(1, 0)] = (t[(1, 0)] + 1) % Lw
    try:
        md.check_realisation(words, t)
        anti = False
    except md.CheckFailure:
        anti = True
    rep.check("negative control: a non-antipodal pair is rejected", anti)
    rep.finish()


if __name__ == "__main__":
    main()
