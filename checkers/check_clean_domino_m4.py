"""check_clean_domino_m4.py: STOPS.md item R1 (the size-free clean-domino lemma fails at m = 4).

Usage: python3 -I checkers/check_clean_domino_m4.py witnesses/clean-domino-m4.json

For each family in the witness file the script
  1. checks that the words are distinct maximal valid words at level 4 and pairwise compatible;
  2. lists EVERY realisation of the family by exhaustive search (no SAT solver): a label s[p][q] in D(p, q) for each
     pair p < q, every triangle balanced; the search checks a triangle as soon as its last label is chosen;
  3. checks that there is at least one realisation (the family is TB-cyc) and that in every realisation every
     domino t has a tight triangle at t or at t + M (no domino is both-clean);
  4. control: for each member, the family without it HAS a realisation with a both-clean domino (so the witness is
     minimal, and the dirtiness test is not vacuous).
Standard library only. Runs in about a second.
"""

import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402


def realisations(words):
    """Yield every realisation of the family as a dict (p, q) -> label, for all ordered pairs."""
    n = len(words)
    L = len(words[0])
    M = L // 2
    order = [(p, r) for r in range(1, n) for p in range(r)]
    dom = {(p, r): md.D(words[p], words[r]) for (p, r) in order}
    lab = {}

    def rec(i):
        if i == len(order):
            s = {}
            for (p, q), c in lab.items():
                s[(p, q)] = c
                s[(q, p)] = (c + M) % L
            yield s
            return
        p, r = order[i]
        for c in dom[(p, r)]:
            # the triangles (q, p, r) with q < p are completed by this label
            if all(md.balanced(lab[(q, p)], c, lab[(q, r)] + M, L) for q in range(p)):
                lab[(p, r)] = c
                yield from rec(i + 1)
                del lab[(p, r)]

    yield from rec(0)


def clean_dominoes(words, s, cands):
    L = len(words[0])
    M = L // 2
    dirty = [md.is_dirty(words, s, t, cands[t]) for t in range(L)]
    return [t for t in range(L) if not dirty[t] and not dirty[(t + M) % L]]


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "witnesses",
                                                              "clean-domino-m4.json")
    w = md.load_witness(path)
    rep = md.Report("R1 clean-domino lemma, m = %d" % w["m"])
    m = w["m"]
    M, L = md.params(m)
    for k, words in enumerate(w["families"]):
        print("family %d: N = %d, level m = %d (M = %d, L = %d)" % (k, len(words), m, M, L))
        try:
            md.check_family(words, m)
            rep.check("words are distinct maximal valid words, pairwise compatible", True)
        except md.CheckFailure as e:
            rep.check("words are distinct maximal valid words, pairwise compatible", False, str(e))
            continue
        cands = {t: md.tight_candidates(words, t) for t in range(L)}
        count = 0
        with_clean = 0
        for s in realisations(words):
            md.check_realisation(words, s)  # re-check each realisation in full, independently of the search
            count += 1
            if clean_dominoes(words, s, cands):
                with_clean += 1
        rep.check("the family is TB-cyc (it has a realisation)", count > 0, "%d realisations in all" % count)
        rep.check("no realisation has a both-clean domino", with_clean == 0,
                  "%d of %d realisations have one" % (with_clean, count))
        # control: every one-member deletion has a realisation with a both-clean domino
        ok_del = 0
        for x in range(len(words)):
            sub = words[:x] + words[x + 1:]
            sub_c = {t: md.tight_candidates(sub, t) for t in range(L)}
            if any(clean_dominoes(sub, s, sub_c) for s in realisations(sub)):
                ok_del += 1
        rep.check("control: each of the %d one-member deletions has a realisation with a both-clean domino"
                  % len(words), ok_del == len(words), "%d of %d" % (ok_del, len(words)))
    rep.finish()


if __name__ == "__main__":
    main()
