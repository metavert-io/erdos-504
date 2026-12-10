"""check_blank_support_m6.py: STOPS.md item R4 (the blank-support lemma fails at m = 6).

Usage: python3 -I checkers/check_blank_support_m6.py witnesses/blank-support-m6.json

The script checks, from the definitions of STOPS.md section 1 and item R4:
  1. x, z and the 64 base words are maximal valid words at level 6;
  2. x is an F-blank at the cut 0 (reads T . F on -1, 0, 1) and z is a T-blank at 0 (reads F . T);
  3. the codes of x and z at the cut 0 agree in at most one coordinate (the pairs for which the lemma was proposed);
  4. the base is a complete cube at 0: every base word has a letter at 0, and the pairs (letter at 0, code at 0)
     run through all 2 * 2^(m-1) = 64 possibilities exactly once;
  5. every base word is compatible with x and with z;
  6. the shipped labels are a realisation of the base (labels in D, antipodal, all 41,664 triangles balanced);
  7. every base pair is supported by x and by z: for each p < q, the label c = s[p][q] has some a in D(b, p) and
     d in D(b, q) with (a, c, d + M) balanced, for b = x and for b = z.
Steps 1-7 together contradict the lemma for this pair (x, z). Standard library only; under a second.
"""

import itertools
import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as md  # noqa: E402


def supported(b, wp, wq, c, L):
    M = L // 2
    return any(md.balanced(a, c, d + M, L) for a in md.D(b, wp) for d in md.D(b, wq))


def main():
    path = sys.argv[1]
    w = md.load_witness(path)
    m = w["m"]
    M, L = md.params(m)
    x, z, base = w["x"], w["z"], w["base"]
    n = len(base)
    rep = md.Report("R4 blank-support lemma, m = %d" % m)
    try:
        for word in [x, z] + base:
            md.check_word(word, m)
        rep.check("x, z and the %d base words are maximal valid words at level %d" % (n, m), True)
    except md.CheckFailure as e:
        rep.check("all words maximal valid", False, str(e))
        rep.finish()
    rep.check("x is an F-blank at 0 (reads T . F on -1, 0, 1)", x[L - 1] == "T" and x[0] == "." and x[1] == "F")
    rep.check("z is a T-blank at 0 (reads F . T on -1, 0, 1)", z[L - 1] == "F" and z[0] == "." and z[1] == "T")
    cx, cz = md.psi_code(x, 0, m), md.psi_code(z, 0, m)
    agree = [k + 1 for k in range(m - 1) if cx[k] == cz[k]]
    rep.check("the codes of x and z agree in at most one coordinate", len(agree) <= 1,
              "code(x) = %s, code(z) = %s, agreements at coordinates %s" % (cx, cz, agree))
    slots = sorted((wd[0], md.psi_code(wd, 0, m)) for wd in base)
    allslots = sorted((B, "".join(g)) for B in "FT" for g in itertools.product("FT", repeat=m - 1))
    rep.check("the base is a complete cube at 0 (one word per letter and code)",
              n == 2 ** m and slots == allslots and len(set(base)) == n, "%d words" % n)
    incompatible = [i for i, wd in enumerate(base) if not md.D(x, wd) or not md.D(z, wd)]
    rep.check("every base word is compatible with x and with z", not incompatible, str(incompatible[:10]))
    try:
        s = md.labels_from_rows(w["realisation_rows"], n, L)
        tri = md.check_realisation(base, s)
        rep.check("the shipped labels are a realisation of the base", True, "%d triangles" % tri)
    except md.CheckFailure as e:
        rep.check("the shipped labels are a realisation of the base", False, str(e))
        rep.finish()
    unsupported = []
    for p, q in itertools.combinations(range(n), 2):
        c = s[(p, q)]
        for name, b in (("x", x), ("z", z)):
            if not supported(b, base[p], base[q], c, L):
                unsupported.append((p, q, name))
    rep.check("every one of the %d base pairs is supported by x and by z" % (n * (n - 1) // 2), not unsupported,
              "%d unsupported (pair, blank) incidences" % len(unsupported))
    rep.finish()


if __name__ == "__main__":
    main()
