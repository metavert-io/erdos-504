"""model.py: the finite model of STOPS.md section 1, written from its definitions.

Standard library only (Python 3.8 or later). Every checker in this folder imports this file and nothing else
outside the standard library.

Conventions (STOPS.md section 1):
  level m >= 2, M = 2m + 1, L = 2M, positions are residues mod L;
  a WORD is a string of length L over {F, T, .}; the word of a set S is F at x in S, T at x if x + M in S, '.' else;
  a VALID set has no two positions (equal ones allowed) at difference M - 1, M or M + 1 (mod L);
  D(p, q) = positions where p reads F and q reads T; p and q are COMPATIBLE if D(p, q) is nonempty;
  a REALISATION s of a family assigns s[p][q] in D(p, q) to every ordered pair, with s[q][p] = s[p][q] + M,
  such that every triple (s[p][q], s[q][r], s[r][p]) is BALANCED (largest cyclic gap at most M).
"""

import itertools
import json
import sys


class CheckFailure(Exception):
    """Raised when a witness does not have a property the checker requires."""


def params(m):
    M = 2 * m + 1
    return M, 2 * M


def level_of(word):
    L = len(word)
    if L % 2 or (L // 2) % 2 == 0:
        raise CheckFailure("word length %d is not 2(2m+1)" % L)
    M = L // 2
    return (M - 1) // 2


def set_of_word(word):
    """The set S of a word, after checking that the word is the word of S."""
    L = len(word)
    M = L // 2
    if any(ch not in "FT." for ch in word):
        raise CheckFailure("word has a letter other than F, T, '.': %r" % word)
    S = frozenset(x for x in range(L) if word[x] == "F")
    for x in range(L):
        expect = "F" if x in S else ("T" if (x + M) % L in S else ".")
        if word[x] != expect:
            raise CheckFailure("word %r is not the word of a set (position %d)" % (word, x))
    return S


def word_of_set(S, M):
    L = 2 * M
    return "".join("F" if x in S else ("T" if (x + M) % L in S else ".") for x in range(L))


def blocked_positions(S, M):
    """Positions y with y - x = M - 1, M or M + 1 (mod L) for some x in S. The difference set {M-1, M, M+1} is
    closed under negation mod L = 2M, so S is valid iff S is nonempty and meets none of these positions."""
    L = 2 * M
    return {(x + d) % L for x in S for d in (M - 1, M, M + 1)}


def is_valid_set(S, M):
    return bool(S) and not (set(S) & blocked_positions(S, M))


def is_maximal_valid_set(S, M):
    """Valid, and every position outside S is blocked (adding it would break validity)."""
    if not is_valid_set(S, M):
        return False
    blocked = blocked_positions(S, M)
    return all(y in S or y in blocked for y in range(2 * M))


def all_maximal_valid_words(m):
    """Every maximal valid word at level m, by brute force (3^M candidate half-words; use for m <= 5)."""
    M, L = params(m)
    swap = {"F": "T", "T": "F", ".": "."}
    out = []
    for half in itertools.product("FT.", repeat=M):
        word = "".join(half) + "".join(swap[ch] for ch in half)
        S = frozenset(x for x in range(L) if word[x] == "F")
        if word_of_set(S, M) == word and is_maximal_valid_set(S, M):
            out.append(word)
    return sorted(out)


def check_word(word, m=None):
    """Raise unless `word` is the word of a maximal valid set (at level m, if given). Returns S."""
    if m is not None and len(word) != 2 * (2 * m + 1):
        raise CheckFailure("word %r has length %d, expected %d" % (word, len(word), 2 * (2 * m + 1)))
    level_of(word)
    S = set_of_word(word)
    M = len(word) // 2
    if not is_valid_set(S, M):
        raise CheckFailure("word %r is not valid" % word)
    if not is_maximal_valid_set(S, M):
        raise CheckFailure("word %r is valid but not maximal" % word)
    return S


def word_class(word):
    """The class: the number of blanks among M consecutive positions (odd, at most m)."""
    M = len(word) // 2
    return word[:M].count(".")


def D(wp, wq):
    """D(p, q): positions where p reads F and q reads T."""
    return [x for x in range(len(wp)) if wp[x] == "F" and wq[x] == "T"]


def balanced(x, y, z, L):
    """Three residues are balanced if they cut the circle Z/L into arcs of length at most M (points may coincide)."""
    M = L // 2
    a, b, c = sorted((x % L, y % L, z % L))
    return b - a <= M and c - b <= M and a + L - c <= M


def colour(word, t):
    """The colour of a word on the domino {t, t+1}: its letter at t, or at t + 1 if t is blank."""
    L = len(word)
    ch = word[t % L]
    return ch if ch != "." else word[(t + 1) % L]


def psi_code(word, u, m):
    """The code of a word at the cut u: its colours on the dominoes starting at u+2, u+4, ..., u+2m-2."""
    return "".join(colour(word, u + 2 * k) for k in range(1, m))


def check_family(words, m):
    """Words maximal valid at level m, pairwise distinct and pairwise compatible. Returns the list of sets."""
    sets = [check_word(w, m) for w in words]
    if len(set(words)) != len(words):
        raise CheckFailure("the family has repeated words")
    for i, j in itertools.combinations(range(len(words)), 2):
        if not D(words[i], words[j]):
            raise CheckFailure("members %d and %d are not compatible" % (i, j))
    return sets


def labels_from_rows(rows, n, L):
    """A realisation given as rows: rows[p] lists s[p][q] for q = p+1, ..., n-1. Returns the full dict."""
    M = L // 2
    if len(rows) != n:
        raise CheckFailure("realisation has %d rows, expected %d" % (len(rows), n))
    s = {}
    for p in range(n):
        if len(rows[p]) != n - 1 - p:
            raise CheckFailure("realisation row %d has length %d, expected %d" % (p, len(rows[p]), n - 1 - p))
        for k, c in enumerate(rows[p]):
            q = p + 1 + k
            if not isinstance(c, int) or not 0 <= c < L:
                raise CheckFailure("label s[%d][%d] = %r is not a residue mod %d" % (p, q, c, L))
            s[(p, q)] = c
            s[(q, p)] = (c + M) % L
    return s


def check_realisation(words, s):
    """Raise unless s is a TB-cyc realisation of the family: antipodal, every label in D, every triple balanced."""
    n = len(words)
    L = len(words[0])
    M = L // 2
    Dsets = {}
    for p in range(n):
        for q in range(n):
            if p == q:
                continue
            if (s[(q, p)] - s[(p, q)]) % L != M:
                raise CheckFailure("labels of the pair (%d, %d) are not antipodal" % (p, q))
            if words[p][s[(p, q)]] != "F" or words[q][s[(p, q)]] != "T":
                raise CheckFailure("label s[%d][%d] = %d is not in D(%d, %d)" % (p, q, s[(p, q)], p, q))
    count = 0
    for p, q, r in itertools.combinations(range(n), 3):
        # one orientation suffices: the other one is the same three points shifted by M
        if not balanced(s[(p, q)], s[(q, r)], s[(r, p)], L):
            raise CheckFailure("triangle (%d, %d, %d) is not balanced" % (p, q, r))
        count += 1
    return count


def tight_candidates(words, t):
    """Triples (R, X, Y) whose WORDS fit a tight triangle at t (F version, STOPS.md section 4.0):
    X reads T . F on t-1, t, t+1; Y reads F . T on t, t+1, t+2; R reads F F F F on t-1, ..., t+2."""
    L = len(words[0])

    def reads(w, start, pattern):
        return all(w[(start + i) % L] == ch for i, ch in enumerate(pattern))

    Rs = [i for i, w in enumerate(words) if reads(w, t - 1, "FFFF")]
    Xs = [i for i, w in enumerate(words) if reads(w, t - 1, "T.F")]
    Ys = [i for i, w in enumerate(words) if reads(w, t, "F.T")]
    return [(R, X, Y) for R in Rs for X in Xs for Y in Ys]


def tight_label_sets(t, L):
    """The labels that make a candidate triple tight at t: s[R][X] = t-1, s[R][Y] = t+2, s[X][Y] in {t+2, t+M-1}."""
    M = L // 2
    return (t - 1) % L, (t + 2) % L, {(t + 2) % L, (t + M - 1) % L}


def is_dirty(words, s, t, cands=None):
    """DIRTY(t): some triple of members is a tight triangle at t under the realisation s."""
    L = len(words[0])
    rx, ry, xy = tight_label_sets(t, L)
    for R, X, Y in (cands if cands is not None else tight_candidates(words, t)):
        if s[(R, X)] == rx and s[(R, Y)] == ry and s[(X, Y)] in xy:
            return True
    return False


def forced_tight_triangle(words, t):
    """A triple that is a tight triangle at t in EVERY realisation: its three domains force the tight labels.
    Returns (R, X, Y) or None."""
    L = len(words[0])
    rx, ry, xy = tight_label_sets(t, L)
    for R, X, Y in tight_candidates(words, t):
        if D(words[R], words[X]) == [rx] and D(words[R], words[Y]) == [ry]:
            dxy = D(words[X], words[Y])
            if dxy and set(dxy) <= xy:
                return (R, X, Y)
    return None


def load_witness(path):
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


class Report:
    """Prints one line per check and a final verdict line; exit status 0 only if every check passed."""

    def __init__(self, name):
        self.name = name
        self.ok = True

    def check(self, label, cond, detail=""):
        status = "PASS" if cond else "FAIL"
        print("  %-4s %s%s" % (status, label, (": " + detail) if detail else ""), flush=True)
        if not cond:
            self.ok = False
        return cond

    def finish(self):
        print("%s: %s" % (self.name, "ALL CHECKS PASSED" if self.ok else "FAILED"), flush=True)
        sys.exit(0 if self.ok else 1)
