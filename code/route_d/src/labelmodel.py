#!/usr/bin/env python3
"""Route D: independent label model, written from the written definition of the model only (no other code read).

M = 2m+1, L = 2M. A valid set is a nonempty S of Z/L with no x, y in S, x - y = M-1, M, M+1 (mod L).
A maximal valid set admits no further residue. Compatible: S and T+M meet.
Class (my definition): the number of maximal cyclic runs of S. Checked below to equal M - |S| and to give
the per-class counts stated in the specification.

Masks are ints: bit x set iff residue x in S.

Usage:
  labelmodel.py counts            # counts for m = 2..7 (compare with the spec)
  labelmodel.py m7 VERTFILE OUT   # enumerate m = 7, compare with the data file's vertex list, write OUT (json)
"""
import sys, json


def params(m):
    M = 2 * m + 1
    return M, 2 * M


def rot(S, r, L):
    """S + r (mod L) as a mask."""
    r %= L
    full = (1 << L) - 1
    return ((S << r) | (S >> (L - r))) & full if r else S


def neg(S, L):
    out = 0
    for x in range(L):
        if (S >> x) & 1:
            out |= 1 << ((-x) % L)
    return out


def valid(S, M, L):
    if S == 0:
        return False
    for d in (M - 1, M, M + 1):
        if S & rot(S, d, L):
            return False
    return True


def maximal_valid_sets(m):
    M, L = params(m)
    nbr = [[(x + d) % L for d in (M - 1, M, M + 1)] for x in range(L)]
    # the difference set {M-1, M, M+1} is closed under negation mod L, so this neighbour relation is symmetric
    for x in range(L):
        for y in nbr[x]:
            assert x in nbr[y]
    lastidx = [max([y] + nbr[y]) for y in range(L)]
    check_at = [[y for y in range(L) if lastidx[y] == i] for i in range(L)]
    out = []

    def rec(i, S, blocked):
        if i == L:
            if S:
                out.append(S)
            return
        for inc in (1, 0):
            if inc:
                if (blocked >> i) & 1:
                    continue
                S2 = S | (1 << i)
                b2 = blocked
                for y in nbr[i]:
                    b2 |= 1 << y
            else:
                S2, b2 = S, blocked
            ok = True
            for y in check_at[i]:  # everything that could cover y is decided: y must be in S or blocked
                if not ((S2 >> y) & 1) and not ((b2 >> y) & 1):
                    ok = False
                    break
            if ok:
                rec(i + 1, S2, b2)

    rec(0, 0, 0)
    # independent double check of validity and maximality, directly from the definitions
    for S in out:
        assert valid(S, M, L)
        for y in range(L):
            if not (S >> y) & 1:
                assert not valid(S | (1 << y), M, L)
    assert len(set(out)) == len(out)
    return out


def runs(S, L):
    return sum(1 for x in range(L) if (S >> x) & 1 and not (S >> ((x - 1) % L)) & 1)


def compatible(S, T, M, L):
    return (S & rot(T, M, L)) != 0


def counts():
    for m in range(2, 8):
        M, L = params(m)
        V = maximal_valid_sets(m)
        cls = {}
        for S in V:
            c = runs(S, L)
            assert c == M - bin(S).count("1"), (m, S)
            cls[c] = cls.get(c, 0) + 1
        print(f"m={m} M={M} L={L} maximal valid sets={len(V)} classes(runs)={dict(sorted(cls.items()))}")


def parse_vertfile(path, m):
    M, L = params(m)
    masks = []
    with open(path) as f:
        for line in f:
            s = line.rstrip("\n")
            assert len(s) == L, s
            S = sum(1 << i for i, ch in enumerate(s) if ch == "F")
            T = sum(1 << i for i, ch in enumerate(s) if ch == "T")
            D = sum(1 << i for i, ch in enumerate(s) if ch == ".")
            assert S | T | D == (1 << L) - 1 and not (S & T) and not (S & D) and not (T & D)
            assert T == rot(S, M, L), "T-part is not S+M"
            masks.append(S)
    return masks


def m7(vertfile, outpath):
    m = 7
    M, L = params(m)
    V = maximal_valid_sets(m)
    file_masks = parse_vertfile(vertfile, m)
    assert len(file_masks) == len(set(file_masks))
    mine = set(V)
    theirs = set(file_masks)
    print("enumerated:", len(mine), " data file:", len(theirs), " equal sets:", mine == theirs)
    assert mine == theirs
    cls = [runs(S, L) for S in file_masks]
    from collections import Counter
    print("classes in file order:", dict(sorted(Counter(cls).items())))
    # dihedral closure of the vertex set (rotations and negation preserve validity and maximality)
    for S in file_masks:
        assert rot(S, 1, L) in theirs and neg(S, L) in theirs
    json.dump({"m": m, "M": M, "L": L, "masks": file_masks, "cls": cls}, open(outpath, "w"))
    print("wrote", outpath)


if __name__ == "__main__":
    if sys.argv[1] == "counts":
        counts()
    elif sys.argv[1] == "m7":
        m7(sys.argv[2], sys.argv[3])
