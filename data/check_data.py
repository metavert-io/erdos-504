#!/usr/bin/env python3
"""Re-check the datasets in this folder against the definitions in README.md.

Standard library only (Python >= 3.8). Run from anywhere:

    python3 -I data/check_data.py            # every set (about 15 seconds with Python 3.15)
    python3 -I data/check_data.py --quick    # skip the gauntlet's per-triple checks

It prints one line per check and ends with "DATA OK" if every check passed; otherwise it exits with status 1.
"""
import hashlib
import itertools
import json
import os
import sys
import zipfile
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
FAILS = []
QUIET = [False]  # while True, only failures are printed


def report(ok, what):
    if not ok or not QUIET[0]:
        print(("ok    " if ok else "FAIL  ") + what)
    if not ok:
        FAILS.append(what)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------------------------------------------
# Label model. M = 2m + 1, L = 2M. A pattern is a word of length L over F, T and '.'.

def pattern_ok(p, M):
    """valid and maximal: (A) p[x+M] = swap(p[x]); no F at distance M-1, M or M+1 from another F; maximal."""
    L = 2 * M
    if len(p) != L or set(p) - set("FT."):
        return False
    swap = {"F": "T", "T": "F", ".": "."}
    if any(p[(x + M) % L] != swap[p[x]] for x in range(L)):
        return False
    F = [x for x in range(L) if p[x] == "F"]
    if not F:
        return False
    bad = {M - 1, M, M + 1}
    if any((a - b) % L in bad for a in F for b in F if a != b):
        return False
    for y in range(L):  # maximal: no further residue can be added
        if p[y] != "F" and all((y - b) % L not in bad for b in F):
            return False
    return True


def pattern_class(p):
    """number of letter changes around the circle, halved (dots ignored)."""
    s = [c for c in p if c != "."]
    return sum(1 for i in range(len(s)) if s[i] != s[i - 1]) // 2


def compatible(p, q):
    return any(a == "F" and b == "T" for a, b in zip(p, q))


def check_family(fam, M, label, cls=None, size=None):
    n = len(fam)
    report(all(pattern_ok(p, M) for p in fam), f"{label}: all {n} patterns valid and maximal (M = {M})")
    report(len(set(fam)) == n, f"{label}: patterns distinct")
    report(all(compatible(p, q) for p, q in itertools.combinations(fam, 2)), f"{label}: pairwise compatible")
    if cls is not None:
        report(all(pattern_class(p) == cls for p in fam), f"{label}: every pattern has class {cls}")
    if size is not None:
        report(n == size, f"{label}: {n} members (expected {size})")


# ---------------------------------------------------------------------------------------------------------------
# Labellings. a[i][j] (i < j) is the label of the pair; i is the lower point.

def check_labelling(a, N, M, label, window):
    """TB and NZ for every triple. window = 'global': labels in [0, M-1] and WA; 'local': CL."""
    tb = nz = 0
    for i in range(N):
        ai = a[i]
        for j in range(i + 1, N):
            x = ai[j]
            aj = a[j]
            for k in range(j + 1, N):
                y = aj[k]
                z = ai[k]
                if x <= y:
                    if not x <= z <= y:
                        tb += 1
                elif not y <= z <= x:
                    tb += 1
                if -2 < x - y < 2:
                    nz += 1
    report(tb == 0 and nz == 0, f"{label}: TB and NZ hold on all {N * (N - 1) * (N - 2) // 6} triples")
    for p in range(N):
        Fl = [a[i][p] for i in range(p)]          # F-labels of p (pairs with a lower point)
        Tl = [a[p][k] for k in range(p + 1, N)]   # T-labels of p
        if window == "global":
            if any(not 0 <= v <= M - 1 for v in Fl + Tl):
                report(False, f"{label}: a label outside [0, M-1] at point {p}")
                return
            if (0 in Fl and M - 1 in Fl) or (0 in Tl and M - 1 in Tl):
                report(False, f"{label}: WA fails at point {p}")
                return
        else:
            for same in (Fl, Tl):
                if same and max(same) - min(same) > M - 2:
                    report(False, f"{label}: CL (same type) fails at point {p}")
                    return
            if Fl and Tl and max(max(Fl) - min(Tl), max(Tl) - min(Fl)) > M:
                report(False, f"{label}: CL (different types) fails at point {p}")
                return
    report(True, f"{label}: " + ("labels in [0, M-1] and WA" if window == "global" else "CL") + " at every point")


def events(a, N, M):
    """ev[p][x] in {'F', 'T', None}: the pair (i, j), i < j, with label v gives j an F-event at v and a T-event at
    v + M, and i a T-event at v and an F-event at v + M (times mod L). Returns None on a clash."""
    L = 2 * M
    ev = [[None] * L for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            v = a[i][j] % L
            for p, x, t in ((j, v, "F"), (j, (v + M) % L, "T"), (i, v, "T"), (i, (v + M) % L, "F")):
                if ev[p][x] not in (None, t):
                    return None
                ev[p][x] = t
    return ev


def b_matrix(cfg):
    N = cfg["N"]
    a = [[None] * N for _ in range(N)]
    for key, v in cfg["b"].items():
        i, j = map(int, key.split(","))
        a[i][j] = v
    if any(a[i][j] is None for i in range(N) for j in range(i + 1, N)):
        return None
    return a


def check_b_config(cfg, label, stats=None):
    M, N = cfg["M"], cfg["N"]
    report(cfg.get("format") == "fz-cfg-1" and M % 2 == 1 and cfg["m"] == (M - 1) // 2,
           f"{label}: format fz-cfg-1, M odd, m = (M - 1) / 2")
    a = b_matrix(cfg)
    report(a is not None and len(cfg["b"]) == N * (N - 1) // 2, f"{label}: a label for every pair")
    if a is None:
        return
    check_labelling(a, N, M, label, "global")
    if stats is None:
        return
    ev = events(a, N, M)
    report(ev is not None, f"{label}: no point has an F- and a T-event at the same time")
    if ev is None:
        return
    L = 2 * M
    prof = {}
    for p in range(N):
        c = pattern_class("".join(e or "." for e in ev[p]))
        prof[str(c)] = prof.get(str(c), 0) + 1
    report(prof == stats["classes"], f"{label}: class profile {prof} matches stats")
    m = cfg["m"]
    kap = []  # kappa_p(x): the type of p's last event at or before time x (cyclically)
    for p in range(N):
        last = [e for e in ev[p] if e][-1]
        row = []
        for x in range(L):
            last = ev[p][x] or last
            row.append(last)
        kap.append(row)
    tight, pm, cuh, ident, sets = [], [], [], True, []
    for t in range(M):
        Sp = [p for p in range(N) if ev[p][(t - 1) % L] == "F" and ev[p][(t + 1) % L] == "T"]
        Sm = [p for p in range(N) if ev[p][(t - 1) % L] == "T" and ev[p][(t + 1) % L] == "F"]
        sets.append((Sp, Sm))
        tight.append(len(Sp) + len(Sm))
        pm.append([len(Sp), len(Sm)])
        tset = set(Sp) | set(Sm)
        used = {tuple(kap[p][(t + 1 + 2 * i) % L] for i in range(m)) for p in range(N) if p not in tset}
        outer = lambda p: tuple(kap[p][(t + 4 + 2 * j) % L] for j in range(m - 2))
        Ap, Am = {outer(p) for p in Sp}, {outer(p) for p in Sm}
        C, U, H = len(Ap & Am), 2 ** (m - 2) - len(Ap | Am), 2 ** m - len(used)
        cuh.append([C, U, H])
        ident = ident and N - 5 * 2 ** (m - 2) == C - U - H
    report(tight == stats["tight"] and min(tight) == stats["min_tight"] and pm == stats["splus_sminus"],
           f"{label}: |Tight(t)| and (|S_t^+|, |S_t^-|) match stats")
    e = [0] * M
    for i in range(N):
        for j in range(i + 1, N):
            e[a[i][j] % M] += 1
    busy = [sum(1 for p in range(N) if ev[p][t] is not None) for t in range(M)]
    report(e == stats["e"] and busy == stats["busy"]
           and [t for t in range(M) if busy[t] == max(busy)] == stats["busiest"]
           and [t for t in range(M) if e[t] == max(e)] == stats["max_cross"],
           f"{label}: e_t, busy_t, busiest and max-crossing times match stats")
    report(cuh == stats["CUH"] and ident, f"{label}: (|C_t|, |U_t|, |H_t|) match stats and N - 5*2^(m-2) = C - U - H")
    # Re-decide the refutations that need nothing beyond these quantities (C5, MATCH and RSS are not re-checked).
    cls_pt = [pattern_class("".join(x or "." for x in ev[p])) for p in range(N)]
    B = 2 ** (m - 2)
    one_sided = any(not Sp or not Sm for Sp, Sm in sets)
    holds = {
        "C18": lambda: one_sided,
        "H": lambda: N <= 2 ** m or one_sided,
        "C24": lambda: any(tight[t] <= B for t in range(M) if busy[t] == max(busy)),
        "MAXCROSS": lambda: any(tight[t] <= B for t in range(M) if e[t] == max(e)),
        "C21c": lambda: any(all(sum(1 for p in Sp + Sm if cls_pt[p] == c) <= comb(m - 1, c - 1)
                                for c in range(1, m + 1, 2)) for Sp, Sm in sets),
        "ZF": lambda: any(not any(ev[p][(t - 2) % L] == "F" and ev[p][t] == "T" and ev[p][(t + 2) % L] == "F"
                                  for p in range(N)) for t in range(L)),
        "W5": lambda: any(not has_clique(N, lambda i, j: (a[min(i, j)][max(i, j)] - t) % M < 5, 6) for t in range(M)),
    }
    for name in cfg.get("refutes", []):
        if name in holds:
            report(not holds[name](), f"{label}: {name} fails on this labelling (re-decided here)")
        else:
            print(f"      {label}: {name} is listed as failing; not re-decided by this script")


def has_clique(n, adj, k):
    """is there a set of k vertices of 0..n-1, pairwise adjacent?"""
    def grow(chosen, cands):
        if len(chosen) == k:
            return True
        for idx, v in enumerate(cands):
            if len(chosen) + len(cands) - idx < k:
                return False
            if grow(chosen + [v], [w for w in cands[idx + 1:] if adj(v, w)]):
                return True
        return False
    return grow([], list(range(n)))


# ---------------------------------------------------------------------------------------------------------------

def check_extremal():
    for name in ("extremal_m4_20.json", "extremal_m5_40.json", "extremal_m6_80.json"):
        d = json.load(open(os.path.join(HERE, "extremal", name)))
        m, M = d["m"], d["M"]
        L, N = 2 * M, len(d["family"])
        label = f"extremal/{name}"
        report(M == 2 * m + 1 and N == 5 * 2 ** (m - 2), f"{label}: M = 2m + 1 and N = 5 * 2^(m-2) = {N}")
        check_family(d["family"], M, label)
        cls = [pattern_class(p) for p in d["family"]]
        report(cls == d["classes"], f"{label}: classes match the patterns")
        prof = {}
        for c in cls:
            prof[str(c)] = prof.get(str(c), 0) + 1
        report(prof == d["profile"], f"{label}: profile {prof}")
        order = d["order_bottom_to_top"]
        report(sorted(order) == list(range(N)), f"{label}: order_bottom_to_top is a permutation")
        pos = {p: i for i, p in enumerate(order)}
        a = [[None] * N for _ in range(N)]
        for key, v in d["labels"].items():
            p, q = map(int, key.split(","))
            i, j = sorted((pos[p], pos[q]))
            a[i][j] = v
        check_labelling(a, N, M, label, "local")
        # projection: the label of (i, j), i < j, lies in the pattern of the upper point (as F) and, shifted by M,
        # in the pattern of the lower point (as F), i.e. it is a T-position of the lower point.
        fam = [d["family"][order[i]] for i in range(N)]
        proj = all(fam[j][a[i][j] % L] == "F" and fam[i][a[i][j] % L] == "T"
                   for i in range(N) for j in range(i + 1, N))
        report(proj, f"{label}: every label lies in the projected patterns (F at the upper point, T at the lower)")
        report(d["verify_failures"] == [], f"{label}: verify_failures is empty")


def check_zoo():
    names = sorted(f for f in os.listdir(os.path.join(HERE, "zoo")) if f.endswith(".json"))
    report(len(names) == 72, f"zoo: {len(names)} configurations")
    index = {}
    with open(os.path.join(HERE, "zoo", "INDEX.tsv")) as fh:
        head = fh.readline().rstrip("\n").split("\t")
        for line in fh:
            row = dict(zip(head, line.rstrip("\n").split("\t")))
            index[row["file"]] = row
    report(sorted(index) == names, "zoo: INDEX.tsv lists exactly the files")
    for name in names:
        raw = open(os.path.join(HERE, "zoo", name), "rb").read()
        cfg = json.loads(raw)
        row = index.get(name, {})
        report(row.get("sha256") == sha256(raw) and int(row.get("M", -1)) == cfg["M"]
               and int(row.get("N", -1)) == cfg["N"], f"zoo/{name}: INDEX row (sha256, M, N)")
        check_b_config(cfg, f"zoo/{name}", stats=cfg["stats"])


def check_zoo_links():
    """the zoo copies of the extremal labellings of section 1: same labellings, points re-indexed."""
    for m, n in ((4, 20), (5, 40), (6, 80)):
        z = json.load(open(os.path.join(HERE, "zoo", f"extremal_m{m}_N{n}.json")))
        x = json.load(open(os.path.join(HERE, "extremal", f"extremal_m{m}_{n}.json")))
        M, L = z["M"], 2 * z["M"]
        pos = {p: i for i, p in enumerate(x["order_bottom_to_top"])}
        ids = [z["source_point_ids"][z["perm"][k]] for k in range(n)]
        ok = z["source_point_ids"] == x["order_bottom_to_top"] and sorted(ids) == list(range(n))
        for i in range(n):
            for j in range(i + 1, n):
                p, q = ids[i], ids[j]
                v = x["labels"].get(f"{p},{q}", x["labels"].get(f"{q},{p}"))
                ok = ok and (z["b"][f"{i},{j}"] - v - M * (pos[p] > pos[q])) % L == 0
        report(ok, f"zoo/extremal_m{m}_N{n}.json is extremal/extremal_m{m}_{n}.json re-indexed "
                   f"(label + M mod L where the order of a pair is reversed)")


def check_gauntlet(quick):
    zpath = os.path.join(HERE, "gauntlet.zip")
    with zipfile.ZipFile(zpath) as z:
        rows = list(csv_rows(z.read("gauntlet/MANIFEST.tsv")))
        files = {n for n in z.namelist() if n.startswith("gauntlet/cfg/")}
        report(len(rows) == 4738 and len(files) == 4738, f"gauntlet: {len(rows)} manifest rows, {len(files)} files")
        report({f"gauntlet/cfg/{r['id']}.json" for r in rows} == files, "gauntlet: manifest ids match the files")
        bad = 0
        before = len(FAILS)
        QUIET[0] = True
        for r in rows:
            raw = z.read(f"gauntlet/cfg/{r['id']}.json")
            cfg = json.loads(raw)
            if sha256(raw) != r["sha256"] or (cfg["M"], cfg["N"], cfg["m"]) != (int(r["M"]), int(r["N"]), int(r["m"])):
                bad += 1
            if not quick:
                check_b_config(cfg, f"gauntlet {r['id']}")
        QUIET[0] = False
        report(bad == 0, "gauntlet: every file matches its manifest row (sha256, M, N, m)")
        if quick:
            print("      (--quick: per-triple checks of the gauntlet skipped)")
        else:
            report(len(FAILS) == before, f"gauntlet: all {len(rows)} labellings pass TB, NZ, the [0, M-1] range and WA")


def csv_rows(data):
    lines = data.decode().splitlines()
    head = lines[0].split("\t")
    for line in lines[1:]:
        yield dict(zip(head, line.split("\t")))


def rotate(p, r):
    return p[-r:] + p[:-r] if r else p


def reflect(p):
    # x -> -x on Z/L
    return p[0] + p[:0:-1]


def dihedral_images(fam):
    L = len(fam[0])
    for r in range(L):
        yield ("rotation", r), frozenset(rotate(p, r) for p in fam)
        yield ("reflection+rotation", r), frozenset(rotate(reflect(p), r) for p in fam)


def triangle_ok(x, y, z, L, M):
    """three residues split the circle into arcs of length <= M."""
    s = sorted((x % L, y % L, z % L))
    gaps = (s[1] - s[0], s[2] - s[1], L - s[2] + s[0])
    return max(gaps) <= M


def replay_chain(fam, chain, M):
    """replay a triangle-propagation refutation (convention in check_m10_p50s.json, TB.chain_convention)."""
    L = 2 * M
    dom = {}

    def D(i, j):
        if (i, j) not in dom:
            dom[(i, j)] = {x for x in range(L) if fam[i][x] == "F" and fam[j][x] == "T"}
        return dom[(i, j)]

    for step in chain:
        i, j, k = sorted(step["triangle"])
        p, q = sorted(step["pair"])
        # s(i,j), s(j,k) from the domains; s(k,i) = s(i,k) + M
        if (p, q) == (i, k):
            new = {v for v in D(i, k) if any(triangle_ok(x, y, v + M, L, M) for x in D(i, j) for y in D(j, k))}
        elif (p, q) == (i, j):
            new = {x for x in D(i, j) if any(triangle_ok(x, y, v + M, L, M) for y in D(j, k) for v in D(i, k))}
        elif (p, q) == (j, k):
            new = {y for y in D(j, k) if any(triangle_ok(x, y, v + M, L, M) for x in D(i, j) for v in D(i, k))}
        else:
            return False, "a step's pair is not in its triangle"
        if sorted(new) != sorted(step["restricted_to"]):
            return False, f"step {step} gives {sorted(new)}"
        dom[(p, q)] = new
    return (not dom[(p, q)]), "the last pair is empty"


def check_m10():
    M = 21
    fams = {}
    for name in ("turanA_m10_counterexample_277.json", "afree277_window_p14s.json",
                 "afree277_window_p32s.json", "afree277_window_p41s.json"):
        d = json.load(open(os.path.join(HERE, "m10", name)))
        report(d["m"] == 10, f"m10/{name}: m = 10")
        check_family(d["family"], M, f"m10/{name}", cls=3, size=277)
        fams[name] = d["family"]
    first = frozenset(fams["turanA_m10_counterexample_277.json"])
    p32 = frozenset(fams["afree277_window_p32s.json"])

    def relation(f, g):
        for how, img in dihedral_images(list(f)):
            if img == g:
                return how
        return None

    report(relation(first, frozenset(fams["afree277_window_p14s.json"])) is not None,
           "m10: p14s is a rotation or reflection of the first family: "
           + str(relation(first, frozenset(fams["afree277_window_p14s.json"]))))
    report(relation(p32, frozenset(fams["afree277_window_p41s.json"])) is not None,
           "m10: p41s is a rotation or reflection of p32s: "
           + str(relation(p32, frozenset(fams["afree277_window_p41s.json"]))))
    report(relation(first, p32) is None, "m10: the first family and p32s are not related by a rotation or reflection")
    chk = json.load(open(os.path.join(HERE, "m10", "check_m10_p50s.json")))
    first_raw = open(os.path.join(HERE, "m10", "turanA_m10_counterexample_277.json"), "rb").read()
    report(chk["source_sha256"] == sha256(first_raw),
           "m10/check_m10_p50s.json: source_sha256 is the SHA-256 of turanA_m10_counterexample_277.json")
    fam = fams["turanA_m10_counterexample_277.json"]
    ok, msg = replay_chain(fam, chk["TB"]["chain"], M)
    report(ok and len(chk["TB"]["chain"]) == chk["TB"]["needed_events"],
           f"m10/check_m10_p50s.json: the {len(chk['TB']['chain'])}-step triangle-propagation chain replays ({msg})")
    core = [fam[i] for i in chk["core"]["minimal_core_member_indices"]]
    report(len(core) == chk["core"]["minimal_core_size"], "m10/check_m10_p50s.json: minimal core size")
    cores = json.load(open(os.path.join(HERE, "m10", "core_anatomy.json")))
    for c in cores:
        check_family(c["min_core"], M, f"m10/core_anatomy.json core {c['core']}", cls=3, size=c["min_size"])
        report(set(c["min_core"]) <= first, f"m10/core_anatomy.json core {c['core']}: a subfamily of the first family")
        check_family(c["prim"], c["prim_M"], f"m10/core_anatomy.json core {c['core']} primitive", cls=3,
                     size=c["prim_size"])


def check_local_rules():
    folder = os.path.join(HERE, "local_rules")
    for name in sorted(os.listdir(folder)):
        d = json.load(open(os.path.join(folder, name)))
        if isinstance(d, list):
            items = [(f"[{k}]", x) for k, x in enumerate(d)]
        elif "family" in d:
            items = [("", d)]
        else:
            items = [(f"[{k}]", x) for k, x in d.items()]
        for tag, it in items:
            fam = it["family"]
            M = len(fam[0]) // 2
            label = f"local_rules/{name}{tag}"
            check_family(fam, M, label)
            if "sigma" not in it:
                continue
            L, sig, n = 2 * M, it["sigma"], len(fam)

            def s(i, j):
                return sig[f"{i},{j}"] % L if i < j else (sig[f"{j},{i}"] + M) % L

            report(len(sig) == n * (n - 1) // 2 and all(
                fam[i][s(i, j)] == "F" and fam[j][s(i, j)] == "T" for i in range(n) for j in range(i + 1, n)),
                f"{label}: sigma(i,j) is F in member i and T in member j, for every pair")
            report(all(triangle_ok(s(i, j), s(j, k), s(k, i), L, M)
                       for i, j, k in itertools.combinations(range(n), 3)),
                   f"{label}: sigma passes the triangle condition on every triple")


def check_sums():
    path = os.path.join(HERE, "SHA256SUMS")
    bad = []
    for line in open(path):
        h, name = line.rstrip("\n").split("  ", 1)
        if sha256(open(os.path.join(HERE, name), "rb").read()) != h:
            bad.append(name)
    report(not bad, "SHA256SUMS: every listed file matches" + (f" (mismatch: {bad})" if bad else ""))


def main():
    quick = "--quick" in sys.argv[1:]
    check_sums()
    check_extremal()
    check_zoo()
    check_zoo_links()
    check_m10()
    check_local_rules()
    check_gauntlet(quick)
    if FAILS:
        print(f"{len(FAILS)} CHECK(S) FAILED")
        sys.exit(1)
    print("DATA OK")


if __name__ == "__main__":
    main()
