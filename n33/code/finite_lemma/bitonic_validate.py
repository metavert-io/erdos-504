# Validate the bitonic-subsequence enumeration logic against brute force on small sizes.
import itertools

def is_bitonic_circ(seq):
    # circular sequence; bitonic: from a minimum, weakly increases then weakly decreases
    n = len(seq)
    for st in range(n):
        if seq[st] != min(seq):
            continue
        s = seq[st:] + seq[:st]
        i = 1
        while i < n and s[i] >= s[i - 1]:
            i += 1
        while i < n and s[i] <= s[i - 1]:
            i += 1
        if i == n:
            return True
    return False

def has_bitonic_sub(perm, L):
    n = len(perm)
    for idx in itertools.combinations(range(n), L):
        if is_bitonic_circ([perm[i] for i in idx]):
            return True
    return False

def brute_count(n, L):
    # circular permutations starting with 0, with 0,2,1 in circular order, avoiding L-term bitonic sub
    cnt = 0
    for rest in itertools.permutations(range(1, n)):
        p = (0,) + rest
        pos = {v: i for i, v in enumerate(p)}
        if not (pos[2] < pos[1]):
            continue
        if not has_bitonic_sub(list(p), L):
            cnt += 1
    return cnt

def has_valley(q, V):
    down = [0] * V; up = [0] * V
    for x in q:
        bit = 1 << x; lower = bit - 1; higher = ~((bit << 1) - 1)
        for t in range(V - 1, 0, -1):
            if down[t - 1] & higher: down[t] |= bit
            if (down[t - 1] | up[t - 1]) & lower: up[t] |= bit
        down[0] |= bit
        if down[V - 1] or up[V - 1]: return True
    return False

def enum_counts(nmax, L):
    states = [(0, 2, 1)]; counts = {3: 1}
    for n in range(3, nmax):
        nxt = []
        for p in states:
            for j in range(1, n + 1):
                q = p[j:] + p[:j]
                if not has_valley(q, L - 1):
                    nxt.append(p[:j] + (n,) + p[j:])
        states = nxt; counts[n + 1] = len(states)
    return counts

bad = 0
for L in (4, 5):
    ec = enum_counts(8, L)
    for n in range(4, 9):
        if n in ec:
            b = brute_count(n, L)
            bad += b != ec[n]
            print('L=%d n=%d enum=%d brute=%d %s' % (L, n, ec[n], b, 'OK' if b == ec[n] else 'MISMATCH'))
if bad:
    raise SystemExit('VALIDATION FAILED: %d mismatches' % bad)
print('VALIDATION OK')
