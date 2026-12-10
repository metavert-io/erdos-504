# Independent re-check of the finite lemma "every circular sequence of 13 distinct reals has a 7-term
# bitonic circular subsequence", with a different valley test (O(n^2) DP: bottom index i,
# longest decreasing ending at i + longest increasing starting at i - 1 >= 6).
import time
def has_valley6(q):
    n = len(q)
    dec = [1] * n
    for i in range(n):
        for j in range(i):
            if q[j] > q[i] and dec[j] + 1 > dec[i]: dec[i] = dec[j] + 1
    inc = [1] * n
    for i in range(n - 1, -1, -1):
        for j in range(i + 1, n):
            if q[j] > q[i] and inc[j] + 1 > inc[i]: inc[i] = inc[j] + 1
    return any(dec[i] + inc[i] - 1 >= 6 for i in range(n))
t0 = time.time()
states = [(0, 2, 1)]
for n in range(3, 13):
    nxt = []
    for p in states:
        for j in range(1, n + 1):
            if not has_valley6(p[j:] + p[:j]):
                nxt.append(p[:j] + (n,) + p[j:])
    states = nxt
    print(n + 1, len(states), round(time.time() - t0, 1), flush=True)
print('DONE: survivors at 13 =', len(states))
