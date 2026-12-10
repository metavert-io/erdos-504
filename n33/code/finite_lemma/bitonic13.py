def has_valley6(q):
    # Bit x of down[t] records a decreasing subsequence
    # of length t+1 ending at value x.
    #
    # Bit x of up[t] records a valley subsequence
    # of length t+1 ending at x, with at least one
    # increasing step, and currently increasing.
    down = [0] * 6
    up = [0] * 6

    for x in q:
        bit = 1 << x
        lower = bit - 1
        higher = ~((bit << 1) - 1)

        for t in range(5, 0, -1):
            if down[t - 1] & higher:
                down[t] |= bit
            if (down[t - 1] | up[t - 1]) & lower:
                up[t] |= bit

        down[0] |= bit
        if down[5] or up[5]:
            return True

    return False


states = [(0, 2, 1)]
counts = [(3, 1)]

for n in range(3, 13):
    next_states = []

    for p in states:
        for j in range(1, n + 1):
            q = p[j:] + p[:j]
            if not has_valley6(q):
                next_states.append(p[:j] + (n,) + p[j:])

    states = next_states
    counts.append((n + 1, len(states)))

assert counts == [
    (3, 1),
    (4, 3),
    (5, 12),
    (6, 60),
    (7, 344),
    (8, 2040),
    (9, 11264),
    (10, 50816),
    (11, 145408),
    (12, 178176),
    (13, 0),
]
assert not states
