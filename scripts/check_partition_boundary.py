"""Certify the finite calculations in research/partition-boundary.md.

Run with Python 3.9 or later, without -O. All arithmetic is integral.
"""

from itertools import accumulate

R = 16
LIMIT = 4 * R * (R - 1)
MAX_L = 200
MAX_DEG = 1300


def partitions(n):
    """Multiply the geometric series for allowed part sizes 1 through n."""
    p = [1] + [0] * n
    for j in range(1, n + 1):
        for t in range(j, n + 1):
            p[t] += p[t - j]
    return p


def direct(p):
    """Compute all coefficients of U_L through MAX_DEG.

    The digits of one large nonnegative integer store successive
    coefficients of a polynomial. Shifts multiply by monomials. Each
    coefficient encountered is at most (MAX_L + 10) * p[MAX_DEG].
    The extra digits below guarantee carry-free addition.
    """
    n = MAX_DEG
    width = ((MAX_L + 10) * p[n]).bit_length() // 8 + 1
    bits = 8 * width
    mask = (1 << (bits * (n + 1))) - 1

    def shift(f, j):
        return (f << (j * bits)) & mask if j <= n else 0

    def geometric(f, j):
        # Multiply by 1/(1-q^j) using the binary expansion of multiplicities.
        while j <= n:
            f += shift(f, j)
            j *= 2
        return f

    def coefficients(f):
        buf = f.to_bytes((n + 1) * width, "little")
        return [int.from_bytes(buf[u:u + width], "little")
                for u in range(0, len(buf), width)]

    # C_m counts partitions inside the staircase (m-1,...,1).
    # row[j] tracks weakly increasing digits ending in j.
    cat = [1, 1]
    row = [1]
    for m in range(2, MAX_L + 1):
        row = [shift(f, j) for j, f in enumerate(accumulate(row + [0]))]
        cat.append(sum(row))
    full = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in p[:n + 1]),
                          "little")

    def boundary(length):
        # The term with h = length has no upper parts. Process h downwards,
        # allowing part sizes h,...,1 only in previously added terms.
        if not length:
            return 0
        b = 1
        for h in range(length - 1, 0, -1):
            d = length - h
            b = geometric(b, h) + shift(cat[d + 1], d * h)
        for j in range(length + 2, n + 1):
            b = geometric(b, j)
        return b

    def words(t, cap):
        if not t:
            yield ()
            return
        for part in range(1, min(cap, t) + 1):
            for tail in words(t - part, part):
                yield (part,) + tail

    def marked(word, length):
        x = (0,) + word + (0,) * (length + 1)
        return sum(all(x[h] + h + 1 >= x[j] + j for j in range(h + 1, length + 2))
                   for h in range(1, length + 1))

    u = 0
    count = 0
    for length in range(MAX_L + 1):
        v = coefficients(u)
        bpoly = boundary(length)
        w = coefficients(bpoly)
        assert all(a >= b for a, b in zip(v, w))
        assert all(b <= 3 * p[j] for j, b in enumerate(w))
        nxt = [v[t] - w[t] + p[t] for t in range(n + 1)]
        if length <= 8:
            for t in range(15):
                assert v[t] == sum(marked(word, length) for word in words(t, t))
                assert nxt[t] == sum(marked(word, length + 1) for word in words(t, t))
        for t in range(n + 1):
            bound = 3 * p[t] + (2 * p[t - 1] if t else 0)
            assert v[t] - (nxt[t - 1] if t else 0) <= bound, (length, t)
            count += 1
        u = u - bpoly + full
    print("Direct enumeration agrees with U_L for L = 0..9 and degrees 0..14.")
    print(f"B_L and U_L - q U_(L+1) bounds, L = 0..{MAX_L}, degrees 0..{n}, {count} checks.")


def ratios(p):
    """Check the remaining degrees before the analytic estimate applies."""
    count = 0
    for length in range(1, LIMIT + 1):
        first = MAX_DEG + 1 if length <= MAX_L else 0
        for t in range(first, R * (length - R)):
            s = t - length + 1
            smaller = p[s] if s >= 0 else 0
            assert 2 * (R - 1) * smaller <= p[t], (length, t)
            count += 1
    print(f"Remaining ratios, 1 <= L <= {LIMIT}, t < {R}(L-{R}), {count} checks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    data = partitions(max(MAX_DEG, R * (LIMIT - R)))
    direct(data)
    ratios(data)

