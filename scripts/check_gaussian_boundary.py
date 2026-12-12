"""Cumulative Gaussian polynomial tests for research/partition-boundary.md.

Uses only integer arithmetic. Run with Python 3.9 or later, without -O.
"""

from itertools import accumulate
from math import comb


def compare(limit):
    # Store coefficients in base 2**bits. For R <= limit the total mass of
    # the marked sum is at most R * 4**(R+1). The unmarked Gaussians and
    # individual staircase polynomials also lie below the chosen base.
    width = (2 * limit + 8 + limit.bit_length() + 7) // 8
    bits = 8 * width
    gauss = [1] * (limit + 2)
    cat = [1]
    small = [1]
    checked = 0
    for r in range(limit + 1):
        cat.append(sum((cat[k] * cat[r-k]) << (bits * k * (r + 1 - k))
                       for k in range(r + 1)))
        if not r:
            continue
        for b in range(1, limit + 2):
            gauss[b] = gauss[b-1] + (gauss[b] << (bits * b))
        small.append(gauss[r-1])
        target = gauss[r+1]
        marked = sum((cat[k+1] * small[r-k]) << (bits * k * (r-k))
                     for k in range(1, r+1))
        bound = r * (r + 1) + 1

        def coefficients(z):
            seq = z.to_bytes(width * bound, "little")
            return [int.from_bytes(seq[j:j+width], "little")
                    for j in range(0, len(seq), width)]

        t = coefficients(target)
        m = coefficients(marked)
        assert sum(t) == comb(2*r + 1, r)
        assert sum(m) == sum(comb(2*k + 2, k + 1) // (k + 2) *
                             (comb(2*r - 2*k - 1, r-k) if r > k else 1)
                             for k in range(1, r + 1))
        slack = list(accumulate(2*a - b for a, b in zip(t, m)))
        assert min(slack) >= 0, (r, min(slack))
        checked += len(slack)
    print(f"Gaussian and marked total masses verified at R = 1..{limit}.")
    print(f"All {checked} cumulative coefficient inequalities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are active.")
    compare(100)
