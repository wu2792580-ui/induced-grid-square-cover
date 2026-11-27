"""Recompute the paper's q=5 counts. Run with Python 3 and NumPy."""
import csv
import sys
from math import isqrt

import numpy as np


def counts(x, block=1_000_000):
    limit = isqrt(2 * x + 10)
    small = np.ones(limit + 1, dtype=bool)
    small[:2] = False
    for r in range(2, isqrt(limit) + 1):
        if small[r]:
            small[r*r::r] = False
    primes = np.flatnonzero(small).tolist()
    eligible = u = v = j = 0
    for start in range(x, 2*x, block):
        size = min(block, 2*x-start)
        prime = np.ones(size + 10, dtype=bool)
        for r in primes:
            first = max(r*r, start + (-start) % r)
            prime[first-start::r] = False
        # Only p = 1 mod 6 qualifies. Padding covers the right endpoint.
        offset = (1 - start) % 6
        def column(h):
            return prime[offset+h:size+h:6]
        p, a, mid, b = (column(h) for h in (0, 4, 6, 10))
        eligible += np.count_nonzero(p)
        u += np.count_nonzero(p & a)
        v += np.count_nonzero(p & b)
        j += np.count_nonzero(p & b & (a | mid))
    return x, eligible, u, v, j, v-j, v-j-u


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("X", "eligible", "A_hits_U", "B_prime_V", "blocked_J", "B_hits", "B_minus_A"))
    for x in (10**6, 10**8, 10**9):
        writer.writerow(counts(x))
