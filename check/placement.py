"""Integer and rational examples for Section 2 of the placement paper.

These examples start with squarefree primitive inputs, so the squarefree
encoding step can be the identity.  The full theorem is checked in Lean.
"""
from fractions import Fraction as Q
from math import isqrt

from criteria import require


def is_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def grid(y, k):
    """Return (p,r) with y <= (p r^2)^2 <= (1 + 15/k) y."""
    require(isinstance(k, int) and k >= 3 and y >= (2*k)**6, "grid hypotheses")
    m = isqrt(y // (2*k)**4)
    p = next(v for v in range(m+1, 2*m+1) if is_prime(v))
    # Monotone binary search includes both endpoints of the grid.
    lo, hi = k+1, 2*k
    while lo < hi:
        mid = (lo+hi) // 2
        if p*p*mid**4 >= y:
            hi = mid
        else:
            lo = mid+1
    require(y <= p*p*lo**4 <= (1+Q(15, k))*y, "grid bounds")
    return p, lo


def primitive(values):
    s = sorted(values)
    return all(a > 0 and all(b % a for b in s[i+1:]) for i, a in enumerate(s))


def place(inputs, targets, k):
    require(len(inputs) == len(targets) > 0 and primitive(inputs), "primitive input")
    require(all(all(n % (d*d) for d in range(2, isqrt(n)+1)) for n in inputs),
            "demonstration requires squarefree inputs")
    require(sorted(targets) == list(targets), "targets must be nondecreasing")
    raw = []
    for a, target in zip(inputs, targets):
        p, r = grid(Q(target, a), k)
        raw.append(a*(p*r*r)**2)
    result = sorted(raw)
    require(primitive(result), "output divisibility")
    require(all(t <= z <= (1+Q(15, k))*t for z, t in zip(result, targets)),
            "bounds after sorting")
    return raw, result


def example():
    inputs = [6, 10, 15, 21, 33, 35, 77, 91]
    k = 60
    d = 91*(2*k)**6
    targets = [d+Q(i, 3) for i in range(len(inputs))]
    return inputs, targets, place(inputs, targets, k)


if __name__ == "__main__":
    a, x, (raw, c) = example()
    print("input | target | before sorting | after sorting")
    for row in zip(a, x, raw, c):
        print(*row, sep=" | ")
    print("Largest relative error after sorting", max(Q(z, t)-1 for z, t in zip(c, x)))
