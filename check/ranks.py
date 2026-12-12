"""Finite illustration of the periodic transfer in the counting-function paper.

The two small prime pools and the slots are illustrative. No finite instance
is used to infer a threshold, a concentration estimate or an asymptotic.
"""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as Q

from criteria import require


@dataclass(frozen=True)
class Pool:
    primes: tuple[int, ...]
    slots: tuple[int, ...]

    def rate(self, rank):
        return Q(self.slots.count(rank), len(self.slots))

    def segment(self, m, lo, hi):
        # q*m belongs to (lo,hi]. Include the right endpoint.
        i = bisect_right(self.primes, lo // m)
        j = bisect_right(self.primes, hi // m)
        return i, self.primes[i:j]


def factors(hi):
    """Return the multiplicity count and the distinct prime divisors."""
    omega = [0] * (hi + 1)
    divisors = [[] for _ in omega]
    for p in range(2, hi + 1):
        if divisors[p]:
            continue
        for n in range(p, hi + 1, p):
            divisors[n].append(p)
        a = p
        while a <= hi:
            for n in range(a, hi + 1, a):
                omega[n] += 1
            a *= p
    return omega, divisors


def example(lo=3000, hi=65000, shift=0):
    require(0 <= lo <= hi and hi >= 12000, "pool extends beyond table")
    omega, div = factors(hi)
    primes = [n for n in range(2, hi + 1) if omega[n] == 1]
    # The first primes carry labels also used in the periodic pools.
    # The final label is beyond the cutoff d and need not be avoided.
    labels = {29: 1, 31: 2, 37: 3, 41: 4, 43: 5, 47: 6}
    d = 5
    pools = {}
    eligible = {}
    for a, b, slots in [(100, 5000, (1, 2, 2, 0)),
                        (5000, 12000, (3, 3, 4, 5, 0, 0, 0))]:
        p = Pool(tuple(q for q in primes if a < q <= b), slots)
        for rank in set(slots) - {0}:
            pools[rank] = p
            eligible[rank] = set(p.primes)
        spend = Q(0)
        total = Q(0)
        for i, q in enumerate(p.primes):
            labels[q] = slots[(i + shift) % len(slots)]
            total += Q(1, q)
            if labels[q]:
                spend += Q(1, q)
        require(spend <= (1-p.rate(0)) * total + Q(len(slots), p.primes[0]),
                "weighted discrepancy")

    def least(n):
        return min((labels[q] for q in div[n] if labels.get(q)), default=hi+1)

    chosen = {n for n in range(1, hi + 1) if omega[n] == least(n)}
    require(all(k not in chosen for n in chosen for k in range(2*n, hi+1, n)),
            "two selected numbers are comparable")
    count = sum(lo < n for n in chosen)
    products, pairs, good = set(), set(), set()
    rows, partial, loss, repeated = 0, 0, 0, 0
    mass = Q(0)
    for m in range(1, hi // 101 + 1):
        j = omega[m] + 1
        if j > d or least(m) <= d:
            continue
        p = pools[j]
        s, E = p.segment(m, lo, hi)
        if not E:
            continue
        rows += 1
        N = len(p.slots)
        partial += int((s + shift) % N != 0 and len(E) % N != 0)
        cost = p.rate(j) * len(E)
        mass += cost
        loss += N
        marked = 0
        for i, q in enumerate(E):
            n = q*m
            require(lo < n <= hi and omega[n] == j, "cofactor arithmetic")
            require(labels[q] == p.slots[(s + shift + i) % N], "slot offset")
            pairs.add((n, q))
            if labels[q] == j:
                require(n in chosen and n not in products, "marked representation")
                products.add(n)
                marked += 1
        require(abs(marked - cost) <= N, "interval discrepancy")

    # Count the other way. Distinct divisors contribute once even when q² | n.
    retained = Q(0)
    for n in range(lo + 1, hi + 1):
        j = omega[n]
        if j > d or least(n) <= d:
            continue
        for q in div[n]:
            if q in eligible[j]:
                good.add((n, q))
                repeated += int(n % (q*q) == 0)
                retained += pools[j].rate(j)
    require(good <= pairs, "missing regrouped term")
    require(retained <= mass <= len(products) + loss <= count + loss,
            "periodic transfer")
    return dict(chosen=count, products=len(products), rows=rows, partial=partial,
                repeated=repeated, retained=retained, mass=mass,
                loss=loss, lower=max(Q(0), retained - loss))


if __name__ == "__main__":
    for key, value in example().items():
        print(f"{key} = {value}")
