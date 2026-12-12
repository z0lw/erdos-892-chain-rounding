"""Exact finite duality tests using only prime-step flows.

Run python3 check/walks.py growth 1 2 3 4 5 6 7 8 9 10 --rows
or python3 check/walks.py peaks 1 2 3 4 5.
"""

from fractions import Fraction as Q
from math import isqrt
from criteria import Program, ordinary, require, validate


def primes(n):
    return [a for a in range(2, n+1)
            if all(a % d for d in range(2, isqrt(a)+1))]


def increments(pairs):
    previous = Q(0)
    for x, q in pairs:
        if q < previous:
            raise ValueError("quotas must be nondecreasing")
        yield x, Q(q)-previous
        previous = Q(q)


def optimize_walk(pairs):
    """Variable 0 is the objective, 1..N are running minima, the rest are flows."""
    validate(pairs)
    n = pairs[-1][0]
    edges = [(a, p) for p in primes(n) for a in range(1, n//p+1)]
    incoming = [[] for _ in range(n+1)]
    outgoing = [[] for _ in range(n+1)]
    for j, (u, p) in enumerate(edges, n+1):
        incoming[p*u].append(j)
        outgoing[u].append((j, p))
    lp = Program(1+n+len(edges))
    for u in range(1, n+1):
        row = {j: -1 for j in incoming[u]}
        lp.le(row | {j: 1 for j, _ in outgoing[u]}, int(u == 1))
        lp.le(row | {u: 1}, int(u == 1))
        if u != 1:
            lp.le({u: 1, u-1: -1}, 0)
    lp.le({0: 1} | {x: -dq for x, dq in increments(pairs)}, 0)
    value, solution, _ = lp.solve()
    # Convert the optimal flow into prime-transition probabilities. At a
    # terminal vertex (or for unused mass) always continue with the prime 2.
    rows = {}
    for u in range(1, n+1):
        mass = Q(u == 1) + sum(solution.get(j, 0) for j in incoming[u])
        r = {p: solution[j]/mass for j, p in outgoing[u] if j in solution}
        rest = 1 - sum(r.values(), Q(0))
        require(rest >= 0, "flow exceeded arrival mass")
        if rest:
            r[2] = r.get(2, 0) + rest
        rows[u] = r
    return value, rows


def evaluate_walk(pairs, rows):
    """Re-evaluate the displayed kernel by the arithmetic recurrence."""
    n = pairs[-1][0]
    h = [Q(0)] * (n+1)
    m = [Q(1)] * (n+1)
    h[1] = Q(1)
    for u in range(1, n+1):
        row = rows[u]
        require(min(row.values()) > 0 and sum(row.values()) == 1, "bad row")
        require(all(p in primes(max(n, 2)) for p in row), "nonprime step")
        if u > 1:
            h[u] = sum((h[u//p]*rows[u//p].get(p, 0)
                        for p in primes(u) if u % p == 0), Q(0))
        m[u] = min(m[u-1], h[u])
    return sum(dq*m[x] for x, dq in increments(pairs)), h, m


def compare(pairs, verbose=False):
    # Remove the cap t <= 1 in the packing program. Example: at the
    # single cutoff 10 with quota 1, the uncapped optimum is 5.
    primal = ordinary(pairs)
    require(primal.rows[0] == ({0: Q(1)}, Q(1)), "unexpected cap")
    primal.rows = primal.rows[1:]
    tau, _, _ = primal.solve()
    dual, rows = optimize_walk(pairs)
    evaluated, h, m = evaluate_walk(pairs, rows)
    require(tau*dual == 1 and evaluated == dual, "walk duality mismatch")
    if verbose:
        print("u | visit probability | running minimum | prime -> probability")
        for u in sorted(rows):
            print(u, h[u], m[u], ", ".join(f"{p} -> {a}" for p, a in sorted(rows[u].items())),
                  sep=" | ")
    return tau, dual


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["growth", "peaks"])
    parser.add_argument("values", nargs="+", type=int)
    parser.add_argument("--rows", action="store_true")
    args = parser.parse_args()
    if min(args.values) <= 0:
        parser.error("expected positive entries")
    pairs = ([(b, i) for i, b in enumerate(args.values, 1)]
             if args.mode == "growth" else [(1 << n, 1 << n) for n in args.values])
    t, s = compare(pairs, args.rows)
    print(f"Uncapped optimum {t}, optimal walk sum {s}, product {t*s}")
