"""Finite arithmetic for caps.tex and degrees.tex. Python 3.10+, no imports
outside the standard library and the adjacent example scripts.

Run python3 check/caps.py. The code reads prefixes of genuine infinite rows
in the parity example. The two finite LPs and the encoding examples do not
test divergence of an infinite score.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor, prod

from criteria import Program, require, validate
from grid import arcs, instances, price
from walks import evaluate_walk, increments, optimize_walk, primes


def cost_bound(a):
    """Upper bound on sum_p 2/D(ap) for D(n)=2**n, omitting composite 4."""
    ratio = Q(1, 2**a)
    return 2 * (ratio**2/(1 - ratio) - ratio**4)


def coded_row(a, row, bit, cutoff):
    """Round an arbitrary finitely supported rational row, returning numerators.

    For each p the provisional probability exceeds (1-t)*row[p] and
    exceeds it by at most 2/D(ap). We bound the tail beyond p by summing
    over all integers > p. This makes a safe lower approximation to the
    unassigned mass. The construction does not depend on the cutoff.
    """
    require(a >= 1 and sum(row.values()) == 1 and min(row.values()) > 0,
            "bad probability row")
    require(all(p in primes(max(row)) for p in row), "nonprime step")
    t = cost_bound(a)
    require(0 < t < 1, "bad row cost")
    scale = 1 - t
    old_tail, used = Q(1), Q(0)
    out = {}
    for p in primes(cutoff):
        q = 2**(a*p)
        step = Q(2, q)
        z = bit(a, p)
        require(z in (0, 1), "bad bit")
        mass = row.get(p, Q(0))
        r = 1 + floor(q*scale*mass)
        r += (z-r) % 2
        require(scale*mass < Q(r, q) <= scale*mass + step, "rounding")
        old_tail -= mass
        # The bound on the unknown overhead beyond p is step/(2**a-1).
        tail_upper = scale*old_tail + step/(2**a-1)
        safe = max(Q(0), 1-used-Q(r, q)-tail_upper)
        u = r + 2*floor(safe/step)
        used += Q(u, q)
        require(0 < u < q and u % 2 == z, "positivity or parity")
        require(0 < 1-used <= tail_upper + step, "tail bound")
        require(used + scale*old_tail < 1, "no room for positive tail")
        out[p] = u
    return out


def rounded_score(pairs, bit):
    """Compare prefix hits to those of a real LP optimizer."""
    value, rows = optimize_walk(pairs)
    score, old, _ = evaluate_walk(pairs, rows)
    require(score == value, "source LP readback")
    N = pairs[-1][0]
    hit = [Q(0), Q(1)] + [Q(0)]*(N-1)
    table = {}
    for a in range(1, N//2+1):
        nums = coded_row(a, rows[a], bit, N//a)
        table.update({(a, p): u for p, u in nums.items()})
        for p, u in nums.items():
            hit[a*p] += hit[a]*Q(u, 2**(a*p))
    require(all(0 < h <= 1 for h in hit[1:]), "invalid hit")
    factor = prod(1-cost_bound(a) for a in range(1, N//2+1))
    require(all(hit[n] >= factor*old[n] for n in range(1, N+1)),
            "finite path comparison")
    new = price(pairs, hit)
    require(factor*value <= new <= value, "score comparison")
    return value, new, table, hit


def block_denom(j):
    return 2**(j+2)*(j+1)*(j+2)


def forced_root(N):
    """The forced first row with F(1,2)=7/8 and rho=1/4."""
    root = {p: Q(1, block_denom(i.bit_length()-1))
            for i, p in enumerate(primes(N), 1)}
    if N >= 2:
        root[2] = Q(7, 8)
    return root


def optimum(pairs, root, use_arcs):
    """Finite optimum with a given first row, by one of two separate LPs.

    The antichain version exhausts all subsets. The flow version starts
    with mass root[p] at p and only has variables on later prime steps.
    """
    validate(pairs)
    N = pairs[-1][0]
    require(set(root) == set(primes(N)) and all(x >= 0 for x in root.values())
            and sum(root.values()) <= 1, "first-row prefix")
    edges = [(a, b) for a, b in arcs(N) if a > 1] if use_arcs else []
    lp = Program(1+N+len(edges))
    lp.le({0: 1} | {x: -w for x, w in increments(pairs)}, 0)
    lp.le({1: 1}, 1)
    for n in range(2, N+1):
        lp.le({n: 1, n-1: -1}, 0)
    if use_arcs:
        for n in range(2, N+1):
            incoming = {j: -1 for j, (_, b) in enumerate(edges, N+1) if b == n}
            outgoing = {j: 1 for j, (a, _) in enumerate(edges, N+1) if a == n}
            lp.le(incoming | {n: 1}, root.get(n, 0))
            lp.le(incoming | outgoing, root.get(n, 0))
    else:
        for k in range(1, N):
            for A in combinations(range(2, N+1), k):
                if any(b % a == 0 for a, b in combinations(A, 2)):
                    continue
                rhs = sum(r for p, r in root.items() if any(n % p == 0 for n in A))
                lp.le(dict.fromkeys(A, 1), rhs)
    value, solution, _ = lp.solve()  # Includes rational primal/dual certificates.
    require(value == sum(w*solution.get(x, 0) for x, w in increments(pairs)),
            "finite score readback")
    return value


def profile_pair(pairs, root):
    a = optimum(pairs, root, False)
    b = optimum(pairs, root, True)
    require(a == b, "antichain / fixed-root flow discrepancy")
    return a

def next_power(base, after, lower):
    q = base*base
    while q <= after or q < lower:
        q *= base
    return q


def headers(stream):
    """Run lengths avoid expanding very large blocks of successive primes.

    A run is (number of prime positions, assigned common denominator).
    The stream is a finite list of stages, not a declaration of its tail.
    """
    seen = set()
    groups = []
    last = 0
    for s, v in enumerate(stream):
        require(type(v) is int and v >= 0, "bad enumeration")
        unit = 4**(s+3)
        last = next_power(2, last, 2*unit)
        groups.append((1, last))
        if v:
            last = next_power(3, last, 2*unit*v)
            groups.append((v, last))
            if v not in seen:
                seen.add(v)
                last = next_power(5, last, unit)
                target = Q(1, 4**(v+1))
                count = ceil(last*target)
                require(target <= Q(count, last) < target+Q(1, unit), "signal cost")
                groups.append((count, last))
    require(all(left[1] < right[1] for left, right in zip(groups, groups[1:])),
            "denominators out of order")
    require(sum(Q(count, q) for count, q in groups) < Q(1, 8), "header cost")
    return groups


def tag(q):
    """Identify the prime base of a nontrivial power of 2, 3 or 5."""
    for base in (2, 3, 5):
        if q >= base and q % base == 0:
            while q % base == 0:
                q //= base
            require(q == 1, "mixed reduced denominator")
            return base
    raise ValueError("no tag")


def header_decode(runs):
    """Recover all completed stages from runs of reduced probabilities.

    The last 2-marker ends the penultimate stage. No information about
    the final stage's length is inferred from a truncated input.
    """
    out = []
    value = None
    for count, probability in runs:
        kind = tag(probability.denominator)
        if kind == 2:
            require(count == 1, "missing marker")
            if value is not None:
                out.append(value)
            value = 0
        elif kind == 3:
            require(value is not None, "missing initial marker")
            value += count
    return out


def reduced_sample(groups):
    """Show nontrivial cancellation in every group without row overflow.

    Only a prefix example for the tag decoder. A completed row with
    these values need not witness divergence of a specified score.
    """
    runs = []
    for count, q in groups:
        b = tag(q)
        prob = Q(b, q)
        require(1 < prob.denominator < q and tag(prob.denominator) == b,
                "denominator failed to reveal its base")
        runs.append((count, prob))
    require(sum(count*prob for count, prob in runs) < Q(5, 8), "sample mass")
    return runs


def saturated_bits(bits):
    """Round trip for id <=_sW B_F, using only exact first-row entries."""
    blocks = [(1, Q(7, 8))]
    for j, bit in enumerate(bits, 1):
        require(bit in (0, 1), "bad bit")
        d = 2+bit
        length = d*2**j
        prob = Q(1, d*block_denom(j))
        require(length*prob == Q(1, 4*(j+1)*(j+2)), "block cost")
        require(prob.denominator > blocks[-1][1].denominator, "block order")
        blocks.append((length, prob))
    out = []
    for j, (count, prob) in enumerate(blocks[1:], 1):
        d = 1/prob/block_denom(j)
        require(d in (2, 3) and count == d*2**j, "bad forced block length")
        out.append(int(d)-2)
    tail = Q(1, 4*(len(bits)+2))
    require(sum(count*p for count, p in blocks)+tail == 1, "forced total")
    return out


def inserted_mass(stages):
    """Exercise the schedule modification in the extension lower bound.

    Stage s uses the supplied increasing block index j >= s+1.
    Only the insertion arithmetic, not the immense prime cutoffs, is needed.
    """
    count = 0
    mass = Q(1, 4)
    previous = 0
    for s, (j, bit) in enumerate(stages):
        require(j > previous and j >= s+1 and bit in (0, 1), "bad insertion stage")
        previous = j
        if bit:
            copies = 2**(j-1-count)*(j+1)*(j+2)
            delta = Q(copies, block_denom(j))
            require(delta == Q(1, 2**(3+count)), "insertion amount")
            count += 1
            mass += delta
    require(1-(mass+Q(1, 2)) == Q(1, 4*2**count), "first-row slack")
    return mass


def main():
    sample = [0, 3, 1, 3, 0, 19, 2]
    for mode, values in (("growth", range(1, 11)), ("peaks", (1, 2, 3))):
        pairs = instances(mode, values)
        value, rounded, nums, _ = rounded_score(pairs, lambda a, p: (a+p) % 2)
        result = profile_pair(pairs, forced_root(pairs[-1][0]))
        print(mode, "real", value, "parity", rounded, "forced-root optimum", result)
        print("  (a, p) -> numerator with denominator 2**(a*p)", nums)
    decoded = header_decode(reduced_sample(headers(sample+[0])))
    require(decoded == sample, "stage decoding")
    print("recovered enumeration prefix", decoded)
    bits = [1, 0, 0, 1, 1, 0]
    require(saturated_bits(bits) == bits, "forced-root bit decoding")
    print("recovered forced-root bits", bits)
    rho = inserted_mass([(s*s+3, bit) for s, bit in enumerate(bits)])
    print("total after finite insertions", rho, "first-row slack", Q(1, 2)-rho)


if __name__ == "__main__":
    main()
