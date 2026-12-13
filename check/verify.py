"""Independent finite checks for the examples and the combinatorial arguments."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, prod
from random import Random

from caps import (coded_row, cost_bound, forced_root, header_decode, headers,
                  inserted_mass, profile_pair, reduced_sample, rounded_score,
                  saturated_bits)
from criteria import clip_growth, compressed, ordinary, profiles, require
from walks import compare
from grid import (arcs, assemble, assembly_example, depth, evaluate as read_grid,
                  exact_integer, example as grid_example, extension_maximum,
                  extension_status, instances, minimum_reserve, prime_square_bracket,
                  saturate)
from scales import exact_dilation, grouped, scales, scan
from ranks import example as rank_example, factors
from placement import example as placement_example, grid, is_prime, place


def primitive(values):
    s = sorted(values)
    return all(b % a for i, a in enumerate(s) for b in s[i+1:])


def check_caps():
    require(cost_bound(1) == Q(7, 8), "complete root bound")
    for k in range(6):
        for bits in product([0, 1], repeat=k):
            bits = list(bits)
            require(saturated_bits(bits) == bits, "block decoding")
            require(inserted_mass([(2**s, b) for s, b in enumerate(bits)])
                    == Q(1, 2)-Q(1, 4*2**sum(bits)), "slack")
    for n in range(1, 11):
        data = instances("growth", range(1, n+1))
        for bit in (lambda a, p: 0, lambda a, p: 1, lambda a, p: (a+p) % 2):
            rounded_score(data, bit)
        profile_pair(data, forced_root(n))
    for stream in ([], [0], [0, 0, 0], [1, 1, 1, 2], [6, 0, 3, 19, 1, 6],
                   [98, 5, 5, 5, 0, 1, 8, 3, 7, 3]):
        groups = headers(stream+[0])
        require(header_decode(reduced_sample(groups)) == stream, "header decoding")
        # The first N stages cover at least N positions. If an element is
        # first announced later, its entire signal mass lies in the tail.
        for count in range(1, len(stream)+1):
            total = Q(0)
            k = count
            for size, q in groups:
                total += Q(max(size-k, 0), q)
                k = max(0, k-size)
            for v in set(stream[count:])-set(stream[:count])-{0}:
                require(total >= Q(1, 4**(v+1)), "late first appearance")
    for i in range(24):
        rng = Random(i)
        n = rng.randint(2, 11)
        weights = {p: rng.randrange(8) for p in forced_root(n)}
        root = {p: Q(m, sum(weights.values())+rng.randint(1, 10))
                for p, m in weights.items()}
        data = instances("growth", sorted(set([n, 1, rng.randint(1, n)])))
        profile_pair(data, root)
        # This row has mass beyond the shorter cutoff. Its length cannot
        # affect any numerator already returned by a shorter query.
        row = {2: Q(1, 7), 11: Q(4, 7), 23: Q(2, 7)}
        bit = lambda a, p: ((a*p+i) % 7) % 2
        a = i+1
        full = coded_row(a, row, bit, 43)
        short = coded_row(a, row, bit, n)
        require(short == {p: u for p, u in full.items() if p <= n}, "row instability")
        require(sum(Q(u, 2**(a*p)) for p, u in full.items()) >= 1-Q(4, 2**(43*a)),
                "row tail readback")
    for data, unrestricted, rounded, forced in (
            (instances("growth", range(1, 11)), Q(3), Q(37, 16), Q(95, 48)),
            (instances("peaks", [1, 2, 3]), Q(7, 2), Q(9, 4), Q(15, 8))):
        require(rounded_score(data, lambda a, p: (a+p) % 2)[:2] == (unrestricted, rounded),
                "parity examples")
        require(profile_pair(data, forced_root(data[-1][0])) == forced, "profile example")
    print("Parity rows, forced-root antichains, prime flows and decoding agree.")


def check_integer_flows():
    growth = instances("growth", range(1, 7))
    peaks = instances("peaks", [1, 2])
    for data, expected, number in [
            ([(1, 1)], Q(1), 1), ([(2, 1)], Q(1), 4),
            ([(2, 1), (4, 2)], Q(35, 36), 80),
            (peaks, Q(25, 9), 80), (growth, Q(373, 150), 16896)]:
        t, optimum = compare(data)
        score, code, count = exact_integer(data)
        require(read_grid(data, 1, code)[0] == score == expected and count == number,
                "finite positive integer program")
        require(t*score <= 1 <= 32*t*score, "integer vs. fractional comparison")
        for S in [1, 2, 7, 32, 101]:
            dual, before, after, base, full = grid_example(data, S)
            require(dual == optimum and before <= after, "wrong continuous value")
            if S == 1:
                require(after <= score, "infinite table exceeded finite maximum")
            # Compute a longer prefix with exactly the same finite baseline.
            N = data[-1][0]
            longer = saturate(19, S, base)
            require(all(longer[e] == full[e] for e in arcs(N)), "prefix dependence")
            read_grid([(19, 1)], S, longer)
    require(grid_example(growth, 1)[:3] == (Q(8, 3), Q(3613, 1800), Q(349, 150)),
            "worked example")
    for k in [1, 2, 3, 4]:
        for cuts in combinations(range(1, 8), k):
            example = instances("growth", cuts)
            for S in [1, 9]:
                grid_example(example, S)
    for seed in range(16):
        rng = Random(seed)
        cuts = sorted(rng.sample(range(1, 22), 6))
        pairs = list(zip(cuts, sorted(Q(rng.randint(1, 30), 7) for _ in cuts)))
        grid_example(pairs, rng.choice([1, 2, 20, 700]))
    require(extension_maximum(growth) == (Q(211, 90), 8376, 0), "extendible prefixes")
    require(extension_maximum([(2, 1)]) == (Q(3, 4), 3, 0), "root budget")
    require(not extension_status(1, {(1, 2): 4}), "exhausted root can still pay")
    # Check the analytic bound independently using a rational finite sum and
    # a telescoping tail. The clipping at 35/72 is not used in this comparison.
    prime_lower, _ = prime_square_bracket(5)
    require(prime_lower + Q(2, 100) < Q(35, 72), "prime upper bound")
    # The final included bit raises z to exactly 1 in the first row. The
    # next, excluded bit must not affect the other edge's numerator.
    N = 31
    codes = [{edge: 1 for edge in arcs(N)} for _ in range(depth(N)+2)]
    codes[depth(7)-1][1, 7] = 2
    codes[depth(11)][1, 11] = 3
    for j, code in enumerate(codes):
        p = [17, 19, 23][j % 3]
        code[1, p] = (p*p)//2
        read_grid([(N, 1)], 1, code)
    assembled = assemble(N, codes)
    require(assembled[1, 7] == 2 and assembled[1, 11] == 1, "mixture cutoff")
    for edge, digit in assembled.items():
        n = edge[1]
        z = sum(Q(code[edge], 2**(j+1)) for j, code in enumerate(codes))
        require(z/32 + Q(123, 128) <= digit <= z/32 + Q(63, 32), "mixture error")
        require(4*n*n < 2**depth(n) <= 8*n*n, "depth")
    require(minimum_reserve(1, assembled) >= Q(35, 72), "infinite assembled budget")
    require(max(assembled.values()) > 3, "mixture did not exercise large digits")
    read_grid([(N, 1)], 1, saturate(N, 1, assembled))
    # A zero last increment can leave a row with zero original visit mass.
    grid_example([(2, 1), (17, 1)], 1)
    large, nr = assembly_example(15)
    require(nr == 10, "not enough finite certificates")
    for N in (1, 3, 5, 9):
        small, _ = assembly_example(N)
        require(all(small[e] == large[e] for e in arcs(N)), "truncated mixture changed")
    for invalid in [{}, {(1, 2): 0}, {(1, 2): 5}, {(1, 2): 1, (1, 1): 1},
                    {(1, 2): Q(1, 2)}]:
        try:
            read_grid([(2, 1)], 1, invalid)
        except AssertionError:
            continue
        raise AssertionError("invalid code was accepted")
    print("Integer maxima, flow prices, rational completions and witness rates agree.")


def check_ranks():
    omega, div = factors(211)
    for n in range(1, 212):
        d = [q for q in range(2, n + 1) if n % q == 0 and is_prime(q)]
        multiplicity = sum(n % q**a == 0 for q in d
                           for a in range(1, n.bit_length()+1))
        require(div[n] == d and omega[n] == multiplicity, "factor sieve")
    result = rank_example()
    require(result["lower"] == Q(6115, 7) and result["products"] == 3982
            and result["chosen"] == 5559, "periodic example")
    for lo, hi, shift in [(0, 20000, 1), (2001, 40000, 3)]:
        row = rank_example(lo, hi, shift)
        require(row["partial"] and row["repeated"] and row["lower"] > 0,
                "missed an incomplete period or a repeated prime")
    require(not any(rank_example(13521, 13521, 2).values()), "empty interval")
    print("Periodic allocation, unique products and regrouping agree.")


def check_scales():
    for h in range(1, 5):
        for values in combinations(range(1, 8), h):
            D, witness = exact_dilation(values)
            require(primitive(witness) and len(witness) == h, "dilation witness")
            # An independent enumeration only needs to rule out D-1.
            if D > 1:
                possible = any(primitive(a) and all(x <= (D-1)*b
                               for x, b in zip(a, values))
                               for a in combinations(range(1, (D-1)*values[-1]+1), h))
                require(not possible, "missed a smaller dilation")
            T = scan(values)
            U = scan(values, compressed)
            require(D * max(v for _, _, v in T) >= Q(1, 32), "scan lower bound")
            for (d, t, _), (e, u, _) in zip(T, U):
                raw = clip_growth([d*b for b in values])
                require(d == e and u == compressed(raw).solve()[0],
                        "grouped height changed the profile optimum")
                require(d < D or t >= Q(1, 3), "clipping a witness")
    # The binary searches do not enumerate entries of the implicit list.
    h = 2**75 + 11
    for d in scales(h):
        pairs = grouped(h, lambda i: i, d)
        require(pairs[-1] == (h, h), "last grouped quota")
        require(all(i == x//d for x, i in pairs[:-1]), "implicit grouping")
    for data, expected in [(list(range(1, 11)), (3, Q(1, 9), Q(1, 16))),
                           (list(range(1, 21)), (4, Q(25, 242), Q(26224641, 655360000))),
                           ([1, 3, 5, 10**6, 10**9], (2, Q(9, 49), Q(4, 25)))]:
        observed = (exact_dilation(data)[0], max(a for _, _, a in scan(data)),
                    max(a for _, _, a in scan(data, compressed)))
        require(observed == expected, "dilation scan regression")
    print("Dyadic scans agree with direct grouping and finite dilation checks.")


def check_ordinary():
    rng = Random(892)
    for n in range(1, 14):
        antichains = [s for k in range(n+1)
                      for s in combinations(range(1, n+1), k) if primitive(s)]
        for run in range(4):
            pairs = [(i, i if not run else rng.randint(1, 2*i))
                     for i in range(1, n+1) if not run or i == n or rng.randrange(2)]
            lp = ordinary(pairs)
            value, primal, dual = lp.solve()
            # All sections through the real intervals are integral antichains.
            starts = [primal.get(2*i, Q(0)) - primal.get(2*i-1, Q(0))
                      for i in range(1, n+1)]
            ends = [primal.get(2*i, Q(0)) for i in range(1, n+1)]
            cuts = sorted(set([Q(0), Q(1)] + starts + ends))
            expectation = [Q(0)]*n
            for lo, hi in zip(cuts, cuts[1:]):
                selected = [i for i in range(1, n+1) if starts[i-1] <= lo < ends[i-1]]
                require(primitive(selected), "threshold failed to give an antichain")
                for i in selected:
                    expectation[i-1] += hi-lo
            require(expectation == [primal.get(2*i-1, 0) for i in range(1, n+1)],
                    "wrong membership probabilities")
            # Extract the minimax upper bound using only the quota multipliers.
            cost = [dual.get(i, Q(0)) for i in range(len(lp.rows)-len(pairs), len(lp.rows))]
            if value < 1:
                scale = sum(c*q for c, (_, q) in zip(cost, pairs))
                require(scale >= 1, "missing dual normalization")
                def score(a):
                    return sum(c*sum(m <= x for m in a) for c, (x, _) in zip(cost, pairs))
                require(max(map(score, antichains)) == value * scale,
                        "exhaustive minimax upper bound disagrees")
            # An optimal value is not presumed to be attainable by a single
            # integral set on the unscaled prefix.
            if not run and n == 10:
                require(value == Q(1, 3), "ordinary regression")
                require(all(min(Q(sum(m <= x for m in a), x) for x, _ in pairs) == 0
                            or a == (1,) for a in antichains), "first-cutoff test")
                require(value > Q(1, n), "expected a finite integrality gap")
    print("Ordinary programs agree with exhaustive antichain bounds and exact interval averages.")


def check_clipping():
    require(clip_growth([1, 3, 5, 10**100, 10**200]) == [(1, 1), (3, 2), (5, 5)],
            "incorrect clipping or repeated cutoff")
    for h in range(1, 5):
        for b in combinations(range(1, 9), h):
            pairs = [(x, i) for i, x in enumerate(b, 1)]
            clipped = clip_growth(b)
            initial = ordinary(pairs).solve()[0]
            reduced = ordinary(clipped).solve()[0]
            W = (h+1)//2
            j = max((i for i, x in enumerate(b, 1) if x <= h), default=1)
            strengthened = W*initial / (W+(h-j)*initial)
            require(initial/3 <= strengthened <= reduced <= initial,
                    "growth comparison failed")
            require(clipped[-1] == (h, h), "wrong final quota")
    for h in range(2, 8):
        for horizon in range(1, 11):
            b = [1] + [horizon+i for i in range(1, h)]
            W = (horizon+1)//2
            rows = dict((min(x, horizon), i) for i, x in enumerate(b, 1))
            require(ordinary(list(rows.items())).solve()[0] == Q(W, W+h-1),
                    "bad extremal value at a fixed horizon")
    sample = [1, 9, 10, 11]
    require(ordinary(clip_growth(sample)).solve()[0] == Q(2, 5)
            and ordinary(list(zip(sample, range(1, 5)))).solve()[0] == Q(2, 3),
            "sharp clipping example")
    print("Sharp clipping and extremal values at fixed horizons checked.")


def check_refining_grid():
    """Check the exact injection and interval endpoints of Lemma 6.1."""
    for h in range(1, 6):
        for e in range(1, min(4, h+1)):
            r, T = 2**h, 2**(e+h)
            for E in range(e, e+h+1):
                q, M, K = 2**E, 2**(e+h-E), 2**(E-e)
                counts = defaultdict(int)
                for i, j in product(range(r), range(2*q)):
                    counts[j*M-i-1] += 1
                used = set()
                for n in range(2*T-r):
                    require(counts[n] >= K, "grid has too few preimages")
                    for k in range(K):
                        i, j = k*M + M-1-n%M, n//M+k+1
                        require(0 <= i < r and 0 <= j < 2*q, "grid address")
                        require(j*M-i-1 == n and (i, j) not in used,
                                "refinement is not injective")
                        used.add((i, j))
    # A miniature profile. Read one cell at a time, keeping negative
    # addresses and repeated heights. The final cell uses a link supplied
    # by an earlier cell, beyond the initial precision.
    B = 4
    depth = B
    hist = {j: 1 for j in range(2*2**B)}
    cost = Q(0)
    heights = []
    for e, h in ((4, 4), (4, 4), (4, 7), (7, 9)):
        require(e <= B or any(e <= j < h for j in heights), "missing link")
        require(e <= depth <= e+h, "unreadable test profile")
        heights.append(h)
        shifted = defaultdict(int)
        for j, multiplicity in hist.items():
            for i in range(2**h):
                shifted[j*2**(e+h-depth)-i-1] += multiplicity
        hist, depth = shifted, e+h
        T = 2**depth
        cost += Q(1, 2**e)
        total = sum(hist.values())
        last = (2-cost)*T
        require(cost <= Q(1, 4) and last.denominator == 1, "grid budget")
        require(min(hist) == -int(cost*T) and max(hist) < 2*T,
                "a boundary address was lost or folded back")
        require(all(hist.get(n, 0)*2*T >= total for n in range(int(last))),
                "successive refinements lose a grid point")
        prefix = [0]
        for n in range(T):
            prefix.append(prefix[-1]+hist.get(n, 0))
        points = sorted({Q(0), Q(1), Q(1, 3), Q(1, 7), Q(1, 2),
                         Q(1, T), Q(1, 2*T), Q(T-1, T), Q(2*T-1, 2*T)})
        for b, c in combinations(points, 2):
            count = prefix[ceil(c*T)] - prefix[ceil(b*T)]
            require(c-b <= Q(2*count, total)+Q(1, T),
                    "half-open interval bound")
    print("Exact grid injection, repeated heights and half-open endpoints checked.")


def check_placement():
    inputs, targets, (raw, result) = placement_example()
    require(raw != result and primitive(result), "expected a nontrivial sorting example")
    require(max(Q(z, t)-1 for z, t in zip(result, targets)) ==
            Q(22699699199993, 815173632000007), "placement regression")
    for k in (3, 4, 8, 30, 60):
        for m in range(2*k, 2*k+14):
            for y in (m*m*(2*k)**4, (m+1)**2*(2*k)**4-Q(1, 7)):
                p, r = grid(y, k)
                require(is_prime(p) and m < p <= 2*m and k < r <= 2*k,
                        "square label structure")
                require((p*r*r)**2 >= y and (r == k+1 or (p*(r-1)**2)**2 < y),
                        "first eligible point")
        tied = [max(inputs)*(2*k)**6]*len(inputs)
        _, output = place(inputs, tied, k)
        require(primitive(output), "overlapping placement windows")
    print("Square labels give primitive placements including ties and a change of order.")


def check_walks():
    # Include repeated and nonintegral quotas, designed to distinguish
    # the uncapped and the capped versions of the optimization problem.
    require(compare([(10, 1)]) == (Q(5), Q(1, 5)), "uncapped regression")
    require(compare([(i, i) for i in range(1, 11)]) == (Q(1, 3), Q(3)),
            "growth walk regression")
    require(compare([(2**i, 2**i) for i in range(1, 6)]) == (Q(8, 21), Q(21, 8)),
            "density walk regression")
    rng = Random(20261212)
    for n in range(1, 14):
        for _ in range(4):
            xs = [i for i in range(1, n+1) if i == n or rng.randrange(2)]
            qs = sorted(Q(rng.randint(1, 5), rng.randint(1, 5)) for _ in xs)
            compare(list(zip(xs, qs)))
    compare([(1, 1), (2, 1), (5, 1), (7, 4), (9, 4)])
    print("Prime-step walk maxima are exactly reciprocal to uncapped chain optima.")


def check_cube():
    # The coverage proof uses integer parity to group a class; the mass
    # calculation is identical on every base, so it suffices to use base 1.
    primes = (2, 3, 5, 7, 11, 13)
    cap = prod(1 + Q(1, p) for p in primes)
    total = defaultdict(Q)
    for flags in product((False, True), repeat=len(primes)):
        active = [p for p, flag in zip(primes, flags) if flag]
        chance = prod(Q(2 if flag else p-1, p+1) for p, flag in zip(primes, flags))
        k = len(active)
        cost = cap * chance * Q(comb(k, k//2), 1 << k)
        for r in range(k+1):
            for subset in combinations(active, r):
                total[prod(subset)] += cost / comb(k, r)
    require(len(total) == 2**len(primes), "a cube vertex was skipped")
    require(all(x*c >= 1 for x, c in total.items()), "insufficient cover weight")
    print("The explicit random-chain cover dominates the harmonic mass at every cube vertex.")


def check_profiles():
    # Up to height 21, the only nonempty profiles have one cell of range 3.
    for H in range(23):
        count = max(0, H-3) + max(0, H-15)
        count += sum(1 + (H-h-16)*64 for h in range(4, H-16+1))
        group = list(profiles(H))
        require(len(group) == count, "profile count mismatch")
        for item in group:
            require(item.cost <= H, "profile beyond cutoff")
            require(all(a > 0 for a in item.vector.values()), "zero entry in profile")
    # The seed (k,h)=(2,4) has exactly one nonempty choice at H=20.
    # The empty profile and the single-prime profile are comparable.
    # Its one-prime mass factor is 2^16/(16*64) = 64.
    for H in (4, 5, 15, 16, 19, 20):
        best = Q(2**H, 1+H)
        for k, lo, S in [(2, 4, 16), (3, 16, 256)]:
            for h in range(lo, H+1):
                factor = 64 if (H, k, h) == (20, 2, 4) else 1
                best += Q(factor * 2**h * S*S, 2**(7*k) * (S+h)**2)
        value = compressed([(2**H, 2**H)]).solve()[0]
        require(value == min(Q(1), best / 2**H), "compressed optimum mismatch")
    lp = compressed([(2**H, 2**H) for H in (4, 8, 12, 17, 20)])
    value, x, y = lp.solve()
    try:
        lp.certify(value, x, {})
    except AssertionError:
        pass
    else:
        raise AssertionError("an empty dual certificate was accepted")
    print("Compressed programs agree with direct counts and independent one-cutoff formulas.")


def subsets(cell, n):
    return list(combinations(cell, n))


def digit(cell, selected):
    # Toy range with lambda=2, delta=1/5 and radix 3.
    u = min((Q(2*cell.index(i)+1, 2*len(cell)) for i in selected), default=Q(1))
    return min(2, int(Q(15, 4)*(1-(1-u)**2)))


def check_digits():
    # Miniature prime cells and labels deliberately independent of the
    # asymptotic ranges.  Check all legal products and all comparisons.
    first = (67, 71, 73, 79, 83, 89, 97, 107)
    last = (109, 113, 127)
    labels = [(101, (11, 13, 17, 19)), (103, (29, 31, 37, 41))]
    candidates = {}
    classes = defaultdict(list)
    digit_min = Q(1)
    for a in (1, 2):
        draws = subsets(first, a)
        probabilities = [Q(sum(digit(first, s) == i for s in draws), len(draws))
                         for i in range(3)]
        digit_min = min(digit_min, *probabilities)
    require(digit_min > 0, "empty digit in toy model")
    for q, multipliers in labels:
        for a, b in product(range(4), range(3)):
            if b and a not in (1, 2):
                continue
            for a_set, b_set in product(subsets(first, a), subsets(last, b)):
                for i, t in enumerate(multipliers):
                    x = q*t*prod(a_set)*prod(b_set)
                    z = (Q(i, 4) + Q(digit(first, a_set), 12) +
                         Q(digit(last, b_set), 36) + Q(1, 36))
                    require(x not in candidates, "nonunique representation")
                    candidates[x] = q, t, (a, b), z
                    classes[q, a, b].append((x, z))
    for x, y in combinations(sorted(candidates), 2):
        if y % x:
            continue
        q, t, (a, b), z = candidates[x]
        Q2, T, (A, B), Z = candidates[y]
        require((q, t) == (Q2, T) and a <= A and b <= B and a+b < A+B,
                "failed to recover the label or order the profiles")
        require(z >= Z, "address increased under divisibility")
    for seed in range(12):
        random = Random(seed)
        keep = []
        endpoints = {}
        for key in sorted(classes, key=lambda k: (sum(k[1:]), k)):
            q, a, b = key
            left = max((hi for (p, c, d), hi in endpoints.items()
                        if q == p and c <= a and d <= b), default=Q(0))
            weight = Q(random.randrange(1, 10), 10) * (1-left)
            right = left + weight
            endpoints[key] = right
            selected = [x for x, z in classes[key] if left <= z < right]
            grid = 12 if b else 4
            lower = (3*digit_min if b else 1) * max(0, weight-Q(2, grid))
            require(Q(len(selected), len(classes[key])) >= lower,
                    "survival bound failed")
            keep.extend(selected)
        require(primitive(keep), "selected proper divisibility pair")
    print("Toy products have unique labels, decreasing addresses and primitive selections.")


if __name__ == "__main__":
    check_ordinary()
    check_clipping()
    check_refining_grid()
    check_walks()
    check_integer_flows()
    check_caps()
    check_placement()
    check_cube()
    check_profiles()
    check_digits()
    check_ranks()
    check_scales()
