"""Integer tests on the prime-multiple graph. Python 3.10+, standard library.

Examples
    python3 check/grid.py growth 1 2 3 4 5 6 --enumerate --rows
    python3 check/grid.py peaks 1 2 3 4 5 --source 16
The peaks mode uses weight 2**e at each listed exponent e. The LP quota is
their cumulative sum. Each output concerns one finite prefix.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import accumulate
from math import isqrt

from criteria import require, validate
from walks import evaluate_walk, increments, optimize_walk, primes


def instances(mode, numbers):
    if not numbers or min(numbers) < 1:
        raise ValueError("expected positive entries")
    data, quota = [], 0
    for m in numbers:
        x = m if mode == "growth" else 2**m
        quota += 1 if mode == "growth" else x
        data.append((x, quota))
    validate(data)
    return data


def arcs(N):
    """(source, target) in topological order, then by increasing child."""
    ps = primes(N)
    for a in range(1, N+1):
        for p in ps:
            if a*p > N:
                break
            yield a, a*p


def price(pairs, visits):
    """Compute weighted running minima without the LP auxiliary variables."""
    current, answer, last = Q(1), Q(0), 0
    for x, w in increments(pairs):
        current = min(current, min(visits[last+1:x+1]))
        last, answer = x, answer + w*current
    return answer


def evaluate(pairs, S, data):
    """Independent readback of a finite table, including its transition law."""
    N = pairs[-1][0]
    require(isinstance(S, int) and S > 0, "source must be positive")
    require(set(data) == set(arcs(N)), "missing arc or nonprime step")
    arrival = [0, S] + [0]*(N-1)
    spend = [Q(0)]*(N+1)
    prob = [Q(0), Q(1)] + [Q(0)]*(N-1)
    for a, n in arcs(N):
        k = data[a, n]
        require(type(k) is int and 1 <= k <= S*n*n, "bad edge numerator")
        require(0 < arrival[a] <= S*a*a, "bad vertex numerator")
        p = n//a
        transition = Q(k, p*p*arrival[a])
        require(0 < transition <= 1 and transition.denominator <= S*n*n,
                "bad transition")
        arrival[n] += k
        prob[n] += prob[a]*transition
        spend[a] += transition
    for n in range(1, N+1):
        require(spend[n] <= 1, "row overspent")
        require(0 < prob[n] == Q(arrival[n], S*n*n) <= 1, "visit identity")
    return price(pairs, prob), prob


def enumerate_codes(pairs):
    """Exhaust all positive integer tables in the unit-source test for tiny N."""
    N = pairs[-1][0]
    edges = list(arcs(N))
    table = {}
    # Capacity is in unnormalised visit units, not integer chips.
    budget = [Q(0), Q(1)] + [Q(0)]*(N-1)

    def extend(i):
        if i == len(edges):
            yield table.copy()
            return
        a, n = edges[i]
        for k in range(1, int(budget[a]*n*n)+1):
            v = Q(k, n*n)
            table[a, n] = k
            budget[a] -= v
            budget[n] += v
            yield from extend(i+1)
            budget[a] += v
            budget[n] -= v
        table.pop((a, n), None)

    yield from extend(0)


def exact_integer(pairs):
    best, best_table, count = Q(-1), None, 0
    for table in enumerate_codes(pairs):
        score, _ = evaluate(pairs, 1, table)
        count += 1
        if score > best:
            best, best_table = score, table
    require(best > 0, "empty integer program")
    return best, best_table, count


@cache
def prime_square_bracket(p):
    """Rational bounds for sum_q 1/q^2 over primes, with gap <= 1/(2*p^2).

    Sum to M using multiples of 1/M^2. There are at most M rounding errors.
    The omitted sum is at most 1/M by telescoping over all integers > M.
    """
    M = 4*p*p
    scale = M*M
    sieve = bytearray([1])*(M+1)
    sieve[:2] = b"\0\0"
    for i in range(2, isqrt(M)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((M-i*i)//i+1)
    lower = Q(sum(scale//(q*q) for q in range(2, M+1) if sieve[q]), scale)
    upper = min(Q(35, 72), lower + Q(2, M))
    require(0 < lower <= upper and upper-lower <= Q(1, 2*p*p), "bad prime bracket")
    return lower, upper


def encode_flow(N, S, flow):
    """Digitize a finitely supported rational subflow. Off-support edges get 1 or 2."""
    require(isinstance(S, int) and S >= 1, "bad source")
    encoded = {}
    for a, n in arcs(N):
        b = flow.get((a, n), Q(0))
        require(isinstance(b, Q) and b >= 0, "expected nonnegative rational flow")
        z = n*n*b
        encoded[a, n] = (1 + int((z+31)/32) if S == 1 else 2 + int((S-1)*z))
    return encoded


def minimum_reserve(S, table, base=1):
    """Minimum budget per row after accounting for all deviations from base.

    Measure the budget in units of base/a^2 and cap its minimum at 1.
    Only rows with a correction and the root need checking.
    """
    corrected, bonus = {1: Q(0)}, {}
    for (a, n), k in table.items():
        require(type(k) is int and k >= base and a >= 1 and n % a == 0,
                "bad finite correction")
        p = n//a
        require(p >= 2 and all(p % i for i in range(2, isqrt(p)+1)),
                "nonprime ratio")
        corrected[a] = corrected.get(a, Q(0)) + Q(k-base, p*p)
        bonus[n] = bonus.get(n, 0) + k-base
    minimum = Q(1)
    for a, cost in corrected.items():
        if a == 1:
            credit = S
        else:
            credit = base*sum(a % p == 0 for p in primes(a)) + bonus.get(a, 0)
        minimum = min(minimum, (credit-cost)/base)
    return minimum


def extension_status(S, table, precision=64):
    """For a complete finite table certify extension, impossibility or no conclusion.

    Set all missing entries to 1. Any later increase cannot help a row with
    fixed incoming edges. The exact threshold is the prime square sum.
    """
    low, high = prime_square_bracket(precision)
    r = minimum_reserve(S, table)
    return True if r >= high else (False if r < low else None)


def extension_maximum(pairs):
    best, count, uncertain = Q(0), 0, 0
    for code in enumerate_codes(pairs):
        ok = extension_status(1, code)
        if ok is None:
            uncertain += 1
        elif ok:
            count += 1
            best = max(best, evaluate(pairs, 1, code)[0])
    return best, count, uncertain


def saturate(M, S, encoded):
    """First M targets of a single infinite completion, using rational arithmetic.

    'encoded' lists every deviation from the constant tail, even those beyond
    M. Its row totals are enclosed from both sides before each extra payment.
    Each output entry is independent of the chosen display horizon.
    """
    base = 1 if S == 1 else 2
    require(minimum_reserve(S, encoded, base) >= Q(35, 72), "unfunded infinite baseline")
    correction = {}
    for (a, n), k in encoded.items():
        require(k >= base, "negative baseline correction")
        correction[a] = correction.get(a, Q(0)) + Q(k-base, n*n)
    received = [0, S] + [0]*(M-1)
    paid, result = [Q(0)]*(M+1), {}
    for a, n in arcs(M):
        lower, upper = prime_square_bracket(n//a)
        capacity = Q(received[a], a*a)
        left = capacity - correction.get(a, Q(0)) - paid[a]
        reserve = left - base*upper/(a*a)
        extra = int(max(0, reserve*n*n))
        paid[a] += Q(extra, n*n)
        result[a, n] = encoded.get((a, n), base) + extra
        received[n] += result[a, n]
        # Include the complete baseline (an infinite row), even at a small M.
        # When the upper bound exceeds the available slack, no extra is paid.
        require(extra == 0 or Q(extra, n*n) <= reserve, "unfunded increment")
        require(0 <= left - base*lower/(a*a) - Q(extra, n*n) < Q(2, n*n),
                "greedy residual is not small")
    return result


def depth(n):
    return (4*n*n).bit_length()


def assemble(N, codes):
    """Read finitely many integer certificates to produce the first N targets.

    Each input is a complete finite unit code, extended by zero. In the theorem
    successive codes must also pass successively higher score thresholds.
    """
    require(len(codes) >= depth(N), "not enough finite certificates")
    table = {}
    for a, n in arcs(N):
        z = sum((Q(codes[j].get((a, n), 0), 2**(j+1))
                 for j in range(depth(n))), Q(0))
        table[a, n] = 1 + int((z+31)/32)
    return table


def example(pairs, S):
    """Compare an exact continuous optimum to two integer certificates."""
    N = pairs[-1][0]
    optimum, rows = optimize_walk(pairs)
    check, visits, _ = evaluate_walk(pairs, rows)
    require(optimum == check, "continuous dual mismatch")
    flow = {(a, n): visits[a]*rows[a].get(n//a, Q(0)) for a, n in arcs(N)}
    encoded = encode_flow(N, S, flow)
    full = saturate(N, S, encoded)
    before, h0 = evaluate(pairs, S, encoded)
    after, h1 = evaluate(pairs, S, full)
    factor = Q(1, 32) if S == 1 else Q(S-1, S)
    for n in range(1, N+1):
        require(factor*visits[n] <= h0[n] <= h1[n], "pointwise coverage")
    require(factor*optimum <= before <= after <= optimum, "score comparison")
    return optimum, before, after, encoded, full


def find_codes(stream, count):
    """Search successive prefixes for count high-scoring unit codes.

    'stream' yields strictly increasing positive cutoffs with nondecreasing
    positive rational cumulative quotas. This search is guaranteed to return
    on infinite inputs with no common positive quota factor. In general it
    may continue forever. A finite stream may end before enough codes appear.
    """
    pairs, found = [], []
    for x, q in stream:
        pairs.append((x, q))
        value, rows = optimize_walk(pairs)
        threshold = 32*(len(found)+1) * 2**(len(found)+1)
        if value <= threshold:
            continue
        checked, hits, _ = evaluate_walk(pairs, rows)
        require(checked == value, "incorrect LP witness")
        flow = {(a, n): hits[a]*rows[a].get(n//a, Q(0)) for a, n in arcs(x)}
        code = encode_flow(x, 1, flow)
        if evaluate(pairs, 1, code)[0] > threshold:
            found.append((len(pairs), code))
            if len(found) == count:
                return found
    raise ValueError("stream ended before enough strict violations were found")


def assembly_example(N):
    """Exercise the search on deliberately large weights with short certificates."""
    weights = [64*x**3*2**x for x in range(1, depth(N)+1)]
    pairs = list(enumerate(accumulate(weights), 1))
    certs = find_codes(pairs, depth(N))
    codes = [c for _, c in certs]
    g = assemble(N, codes)
    # The theorem only bounds a sum at witnessed endpoints included in the display.
    checked = 0
    for j, (end, _) in enumerate(certs):
        cutoff = pairs[end-1][0]
        if cutoff > N:
            break
        small = {edge: v for edge, v in g.items() if edge[1] <= cutoff}
        value, _ = evaluate(pairs[:end], 1, small)
        require(value > j+1, "divergence rate")
        checked += 1
    require(checked > 0, "no witnessed endpoints")
    return g, checked


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["growth", "peaks"])
    parser.add_argument("values", nargs="+", type=int)
    parser.add_argument("--source", type=int, default=1)
    parser.add_argument("--rows", action="store_true")
    parser.add_argument("--enumerate", action="store_true",
                        help="exhaust the finite unit-source test, feasible only for tiny cutoffs")
    args = parser.parse_args()
    data = instances(args.mode, args.values)
    if args.mode == "peaks":
        print("Density weights 2**e, with cumulative quotas (grid convention).")
    optimum, before, after, encoded, full = example(data, args.source)
    print(f"Continuous optimum {optimum}, source {args.source}, "
          f"rounded score {before}, completed score {after}")
    if args.rows:
        print("a | n | baseline | completed")
        for a, n in full:
            print(a, n, encoded[a, n], full[a, n], sep=" | ")
    if args.enumerate:
        best, _, count = exact_integer(data)
        print(f"Finite unit-source maximum {best} over {count} positive tables")
        require(optimum/32 <= best <= optimum, "incorrect finite comparison")
        ext, count, uncertain = extension_maximum(data)
        name = "lower bound" if uncertain else "maximum"
        print(f"Extendible unit-source {name} {ext} over {count} certified tables, "
              f"{uncertain} undecided")
