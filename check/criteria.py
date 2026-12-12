"""Small exact instances of the two tests in Sections 1 and 2.

Python >= 3.10, standard library.  A transparent rational simplex implementation
is used for examples.  The complexity bound in the paper uses polynomial-time
LP, not this example solver.  All optima are certified by exact primal and
dual inequalities.  No finite prefix decides an arbitrary infinite input.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import groupby
from math import factorial, prod

ZERO = Q(0)
ONE = Q(1)


def require(condition, why):
    if not condition:
        raise AssertionError(why)


def dot(row, point):
    return sum((a * point.get(j, ZERO) for j, a in row.items()), ZERO)


def add(row, factor, other):
    """row += factor * other; keep the sparse representation canonical."""
    if not factor:
        return
    for j, y in other.items():
        value = row.get(j, ZERO) + factor * y
        if value:
            row[j] = value
        else:
            row.pop(j, None)


class Program:
    """Maximize variable 0 subject to rows A x <= b and x >= 0, b >= 0."""

    def __init__(self, variables):
        self.n = variables
        self.rows = []

    def le(self, row, rhs):
        require(rhs >= 0, "initial basic solution must be feasible")
        require(all(0 <= j < self.n for j in row), "invalid variable")
        self.rows.append(({j: Q(a) for j, a in row.items() if a}, Q(rhs)))

    def certify(self, value, primal, dual):
        """Independent weak-duality certificate checker, using the input rows."""
        require(all(0 <= j < self.n and v >= 0 for j, v in primal.items()),
                "primal variable outside domain")
        require(all(0 <= j < len(self.rows) and v >= 0 for j, v in dual.items()),
                "dual variable outside domain")
        upper, coefficients = ZERO, {}
        for i, (row, b) in enumerate(self.rows):
            require(dot(row, primal) <= b, f"primal row {i}")
            upper += b * dual.get(i, ZERO)
            add(coefficients, dual.get(i, ZERO), row)
        require(all(coefficients.get(j, ZERO) >= (j == 0) for j in range(self.n)),
                "dual does not dominate objective")
        require(upper == primal.get(0, ZERO) == value, "duality gap")

    def solve(self):
        # Dictionary: basic variable = rhs - row dot nonbasic variables.
        rows = [dict(r) for r, _ in self.rows]
        rhs = [b for _, b in self.rows]
        basis = list(range(self.n, self.n + len(rows)))
        obj = {0: ONE}
        value = ZERO
        # Bland's rule for both entering and leaving variables.
        while True:
            enter = min((j for j, a in obj.items() if a > 0), default=None)
            if enter is None:
                break
            options = ((rhs[i] / r[enter], basis[i], i)
                       for i, r in enumerate(rows) if r.get(enter, ZERO) > 0)
            winner = min(options, default=None)
            require(winner is not None, "unexpectedly unbounded program")
            step, leave, pivot = winner
            p = rows[pivot].pop(enter)
            replacement = {j: x / p for j, x in rows[pivot].items()}
            replacement[leave] = ONE / p
            rows[pivot], rhs[pivot], basis[pivot] = replacement, step, enter
            for i, row in enumerate(rows):
                if i != pivot and enter in row:
                    factor = row.pop(enter)
                    rhs[i] -= factor * step
                    add(row, -factor, replacement)
            gain = obj.pop(enter)
            value += gain * step
            add(obj, -gain, replacement)
        primal = {b: rhs[i] for i, b in enumerate(basis) if b < self.n and rhs[i]}
        dual = {j - self.n: -v for j, v in obj.items() if j >= self.n and v}
        self.certify(value, primal, dual)
        return value, primal, dual


def chain_program(size, relations, quota_rows):
    """Element i uses variables 1+2*i and 2+2*i for its weight and endpoint."""
    lp = Program(1 + 2 * size)
    lp.le({0: 1}, 1)
    for i in range(size):
        lp.le({1 + 2*i: 1, 2 + 2*i: -1}, 0)
        lp.le({2 + 2*i: 1}, 1)
    for i, j in relations:
        require(i != j, "only strict comparisons are allowed")
        lp.le({2 + 2*i: 1, 1 + 2*j: 1, 2 + 2*j: -1}, 0)
    for quota, allowance, terms in quota_rows:
        row = {1 + 2*i: -w for i, w in terms}
        row[0] = quota
        lp.le(row, allowance)
    return lp


def validate(pairs):
    if not pairs or any(not isinstance(x, int) or x < 1 or q <= 0 for x, q in pairs):
        raise ValueError("expected positive integer cutoffs and positive quotas")
    if any(a >= b for (a, _), (b, _) in zip(pairs, pairs[1:])):
        raise ValueError("cutoffs must strictly increase")


def clip_growth(values):
    """The linear horizon reduction in Section 2, with one quota per cutoff."""
    raw = [(b, i) for i, b in enumerate(values, 1)]
    validate(raw)
    # Later entries have the larger quota.
    return list({min(b, len(raw)): i for b, i in raw}.items())


def ordinary(pairs):
    validate(pairs)
    n = pairs[-1][0]
    relations = ((u-1, v-1) for u in range(1, n+1)
                 for v in range(2*u, n+1, u))
    quotas = ((q, 0, [(i, 1) for i in range(x)]) for x, q in pairs)
    return chain_program(n, relations, quotas)


def S(j):
    return 1 << (1 << j)


@cache
def c(j):
    return sum((Q(1, r << r) for r in range(1, 4*j+1)), ZERO)


def allowed(k, counts):
    for j in range(k+1, max(counts, default=k)+1):
        m = counts.get(j, 0)
        if m > 2**j:
            return False
        if j < max(counts) and abs(m - (2**(j-1))*c(j)) > 2**((3*j+3)//4):
            return False
    return True


def cells(k, budget):
    """Enumerate only the cells whose left endpoints fit the cost budget."""
    j = k+1
    while S(j-1) <= budget:
        M = 2**(2*j)
        for a in range(S(j-1), min(budget+1, S(j))):
            for u in range(min(M, (budget-a)*M+1)):
                location = a + Q(u, M)
                mass = Q(2**a, a*M) * (1 + c(j)/M)**u
                yield (j, a, u), location, mass
        j += 1


@dataclass
class Profile:
    k: int
    h: int
    vector: dict
    cost: Q
    mass: Q

    def below(self, other):
        return ((self.k, self.h) == (other.k, other.h) and
                self.vector != other.vector and
                all(r <= other.vector.get(v, 0) for v, r in self.vector.items()))


def block(k, h, height):
    seed = Q(2**h, 2**(7*k)) / (1+Q(h, S(k)))**2
    options = list(cells(k, height-h))
    counts = defaultdict(int)
    vector = {}

    def extend(start, cost, weight):
        if allowed(k, counts):
            yield Profile(k, h, dict(vector), cost, weight)
        for i in range(start, len(options)):
            v, location, w = options[i]
            if cost + location > height:
                break
            j = v[0]
            limit = min(2**j - counts.get(j, 0), (height-cost)//location)
            for multiplicity in range(1, limit+1):
                vector[v] = multiplicity
                counts[j] += multiplicity
                yield from extend(i+1, cost+multiplicity*location,
                                  weight * w**multiplicity / factorial(multiplicity))
                counts[j] -= multiplicity
                if not counts[j]:
                    del counts[j]
                del vector[v]
    yield from extend(0, Q(h), seed)


def profiles(height):
    k = 2
    while S(k-1) <= height:
        for h in range(S(k-1), height+1):
            yield from block(k, h, height)
        k += 1


def compressed(pairs):
    validate(pairs)
    quotas = {}
    for x, q in pairs:
        H = (x-1).bit_length()
        quotas[H] = max(quotas.get(H, ZERO), q)
    items = list(profiles(max(quotas)))
    relations = []
    for _, group in groupby(enumerate(items), lambda z: (z[1].k, z[1].h)):
        group = list(group)
        relations.extend((i, j) for i, a in group for j, b in group if a.below(b))
    rows = ((q, Q(2**H, 1+H), [(i, p.mass) for i, p in enumerate(items) if p.cost <= H])
            for H, q in quotas.items())
    return chain_program(len(items), relations, rows)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("test", choices=["ordinary", "compressed"])
    parser.add_argument("mode", choices=["growth", "peaks"])
    parser.add_argument("--clip", action="store_true",
                        help="truncate growth deadlines at the prefix length, then merge ties")
    parser.add_argument("values", nargs="+", type=int,
                        help="positive b_i for growth, positive n_i for peaks")
    options = parser.parse_args()
    if min(options.values) < 1:
        parser.error("expected positive entries")
    pairs = ([(b, i) for i, b in enumerate(options.values, 1)]
             if options.mode == "growth" else [(1 << n, 1 << n) for n in options.values])
    if options.clip:
        if options.mode != "growth":
            parser.error("--clip applies only to growth")
        pairs = clip_growth(options.values)
        print(f"Clipped growth constraints {pairs}")
    build = ordinary if options.test == "ordinary" else compressed
    program = build(pairs)
    result, _, _ = program.solve()
    print(f"{program.n} variables, {len(program.rows)} inequalities plus nonnegativity")
    print(f"Certified finite-prefix optimum {result}")
