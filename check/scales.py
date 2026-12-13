"""Estimate the least common dilation of growth deadlines by exact LP values.

The optional enumeration is a separate exponential-time check for tiny inputs.
"""

from criteria import compressed, ordinary, require, validate


def scales(h):
    # End at the first power of two at least 2h.
    return [1 << j for j in range((2*h-1).bit_length()+1)]


def grouped(h, deadline, d):
    """Group the clipped quotas by height with random access, indexed from 1.

    Assumes a sorted increasing input. Returns only a strictly new quota at
    each height. A representative power of two has the same ceiling height
    as the original cutoff, even when h is not a power of two.
    """
    if h < 1 or d < 1:
        raise ValueError("positive length and scale required")
    H = (h-1).bit_length()
    pairs = []
    last = 0
    for k in range(H+1):
        if k == H:
            last = h
        else:
            upper = h + 1
            limit = (1 << k) // d
            while upper - last > 1:
                i = (last + upper) // 2
                if deadline(i) <= limit:
                    last = i
                else:
                    upper = i
        if last and (not pairs or pairs[-1][1] < last):
            pairs.append((min(h, 1 << k), last))
    return tuple(pairs)


def scan(values, build=ordinary):
    validate([(b, i) for i, b in enumerate(values, 1)])
    # Clipped programs can repeat at different d.
    cache = {}
    rows = []
    h = len(values)
    clipped = [min(h, b) for b in values]
    for d in scales(h):
        if build is compressed:
            pairs = grouped(h, lambda i: clipped[i-1], d)
        else:
            pairs = tuple({min(h, b*d): i
                           for i, b in enumerate(clipped, 1)}.items())
        if pairs not in cache:
            cache[pairs] = build(pairs).solve()[0]
        v = cache[pairs]
        rows.append((d, v, v*v/d))
    return rows


def exact_dilation(values):
    """Find the optimal dilation and give an increasing witness.

    A feasible primitive h-tuple exists in (h,2h]. It is safe to stop at
    d=2h. A tuple meeting given deadlines is enumerated in increasing order,
    with pruning only for violated divisibility or lack of room at the end.
    """
    validate([(b, i) for i, b in enumerate(values, 1)])
    h = len(values)

    def extend(start, d, chosen):
        i = len(chosen)
        if i == h:
            return chosen
        stop = min(d*values[i], d*values[-1]-(h-1-i))
        for y in range(start, stop+1):
            if (y != 1 or h == 1) and all(y % a for a in chosen):
                result = extend(y+1, d, chosen+(y,))
                if result is not None:
                    return result
        return None

    for d in range(1, 2*h+1):
        answer = extend(1, d, ())
        if answer is not None:
            require(all(a <= d*b for a, b in zip(answer, values)), "deadline check")
            return d, answer
    raise AssertionError("elementary upper bound failed")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", nargs="+", type=int, help="strictly increasing deadlines")
    parser.add_argument("--exact", action="store_true", help="also enumerate on tiny data")
    args = parser.parse_args()
    print("d | clipped T | T^2/d | clipped U | U^2/d")
    first = scan(args.values, ordinary)
    second = scan(args.values, compressed)
    for (d, t, a), (_, u, b) in zip(first, second):
        print(d, t, a, u, b, sep=" | ")
    print("L =", max(row[2] for row in first))
    print("M =", max(row[2] for row in second))
    if args.exact:
        optimum, example = exact_dilation(args.values)
        print("Least integer dilation", optimum, "with witness", example)
