"""Independent finite enumeration for n = 1, 2, 3. No input files."""

import json
import math
from itertools import permutations, product


def permutation_counts(n):
    """Test each permutation against all single-bit flips."""
    domain = range(1 << n)
    counts = [0] * (1 << (n * n))
    fully_dependent = 0
    for f in permutations(domain):
        ignored = 0
        for j in range(n):
            changed = 0
            for x in domain:
                changed |= f[x] ^ f[x ^ (1 << j)]
            for i in range(n):
                if not changed & (1 << i):
                    ignored |= 1 << (i * n + j)
        if ignored == 0:
            fully_dependent += 1
        # All subsets of the actual ignored positions are satisfied.
        e = ignored
        while e:
            counts[e] += 1
            e = (e - 1) & ignored
        counts[0] += 1
    assert counts[0] == math.factorial(len(domain))
    return fully_dependent, counts


def tuple_counts(n):
    """Select eligible scalar functions, then test ordered tuples directly."""
    size = 1 << n
    eligible = []
    for table in product((0, 1), repeat=size):
        for j in range(n):
            if all(table[x] == table[x ^ (1 << j)] for x in range(size)):
                eligible.append(table)
                break
    counts = []
    for k in range(n + 1):
        wanted = [1 << (n - k)] * (1 << k)
        count = 0
        for functions in product(eligible, repeat=k):
            hist = [0] * (1 << k)
            for x in range(size):
                y = 0
                for i, t in enumerate(functions):
                    y |= t[x] << i
                hist[y] += 1
            if hist == wanted:
                count += 1
        counts.append(count)
    return counts


def avoidance_counts(n, e, permutation_count):
    """Build every map satisfying e once, recording its exact image."""
    size = 1 << n
    masks = range(1 << size)
    if e == 0:
        return [(size - bin(b).count("1")) ** size for b in masks]

    choices = []
    for i in range(n):
        ignored_inputs = (e >> (i * n)) & (size - 1)
        # x and x & ~ignored_inputs must get the same i-th output bit.
        representatives = [x & ~ignored_inputs for x in range(size)]
        keys = sorted(set(representatives))
        rows = []
        for assignment in product((0, 1 << i), repeat=len(keys)):
            table = dict(zip(keys, assignment))
            rows.append(tuple(table[r] for r in representatives))
        choices.append(rows)

    support = [0] * len(masks)
    for rows in product(*choices):
        image = 0
        for bits in zip(*rows):
            image |= 1 << sum(bits)
        support[image] += 1
    assert support[-1] == permutation_count
    return [sum(support[a] for a in masks if not (a & b)) for b in masks]


def enumerate_dimension(n):
    s, p = permutation_counts(n)
    c = tuple_counts(n)
    selected = range(len(p)) if n <= 2 else (0, 1, 3, 9, 73, 84, 98, 273, 511)
    z = {str(e): avoidance_counts(n, e, p[e]) for e in selected}
    return {"S": s, "C": c, "P": p, "Z": z}


if __name__ == "__main__":
    print(json.dumps({str(n): enumerate_dimension(n) for n in (1, 2, 3)}))
