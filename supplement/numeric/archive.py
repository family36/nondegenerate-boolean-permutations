"""Reaggregate published data only. This never computes the archived class M's."""
import gzip
import hashlib
import itertools
import json
import sys
from collections import Counter
from math import comb, factorial, prod
from pathlib import Path


# The reference numbers and compressed certificate digest are from the
# public README. They are compared only after aggregation.
REFERENCE = {
    4: ([1, 252, 31000, 1687296, 37804032], 19344102217728),
    5: ([1, 63700, 1277145000, 5088826059360, 3450892322434560,
         630999279088619520], 262991443122826122033804556173127680),
}
CERT_SHA256 = "34cded5e7063123caf2f7f6ed0966c7559ddb01fd629e59cff4915bee4d7cdcd"


def distinct_keys(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key in results")
    return obj


def expand(n, k):
    return factorial(1 << (n - k)) ** (1 << k)


def from_coefficients(n, c):
    return sum((-1)**k * comb(n, k) * value * expand(n, k)
               for k, value in enumerate(c))


def old_b(n, path):
    raw = path.read_bytes()
    data = json.loads(raw, object_pairs_hook=distinct_keys)
    assert len(data) == {4: 149, 5: 3237}[n]
    maps = [
        [sum(1 << p[j] for j in range(n) if mask & (1 << j))
         for mask in range(1 << n)]
        for p in itertools.permutations(range(n))
    ]
    seen = set()
    mult_checks = sign_checks = 0
    labels, c = [0] * (n + 1), [0] * (n + 1)
    s = 0
    for key, entry in data.items():
        rows = list(map(int, key.split(","))) if key else []
        k = len(rows)
        assert k <= n and all(0 < r < (1 << n) for r in rows)
        m = int(entry["M"])
        assert m >= 0
        padded = rows + [0] * (n - k)
        images = {tuple(sorted(table[r] for r in padded)) for table in maps}
        representative = min(images)
        assert representative not in seen
        seen.add(representative)
        row_orders = factorial(n) // prod(factorial(v) for v in Counter(padded).values())
        mult = row_orders * len(images)
        sign = (-1)**sum(r.bit_count() for r in rows)
        if "mult" in entry:
            assert entry["mult"] == mult, key
            mult_checks += 1
        if "sign" in entry:
            assert entry["sign"] == sign, key
            sign_checks += 1
        labels[k] += mult
        s += sign * mult * m * expand(n, k)
        fixed_rows, remainder = divmod(mult, comb(n, k))
        assert remainder == 0
        c[k] += (-1)**k * sign * fixed_rows * m
    assert s == from_coefficients(n, c)
    assert (c, s) == REFERENCE[n]
    return dict(n=n, sha256=hashlib.sha256(raw).hexdigest(), classes=len(seen),
                stored_mult_checked=mult_checks, stored_sign_checked=sign_checks,
                labels_by_k=labels, C=c, S=s)


def old_a(path):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest == CERT_SHA256
    # Inclusion-exclusion on ignored inputs of one balanced truth table.
    first = sum((-1)**(j - 1) * comb(5, j) * comb(1 << (5-j), 1 << (4-j))
                for j in range(1, 5))
    totals = [0] * 4
    count = 0
    with gzip.open(path, "rt", encoding="ascii") as lines:
        for line in lines:
            if line.startswith("#"):
                continue
            f1, f2, weight, m, edges, triangles = line.split()
            w = int(weight)
            assert w > 0
            for i, value in enumerate((1, int(m), int(edges), int(triangles))):
                assert value >= 0
                totals[i] += w * value
            count += 1
    assert count == 122536
    c = [1, first] + [value * (1 << i) * factorial(i)
                      for i, value in enumerate(totals)]
    s = from_coefficients(5, c)
    assert (c, s) == REFERENCE[5]
    return dict(n=5, sha256=digest, lines=count, weighted_sums=totals, C=c, S=s)


if __name__ == "__main__":
    b4, b5, a5 = map(Path, sys.argv[1:])
    results = {"B4": old_b(4, b4), "B5": old_b(5, b5), "A5": old_a(a5)}
    for key in ("C", "S"):
        assert results["B5"][key] == results["A5"][key]
    print(json.dumps(results))
