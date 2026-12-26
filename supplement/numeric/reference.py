"""Enumerate all maps for n = 1, 2, 3 and write their counts to a new directory."""

import datetime
import itertools
import json
import math
from pathlib import Path
import sys
import time


START = time.perf_counter()
JST = datetime.timezone(datetime.timedelta(hours=9))
OUT = Path(sys.argv[1])


def checkpoint():
    if time.perf_counter() - START >= 270:
        raise TimeoutError("stopping below the 300 s limit")


def log(message):
    now = datetime.datetime.now(JST).isoformat(timespec="milliseconds")
    print(now, round(time.perf_counter() - START, 3), message, flush=True)


def invariant_pairs(ys, n):
    # Changed output bits, over all pairs of inputs differing in axis j.
    if n == 3:
        a, b, c, d, e, f, g, h = ys
        j0 = (a ^ b) | (c ^ d) | (e ^ f) | (g ^ h)
        j1 = (a ^ c) | (b ^ d) | (e ^ g) | (f ^ h)
        j2 = (a ^ e) | (b ^ f) | (c ^ g) | (d ^ h)
        return 511 ^ (SPREAD[j0] | (SPREAD[j1] << 1) | (SPREAD[j2] << 2))
    mask = 0
    for i in range(n):
        for j in range(n):
            if all(((ys[x] ^ ys[x ^ (1 << j)]) >> i) & 1 == 0
                   for x in range(len(ys))):
                mask |= 1 << (i * n + j)
    return mask


SPREAD = tuple(sum(((v >> i) & 1) << (3 * i) for i in range(3))
               for v in range(8))


def every_row_has_axis(mask, n, k):
    return all((mask >> (i * n)) & ((1 << n) - 1) for i in range(k))


def count_small_rows(n, k):
    # k < n. Ordered rows correspond to the specified bits of each value.
    N = 1 << n
    values = range(1 << k)
    return sum(all(ys.count(v) == N // len(values) for v in values)
               and every_row_has_axis(invariant_pairs(ys, n), n, k)
               for ys in itertools.product(values, repeat=N))


def run(n):
    assert n in (1, 2, 3)
    N = 1 << n
    pair_masks = range(1 << (n * n))
    output_masks = range(1 << N)
    full = len(output_masks) - 1
    hist = [[0] * len(output_masks) for _ in pair_masks]
    s = 0
    kn = 0
    total = 0
    bits = [1 << y for y in range(N)]
    for ys in itertools.product(range(N), repeat=N):
        total += 1
        if total % 262144 == 0:
            checkpoint()
        mask = invariant_pairs(ys, n)
        image = 0
        for y in ys:
            image |= bits[y]
        hist[mask][image] += 1
        if image == full:
            s += mask == 0
            # n-bit outputs with equal frequencies occur exactly once each.
            kn += every_row_has_axis(mask, n, n)
    assert total == N**N == sum(map(sum, hist))
    k_counts = [count_small_rows(n, k) for k in range(n)] + [kn]
    assert k_counts[0] == 1
    # Each row lists all B. Include an exact mask whenever it contains E.
    by_mask = [[(image, c) for image, c in enumerate(row) if c]
               for row in hist]
    bijections = []
    maps = []
    for E in pair_masks:
        checkpoint()
        images = [0] * len(output_masks)
        for mask in pair_masks:
            if E & mask == E:
                for image, count in by_mask[mask]:
                    images[image] += count
        bijections.append(images[full])
        used = [(image, c) for image, c in enumerate(images) if c]
        maps.append([sum(c for image, c in used if not B & image)
                     for B in output_masks])
    assert bijections[0] == math.factorial(N) and bijections[-1] == 0
    assert maps[0] == [(N - B.bit_count())**N for B in output_masks]
    assert maps[-1] == [N - B.bit_count() for B in output_masks]
    assert all(row[-1] == 0 for row in maps)
    assert s == hist[0][full]
    result = dict(n=n, S=s, bijections=bijections, k_counts=k_counts, maps=maps)
    data = json.dumps(result, separators=(",", ":"))
    path = OUT / f"n{n}.json"
    path.write_text(data, encoding="utf-8")
    assert json.loads(path.read_text(encoding="utf-8")) == result
    log(f"n={n} total={total} S={s} k_counts={k_counts} "
        f"bijections[0]={bijections[0]} E={len(pair_masks)} "
        f"B={len(output_masks)} file_bytes={path.stat().st_size}")


if __name__ == "__main__":
    OUT.mkdir()
    log(f"Python {sys.version}")
    for size in (1, 2, 3):
        run(size)
    log("finished")
