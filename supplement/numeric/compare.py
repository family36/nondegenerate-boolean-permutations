"""Compare the entire measured JSON objects; never use the archived data as the small-case oracle."""
from pathlib import Path
import hashlib
import json
import sys


def strict(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def load(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=strict)


def compare(paths):
    a, b = map(load, paths)
    assert a == b and set(a) == {"1", "2", "3"}
    p_rows = z_cells = pairs = 0
    for n in [1, 2, 3]:
        entry = a[str(n)]
        N = 1 << n
        emax = 1 << (n*n)
        assert set(entry) == {"S", "C", "P", "Z"}
        assert len(entry["P"]) == emax and len(entry["C"]) == n+1
        selected = range(emax) if n < 3 else [0, 1, 3, 9, 73, 84, 98, 273, 511]
        assert set(entry["Z"]) == set(map(str, selected))
        assert all(len(z) == 1 << N for z in entry["Z"].values())
        p_rows += emax
        z_cells += len(selected) * (1 << N)
        pairs += emax * (1 << N)
        print(n, entry["S"], entry["C"], len(entry["P"]), len(selected) * (1 << N))
    canonical = json.dumps(a, sort_keys=True, separators=(",", ":")).encode("ascii")
    print("equal", p_rows, z_cells, "algorithm_pairs", pairs)
    print("canonical_sha256", hashlib.sha256(canonical).hexdigest())


if __name__ == "__main__":
    compare(sys.argv[1:])
