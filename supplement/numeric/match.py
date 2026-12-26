"""Compare all three enumeration files with the local count_space.py."""

from datetime import datetime, timedelta, timezone
import hashlib
import json
from pathlib import Path
import sys
import time
from types import ModuleType


ROOT = Path(sys.argv[1])
SOURCE = Path(__file__).resolve().with_name("count_space.py")
START = time.perf_counter()
JST = timezone(timedelta(hours=9))
EXPECTED = {
    "count_space.py": "4d4c9dd6e04c17fa1b85c98f918d4aadf84e688a087fcbb801e4d51aec523ae3",
    "n1.json": "ce8f40ad9ededeaa01d80f23d14dded0240f23d135b35e130384eefc48b9459f",
    "n2.json": "307403c07226670cebb2e887c806323eb4d59c648afac36e307c0741df366016",
    "n3.json": "ad97e86dad6890f3824ab8df5654be8c08af7fc0ee52ab1373ca47935d17de4c",
}


def elapsed():
    return time.perf_counter() - START


def log(*args):
    print(datetime.now(JST).isoformat(timespec="milliseconds"),
          round(elapsed(), 3), *args, flush=True)


def read_frozen(path):
    raw = path.read_bytes()
    if path == SOURCE:
        raw = raw.replace(b"\r\n", b"\n")
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED[path.name]:
        raise ValueError(f"unexpected digest for {path.name}: {digest}")
    log(path.name, digest)
    return raw


def check(value, expected, *indices):
    if value != expected or type(value) is not int:
        raise ValueError((indices, value, expected))


def main():
    log(sys.version)
    candidate = ModuleType("count_space")
    exec(compile(read_frozen(SOURCE), str(SOURCE), "exec"), vars(candidate))
    totals = dict(S=0, C=0, E=0, EB=0, recorded_S=0, recorded_C=0,
                  recorded_E=0, recorded_EB=0)
    for n in (1, 2, 3):
        ref = json.loads(read_frozen(ROOT / f"n{n}.json"))
        N = 1 << n
        pairs = range(1 << (n * n))
        bans = range(1 << N)
        check(ref["n"], n, n, "input")
        check(len(ref["k_counts"]), n + 1, n, "reference C size")
        check(len(ref["bijections"]), len(pairs), n, "reference E size")
        check(len(ref["maps"]), len(pairs), n, "reference A size")
        start_n = elapsed()
        for E in pairs:
            if elapsed() > 155:
                raise TimeoutError("stopping comparison below 180s")
            check(len(ref["maps"][E]), len(bans), n, E, "reference B size")
            fixed, plan = candidate.make_plan(n, E)
            permutation_count = 0
            for B in bans:
                value = candidate.inner(N, fixed, plan, B)
                check(value, ref["maps"][E][B], n, "A", E, B)
                totals["EB"] += 1
                permutation_count += (-1)**B.bit_count() * value
            check(permutation_count, ref["bijections"][E], n, "E", E)
            totals["E"] += 1
        log(n, "inner and signed sum matched", len(pairs), len(pairs)*len(bans))
        direct_time = elapsed() - start_n
        if elapsed() + 1.4 * direct_time > 165:
            raise TimeoutError("insufficient time left for count")
        actual = candidate.count(n)
        check(actual["S"], ref["S"], n, "S")
        totals["S"] += 1
        check(len(actual["C"]), n + 1, n, "C size")
        for k in range(n + 1):
            check(actual["C"][k], ref["k_counts"][k], n, "C", k)
            totals["C"] += 1
        log(n, "count matched", actual)
        if elapsed() + 1.4 * (elapsed() - start_n) < 165:
            details = candidate.count(n, record=True)
            check(details["S"], ref["S"], n, "record S")
            totals["recorded_S"] += 1
            check(len(details["C"]), n + 1, n, "record C size")
            for k in range(n + 1):
                check(details["C"][k], ref["k_counts"][k], n, "record C", k)
                totals["recorded_C"] += 1
            check(len(details["P"]), len(pairs), n, "P size")
            for E in pairs:
                check(details["P"][E], ref["bijections"][E], n, "record E", E)
                totals["recorded_E"] += 1
            for key, row in details["Z"].items():
                E = int(key)
                if E not in pairs:
                    raise ValueError((n, "record E out of range", E))
                check(len(row), len(bans), n, "record B size", E)
                for B in bans:
                    check(row[B], ref["maps"][E][B], n, "record A", E, B)
                    totals["recorded_EB"] += 1
            log(n, "recorded P and Z matched", len(pairs), len(details["Z"])*len(bans))
        else:
            log(n, "optional record=True skipped for budget")
    if totals != dict(S=3, C=9, E=530, EB=131336, recorded_S=3, recorded_C=9,
                      recorded_E=530, recorded_EB=2568):
        raise RuntimeError(f"incomplete comparison: {totals}")
    log("matched", totals)


if __name__ == "__main__":
    main()
