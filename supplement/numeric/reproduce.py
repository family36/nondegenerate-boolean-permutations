"""Run the numerical checks sequentially in a new directory."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ARCHIVE_SHA256 = (
    "0c4fe4a0352059224bf65537f844c8fad14b6568925916dd702cc265bb25f3b3",
    "f10c1b9f592ae1b6ee47c8c0d1119d3db1e52ae80d55eaf9fe2a4a7bd805c0d5",
    "34cded5e7063123caf2f7f6ed0966c7559ddb01fd629e59cff4915bee4d7cdcd",
)
# Standard output is compared with the saved values after CRLF to LF conversion.
EXPECTED = {
    "count.json": "534e7d1cc211289b1023cf902f19bf8c79c1b14a490612d06dfbe1b45459c688",
    "brute.json": "3dbad4665d8cac95ec45ec284ad9b3d5857c69beac7c25ca5d4fe586748d4498",
    "agreement.txt": "fe205d293b8a91dfb04b7330dff5f1bb09bbd13a4b6ea6dd4c1291800642998b",
    "archive.json": "a07a0ebfba24aa1444b2d5e1c75e2c4fb06ba4f9ffc3854e55f3e2902a422b73",
}


def run(out, script, result, *args):
    command = [sys.executable, "-B", HERE / script, *args]
    path = out / result
    start = time.perf_counter()
    with path.open("xb") as log:
        subprocess.run(command, stdout=log, check=True, timeout=900)
    if result in EXPECTED:
        digest = sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if digest != EXPECTED[result]:
            raise ValueError(f"unexpected output in {result}: {digest}")
    print(f"{script} -> {path} ({time.perf_counter() - start:.3f} s)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new output directory")
    parser.add_argument("--archive", nargs=3, type=Path, metavar=("B4", "B5", "A5"),
                        help="also reaggregate the three specified archive files")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run Python without optimization so assertions are active")
    if args.archive:
        for path, expected in zip(args.archive, ARCHIVE_SHA256):
            if sha256(path.read_bytes()).hexdigest() != expected:
                parser.error(f"unexpected archive digest for {path}")

    out = args.out
    out.mkdir()
    run(out, "reference.py", "enumeration.log", out / "direct")
    run(out, "match.py", "match.log", out / "direct")
    run(out, "count_space.py", "count.json")
    run(out, "brute.py", "brute.json")
    run(out, "compare.py", "agreement.txt", out / "count.json", out / "brute.json")
    if args.archive:
        run(out, "archive.py", "archive.json", *args.archive)
    print((out / "match.log").read_text(encoding="utf-8").splitlines()[-1])
    print((out / "agreement.txt").read_text(encoding="ascii"), end="")


if __name__ == "__main__":
    main()
