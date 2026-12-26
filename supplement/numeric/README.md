# Numerical checks for Boolean permutations

Use Python 3.10 or later with assertions enabled (standard library only, tested
with CPython 3.13.15). Create a sibling of the repository named
`preprint-check` as in [the reproduction guide](../../REPRODUCE.md).
From this directory, use a fresh output name for each run.

```sh
python -B reproduce.py ../../../preprint-check/counts
```

This requires no input files. The scripts run sequentially. A mismatch, a
timeout or an incomplete comparison causes a nonzero exit. The final lines give
the comparison totals and the SHA-256 digest of the canonical diagnostic JSON.
The driver allows 900 seconds per child process. The direct enumerator
checks elapsed time against 270 seconds. The full comparison uses a
155-second checkpoint and a 165-second budget estimate. A diagnostic
pass skipped for time causes the final completeness check to fail.

| n | Maps enumerated | S(n) | C in increasing order of k | ν values | All (E,B) | Saved in Z |
|---:|---:|---:|---|---:|---:|---:|
| 1 | 4 | 2 | 1, 0 | 2 | 8 | 8 |
| 2 | 256 | 0 | 1, 4, 8 | 16 | 256 | 256 |
| 3 | 16,777,216 | 24,576 | 1, 12, 120, 768 | 512 | 131,072 | 2,304 |

`reference.py` enumerates all maps and groups them by their invariant
output–input pairs and image. It also tests ordered output rows for joint
balance and degeneracy. `match.py` compares these direct counts in `direct/`
with the recursion in `count_space.py`. In `match.log`, expect `S=3`, `C=9`,
`E=530`, `EB=131336` and `recorded_EB=2568`.

Read `count.json` as `data` and select the dimension with `entry = data[str(n)]`.
Then `entry["P"][E]` is ν(E) and `entry["Z"][str(E)][B]` counts maps satisfying
E and avoiding B for the saved E masks. Bit `i*n+j` of E requires output i to ignore input j.
Bit y of B forbids output y. Indices start at zero. The 2,568 saved Z values
are a subset of the 131,336 checked. At n = 3 the saved E masks are
0, 1, 3, 9, 73, 84, 98, 273 and 511. `compare.py` checks the diagnostic
output against a second enumeration in `brute.py` and writes `agreement.txt`.

For the example in Section 3, open `direct/n3.json` and read its `maps` array.
The entry `maps[283][126] = 2` counts the two constant maps. The mask 283
is absent from the saved subset in `Z`. The direct files include every mask.

## Optional reaggregation of earlier data

For the four- and five-bit checks, supply the three files from the earlier
[*Super dependent S-boxes*, version 1.2](https://doi.org/10.5281/zenodo.25018389)
data archive in the order below, replacing `DATA`
with its extracted root. The files are external to this supplement.

```sh
python -B reproduce.py ../../../preprint-check/counts-with-archive --archive DATA/independent_S5/results4.json DATA/independent_S5/results5.json DATA/data/certificate_n5.tsv.gz
```

The driver verifies the raw bytes of the three extracted files against
their SHA-256 hashes before running the checks. Preserve line endings and
leave the certificate compressed.
`archive.py` reweights existing class counts and aggregates the five-bit
certificate. Expect S(4) = 19344102217728 and S(5) =
262991443122826122033804556173127680 in `archive.json`, with both five-bit
aggregates agreeing on all coefficients. Class weights and signs are recomputed
for all 149 and 3,237 records respectively. The stored fields are available
for comparison in 149 and 3,001 records respectively. The prefix certificate
contributes the weighted sums for k = 2 through 5. The empty tuple gives
k = 0, and single-row inclusion–exclusion supplies k = 1. This step assumes
the archived counts and coverage. The recursion runs only for n = 1, 2, 3.
