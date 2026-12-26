# Checking the counting theorem in Lean

## Prepare the libraries

Use Python 3.10 or newer (standard library) and the
[Lean 4.36.0 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
Keep the Lake project for dependencies separate from this repository.

1. Use a project with toolchain `leanprover/lean4:v4.36.0`. To prepare a new
   one, create a Lake project with the math template under that toolchain.
   Pin the `mathlib` requirement in its Lake configuration to
   [this Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
   and resolve the dependencies with Lake. Fetch the matching Mathlib build
   cache or build the libraries locally before running the checker.
2. Check the executable's version and the project's `lake-manifest.json`.
   The `mathlib` revision must be `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
   (v4.36.0). Compare the other package revisions with the
   [pinned upstream manifest](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json).
   For Git checkouts, compare each package's HEAD with its recorded revision.
3. Locate `.lake/packages` in that project. The compiled modules belong in
   `<package>/.lake/build/lib/lean` under that directory. In particular,
   check for the `mathlib/.lake/build/lib/lean/Mathlib` directory.

The checker verifies the Lean version and reads the prebuilt libraries
offline. It does not invoke Lake or establish the provenance of those builds.

## Rebuild the proofs

From this directory, replace the two input paths and choose a new output
directory under an existing parent.

```sh
python -B rebuild.py --lean /path/to/lean/bin/lean --packages /path/to/project/.lake/packages --out ../../../preprint-check/lean
```

Point to the toolchain binary (`lean.exe` on Windows) so that the selected
version is independent of the working directory. The script builds
`Outer`, `InnerCore`, `Connect`,
`Size`, `Bound`, `CostLink` and `Coeff` in order, then checks `CheckC.lean`
against the new objects. It uses `-j1 -M6144` and a total timeout of 880 seconds.
The output directory contains the objects, transcripts and `build.json`.

On success the final line begins with `PASS` and the exit status is 0.
The script compares the 62 axiom
reports in [lean-results.txt](lean-results.txt) and the type of `order_min`
and four repeated reports in [checkc-output.txt](checkc-output.txt).
The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

In [CostLink.lean](CostLink.lean), `count_and_work` proves the counting
identity and the bounds on calls and products for the same recursion.
`run_value` connects its value to the count used in [Coeff.lean](Coeff.lean)
for coefficient recovery. [CheckC.lean](CheckC.lean) collects the statements
as type checks. The bit complexity analysis and Python implementation lie
outside these proofs.

## Where to find each proof

| Source | Topic in the paper |
|---|---|
| `Outer.lean`, `InnerCore.lean`, `Connect.lean` | Sections 1–3, in particular the map count and the root identity (7) |
| `Size.lean` | Shared variables and assignments in (5)–(6) |
| `Bound.lean` | Lemma 3, inequality (8) with the denominator cleared |
| `CostLink.lean` | Theorem 1, the value and both counts for a single recursion, summed over all roots |
| `Coeff.lean` | Sections 2 and 5, especially (10) and the exact quotient |
| `CheckC.lean` | Local checks of the definitions, signed identity, expansion bounds and coefficient formulas |

All statements in `CheckC.lean` are self-contained given the seven modules
and their imports. `Q0011` is a Lean namespace. Indices in Lean start at
zero. The paper numbers the rows and axes from one.
