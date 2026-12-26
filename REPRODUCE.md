# Reproducing the preprint

Use a clean copy of the repository. Work in a separate directory for all
generated files. The PDF, numerical checks and Lean proofs can be reproduced
independently. Only the optional historical comparison needs external data.

The reference environment was Windows 11, TeX Live 2026, CPython 3.13.15
(standard library, assertions enabled) and Lean 4.36.0 with the dependencies
listed in the [Lean instructions](supplement/lean/README.md). The examples
below use PowerShell. Start at the repository root and run the sections in
the same shell. Stop on a nonzero exit code. Use a new output directory each
time.

## 1. Check the files

```powershell
$root = (Get-Location).Path
$work = Join-Path (Split-Path -Parent $root) 'preprint-check'
New-Item -ItemType Directory -Path $work -ErrorAction Stop | Out-Null
python -B -c "from pathlib import Path as P; import hashlib as h; rows=P('SHA256SUMS').read_text(encoding='ascii').splitlines(); bad=[s[66:] for s in rows if h.sha256(P(s[66:]).read_bytes()).hexdigest()!=s[:64]]; print(len(rows),'files, mismatches',bad); raise SystemExit(int(bool(bad)))"
```

Expect 29 files and an empty mismatch list. The [manifest](SHA256SUMS)
covers all distributed files except itself. It uses raw file bytes, including
line endings. Keep LF endings when checking out the files.

## 2. Rebuild the PDF

Use pdfLaTeX and BibTeX with the packages named at the start of
[main.tex](paper/main.tex), including the New PX text and math fonts.

```powershell
$tex = Join-Path $work 'tex'
New-Item -ItemType Directory -Path $tex -ErrorAction Stop | Out-Null
Copy-Item -LiteralPath 'paper/main.tex','paper/refs.bib' -Destination $tex
$env:SOURCE_DATE_EPOCH = '1798243200'
$env:FORCE_SOURCE_DATE = '1'
Push-Location -LiteralPath $tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error main.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error main.tex
Pop-Location
Get-FileHash -Algorithm SHA256 -LiteralPath 'paper/main.pdf',"$tex/main.pdf"
```

The final log should have no unresolved citations or references. The two
hashes agreed in the reference environment. Differences in TeX packages or
font versions can change the bytes. In that case compare the rendered pages
with the [distributed PDF](paper/main.pdf).

## 3. Compare the counts with direct enumeration

```powershell
Push-Location -LiteralPath 'supplement/numeric'
python -B reproduce.py "$work/counts"
Pop-Location
```

The expected totals are 2, 0 and 24,576. The final comparison checks all
131,336 root values. The canonical diagnostic JSON has SHA-256
`c72b84e309ac86b4092cfb63ab3453ef2e5803481366b006dbddfcfb37d1f41f`.
This digest uses sorted keys and compact JSON. It differs from the digest
of the saved file. See the [numerical instructions](supplement/numeric/README.md)
for the indexing convention, example and time limits.

### Optional comparison with published data

Extract the [earlier five-bit archive, version 1.2](https://doi.org/10.5281/zenodo.25018389)
separately. Set `$data` to the absolute path of the extracted directory
containing `independent_S5` and `data`. Leave the certificate compressed.
The driver checks all three file hashes, repeats the small cases and
reaggregates the earlier records for four and five bits.

```powershell
Push-Location -LiteralPath 'supplement/numeric'
python -B reproduce.py "$work/counts-with-archive" --archive "$data/independent_S5/results4.json" "$data/independent_S5/results5.json" "$data/data/certificate_n5.tsv.gz"
Pop-Location
```

The [expected totals and assumptions](supplement/numeric/README.md#optional-reaggregation-of-earlier-data)
apply to the archived records. Their accuracy and completeness are assumed.

## 4. Check the Lean statements

Follow the [dependency and version checks](supplement/lean/README.md).
Set `$lean` to the absolute path of the toolchain executable and
`$packages` to the absolute path of the prepared project's `.lake/packages`.

```powershell
Push-Location -LiteralPath 'supplement/lean'
python -B rebuild.py --lean $lean --packages $packages --out "$work/lean"
Pop-Location
```

Expect a final `PASS` after seven module builds and the type checks in
[CheckC.lean](supplement/lean/CheckC.lean). The 62 axiom reports and four
repeats should agree with the supplied reference outputs. Section 6 of
the paper gives the separate proof of the bit bounds.

Repeat the Python checksum command from Section 1 after the checks.
