# Exact Enumeration of Nondegenerate Boolean Permutations via Recursive Conditioning

**Keita Yamamoto** · Preprint v1.0.1 · Revised 26 December 2026 · **Not peer reviewed**

[Read the PDF](paper/main.pdf) · [Version DOI 10.5281/zenodo.25656699](https://doi.org/10.5281/zenodo.25656699) · [LaTeX source](paper/main.tex) · [Bibliography](paper/refs.bib) · [Reproduce the checks](REPRODUCE.md)

## In plain words

Imagine a table that pairs every possible input of $n$ bits with a different
output of $n$ bits. Pick any input bit and any output bit. Can you find an
input where flipping just that input bit changes the chosen output bit?
We count the tables for which the answer is yes for **every pair**.
Different pairs can have different witnesses. Bit positions are labelled.

For three bits, 24,576 of the 40,320 permutations pass the test. How can we
count them for general $n$ without testing every permutation?

## Results

[O’Connor’s 1991 formula](https://link.springer.com/chapter/10.1007/3-540-46416-6_31)
expresses the answer in terms of coefficients that count jointly balanced
tuples of output rows, each of which ignores at least one input bit. The
[earlier five-bit study](https://doi.org/10.5281/zenodo.25018389) already
recovered all those coefficients for five bits. Section 6 of that study
also gives a polynomial-time method in $N=2^n$ for the two-row coefficient.

For any positive $n$, one pass over all prescribed missing dependencies
and all sets of forbidden outputs recovers **all coefficients**.
Fix one such pair of sets and split the input table in two.
Some entries in the component truth tables are read by both halves. Choose
their values once, count the two halves independently given those values,
then sum the products. Section 3 shows how choosing the shared entries twice
would turn a count of two into four.

At each step, split along an axis with the fewest shared undetermined bits.
With $N=2^n$ input words, Lemma 3 bounds the total along each path by $N-1$.
Over all roots, Theorem 1 bounds the calls by $H=(2N-1)2^{n^2+2N-1}$ and
the products by $H/2$. For $P=(n+1)N+n^2+4$, the sequential bit analysis
gives $O(HP^4)$ time and $O(nP)$ working bits in the same depth-first run.
The time bound
$2^{(2+o(1))N}$ retains the factor $2^{n^2}$.

The paper makes no claim of priority, optimality or practical performance
at larger sizes. Section 7 discusses the earlier methods and identifies a
technical report cited by O’Connor that we have not seen.

## Verification

| Evidence | Scope |
| --- | --- |
| [Lean 4.36.0 proofs](supplement/lean/README.md) | Counting identity, call and product bounds for the same recursion, and exact recovery of all coefficients. |
| [Proof in Section 6](paper/main.pdf#page=5) | Sequential bit time and working space. This analysis is outside the formalization. |
| [Python checks](supplement/numeric/README.md) | Direct enumeration for one through three bits agrees on the three totals, nine coefficients, 530 prescribed permutation counts and all 131,336 root values. The 2,568 saved diagnostic values are included in that total. |
| Optional historical check | Reaggregation for four and five bits assumes the earlier records and their coverage. The new recursion was run only for one through three bits. |

Lean does not verify the Python programs or their numerical results.
The checks imply no recognition by the contest organizers.

## AI use

AI agents devised the argument and complexity analysis, wrote the manuscript,
programs and formal proofs, and ran the numerical and formal checks. Separate
AI sessions reviewed the mathematics and evidence internally. The author
reviewed and approved Sections 1–3 of the second Japanese statement, covering
the counting identity, the expansion bounds and coefficient recovery.
That review excluded the bit analysis and did not check each proof or
calculation step by step. The preprint has had no external peer review.

## Files and citation

[Reproduction instructions](REPRODUCE.md) cover the PDF, programs, proofs
and [SHA-256 checksums](SHA256SUMS). The [license](LICENSE) grants
CC BY 4.0 for the paper and documentation and MIT for the code.

Keita Yamamoto (2026). *Exact Enumeration of Nondegenerate Boolean Permutations via Recursive Conditioning*. Preprint v1.0.1, revised 26 December 2026.
Zenodo. [https://doi.org/10.5281/zenodo.25656699](https://doi.org/10.5281/zenodo.25656699)

[GitHub release v1.0.1](https://github.com/family36/nondegenerate-boolean-permutations/releases/tag/v1.0.1) · [Release PDF](https://github.com/family36/nondegenerate-boolean-permutations/releases/download/v1.0.1/main.pdf) · [GitHub repository](https://github.com/family36/nondegenerate-boolean-permutations) · [Machine-readable citation](CITATION.cff)

The [first version, v1.0.0](https://github.com/family36/nondegenerate-boolean-permutations/commit/204707105196cdf8499ad2bdbda47040a544ef54),
was posted on 26 December 2026. This revision clarifies the sequential
bit costs, the scope of the Lean proofs, the earlier counting methods and
the numerical comparisons. The results and verification code are unchanged.
