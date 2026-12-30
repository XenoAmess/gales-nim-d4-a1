# Computing Sprague–Grundy values in Gale's Nim

[Preprint D4-A1](https://zenodo.org/records/25793442) by Jin Xu, [version DOI](https://doi.org/10.5281/zenodo.25793442).

Use the pinned Lean 4.36.0 and Mathlib commit in this directory. Run
`lake exe cache get` and `lake build` here for the proofs. Solution imports
the proof sources and requests the axiom sets of the 116 targets in targets.tsv.
Challenge is an independent statement file. Its placeholder proofs are confined
to that file. No proof source imports Challenge.

The two rank bounds are compared under different hypotheses. The paired
case uses Paired. The general case uses Triangle with bounded side sets.
Both explicit_wave certificates include the full trajectory via wave and menu.
The proof of cutoff_gap concerns integer rounding only. Timing records and
C++ code are outside the mathematical comparison.

The paper's cutoff B is named Star in the code. The comparison
also covers its one-layer refinement, the exact sample counts, the reduction
to root costs and the limit implication. The limiting question remains open.

The author used AI assistance for proof development, drafting and checking.

## Numbering in the proof sources

The five comments below cite Jin Xu's [A025 preprint](https://doi.org/10.5281/zenodo.25568313)
([6] in D4). File names are relative to math/. Use [targets.tsv](targets.tsv)
for the D4 statement list.

| File and comment line | A025 | Relation to D4 |
| --- | --- | --- |
| GalesNimDamArea.lean, 30 | Corollary 15, p. 27 | The proof named remove_depth uses the earlier cutoff B (Tight). D4 Corollary 5 uses the cutoff called B* in A025, Eq. (1), p. 29. See remove_depth_star in the same file. |
| GalesNimDamAreaLimits.lean, 29 | Theorem 17, p. 31 | The staircase term in the upper bound occurs in D4 Theorem 8. |
| GalesNimDamAreaMin.lean, 88 | Eq. (3), p. 38 | The old inequalities follow from the exact formula in D4 Theorem 7. |
| GalesNimDamLabelled.lean, 27 | Theorem 16, p. 27 | D4 Theorem 6 uses the descending shape [6,3] and includes the empty path. |
| GalesNimDamSharp.lean, 63 | Theorem 16, p. 27 | The proof uses [3,6]. The permutation in sharp_labelled_onset in GalesNimDamLabelled.lean gives the order used in D4 Theorem 6. |

The distinction between Tight and Star also applies to the two choices
in GalesNimArticleOverlay.lean.

## Source of the archived examples

In data/DAM-A025-mathematics.zip the references to Askgaard in
math/SymmetricMexAskgaardExample.lean, math/SymmetricMexAskgaardAsymmetric.lean
and math/GalesNimDamLandauWidths.lean refer to Jens Askgaard,
“On the Additive Period Length of the Sprague-Grundy Function of Certain Nim-like Games,”
*Integers* **21** (2021), #G3.
See the [journal PDF](https://math.colgate.edu/~integers/vg3/vg3.pdf)
or the [archived journal copy](https://doi.org/10.5281/zenodo.10842693).

Example 1 (pp. 2–3) uses an empty seed and constant interval exclusions.
For bounds (−2, 2) the displacement pattern is 2, 2, −2, −2 and the
least positive additive period is 4. The cycle lengths in Theorem 4
as printed (p. 28) would sum to 3, with at most two cycles.
Their least common multiple is at most 3. For bounds (−n, 1) with
positive integer n, the example has period n+1 while the printed
constraint allows only one cycle of length n. The archived proofs
use these cases as counterexamples to the printed bound. The D4
results use no such bound.
