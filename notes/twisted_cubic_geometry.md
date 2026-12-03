# Twisted cubics: what is kernel-checked

This note records the original Lean audit of [twisted_cubic_reduction.md](twisted_cubic_reduction.md). The [Current elementary reduction](twisted_cubic_elementary.md) replaces the base-point calculation and the intersection-theory route to strip squarefreeness.

- [TwistedCubicGeometry.lean](../lean/TwistedCubicGeometry.lean) proves its Lemma 1 and the common-zero and base-point statements that need no computer algebra.
- [TwistedCubicGeometryBlocks.lean](../lean/TwistedCubicGeometryBlocks.lean) kernel-checks the enumeration of base-point configurations.

Lean 4.33.1 checks both with standard axioms only. [Kernel output](../evidence/twisted_cubic_geometry_lean.log)

**The full theorem is not proved.** Its remaining steps are listed under "Missing implications".

## Setting (`TwGrid f t₀`)

`f i j ∈ ℝ[X]` are the nine root coordinates in an affine chart of the real parameter line. The hypotheses are:

- **Rectangles.** For all rows `i, k` and columns `j, l`, `f i j³ + f k l³ = f i l³ + f k j³` as polynomials (additive grid layout).
- **Point.** At the parameter `t₀`, the nine values are positive and pairwise distinct.
- **Span.** The nine forms are not all proportional, which follows from spanning the binary cubics.

The general lemmas assume no degree bound. Some lemmas also assume degree at most 3. A point at `∞` is moved to a finite parameter by a real change of chart.

## Proved, unconditional

| Note's wording | Lean |
| --- | --- |
| Three independent forms have independent cubes | `cube_rel`: if `αu³ + βv³ + γw³ = 0` with all six nonzero, then `v, w ∈ ℝu`. It uses Mathlib's `Polynomial.flt_catalan` after removing `gcd(u, v)`. |
| A rectangle of rank ≤ 2 is excluded | `binary_indep` (the four cubic monomials in two independent `g, h` are independent), then `TwGrid.no_rank_two` through `line_classification` |
| Rank-one propagation contradicts `dim V = 4` | `TwGrid.no_rank_one` |
| A proportional pair in a rectangle is impossible; the nine forms are pairwise nonproportional | `TwGrid.nonproportional` |
| `x_{ij} = x_{il}` holds exactly when `b_j = b_l`, and then in every row | `TwGrid.col_zero_iff`, `TwGrid.row_zero_iff` |
| A base point is real and unique | `TwGrid.base_point_real` (no common nonreal root), `TwGrid.base_point_unique` (no two common real roots), `TwGrid.base_point_unique_infty` (`∞` together with a real root), all for degree ≤ 3 |
| Cube differences: `f_{mj} - f_{ml} ∈ ⟨ℓ_z³⟩` | `TwGrid.cube_diff`, `TwGrid.cube_diff_eq` |
| No block is `3 × 3` | `no_common_zero`, `no_common_zero_infty`. If `1`, respectively `X³`, lies in the span, the nine forms have no common zero. |
| Positivity claims for the six positive-dimensional components of Proposition 3 | `prop3_quadric`, `prop3_generator` |

## Proved, conditional or finite

- **`TwGrid.pair_count`.** If two rectangles in a pair of rows have base points, so does the third. It assumes `hline`: in a rectangle with no common real zero, the two equal-row differences share at most one real zero. This is the note's intersection number 1 with the real line `a = d, b = c`, which is **not proved**. The lemma covers the "0, 1 or 3" step.
- **`admissible_iff` and `orbit_reps`.** These are a finite check over all `2¹⁵` sets of blocks. It finds exactly 41 admissible configurations, which are the images of 5 representatives under row and column permutations and transposition. These are the note's five configurations. The admissibility conditions are:
  - rectangles of distinct blocks are disjoint (from `base_point_unique`);
  - each cell lies in at most three blocks (a cubic has at most three roots);
  - each pair of rows or columns carries 1 or 3 base-point rectangles. This needs Corollary 5 and `hline`, neither of which is proved.

## Missing implications

1. **Parametrization.** A real twisted cubic is `ℙ¹_ℝ`, its nine coordinates are binary cubics spanning `V`, and `P` is a real parameter. This is standard and not stated in Lean.
2. **Intersection theory on the Fermat surface.**
   - Ordinary rank-3 rectangles are tangent sections.
   - Twisted cubic classes come from sixes: there are 72, two of them real (`twisted_cubic_lines.py`; my re-run gives output identical to its log).
   - Intersection numbers equal gcd degrees of pulled-back forms.
   - From these come the gcd bound 1 and the matrix `N` (entries ≤ 2, row sums 3).

   Mathlib has no intersection theory on surfaces. Everything after this step depends on it.
3. **Lemma 2.** It is elementary given step 2, but not formalized.
4. **Proposition 3.** Partly kernel-checked; see [twisted_cubic_prop3.md](twisted_cubic_prop3.md). These parts are proved:
   - the exact row reduction;
   - patterns `120` and `201`;
   - the vertical case of every pattern;
   - for 21 patterns, a reduction to one remaining system `Rest_<pat>`.

   The remaining system for those 21 patterns is open. So are patterns `131`, `223`, `300` and `333`, including the completeness of the `131` classification.
5. **Proposition 4.** Now kernel-checked for the pattern-131 grid, for all four sign choices, together with its third-column step; see [twisted_cubic_prop4.md](twisted_cubic_prop4.md). It still depends on Proposition 3 to reach an arbitrary grid.
6. **Base points.** The Singular computation of minimal associated primes for the five configurations is not checked. Only the enumeration that produces the configurations is.

## Premise tests

I found no counterexample to any intermediate claim.

- Every claim of Lemma 1 and of the common-zero and base-point paragraphs holds, in the stronger form above (any degree, any real chart).
- The block enumeration agrees exactly, in Python and in the kernel.
- The discriminant identity of Proposition 3 holds: the second generator has discriminant `-3y₃²(y₃ ∓ 1)²` in `y₂`. `prop3_generator` proves positivity for `y₂, y₃ > 0` in both sign choices.

## Status

The twisted-cubic exclusion remains computer-assisted. Its Lemma 1, its common-zero layer and Proposition 4 are now proved in Lean. The open implications are the intersection-theory input (step 2) and the two Singular computations (steps 4 and 6). The original existence problem remains open.
