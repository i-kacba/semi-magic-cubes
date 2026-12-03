# Plane cubics through a positive distinct grid

[PlaneCubic.lean](../lean/PlaneCubic.lean) proves `no_plane_cubic`: no plane cubic curve and no plane lies in the cube variety through a point with positive, pairwise distinct root coordinates. It covers every cubic, reducible or not, and needs no irreducibility. Lean 4.33.1 checks it with standard axioms only. [PlaneCubicLabels.lean](../lean/PlaneCubicLabels.lean) holds the finite label check it uses. [Kernel output](../evidence/plane_cubic_lean.log)

## Hypotheses

The coordinates are those of [conic_projective.md](conic_projective.md).

- **Embedding.** The plane is `ℝ³`, and `y i j` are the nine root coordinates restricted to it, written as linear forms in square layout. Three of them have nonzero determinant (`hemb`).
- **Polynomial containment.** There is a function `F` on `ℝ³` such that, for every row `i` and column `j`, `Σₖ y_{ik}(X)³ − Σₖ y_{kj}(X)³ = c_{ij} F(X)` on `ℝ³` (`hdiv`). For a cubic form `F`, this says that the scheme `F = 0` lies in the cube variety, because a cubic in the ideal `(F)` is a scalar multiple of `F`. The case where all `c_{ij}` are zero is the plane itself.
- **Point.** `P` is semi-magic, and its nine root values are positive and pairwise distinct. `no_plane_cubic_of_mem` assumes `F P = 0` instead of semi-magic.

## Check of the original argument

The argument in [plane_cubic_exclusion.md](plane_cubic_exclusion.md) holds; I found no counterexample to any intermediate claim. I checked each step:

- The zero-rectangle criterion.
- The extension to a nonzero rectangle with a proportional pair.
- The classification by mixed derivatives.
- The combinatorics of `U`-cells.
- The ending with the additive grids `M` and `N`.
- The bound of rank 7 from a line of maximal collinearity.
- The final step modulo `Sym³ W₀`.

Two points about its scope:

- Irreducibility of `F` is used only in the proportional case, to exclude `F` being a cubic in two linear forms. The distinct case uses only that the rectangle cubics span at most one dimension.
- The section "Consequence for plane curves" reduces reducible cubics to their line and conic components. The formal theorem does not need that reduction: it treats every cubic `F`, including line-and-conic and three-line cubics, and the plane itself.

## Proof in Lean

The formal proof takes a shorter route than the note.

- **Normal form.** Change to the grid layout of `AdditiveGrid.lean` (`toGrid`, `Bg_comb`). Normalize every form to take the value `1` at `P`. The weights `z = p³` are then positive, distinct and additive (`Data`).
- **Rank condition.** Polarizing gives `rk_of`: for rectangles `d, d'` and products `g, g'` of three linear forms on the dual plane, `T_d(g) T_{d'}(g') = T_d(g') T_{d'}(g)`.
- **Pair test (`Data.pt`).** Suppose a rectangle has forms that are not all proportional. Then `T ≢ 0` on it (`Data.nz`). If in addition a product `u·v` of two linear forms vanishes at its four forms, then `u·v` vanishes at all nine forms.
- **Equality pattern.** Either every rectangle has four equal or four pairwise distinct forms (`allEq_or_distinct`), or some rectangle is non-uniform and has a repeated form.
  - **Repeated form (`Data.caseI`).** If the block's forms are collinear, the pair test with the line squared puts all nine forms on one line, which contradicts the embedding. Otherwise every form is one of the three block forms (`lines_meet`).
  - **Three classes (`Data.e3`, `e3comb`).** The signed class weights in rectangles have rank one. So every rectangle is uniform or shows all three classes. The two classes with sign opposite to the third are closed under rectangle completion, because they are zero sets of nonnegative additive arrays. The finite check `labels_contra` excludes this over all `3⁹` labellings.
  - **Nine distinct forms (`Data.distinct`).** The pair test with the three pairings of the block puts three block forms on a line (`some_triple`). Either all four block forms lie on that line, or eight forms lie on it and one does not (`outside_on_line`, `Data.tri_case`). Both cases contradict the pair test (`Data.eight`) or the embedding.

## Status

There is no open input inside the plane. [plane_equation.md](plane_equation.md) derives these hypotheses from an actual plane of `ℝ⁹` and a homogeneous equation whose ideal contains the restricted cubics. In degree `≥ 4` the restricted cubics vanish, which is the case `F = 0` here. It also covers degrees two and one. The original existence problem remains open. These results exclude only plane curves. Curves spanning a `P³` or more, and isolated solutions, are not covered.
