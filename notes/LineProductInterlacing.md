# Order classification for two triples with equal sum and product

Status: **PROVEN** in Lean with pinned axioms. [Lean](../lean/LineProductInterlacing.lean) · [Pinned audit](../evidence/LineProductInterlacing.kernel.log)

This is the abstract real statement behind the ordering of the six line products. It adds no new restriction on physical grids. The physical order and the coefficient are prior results, cited below.

## Statement

Let `R₁ ≤ R₂ ≤ R₃` and `K₁ ≤ K₂ ≤ K₃` be positive reals with equal sums and equal products. Put `c = e₂(R) − e₂(K)`.

```
∏(T − Rᵢ) − ∏(T − Kⱼ) = c·T                              (cubic_difference)
c = 0  ⇒  the two cubics coincide                          (same_roots_of_tie)
c > 0  ⇒  R₁ < K₁ ≤ K₂ < R₂ ≤ R₃ < K₃                      (interlace)
same cubic,  or  R K K R R K,  or  K R R K K R             (order_classification)
```

Ties inside one triple are allowed. Ties between the triples occur only when the multisets agree.

*Proof.* The cubics share their `T²` and constant coefficients, so they differ by `c·T`. For `c > 0` the cubic of `R` equals `c·K₁ > 0` at `K₁`, which gives `R₁ < K₁`. The cubic of `K` equals `−c·R₃ < 0` at `R₃`, which gives `R₃ < K₃`. If `R₂ ≤ K₂` as well, every `Kⱼ` is at least its partner with two strict inequalities, and the sums differ. ∎

`interlace_core` isolates the sign argument. It uses only the two evaluations at `K₁` and `R₃` and the equal sums. An earlier version carried a third evaluation at `R₂`, which was not needed. Positivity is used only for the triple whose least root is the larger one, so `interlace` assumes `K₁ > 0` and nothing about the sign of `R₁`.

## Relation to the grid

In a 3×3 square with equal row and column sums, the three row products and the three column products have equal sums and equal products. For nine pairwise distinct positive entries `c ≠ 0`, so exactly the two interlaced orders occur.

Prior art in this project, which already contains the physical content:

- `comparisons` in [WholeSquareCyclicGrowth.lean](../lean/WholeSquareCyclicGrowth.lean) gives `a < {x, y} < {b, c} < z` on sorted grids.
- `physical_order`, `physical_data`, `mixed_row` and `mixed_product` in [WholeSquareScoreFermatDefects.lean](../lean/WholeSquareScoreFermatDefects.lean), and [WholeSquareOrdinaryResultantBudget.md](WholeSquareOrdinaryResultantBudget.md), give the two cubics and the coefficient `±Δ`, the product of the six gaps.
- The physical difference and its factorization are recorded in `WholeSquareLineProductGaps`.

The present file is distinct only in generality. It needs no grid, no integrality and no ordering of the entries.

## Scope

This note makes no statement about uniqueness of columns. The companion note [ThueSiegelGate.md](ThueSiegelGate.md) closes the Thue–Siegel criteria only at the common integer scale. After independent primitive reduction of the two column pairs those criteria can hold when the larger column's pair has a common factor of at least 17, and that range is open.

## Remark on Hadamard powers

Write `F(r) = Σᵢ Rᵢʳ − Σⱼ Kⱼʳ`. It vanishes to order two at `r = 0` and to order one at `r = 1`. The interlaced order has three sign changes, so by Laguerre's rule for exponential sums these are all the real zeros. Hence `F(r)` has the sign of `1 − r` for every real `r ≠ 0, 1`, up to the orientation of the two triples. With cube line products this fixes the sign of `det(x_{ij}^n)` in the additive reading for every integer `n ≠ 0, 3`. The case `n = 1` is the root determinant already used in the project. This remark is not formalized.
