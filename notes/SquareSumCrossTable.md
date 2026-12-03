# Row and column sums of squares, and the within-packet gap

Status tags: **PROVEN** (Lean, pinned axioms), **DERIVED** (hand derivation, not formalized), **PRIOR** (already in this project).

Two routes from the normalized doubly stochastic matrix were examined and both stop. An upper bound for the minimum nonzero within-packet trace half-gap is equivalent to a height bound, so it is not an intermediate statement. The second-moment identity for rows and columns is the rectangle identity in another form. No mechanism bounding primitive heights was found. [Lean](../lean/SquareSumCrossTable.lean) · [Pinned audit](../evidence/SquareSumCrossTable.kernel.log)

Notation: `A = (a_rs)` is the semi-magic matrix of cube values with line sum `S`, written in additive coordinates as in the Lean file, and `Z` is the largest root.

## The within-packet half-gap

For rows `i, k` and columns `j, l` the half-gap is `G = a_ij·a_kj − a_il·a_kl`. For a grid of cubes it is `U³ − V³` with `U`, `V` products of two roots.

- **PROVEN.** The four entries of a 2×2 block sum to `S` plus the complementary cell (`block_sum`). For naturals `V < U`, `3U² + 1 ≤ (U³ − V³) + 3U` (`cube_gap_lower`).
- **DERIVED.** One of the four block entries is at least `(S + 1)/4`, so the larger of the two pair products has `U³ ≥ (S + 1)/4`. With `S > Z³` a nonzero half-gap exceeds `3U² − 3U`, where `U > 0.63·Z`. The authoritative form of this lower bound is in the parent note on linked traces.
- **DERIVED.** Hence a bound `G ≤ F(Z)` on the minimum nonzero half-gap, with `F(Z)` eventually below `3(0.63Z)² − 3(0.63Z)`, holds for a family of grids exactly when their heights are bounded. An absolute bound is the same statement with a constant. A divisibility `G ∣ X` with `X ≠ 0` gives `|X| ≥ |G|`, so it cannot supply the bound either.
- **PROVEN.** Equality of the line sums gives linear relations among the eighteen half-gaps, for example `G(0,1) + G(0,2) = (S − w − x)·(w − x)` for the first two entries `w, x` of row 0 (`linked_vertical_gaps`). The vertical and diagonal pairings of a block satisfy `(wy − xz)² − (wz − xy)² = (w² − x²)(y² − z²)` (`pairing_squares`). Neither is multiplicative in the half-gaps.
- **DERIVED.** With `r` the third row and `m` the third column, `G = a_rm·(a_rl − a_rj) − (Y_rj − Y_rl)`, where `Y` is the table of gap products below. So a half-gap is a cube times a difference of two cubes on one line, minus a difference of two gap products.

This does not show that such an upper bound fails for rational grids. It shows that proving it is the same task as bounding the height.

## The cross table of second moments

Let `rowSq r` and `colSq m` be the sums of squares of the rows and columns of `A`. For cubes these are sums of sixth powers of roots.

**PROVEN.** For every 3×3 semi-magic square over a commutative ring:

```
Σ rowSq = Σ colSq                                        (sum_eq)
e₂(rowSq) = e₂(colSq)                                    (second_eq)
∏(T − rowSq r) − ∏(T − colSq m) = −8·Δ                   (cubic_shift)
every line product of colSq m − rowSq r is −8·Δ          (row_products, column_products)
colSq m − rowSq r = 2·(P-gap)·(Q-gap)                    (cross_entry_gaps)
```

Here `Δ` is the product of the six axial gaps. Over the integers each cross entry divides `8Δ` (`cross_entry_dvd`). The off-diagonal entry of `AAᵀ` for two rows is `(S² − σ)/2` plus the `rowSq` of the third row, with `σ = Σ a²` (`gram_entry`), so the packet trace sums satisfy the same relations. `example_values` checks `P = (5, 7, 12)`, `Q = (0, 1, 3)`, where the common line product is `−3360`.

**PRIOR.** The last line shows that this is not new. The two arm pairs of a cell have the same sum, so `colSq m − rowSq r` is twice the difference of the two arm products, and that difference is the cofactor of the additive table, a product of one gap from each axis. This is the opposite-product identity of [control_opposite_product.md](control_opposite_product.md). The cross table is twice a rank-one matrix. The second-moment form adds only the statement that a column sum of sixth powers minus a row sum of sixth powers through a cell equals twice the product of the two opposite gaps.

The identities hold for every integer semi-magic square. They carry no information about cubes and bound no height.

## Eisenstein reading

**DERIVED.** Put `α = P₀ + P₁ω + P₂ω²` and `β = Q₀ + Q₁ω + Q₂ω²`. The matrix `A` is determined by `(S, α, β)`, its singular values are `S` and `√N(α) ± √N(β)`, and `Σ a² = S² + Σ (six gaps)²`. The matrices `AAᵀ` and `AᵀA` correspond to `2αβ` and `2ᾱβ`, which have equal norm. This is the source of the equal second symmetric functions. The constant `8Δ` comes from `Im(α³)·Im(β³) = (27/4)·V(P)·V(Q)`.
