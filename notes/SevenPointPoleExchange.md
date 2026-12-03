# Pole exchange on the seven marks, and what a descent on root grids would need

Status tags: **PROVEN** (Lean, pinned axioms), **LITERATURE** (checked against the cited text unless stated), **DERIVED** (hand derivation, not formalized), **PRIOR** (already in this project), **OPEN**.

No descent on primitive root grids was found. A single-valued exchange is excluded by prior theorems of this project. The one finite family of base symmetries beyond the known 72 is the relabelling of seven marks on a line. It gives 69 further tables on the same marks, and none of them is a cube table, by Fermat's theorem for exponent three. A multivalued descent needs uniform control of the cube class of a branch form at every grid. That is the twist problem this project already lists as open. [Lean](../lean/SevenPointPoleExchange.lean) · [Pinned audit](../evidence/SevenPointPoleExchange.kernel.log)

Notation: `T_ij = A_i + B_j = x_ij³` is the additive table of a grid, `V ⊂ P⁸` the root fourfold, `Λ = P⁴` the space of additive tables up to scale, and the chamber is the set of grids with nine distinct positive cells.

## Prior results used

- **PRIOR.** Every dominant rational self-map of `V` over `ℚ` is one of the 72 row and column permutations with optional transpose, and it preserves the primitive root height exactly. [WholeSquareCanonicalRigidity.md](WholeSquareCanonicalRigidity.md)
- **PRIOR.** `π₁(V_sm) = 1`, so every connected cover of `V` that is étale in codimension one is trivial. [WholeSquareProjectiveUniform.md](WholeSquareProjectiveUniform.md)
- **PRIOR.** The three rows are rational points of one genus-ten two-gap curve. A rational map from three copies of that curve to it is constant or a projection, its rational automorphism group is trivial, and a rational isomorphism between two physical two-gap curves is affine on the branch line. [WholeSquareBandAffineLifts.md](WholeSquareBandAffineLifts.md)
- **PRIOR.** The six residual points of the plane through three rows are generically conjugate, with monodromy `S₆`. [WholeSquareCollisionProjection.md](WholeSquareCollisionProjection.md)
- **PRIOR.** The pole is a seventh mark next to the six marks of the ball quotient. [WholeSquareBallIntegrality.md](WholeSquareBallIntegrality.md)

**DERIVED.** A Vieta-style exchange, meaning a residuation whose residual is one point, is a birational involution of `V`. By the first item it is one of the 72 maps, so it lowers no height. Exchanging one row for another rational point of the same two-gap curve by a rational formula is excluded by the third item.

## Seven marks and seventy structures

**DERIVED.** Put the row marks `A₀, A₁, A₂`, the column marks `−B₀, −B₁, −B₂` and the pole `∞` on a projective line. The nine cells are the differences of a row mark and a column mark. The six gaps are the differences of two marks on one side. Tables up to scale are six marks up to affine maps, so `Λ` minus the nine cell hyperplanes and the six gap hyperplanes is `M₀,₇`.

A structure is a choice of pole among the seven marks and a split of the other six into two triples. Its table is formed in a coordinate with the chosen pole at infinity, and is defined up to scale. There are `7 · 10 = 70` structures, and the stabilizer of one in `S₇` is the known group of order 72. The group `S₇` acts on `Λ` by birational maps that are monomial in the nine cells and six gaps.

**LITERATURE.** Bruno and Mella, Theorem 3: for `n ≥ 5` the automorphism group of the compactified moduli space of `n`-pointed rational curves is `Sₙ`. Their introduction also records Kapranov's model as an iterated blow-up of `P^{n−3}` at `n − 1` points, with forgetful maps given by linear projections up to standard Cremona transformations.

**DERIVED.** An automorphism of the open space `M₀,₇` extends to the compactification, because the compactification is the log canonical model of the open space. So the 5040 relabellings are all the birational self-maps of `Λ` that are regular and invertible away from the cells and gaps. The ampleness of the log canonical class used here is quoted from memory. The results below do not depend on this completeness statement.

## The exchange of the pole with a column

Fix a column `m` and let `g_j`, `g_l` be the gaps from column `m` to the other two columns. The exchange of the pole with the mark of column `m` is, on each row,

```
T'_im = g_j·g_l / T_im,    T'_ij = g_l·T_ij / T_im,    T'_il = g_j·T_il / T_im.
```

**PROVEN**, over any field, for a row `(t, t + g, t + k)` with `t ≠ 0`:

```
the new row has gaps k and g from the pole column          (exch_gaps)
the exchange is an involution                              (exch_involutive)
each new cell times t is a product of cells and gaps       (exch_monomial)
if g = a³ and k = b³, a cube row goes to a cube row        (exch_roots)
```

The new gaps do not depend on the row, so the new table is additive. The two gaps trade places.

**DERIVED.** In roots, a row `(x, y, z)` is the point `[x : y : z : 1]` of the projective two-gap curve in `P³`. The exchange reads the same point in the chart where the first coordinate is 1, and multiplies the three cubes `(1/x³, y³/x³, z³/x³)` by `(g_j·g_l, g_l, g_j)`. So it sends a grid to an additive table whose columns are cubes twisted by `(g_j·g_l, g_l, g_j)`. On `V` it gives a correspondence whose components have degree 9 over `V` and are defined over the field of the two cube roots of the gaps.

## No other structure is a cube table

**PROVEN.** For rationals `x, y ≠ 0`, if `x³ − y³ = z³` then `z = 0` (`diff_cubes_not_cube`, from Mathlib's `fermatLastTheoremThree`). So a gap of a table of nonzero cubes with distinct marks is never a rational cube.

**PROVEN.** Take a row with cube cells `x³` in the pole column and `y³ ≠ x³` in a second column, `x, y ≠ 0`, and any nonzero second gap. Its exchange is not `c` times a cube in both of these columns, for any `c` (`pole_exchange_no_grid`).

**PROVEN.** Two cells of the following shapes are never both `c` times a cube:

```
pole fixed: a same-side difference x³ − y³ ≠ 0 and a cross difference z³ ≠ 0     (fixed_pole_no_grid)
pole at n:  1/(p − n) and 1/(p − n) − 1/(y − n), where p − n = u³, p − y = v³    (moved_pole_same_side)
pole at n:  1/(p − n) and 1/(p − n) − 1/(y − n), where p − n = u³, y − n = v³    (moved_pole_opposite_side)
```

In the last two lines `1/(a − n)` is the coordinate of the mark `a` with the pole at `n` (`moved_pole_cell`), the old pole has coordinate 0, and `u, v ≠ 0`.

**PROVEN.** There are 140 ordered structures, that is 70 structures (`structure_count`). Each of them, other than the original one in its two orders, contains two cells of one of the shapes above (`structures_obstructed`, by kernel evaluation). The original one does not (`original_unobstructed`).

**DERIVED.** Combining these, for seven distinct rational marks whose original table consists of rational cubes, none of the other 69 structures is proportional to a table of cubes. Distinct marks make all cells and gaps nonzero. The link between the finite check and the rational lemmas is by hand:

- With the pole fixed, a regrouped structure has a cell made of two marks of one side. Its value is a gap, which is a difference of two nonzero cubes through any mark of the other side. It also has a cell made of two marks of different sides, which is a cube up to sign.
- With the pole at a finite mark `n`, the triple that does not contain the old pole contains a mark `p` of the side opposite to `n`. The cells `(p, ∞)` and `(p, y)` then have the two listed forms, with `y` on the side of `n` or on the side of `p`.

Consequences:

- None of the `5040 − 72` relabellings outside the known group sends a chamber grid to a cube table. The correspondences they define on `V` have no rational arrow from the chamber.
- A set of seven rational marks carries at most one cube structure.

The row-curve case of this was implicit in the third prior item, where a rational isomorphism of physical two-gap curves must fix the point above infinity. What is added here is the statement for whole tables and all 70 structures, the explicit monomial form, and the finite check.

## What a multivalued descent would need

Let `Γ ⊂ V × V` be an irreducible correspondence with projections `p` (source) and `q` (target), both generically finite, and `deg p ≥ 2`. A descent needs, at every chamber grid `P` above some height, a rational point of `Γ` over `P` whose target is a chamber grid of smaller height.

1. **Branch is unavoidable. DERIVED from PRIOR.** Since `π₁(V_sm) = 1`, the normalized projection `p` is branched along a divisor of `V`. There is no unramified cover to lift rational points to, so the Chevalley–Weil step of a classical descent has no starting point.
2. **No coprime-factor identity. DERIVED from PRIOR.** If a rational function `F` on `V` has a divisor divisible by 3, then adjoining its cube root is étale in codimension one, hence trivial, and `F` is a rational constant times a cube. So `V` carries no identity of Fermat's kind, in which coprime factors of a cube are forced to be cubes.
3. **A Galois source side asks for a fixed twist. DERIVED.** If `p` is a Kummer cover obtained from a base map, a rational arrow from `P` exists exactly when certain forms `F_k`, vanishing on the branch divisor, take values in `c·ℚ³` at `P` with a common `c`. For the relabellings above the `F_k` are gaps and the condition never holds. In general the condition says that the cube class of `F_k(P)` is prescribed at every grid. This holds for geometric reasons only when the map lifts to a rational self-map of `V`, which returns to the 72 maps or to item 6.
4. **A non-Galois source side has no mechanism. PRIOR for the example.** Where the branch is simple, the local monodromy is a transposition and gives no condition at any prime. Then a rational branch is an extra rational point with no source, as for the six residual points with monodromy `S₆`.
5. **Height. DERIVED.** Since `K_V = 3H`, the root height is the canonical height. Where `p` and `q` are finite, `3(p*H − q*H)` is linearly equivalent to `R_q − R_p`, the difference of the two ramification divisors. A drop in height along arrows is the same as an excess of ramification on the target side. With an unramified source side the target height could exceed the source height by at most a bounded factor, and item 1 says there is no such side.
6. **Non-dominant maps. OPEN.** The theorem on the 72 maps does not cover a rational map from `V` onto a proper subvariety of `V`. Such a map with image meeting the chamber exists exactly when the chamber meets a subvariety dominated by `V`. That is a question about existence of special subvarieties. By [WholeSquarePhysicalDivisors.md](WholeSquarePhysicalDivisors.md) no chamber divisor is uniruled.

**OPEN.** The missing input is therefore uniform control of a twist: a branch form whose value at every primitive chamber grid has its cube class in a fixed finite set. For the gaps this is the uniformity question at the end of [WholeSquareProjectiveUniform.md](WholeSquareProjectiveUniform.md). Nothing in this note supplies it.

## Scope

- The statements concern base maps that are monomial in cells and gaps, and correspondences on `V` itself. A correspondence that changes the gap shape through an isogeny between Jacobian factors is not treated.
- Item 3 is proved here only for Kummer covers from a base map. For a general Galois cover the same conclusion follows from the local form of a branch point and is not written out.
- The uniqueness of the cube structure says nothing about whether any seven marks carry one.
- No height bound and no count of grids follows.

## References

- A. Bruno and M. Mella, *The automorphism group of M̄₀,ₙ*, J. Eur. Math. Soc. 15 (2013), 949–968. [arXiv:1006.0987](https://arxiv.org/abs/1006.0987). Theorem 3 and the introduction were read in the arXiv version.
- M. Kapranov, *Veronese curves and Grothendieck–Knudsen moduli space M̄₀,ₙ*, J. Algebraic Geom. 2 (1993), 239–262. Cited through the first reference.
