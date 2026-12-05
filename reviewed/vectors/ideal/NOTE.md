# The line picture: each transversal is a rational line through the Fermat cubic

Index note for this track. The proofs live in the reports linked below; this note records the statements and
their status as of 2026-12-02. Status words: **PROVEN** (in the linked report), **REFEREED** (also passed an
independent review), **CHECKED** (numerically), **OPEN**.

## Setup

Additive grid `M_ij = P_i - Q_j = c_ij^3`, semi-magic square `A` whose rows and columns are the six
transversals of `M`. Fix a transversal `pi`; let the other two transversals of the same parity be the rows
`1, 2` of `A`, with columns `s = 0, 1, 2`. Pair products `U_s = c_{1s} c_{2s}`, `u_s = U_s^3`.

- `D = lambda(u_0, u_1, u_2)`, `lambda(A,B,C) = A^2 + B^2 + C^2 - 2AB - 2BC - 2CA` (the grid discriminant).
- `K = Q(sqrt D)`, `z_2 = (u_0 + u_1 - u_2 + sqrt D)/2`, cyclically `z_0, z_1`; `N(z_2) = u_0 u_1`.
- Unitarity triangle: `w_0 + w_1 + w_2 = 0` with `w_0 : w_1 : w_2 = -z_2 : u_1 : z_2 - u_1` in `P^2(K)`.
- Cell classes `zeta_ij = [z_ij] in K^*/K^*3` form an additive grid `zeta_ij = a_i - b_j`, `sum a = sum b`.
  On a transversal the three classes sum to zero, so they are all equal or pairwise distinct. Their common
  difference is the **line class** `m_pi`.

## Statements

1. **PROVEN** ([lines/REPORT.md](../lines/REPORT.md) section 1; **REFEREED** as section 1 of the etale report).
   On the chart `U_2 (U_2^3 - U_0^3) D != 0` the cubic algebra cut on the Fermat cubic `x^3 + y^3 + z^3 = 0`
   by the rational line `U_0 x + U_1 y + U_2 z = 0` is `Q[t]/(t^3 - 3 n t - Tr(mu))`, `mu = z_2 conj(z_0)`,
   `n = U_0 U_1^2 U_2`, via `t = ((U_2^3 - U_0^3) x - U_0^2 U_1)/U_2`. This is the Kummer algebra of the line
   class, not a cell cubic (unless the cell classes span a line). The two algebras do not agree on the whole
   locus `U_2 D != 0`.
2. **PROVEN** (Lemma A, lines report sections 1-2). A transversal is scalene (three different pair products)
   iff its three cell classes are pairwise distinct iff its line cubic is irreducible, for imaginary, real and
   split `D`. At least four of the six transversals of a positive distinct cube grid are scalene, and each
   scalene line gives a non-torsion cubic point of trace zero on the Fermat cubic.
3. **REFEREED** ([etale/REPORT.md](../etale/REPORT.md) sections 1-5, review in
   [etale-review/REVIEW.md](../etale-review/REVIEW.md)). The six lines give a geometrically connected
   `(Z/3)^3` cover of the double cover of `X` with maps to `E^12`, image of dimension four. Over `Q` the
   oriented cover needs `sqrt(-3D)`. The six line classes span a three-dimensional space; the nine cell
   classes span dimension four. For every square class `d` and finite set `T` of primes only finitely many
   rational grids outside an explicit closed set have `D in d Q^*2` and line defects in `T`.
4. **PROVEN, not yet refereed** (etale report section 8). The same finiteness holds for all primitive positive
   grids with at least four distinct cell values, with a bound `C^(1+r)`, `r = rank E(L(d,T))`; three distinct
   values admit infinite families. `X` has no fibration onto a hyperbolic orbicurve, also with Campana's
   inf-multiplicities.
5. **PROVEN** (lines report sections 4-5). Root numbers of the Fermat cubic over the line fields: exact local
   formula at 3; signs `sgn(D), -sgn(D), -sgn(D)` for `D = 1, 5, 6 mod 9`. If `D = 6 mod 9` then
   `rank E_16D(Q) >= 3` (`>= 2` in the cyclic case). Unramifiedness of a line field over its resolvent is not
   special to cube grids; it fails only at defect primes, where the line reduces to a flex tangent.

## What is specific to nine cubes

One line carries no constraint: every rational line gives a cubic point on the Fermat cubic. The grid is the
condition that six lines come from one array, `U^{(pi)}_s = k_s / c_{pi,s}`. All six cubic points share the
quadratic resolvent `Q(sqrt(-3D))`.

## Open

- Uniformity in the square class `d` and the defect set `T`. In orbifold terms: the hexahedral `P^4` has
  order 3 along the ten tropes and order 6 along `D = 0`; cube grids are integral for nine tropes only, and the
  covering arguments need `v_p(D)` even (or divisible by 6) outside a finite set.
- Whether the nine-cube level propagates along rational `lambda`-isogenies ([hecke/](../hecke/), interim
  answer: no).
- The two one-dimensional class shapes ([shapes/](../shapes/)).

Scripts in this folder: [line_class.gp](line_class.gp) and [line_field.gp](line_field.gp) (field
identification on 14 triples), [unram.gp](unram.gp) (ramification statistics), [jexc_density.py](jexc_density.py)
(sampling of the jet test on the restricted chart: all rank failures on Latin planes).
