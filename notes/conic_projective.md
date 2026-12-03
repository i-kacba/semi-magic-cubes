# Plane curves of degree two through a positive distinct grid

[ConicProjective.lean](../lean/ConicProjective.lean) proves `no_plane_quadric` for every curve `XᵀAX = 0` (`A` symmetric) in a plane of `P⁸`, including `A = 0`. Lean 4.33.1 checks it with standard axioms only. [Kernel output](../evidence/conic_projective_lean.log)

## Hypotheses

- **Embedding.** `X ∈ ℝ³` are coordinates of the plane. The nine root coordinates restricted to it are linear forms `y i j`, and three of them have nonzero determinant (`hemb`). Without this condition the plane is not mapped injectively into `P⁸`.
- **Polynomial containment.** For each row `i` and column `j`, `Σₖ y_{ik}(X)³ - Σₖ y_{kj}(X)³ = Q(X) ℓ_{ij}(X)` on `ℝ³` (`hdiv`). Over the infinite field `ℝ` this is the identity of polynomials, so it is the scheme containment of the curve in the cube variety.
- **Real point.** `P` is a point with `Q(P) = 0` whose nine coordinates are positive and pairwise distinct.

A conjugate pair of complex lines, such as `X₁² + X₂² = 0`, has the single real point `(1 : 0 : 0)` (`conjugate_pair_real_locus`). Requiring the cube equations only on real points of the curve would reduce to `P` lying in the cube variety, which says nothing about the curve. The polynomial containment above is the condition the theorem uses.

## Proof

- **`det A ≠ 0`.** This is the smooth conic, handled by `no_real_conic_of_equation`.
- **`det A = 0` and `A P ≠ 0`.** `P` is a smooth point of a real line pair. A nonzero kernel vector `n` of `A` (a cross product of two rows) spans with `P` a real line inside the curve (`tangent_line_case`). If every row cross product vanishes, then `Q(P) = 0` forces `A P = 0`.
- **`A P = 0`.** `P` is the vertex of a real or conjugate line pair, a point of a double line, or any point of the plane when `A = 0`. `exists_isotropic` gives a complex direction `aU + bV` with `Q(aU + bV) = 0`, so the complex line through `P` in that direction lies in the curve. `moments_of_H` reads the complex moment equations of that line off the real polynomial identities (`singular_point_case`).
- **A line through `P` in the cube variety is a point.**
  - At each intersection the slopes satisfy moment equations of orders 0 to 3, with weights `±p³` from the positive values `p`. Distinctness at `P` makes every proper partial sum of the weights nonzero, so `moment_rigid` and `four_ratio` force the four slopes to agree.
  - Three intersections in the first row connect all nine cells (`line_core`), so the nine slopes share one value `κ`.
  - With `hemb`, `cramer_ab` then shows that the direction of the line is proportional to `P`.

## Status

Under these hypotheses no plane curve of degree two (and no plane) passes through a positive distinct grid. There is no surviving case to model. [plane_equation.md](plane_equation.md) derives these hypotheses from an actual plane of `ℝ⁹` and an equation whose ideal contains the restricted cubics. The original existence problem remains open.
