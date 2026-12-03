# Which triples of offsets are realizable

For rationals `d₁ < d₂ < d₃` of any sign, one positive base at offset `0` and one positive scale make all three offsets positive rational cubes exactly when `d₁ + d₃ ≠ 2d₂`. This is kernel-checked in [TripleUniversal.lean](../lean/TripleUniversal.lean) as `realizable_iff`. `lowest_base_iff` gives the same criterion with the base at `d₁`.

The proof assumes no external input: no Nagell–Lutz, torsion classification, Mordell–Weil theorem or real topology.

So triples never obstruct a semi-magic square of cubes beyond the progression case. Every obstruction must use at least four offsets.

## Proof outline (all in Lean)

Write `α = d₃ − d₂`, `β = d₂ − d₁` and `α/β = p/q` in lowest terms. A realization of the triple is a point `0 < a < b`, `0 < c` on `p a³ + q c³ = (p+q) b³` with `d₁ b³ < d₂ a³`. Here `a, b, c` are the cube roots at `d₁, d₂, d₃`.

1. **Progressions** (`ap_not_realizable`). These give `a³ + c³ = 2b³` with `0 < a < b < c`, which `CubeProgressions.no_positive_rational_cube_progression` excludes.

2. **An explicit map** (`phi_on`). Let `m = pq(p+q)`. Then `(x, y) ↦ (a : b : c)` sends `y² = x³ − 432m²` to the cubic, with
   - `a = x² − 12q(p+q)x − 2(p+2q)y + 72p²q(p+q)`,
   - `b = x² + 12pqx + 2(q−p)y − 72pq(p+q)²`,
   - `c = x² − 12p(p+q)x + 2(2p+q)y + 72pq²(p+q)`.

   The identity `p a³ − (p+q) b³ + q c³ = 108 m (x − 4s)² (y² − x³ + 432m²)` is checked by `ring`. Large `x` maps near `(1:1:1)`. There, `b − a = 6q((4p+2q)x + y − 12p(p+q)(2p+q))`, so `y > 0` puts the image on the side `a < b`, and `b − a < εb` for any `ε` once `x` is large (`near_base`).

3. **A 2-adic certificate of infinite order** (`dbl_val`, `chain`, `start_point`). If `3v₂(x) < v₂(B)` on `y² = x³ + B`, the doubling formula `x(2P) = (x⁴ − 8Bx)/(4y²)` lowers `v₂(x)` by exactly 2. The doublings are then pairwise distinct.

   The tangent point `G = (4s, 4w)`, with `s = p²+pq+q²` and `w = (p−q)(2p+q)(p+2q)`, comes from `SuppliedShapeTriples.gap_point`. Here `s` is odd and `2 ∣ m`.
   - If `4 ∣ m`, `G` itself starts the chain.
   - Otherwise `4 ∣ w`, by a `decide` over `ZMod 4`. Then `x(2G) = s(w² + 243m²)/w²` has `v₂ = 2v₂(m) − 2v₂(w) < 0`, and `2G` starts the chain.

4. **Recurrence near the point at infinity, with sign** (`far_point`). Take infinitely many points with distinct `x` on `y² = x³ + B`, `B ≤ −1`. Either one already has large `x`, or two of them fall in one cell of a `1/K` grid.

   In the second case, the chord through one point and the negative of the other has slope `l` with `l(y₁ − y₂) = x₁² + x₁x₂ + x₂² ≥ 3`, so `l² > K²`. Its third point therefore has `x > K² − 2M` (`chord_point`). Replacing `y` by `|y|` fixes the sign.

5. **Assembly** (`density`, `nonap_realizable`).
   - Points with `y > 0` and large `x` give `0 < a < b`, `0 < c` and `b − a < εb`.
   - With `ε = (d₂−d₁)/(3(|d₂|+1))`, this gives `b³ − a³ ≤ 3εb³`, which implies `d₁ b³ < d₂ a³`.
   - `SuppliedShapeTriples.realizable_of_point` then gives the realization.

## Remarks

- The exceptional Jacobians `D = 1` and `D = 2` need no separate treatment. In lowest terms `p ≠ q` is exactly the non-progression condition, and the 2-adic chain works for every such pair.
- Lean proves that the iterated doublings of the chain start have pairwise distinct abscissae. It states this in coordinates, not in the group law. Read in the group law, `G` has infinite order on `y² = x³ − 432m²` for every coprime `p ≠ q`, so every non-progression triple curve has rank at least 1. This includes `D = 800130`, where `G = (110284, 32630752)` for `(p, q) = (149, 30)`.
- The proof gives no size bound on witnesses. The explicit tables in [SuppliedShapeTriples.lean](../lean/SuppliedShapeTriples.lean) show witnesses of up to 20877 digits for the supplied shapes.
