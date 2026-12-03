# Ratio 3: the complete 3-isogeny descent

Lean file: [RatioThreeDescent.lean](../lean/RatioThreeDescent.lean). It imports `RatioThreeTripling` and
`RectangleQuotientRankFactorization` (the 64477/67 Eisenstein toolkit). It uses standard axioms
only, with no `sorry` or `native_decide`. The [log](../evidence/ratio_three_descent_lean.log) is a clean
sequential build of ResearchClaims → RectangleQuotient → RatioThreeExclusion →
RatioThreeTripling → RectangleQuotientRankDual → RectangleQuotientRankFactorization →
RatioThreeDescent, pinned Lean 4.33.1.

## Result (unconditional)

| Lean | Statement |
|---|---|
| `weak3` | `E(ℚ) = 3E(ℚ) + E(ℚ)[3]` for `E : Y² = X³ + (3X+36)²` |
| `rational_points` | every rational point of `E` is 3-torsion, i.e. `E(ℚ) = {0, (0, ±36)}` |
| `no_positivePoint` | `¬ RectangleQuotient.PositivePoint 3 1` |
| `grid_ratio_three` | in every sorted rational cube grid, no vertical gap is 3 times a horizontal gap, nor the reverse |

This closes the ratio-3 slice. It is a partial result for the semi-magic-square problem, so it
triggers no submission.

## Structure

`T = (0, 36)`, `φ : E → E' = E/⟨T⟩`. `E'` is the cover `H₁ : t³ − v³ − 6tvw = 72w³`, with
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`. The grid cubic `D` is the same curve: by
`general_factor_cubes`, grid points have trivial `δ`.

**(S1) φ̂-side.** `δ(P) = y − 3x − 36`, with `δ · (y + 3x + 36) = x³`.

- `delta_val`: `3 ∣ v_p(δ)` for every prime `p ≠ 3`.
  - At `p ≥ 5`, `y ∓ (3x + 36)` are coprime away from 6.
  - At `p = 2`, the local condition: valuation cases `v₂(x) < 0, 0, 1, 2, ≥ 3`, solved by
    `omega`.
- `rat_cube` (via the factorization lemma `nat_cube`): such a rational is `3^i U³`.
- `add_T`: `δ(P + T) x³ = −5184 δ(P)`, computed in Mathlib's group law. So `P`, `P + T`, or
  `P + 2T` has `δ` a cube.

**(S2) φ-side.** For a primitive point of `H₁` with `w ≠ 0`, let `L₁ = (v − 2w) + (t + v)ζ`.
Then `L₀ L₁ L̄₁ = 64w³`.

- `class54`: `L₁ = s ζ^k (√−3)^j γ³`. The proof adapts `support_aux`/`cube_part` with
  `134 → 2`. The only bad primes are `2` (inert) and `λ`, so there are no split-prime classes,
  and the reused lemmas are `lam_pow`, `unit_form`, `ev_inj`, `irreducible_inert` and
  `lam_irreducible`.
- `local3`: `k = 0`. From the curve modulo 9 and 27, either:
  - `3 ∤ w`, `3 ∣ v` and `L₁ ≡ (w, 0)`; or
  - `3 ∣ w`, `9 ∣ t − v − 2w` and `L₁/√−3 ≡ (v, 0) (mod 3)`.

  Modulo 3, `s ζ^k γ³ ≡ s(a + b) ζ^k`, which decides `k` (`cube_mod3`, `decide` over `ZMod 3`).
  The 64477/67 file needed split nodal primes here. For conductor 54 there are none, and the
  ramified prime suffices.

**Closing the cycle in Mathlib's group law.**

- `D1_eq` and `E_point` are the 64477/67 formulas specialized to `u = 2`, `κ = 64`.
  `L₁ = s (√−3)^j γ³` gives `Γ = F + Gζ = (−1)^j s N(γ) (√−3)^j γ` on the cubic model `D₁` of
  `E`, with `Γ³ = N(Γ) L₁`, and `Q = (−72w/ℓ, −108F/ℓ) ∈ E(ℚ)` with `ℓ = F − 2G + 2w ≠ 0`
  (`ell_ne_zero`: `D₁(2G − 2w, G, w) = −72w³`).
- `composite`: `φ₃(x_Q)(wN)² = ψ₃(x_Q)²·(tN)(vN)`. This is a degree-15 identity modulo `D₁`; the
  `linear_combination` cofactor was found with PARI and checked by `ring`.
- With `RatioThreeTripling.triple_some`, `triple_of_trivial_class` gives `x(3Q) = tv/w²`.
  `third_of_cube` then gives `P = ±3Q` (`Point.X_eq_iff`).

**Termination** is `RatioThreeTripling.divisible_eq_zero` (3-adic, no heights). `weak3` and
`torsion_of_weak3` give `rational_points`.

## Computation (PARI/GP, external, used only to find certificates)

- `E/⟨T⟩` has `j = −1167051/512`, conductor 54 and trivial torsion. Tamagawa numbers:
  `c₂(E) = c₂(E') = 1`, `c₃(E) = 3`, `c₃(E') = 1`. These predicted which local conditions cut
  the Selmer groups to the torsion image: 2 for φ̂, 3 for φ.
- A numerical check that `3Q = φ̂(R)` exactly, and the cofactors for `composite` and `add_T`.
  Lean re-verifies both.
