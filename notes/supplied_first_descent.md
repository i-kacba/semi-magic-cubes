# First supplied table: excluded at every scale

Lean files:
- [SuppliedFirstCurve.lean](../lean/SuppliedFirstCurve.lean): the curve, tripling, termination and the
  local conditions on `E`.
- [SuppliedFirstDescent.lean](../lean/SuppliedFirstDescent.lean): the cover, the cycle and the exclusion.

Both use standard axioms only, with no `sorry` or `native_decide`. The
[log](../evidence/supplied_first_descent_lean.log) is a clean sequential build of ResearchClaims →
RectangleQuotient → RatioThreeExclusion → RatioThreeTripling → RectangleQuotientRankDual →
RectangleQuotientRankFactorization → RatioThreeDescent → ShapeTranslate → SuppliedShapeExclusion
→ SuppliedFirstCurve → SuppliedFirstDescent, pinned Lean 4.33.1.

## Result (unconditional)

```
SuppliedFirstDescent.first_excluded : ¬ ShapeTranslate.Realizable ShapeTranslate.firstOffsets
```

No positive rational base and scale make all nine offsets `{0, 1, 14, 45, 46, 59, 105, 106, 119}`
(rows `0, 45, 105`, columns `0, 1, 14`) positive rational cubes. The proof is
`SuppliedShapeExclusion.first_excluded_of_points` applied to `no_positivePoint :
¬ PositivePoint 1 45`, i.e. `E(ℚ) = {0, (0, ±180)}` for `E : Y² = X³ + (135X + 180)²`
(`rational_points`). There are no remaining conditional inputs. This is not the full
semi-magic-square problem, so it triggers no submission.

## Choice of ratio

| ratio | rank (PARI) | bad primes of the φ-side, `κ = 2c − (2a/3)³` |
|---|---|---|
| **1/45** | **0** | `−2⁶·3²·5·11·23`: all inert or `λ` |
| 13/60 | 0 | includes `73` (split) |
| 1/105 | 0 | includes `7`, `13` (split) |
| 13/105 | 0 | includes `7` (split) |
| 45/1 (transposed `0, 1, 45, 46`) | **1** | not usable |

The transposition is rigorous: `offset_mark` with `(m, n) = (45, 1)` uses the same four offsets.
But `E(45, 1)` has rank 1, so the quotient is not symmetric in `m, n`, and only the given
orientation `1/45` can work.

## The descent

`T = (0, 180)`, `φ : E → E' = E/⟨T⟩ ≅ H₁ : t³ − v³ − 270tvw = 360w³`.

**Termination** (`SuppliedFirstCurve`).
- `TriplingBound`, `divisible_eq_zero_of` and `torsion_of_weak3_of` are generic: they hold for
  any Weierstrass curve over `ℚ` with `‖x(3P)‖₃ ≥ 9·max(1, ‖x(P)‖₃)` off the 3-torsion.
- `tripling_bound` proves this bound for `E`. Its 3-adic structure (IV*, `c₃ = 3`) matches the
  ratio-3 curve: `v₃(x) = 1` never occurs, and tripling sends every class into the formal group.

**(S1) φ̂-side**, with `δ = y − 135x − 180`:
- `delta_val`: `3 ∣ v_p(δ)` for `p ∉ {3, 5}`. This is coprimality away from 30, plus the
  2-adic local condition.
- `val5_add_T`: translation by `T` (`add_T`: `δ(P+T)x³ = −129600 δ(P)`) shifts `v₅(δ)` by 2
  mod 3. So one of `P`, `P + T`, `P + 2T` has `3 ∣ v₅(δ)`.
- `delta_three`: the 3-adic local condition, `δ = 3^i U³ ⇒ i = 0`.
  - For `v₃(x) ≤ 0`, `v₃(δ)` is a multiple of 3.
  - For `v₃(x) ≥ 2`, exactly one of `y ∓ (135x+180)` has valuation 2, with unit part
    `≡ ∓40 (mod 9)`. Its square is not `≡ 1 (mod 9)`, unlike that of a unit cube (`unit6`).
- With `RatioThreeDescent.rat_cube` this gives `delta_cube`: `δ` is a rational cube.

**(S2) φ-side.** `L₁ = (v − 90w) + (t + v)ζ`, with `L₀ L₁ L̄₁ = −728640w³`.
- `class45` adapts the Eisenstein factorization of the ratio-3/64477 files to the inert primes
  `2, 5, 11, 23` and `λ`. It gives `L₁ = s ζ^k (√−3)^j γ³`.
- `local5`: modulo 5, `t ≡ v` and `5 ∤ v`, so `L₁ ≡ v√−3`. Since `√−3` and `𝔽₅*` are cubes in
  `𝔽₂₅`, this forces `k = 0` (`decide` over `ZMod 5`).

**The cycle in Mathlib's group law.**
- `triple_of_trivial_class`: `Q = (−360w/ℓ, −540F/ℓ)` has `x(3Q) = tv/w²`. This is the
  degree-15 identity `composite` modulo `D₁`; its cofactor was found by PARI and checked by `ring`.
- `third_of_cube` then gives `P = ±3Q`.
- `weak3` and `torsion_of_weak3_of` give `rational_points`.

## Computation (PARI/GP, external, certificates only)

- Ranks and torsion of the eight curves above. `E' = E/⟨T⟩` has trivial torsion and rank 0.
- Tamagawa numbers. `c₅(E) = 3`, `c₅(E') = 1` explain why 5 kills the φ-class; `c₂ = 1` on both
  sides explains the 2-adic φ̂-condition.
- 3-adic sampling of `δ` classes. The bad φ̂-covers `d ∈ {5, 25, 3, 15, 9, 225}` have no
  primitive 3-adic points modulo `27`, `81` and `243` respectively. These were not used in Lean;
  the case argument replaced them.
- Cofactors for `composite` and `add_T`, and `φ₃` with its Horner certificates.
