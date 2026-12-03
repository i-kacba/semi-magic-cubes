# Ratio 24 is excluded

Lean file: [RatioRationalParameterTwentyFour.lean](../lean/RatioRationalParameterTwentyFour.lean), with log
[RatioRationalParameterTwentyFour_lean.log](../evidence/RatioRationalParameterTwentyFour_lean.log).
- Pinned Lean 4.33.1, one low-priority job capped at 6 GB.
- No errors or warnings.
- All 14 printed results use only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`.

This discharges the one hypothesis of `RatioRationalParameter.grid_24_of`.

## Results (unconditional)

| Lean | Statement |
|---|---|
| `not_positivePoint_1_24` | `E(1, 24) : Y² = X³ + (72X + 96)²` has no rational point with `X > 0`. |
| `grid_24` | The perpendicular gap ratios `24` and `1/24` are impossible at every rectangle of every sorted rational cube grid. |
| `minimal_0_1_24` | `0, 1, 24, 25` is a minimal non-realizable offset set: every proper subset is realizable. |
| `x_eq_zero` | Every rational point of `y² = x³ + (36x + 12)²` has `x = 0`. |
| `hesseOnlyPoint` | `H : t³ − v³ − 72tvw = 24w³` has no integer point with `w ≠ 0`. |

The two orientations of ratio 24 behave differently:
- `E(24, 1)` has the positive point `(4, 10)` (`RatioRationalParameter.positivePoint_24_1`).
- `E(1, 24)` has none, and one orientation without a point is enough for
  `RectangleGapRatio.excluded`.

## Proof structure

The map `(X, Y) ↦ (X/4, Y/8)` takes `E(1, 24)` to `y² = x³ + (36x + 12)²`, which is
`Wab (3n) b` with `n = b = 12`.
- This curve is outside the 3-adic family, since `v₃(b/9) = −1`, and no rescaling fixes that.
- So the uniform tripling bound of `RatioDescentFamily` does not apply.
- Instead the proof follows the 19/5 certificate (`SuppliedSecondDescent`): infinite descent on
  `v₃(w)` over the cover `H`.

| Step | Lean | Comparison with 19/5 |
|---|---|---|
| (S1) | `alpha_class` | New. `delta_val_crit` holds at every `p ≠ 3` (`v_p(72) + v_p(1/3) ∈ {0, 3}`). `rat_cube` then gives `Y + 36X + 12 ∈ {1, 24, 24²}·ℚ*³`. 19/5 needed a 463-line file here. |
| (S2) | `dualDescent` | New. `κ = −13800 = −2³·3·5²·23` has no prime `≡ 1 (mod 3)`, so `class_inert` applies. `local3` fails because `3 ∣ n`. |
| 3-adic | `nine_dvd`, `local_three` | New kernel tables. Every primitive point of `H` has `9 ∣ t − v` and `3 ∣ w`, so `L₁ ≡ v√−3 (mod 9)` with `3 ∤ v`. A table over all residues mod 9 then forces `ζ⁰`. |
| Gain | `trip_mod9`, `trip_val`, `measure_drop` | The 19/5 lemmas with `(2n, 2b) = (24, 24)`. The mod-9 table is re-decided by the kernel. `Φ = φ ∘ φ̂` raises `v₃(w)` by 2 and gives `v₃(v) = 1`. |
| Link | `phi_of_cube`, `class_one/two/three`, `descent_step` | `φ(F, G, w) = N(F, G)·(t, v, w)` follows directly from `RatioDescentFamily.D1_eq`. The class lemmas are the 19/5 identities with `a = 36`, `b = 12`. |
| Close | `hesseOnlyPoint`, `x_eq_zero` | Strong induction on `v₃(w)`, as for 19/5. |

PARI agrees but plays no role in the proof: rank 0, torsion `ℤ/3`, conductor `3⁵·5·23`.

## Scope

- This settles ratio 24, the `k = 1/2` member of the family `3/k³`, together with its
  reciprocal.
- It does not settle the other inert `b = 2` values, such as `a = 5, 17`. There both orientations
  have rank 1 by PARI. Ratios `24/125`, `24/4913`, … remain open.
- A quotient exclusion rules out the ratio in grids. It says nothing about other ratios and gives no
  square witness.
