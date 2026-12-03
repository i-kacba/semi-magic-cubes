# Rational parameters `k = a/b` in the ratio family `3/k³`

Lean file: [RatioRationalParameter.lean](../lean/RatioRationalParameter.lean), with log
[RatioRationalParameter_lean.log](../evidence/RatioRationalParameter_lean.log).
- Pinned Lean 4.33.1, one low-priority job capped at 6 GB.
- No errors or warnings.
- All 24 printed results use only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`.

Survey (PARI, evidence only):
[RatioRationalParameter_survey.py](../evidence/RatioRationalParameter_survey.py), output in
[RatioRationalParameter_survey.log](../evidence/RatioRationalParameter_survey.log).

No earlier file treats non-integral `k`, so nothing here overlaps.

## Setup

Take `k = a/b` in lowest terms with `3 ∤ ab`, so the ratio is `3/k³ = 3b³/a³`.
- `E(3, k³)` is isomorphic to `y² = x³ + (3a²x + 36b⁶)²`. This is `Wab (3n) B` with `n = a²`,
  `B = 36b⁶`.
- The existing descent applies to this model:
  - the uniform 3-adic termination;
  - `class_inert` / `class_split`, with `κ = 8(9b⁶ − a⁶)`;
  - the valuation criterion for `(S1)` at every prime not dividing `3b`.
- What is new is the primes of `b`. They are multiplicative primes and they genuinely enlarge the
  φ̂-Selmer group: `(S1)` gains a class `p` for each `p ∣ b`.

## Results (unconditional)

| Lean | Statement |
|---|---|
| `positivePoint_3_eighth`, `positivePoint_24_1` | Control: `E(3, 1/8)` has the positive point `(4, 10)`. So the `E(24, 1)` orientation of ratio 24 has a positive point. |
| `not_S1_control` | `(S1)` fails for `k = 1/2`: the point `(256, 5120)` on the rescaled model has `δ = 2¹¹`. |
| `grid_24_of` | `¬ PositivePoint 1 24` excludes ratio 24 from every sorted rational cube grid. The hypothesis is discharged in `RatioRationalParameterTwentyFour`. |
| `cube_of_norm_zero` | Over any field, `a³ + db³ + d²c³ − 3dabc = 0` with `(a, b, c) ≠ 0` forces `d` to be a cube. An explicit cube root is given. |
| `twisted_point` | `δ = dU³` lifts to a primitive point of `d²v³ − du³ − 6nd·uvw = 2Bw³`. |
| `S1_twoPow` | `(S1)` for `(a², 36·2^{6β})` when some prime `q ∣ 9·2^{6β} − a⁶` has 2 not a cube mod `q`. |
| `local9'` | `RatioSplitFamily.local9` for any `B = 9B₀`, `3 ∤ B₀`. |
| `local2` | For odd `n` and `2⁸ ∣ B`: `L₁ ≡ 1 (mod 2)`, or `L₁ = 2u` with `u ≡ 1 (mod 2)`. |
| `S2_twoPow` | `(S2)` for one split prime `q = N(π)` when `π` passes the kernel test `TestTwo`. This is `Test9` plus the 2-adic escape `ζ^i ρ ≢ 1 (mod 2)`. |
| `family_twoPow` | **Uniform theorem.** Assume `a` odd, `3 ∤ a`, `β ≥ 1`, and that `q = N(π)` is the only prime `≡ 1 (mod 3)` dividing `9·2^{6β} − a⁶`. If 2 is not a cube mod `q` and `TestTwo π` holds, then `¬ PositivePoint 3 ((a/2^β)³)`. |
| `grid_24_343`, `grid_24_12167`, `grid_192` | New grid exclusions, listed below. |
| `minimal_0_24_343`, `minimal_0_24_12167`, `minimal_0_1_192` | Minimal non-realizable rectangles for the same three values. |

New grid exclusions, each with its reciprocal:

| `k` | Ratio | Minimal rectangle | Split prime |
|---|---|---|---|
| `7/2` | `24/343` | `0, 24, 343, 367` | `367` |
| `23/2` | `24/12167` | `0, 24, 12167, 12191` | `73` |
| `1/4` | `192` | `0, 1, 192, 193` | `193` |

- For `k = 23/2`, PARI's 2-descent only gives rank `[0, 2]`. Lean settles rank 0.
- All three ratios are outside the integer census and are new.

## Why one split prime is exactly what `b = 2^β` needs

Each side of the descent gains one new class, and each is killed at the other's prime.

**φ̂ side.** At a prime `q ∣ κ`, the curve reduces to a nodal cubic with `B ≡ 4n³`.
- A φ̂-class `d = 2^j 3^i` becomes the norm form of `𝔽_q(∛d)` on the twisted cover.
- That form has only the trivial zero unless `d` is a cube.
- 3 is a cube mod `q`, since `k³ ≡ ±3`. So the class of 2 dies exactly when 2 is not a cube
  mod `q`.

**φ side.** The class of `π_q` survives at 3, because the 3-adic `Test9` fails whenever 3 is a cube
mod `q`.
- It dies at 2 instead. The parity analysis of `H` gives `L₁ = 2^e u` with `u ≡ 1` in `𝔽₄`.
- This forces `ζ^i ρ ≡ 1 (mod 2)`.

**Survey.** On all 19 single-split values `b = 2`, `a ≤ 110`:
- `TestTwo π_q` passes exactly when 2 is not a cube mod `q`. This is cubic reciprocity between
  the 2-adic class of `π` and the cubic residue symbol of 2 mod `q`.
- PARI gives rank 0 for every passing case it can decide.
- Lean checks both conditions per instance. Cubic reciprocity is not formalized and not needed.

## Blocked directions and remaining obstruction

- **No split prime (`b > 1` with only one prime of `b`).** PARI gives rank 1, which is consistent
  with the class of `p ∣ b` surviving every local condition (not proved in general):
  - `b = 2`: `a = 1, 5, 17, 29, 107, 109`;
  - `b = 4, 5, 7, 8, 11, 13`: three cases each.

  These quotient points are genuine, so the `E(3, k³)` orientation cannot exclude those ratios.
  Example (certified): `k = 1/2`, ratio 24, point `(4, 10)`.
- **Ratio 24 itself is settled through the other orientation.** `E(1, 24)` lies outside the
  3-adic family, so neither the tripling bound nor this descent applies to it.
  [RatioRationalParameterTwentyFour.lean](../lean/RatioRationalParameterTwentyFour.lean) proves
  `¬ PositivePoint 1 24` by the `v₃(w)` descent used for 19/5. It then discharges `grid_24_of`
  (`grid_24`, `minimal_0_1_24`).
- **What a quotient point does not give.** A positive point on `E(24, 1)` is only a necessary
  condition for the rectangle `0, 1, 24, 25`. Realizability also needs the base square test of
  `ShapeTranslate.realizable_iff`, plus the other orientation. None of this produces a square
  witness.
- **Two primes in `b`.** For `b = 10` the inert cases `a = 41, 47` have rank 0 by PARI, but the
  classes of 2, 5 and 10 are not killed by the conditions used here. Class 10 is a 3-adic cube.
  Either Sha or a further local condition is involved; this is not formalized.
- **Two primes `≡ 1 (mod 3)`, or 2 a cube mod `q`.** Examples: `a = 41, 65, 77` with `b = 2`.
  These need conditions beyond `TestTwo`, and `a = 65` has rank 0 despite failing it.
- No infinitude is claimed for any family.
