# A parametric 3-descent for rectangle quotients

Lean file: [RatioDescentFamily.lean](../lean/RatioDescentFamily.lean), with log
[ratio_descent_family_lean.log](../evidence/ratio_descent_family_lean.log).
- Pinned Lean 4.33.1, no errors or warnings.
- All 18 printed results use only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`.
- Dependencies are the clean sequential build recorded in
  [supplied_gap_ratios_lean.log](../evidence/supplied_gap_ratios_lean.log); the source hashes match.

Survey (PARI, external evidence only): [ratio_descent_family_scan.py](../evidence/ratio_descent_family_scan.py),
output in [ratio_descent_family_scan.log](../evidence/ratio_descent_family_scan.log).

## Results (unconditional)

| Lean | Statement |
|---|---|
| `family_three_cube` | Suppose `3 ∤ k` and no prime `≡ 1 (mod 3)` divides `k(9 − k⁶)`. Then `¬ PositivePoint 3 (k³)`: `E(3, k³)` has only its 3-torsion. |
| `grid_three_cube` | For such `k > 0`, in every sorted rational cube grid no perpendicular gap ratio equals `3/k³` or `k³/3`. |
| `no_positivePoint_3_8`, `grid_3_8` | `k = 2`: the ratios `3/8` and `8/3` are impossible. This is new. |
| `no_positivePoint_3_1331`, `no_positivePoint_3_4913` | `k = 11` and `k = 17`. |

- The hypothesis of `family_three_cube` is a finite arithmetic check for each `k`. Each instance
  discharges it with `inert_of_factors` from an explicit prime factorization.
- Members up to 400: `k = 1, 2, 11, 17, 23, 41, 46, 80, 82, 173, 227, 257, 290, 293, 334, 382`.
- `k = 1` recovers ratio 3 independently of `RatioThreeDescent`.
- PARI agrees: rank 0 for `k = 1, 2, 11, 17, 23, 41, 80`.
  - For `k = 46` and `k = 82`, PARI's 2-descent only gives the bound `[0, 2]`.
  - The theorem settles those cases as rank 0.

## The parametric reduction (all `n, b`, Mathlib's group law)

The curve is `E(3n, b) : Y² = X³ + (3nX + b)²`. Setting `b = 4nm²` gives
`PositivePoint m n`.

- **Generic algebra.**
  - `triple_some`: `x(3P)ψ₃² = φ₃`, with explicit `ψ₃` and `φ₃` in `a, b`.
  - `T = (0, b)` is 3-torsion.
  - `add_T`: `δ(P + T)x³ = −(2b)²δ(P)`, where `δ = y − ax − b`.
  - On the cover `H : t³ − v³ − 6ntvw = 2bw³`: `D1_eq`, `E_point`, and `composite`, a
    degree-15 identity with one cofactor valid for all `n, b`.
  - `triple_of_trivial_class`: a trivial φ-class gives `Q` with `x(3Q) = tv/w²`.
- **Termination, uniform on the 3-adic family** `‖a/3‖₃ ≤ 1`, `‖b/9‖₃ = 1`.
  - For `b = 4nm²` this means `v₃(n) + 2v₃(m) = 2`.
  - `big_case`, `no_valuation_one` and `small_case` use certificates that hold for all `a, b`
    by weighted homogeneity of `φ₃`.
  - `tripling_bound` then feeds the generic `SuppliedFirstCurve.divisible_eq_zero_of`.
- **Reduction.** `weak3`, `rational_points` and `no_point` derive `E(ℚ) = E(ℚ)[3]` from two
  named conditions:
  - `S1 n b`: `δ ∈ {1, 2b, (2b)²}·ℚ*³` (the φ̂-Selmer group is `⟨2b⟩`);
  - `S2 n b`: `L₁ = s(√−3)^j γ³` on primitive points of `H` (the φ-Selmer group is trivial).
- **Uniform certificates.**
  - `delta_val_crit`: `3 ∣ v_p(δ)` holds whenever `c₂ ≤ 2c₁` and `3 ∣ c₁ + c₂`, where
    `c₁ = v_p(6n)` and `c₂ = v_p(b/3n)`. `S1_cube` uses this to prove `S1` for `(n, m) = (k³, 3)`
    and every `k` prime to 3.
  - `class_inert`: if no prime `≡ 1 (mod 3)` divides `κ = 2b − 8n³`, then
    `L₁ = s ζ^i (√−3)^j γ³`. This is generic unique factorization in `ℤ[ζ]`: strip the inert
    primes of `κ` and `λ`, then extract the cube.
  - `local3`: if `3 ∤ n` and `9 ∣ b`, the 3-adic condition forces `i = 0`. This holds for every
    `n` prime to 3 and every `m` with `3 ∥ m`.

## Why this family, and where a broader family stops

1. **(S1) by valuations alone.** Inside the 3-adic family, `delta_val_crit` handles every prime
   `p ≠ 3` exactly when `m = ±3` and `n` is a cube (prime to 3), or `m = ±1` and `n = 9k³`.
   - Any prime `p ≠ 3` dividing `m` gives `c₂ = 2v_p(m) > 2c₁ = 0`.
   - Its class then needs a genuine local condition or the translation by `T`. Example: `1/45`
     used translation at 5.
   - The branch `m = ±1` fails at the next step: `local3` needs `3 ∤ n`. Indeed `1/9` has rank 1.
2. **(S2), split primes.** A prime `q ≡ 1 (mod 3)` dividing `κ = 8n(m² − n²)` adds the class
   `π_q/π̄_q`.
   - Killing it needs a cubic-residue local condition that depends on `q`.
   - This is a genuine obstruction: within `m = 3, n = k³` the curve has rank 1 for
     `k = 5, 8, 10, 19`, each of which has split primes. So there is no uniform certificate on the
     whole `m = 3` line.
3. **Infinitude of the inert family is open.** It needs infinitely many `k` with
   `k(3 − k³)(3 + k³)` free of primes `≡ 1 (mod 3)`.
   - Heuristically the count up to `K` is about `K/(log K)^{3/2}`, so infinitely many are
     expected.
   - No known result proves this for polynomials of degree above 1.
   - Within the method, this is the exact mathematical input separating `family_three_cube` from
     an unconditional infinite family.
4. **Outside the 3-adic family** the tripling-bound termination does not apply as stated.
   - `19/5` and `64477/67` closed with a different 3-adic measure (`v₃(w)` on `H`).
   - The survey of coprime `m, n ≤ 24` finds many small closable ratios outside the family:
     `1/2, 1/4, 1/5, 5/4, 7/1, 1/10, 1/11, 13/5, 7/11, 9/8, 16/1, 17/1`, …
     - Ratios `1/2` and `2/1` are already excluded by Euler, since the offsets `0, 1, 2, 3` form
       an arithmetic progression.
   - A second uniform termination lemma for `3 ∤ mn` would cover them. It is not done here.

## Survey numbers (PARI, coprime `m, n ≤ 24`)

- 3-adic family: 91 pairs.
  - 42 have rank 0.
  - 32 are closable by this descent (`dim Sel^α = 1`, `Sel^α̂ = 0`).
  - 10 have rank 0 but `dim Sel^α = 3`; the method cannot reach them.
- The family `m = 3, n = k³` for `k ≤ 19`: `dim Sel^α = 1` in every computed case, as
  `S1_cube` predicts.
  - Every inert member (`k = 1, 2, 11, 17`) is closable with rank 0.
  - Rank-1 cases always have a split prime.
