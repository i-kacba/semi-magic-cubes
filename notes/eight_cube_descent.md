# Kernel-checked descent for `X³ + Y³ = p q Z³`

Lean file: [EightCubeDescent.lean](../lean/EightCubeDescent.lean). It imports `BoundedGapDenominators`
and Mathlib's `ℚ(ζ₃)` infrastructure:

- `three_pid` and `Units.mem` (the six units of `ℤ[ζ₃]`);
- `exists_associated_pow_of_mul_eq_pow'` (cube extraction);
- `exists_add_pow_prime_eq` (Frobenius).

The file uses standard axioms only, with no `sorry`, `native_decide` or new axioms
([log](../evidence/eight_cube_descent_lean.log), a clean sequential build of CubeRectangle →
RationalGapDenominator → BoundedGapDenominators → EightCubeDescent, Lean 4.33.1, no warnings).
Only the elementary descent of [eight_cube_gap_exclusion.md](eight_cube_gap_exclusion.md) is
formalized. Its 3-isogeny rank section is not.

## Main results

| Lean | Statement |
|---|---|
| `no_solution` | primes `p ≡ 5`, `q ≡ 2 (mod 9)`: `A³ + B³ = p q C³` over `ℤ` forces `C = 0` |
| `eight_cube_no_solution` | the case `p q = 5 · 5856689 = 29283445` |
| `no_rational_cubes` | `b³ − a³ ≠ 234267560 = 2³ · 5 · 5856689` for all `a, b : ℚ` |
| `eight_cube_no_rational_grid` | no rational grid `x i j³ = x 0 0³ + a i + b j` with rows `(0, 4118877, 235655784)` and columns `(0, 240597, 1388224)`; any base, any denominators, no positivity |
| `eight_cube_not_fixedGapGrid` | `¬ FixedGapGrid 240597 1147627 4118877 231536907 x` |

## Hypothesis check

The note's argument is correct. One wording fix: "no nonzero primitive solution" is false as
stated, because `(1, −1, 0)` is one. The intended and proved statement is "no solution with
`C ≠ 0`".

All other steps were checked independently, then by the kernel:

- the signs and units;
- the classes of `λ` at the inert prime;
- `9 ∤ p² − 1`;
- the 3-adic valuations;
- the mod-9 tables.

Mathlib's `λ = η − 1` is the note's `−(1 − ζ)`. The sign is absorbed into the cube, so
`A + B = −9 f g (f − g)` here.

## Proof structure

1. **Integer setup** (`inert_sum`, `common_prime`). Reduce to `gcd(A, B) = 1`: a common prime
   also divides `C`, because `p q` is squarefree. Then `p q ∣ A + B` by `root_congr` at
   `p, q ≡ 2 (mod 3)`. If `3 ∤ C`, then `A² − AB + B² = n³`. If `3 ∣ C`, then it is `3 n³` and
   `3 ∣ A + B`.
2. **Cube extraction in `𝓞 K`** (`e0_K`, `e1_K`). The factors `A + Bη` and `A + Bη²` are coprime,
   or are coprime after removing one `λ` from each. The Bezout witnesses are explicit, using
   `3 = −η² λ²`. So `A + Bη = u λ^e γ³`.
3. **Unit at `p`** (`char_eq`, `unit_e0`, `unit_e1`). Take the cube character `x ↦ x^m` modulo
   `p`, with `m = (p² − 1)/3` and `p = 18k + 5`. Frobenius on coordinates `γ = a + bη` gives
   `γ^(3m) ≡ N(γ)^(p−1) ∈ {0, 1}`. Also `χ(λ) = η`, `χ(B) = 1` and `η ≢ 1 (mod p)`. Hence
   `u = ±η²` when `e = 0` and `u = ±1` when `e = 1`.
4. **Case `3 ∤ C`.** Modulo 3, `(f + gη)³ ≡ f³ + g³`, so `A ≡ B (mod 3)`. Modulo 9 with
   `p q ≡ 1`, this is impossible (`mod9_unit`, `decide`).
5. **Case `3 ∣ C`.** Comparing coordinates gives `A = −f³ − g³ − 3f²g + 6fg²` and
   `B = f³ + g³ − 6f²g + 3fg²`. Then `−27 f g (f−g) U³ = p q C³` with `U = f² − fg + g²`, and
   `3U ∣ C` (`dvd_of_cube_dvd`).
6. **Integer descent** (`descent_fg`, `split_descent`). The factors `f, g, f − g` are pairwise
   coprime, each a cube times its share of `p, q` (`factor_form`). If `p` and `q` lie in
   different factors, a `decide` table modulo 9 excludes it (`mod9_split`). Otherwise there is
   a new solution with `0 < |c| ≤ |C|/(3U) < |C|`. Strong induction on `|C|` closes the proof.

## Boundary

- This rules out the fixed gap tuple over `ℚ` at every denominator and every base. That is
  strictly stronger than the denominator results in `NoCubeTranslate`.
- It does not rule out the scale-free family of `ScaleFreeOffsets`. With integer scale `L`, the
  needed curve is `X³ + Y³ = d L Z³`, which is covered only when `L` is a rational cube.
- No other gap tuples are affected.
