# Denominators with at most two split primes

This formalizes the general part of
["A denominator bound with at most two split primes"](global_descent_mixed_differences.md#a-denominator-bound-with-at-most-two-split-primes).
Lean file: [BoundedGapDenominators.lean](../lean/BoundedGapDenominators.lean), standard axioms only
([log](../evidence/bounded_gap_denominators_lean.log)).

**Setting (`FixedGapGrid`).** Fix positive integer adjacent gaps `H₁, H₂` along the rows
and `V₁, V₂` along the columns. The total cube span is `T = H₁+H₂+V₁+V₂`. Take nine
distinct positive rationals with

```
x i j³ = x 0 0³ + a i + b j,   a = (0, V₁, V₁+V₂),   b = (0, H₁, H₁+H₂).
```

`W = lcd x` is the least common denominator of the roots, as in
`RationalGapDenominator`. Let `I ∣ W` have no prime factor `≡ 1 (mod 3)`, and put `c = 3`
if `3 ∣ I`, `c = 1` otherwise (`cOf`).

**Results.** The bounds are stated with cubes, so no cube root appears.

| Statement | Lean | Meaning |
|---|---|---|
| `(8 I³)³ < c³ W³ T` | `inert_spacing` | the nine scaled roots agree mod `I³/c` |
| `(2 I³ p^{3e})³ < c³ W³ T` for a prime `p ≡ 1 (mod 3)` with `p^e ∣ W`, `e ≥ 1` | `split_spacing` | three scaled roots agree mod `p^{3e}` |
| `W = I·A·B` with `A ≥ B`, each `1` or a power of a prime `≡ 1 (mod 3)`, gives `64 W³ < c⁶ T²` | `two_split_bound`, `rational_two_split_bound` | at most two split primes, i.e. `W < c² T^{2/3}/4` |
| for `A > 1` also `(2 I² A)³ < c³ T` | same | the per-prime bound |

**Proof ingredients.** Each ingredient is an explicit lemma.

- **Numerators (`scaled_of_rational`).** `y = W x` is a positive injective integer array
  with `y i j³ = y 0 0³ + W³(a i + b j)`. By minimality of `W`, every prime of `W` leaves
  some numerator a unit, hence all of them (`Scaled.units`).
- **Real span (`Scaled.bounds`, `Scaled.span`).** All roots lie in `[y 0 0, y 2 2]`, and
  `(y 2 2 − y 0 0)³ < W³ T`.
- **Inert and 3 (`Scaled.inert_congr`).** From `I³ ∣ (u−v)·Q(u,v)`: at primes
  `≡ 2 (mod 3)`, `Q` is coprime to `I`; at 3, `Q = 3k` with `3 ∤ k`. So `I³/c ∣ u − v`.
- **Split (`Scaled.split_class`).** The nine residues mod `p` lie among the at most three
  roots of `X³ = y 0 0³` in `ZMod p`. The pigeonhole principle gives three cells with one
  residue, and since `Q` is a unit there they agree mod `p^{3e}`.
- **Spacing (`spread`).** `n` integers pairwise congruent mod `K` inside `[lo, hi]` satisfy
  `(n−1)K ≤ hi − lo`. The moduli `I³/c` and `p^{3e}` are coprime.

**Eight-cube example.** The gaps are `(240597, 1147627)` and `(4118877, 231536907)`, with
`T = 237044008`. `eight_cube_bound` gives `64 W³ < c⁶ T²` for any rational grid with these
exact gaps and at most two split primes. So `W ≤ 861790` (`c = 3`) or `W ≤ 95754` (`c = 1`).
The per-prime form `(2I²A)³ < c³T` is the box searched by
[bounded_denominators.py](../evidence/bounded_denominators.py).

**Exclusion.** The exclusion is proved in
[NoCubeTranslate.lean](../lean/NoCubeTranslate.lean) ([note](no_cube_translate.md)) by a different
route. No translate of the nine offsets is a set of cubes modulo 31, 37 or 73, so all three
divide `W`. That is impossible with at most two split primes (`eight_cube_not_two_split`).
This needs neither this bound nor the script's pair enumeration. The same check over 21
primes gives `W ≥ 1.44·10⁴⁸` for every rational grid with these gaps (`eight_cube_lcd_ge`).
