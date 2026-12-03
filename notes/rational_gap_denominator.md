# Rational translations of the §4 gap family

This formalizes the rational part of
[§4](global_descent_mixed_differences.md#4-an-infinite-excluded-family-with-five-prescribed-cubes),
including the local inputs from §§1–2 at `p`, at `3` and at the primes `≡ 2 (mod 3)`. Lean
file: [RationalGapDenominator.lean](../lean/RationalGapDenominator.lean), standard axioms only
([log](../evidence/rational_gap_denominator_lean.log)).

**Setting.** Let `p` be any prime `≡ 2 (mod 3)` with `p ≥ 5`. The first row of roots is
`1, 1+p, 1+3p` and the first column is `1, 1+4p, 1+7p`. These fix the four adjacent cube
gaps. `GapGrid p x` says that the nine rationals `x i j` are positive and satisfy

```
x i j³ = x 0 0³ + rowOff p i + colOff p j,
```

so the grid has exactly these gaps and an arbitrary base. `lcd x` is the least positive
integer clearing all nine denominators, defined by `Nat.find`.

**Results.**

- `rational_split_prime`: `lcd x` has a prime factor `≡ 1 (mod 3)`.
- `rational_bound` is the quantitative version, (6) of the note. Take any split
  `lcd x = I·J` where every prime of `J` is `≡ 1 (mod 3)` and no prime of `I` is. Put
  `κ² = 9` if `3 ∣ lcd x`, and `κ² = 1` otherwise. Then

  ```
  4 p² I^5 < κ² J (1 + 3p).
  ```

  So the split part satisfies `J > 4p² I^5 / (κ²(1+3p))`.

**Proof outline.** The theorems prove four steps.

1. **Primitive numerators (`numerators`).** `y = lcd(x)·x` is a positive integer array
   with `y i j³ = y 0 0³ + W³(rowOff + colOff)`. By minimality of `W = lcd x`, every prime
   of `W` leaves some numerator a unit.
2. **Units (`core_bound`).** At each prime of `W` all nine numerators are units. So are
   they at `p`. If `p ∤ W`, the gap `(1+p)³ − 1 = p(3+3p+p²)` has valuation one, so `p`
   cannot divide them all.
3. **One rectangle (`rect_bound`).** Let `N` divide both gaps, with every prime of `N` equal
   to 3 or `≡ 2 (mod 3)` and the corner a unit there. The identity
   `3HV(b+c) = m·Q(a,b)·Q(a,c)·Q(b+c−a,d)` gives `N² ≤ κ² m`. At `q ≡ 2 (mod 3)` the roots
   agree mod `q` (`root_congr`), so the three norm factors are units. At `3` each factor
   has valuation exactly one (`root_congr_three`, `Q_three`). The rectangle uses
   `N = p·I³`, and `m > 0` comes from `CubeRectangle.mixed_difference_pos`.
4. **Outer rectangle.** The four adjacent mixed differences sum to the outer one. That is
   below the outer horizontal increment `y 0 2 − y 0 0`, whose cube is less than
   `W³((1+3p)³ − 1)`. Hence `4N² < κ² W (1+3p)`.

The corollary takes `J = 1`. If `3 ∤ W`, then `4p² > 1+3p`. If `3 ∣ W`, then `3 ∣ I`, so
`I^5 ≥ 243`.

**Scope.** This covers every `p ≡ 2 (mod 3)` with `p ≥ 5`, every positive base, and every
rational grid with these exact gaps. Integral translations are covered separately in
`MixedGapObstruction.lean`.
