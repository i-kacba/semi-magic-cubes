# Primes forced by a missing cube translate

Lean file: [NoCubeTranslate.lean](../lean/NoCubeTranslate.lean), imports
[BoundedGapDenominators.lean](../lean/BoundedGapDenominators.lean). Standard axioms only, no `sorry`
or `native_decide` ([log](../evidence/no_cube_translate_lean.log), a clean sequential build of
CubeRectangle → RationalGapDenominator → BoundedGapDenominators → NoCubeTranslate, Lean 4.33.1).

**Setting.** The setting is `FixedGapGrid H₁ H₂ V₁ V₂ x`, as in
[bounded_gap_denominators.md](bounded_gap_denominators.md). It has nine distinct positive
rationals with `x i j³ = x 0 0³ + a i + b j`, where `a = (0, V₁, V₁+V₂)` and
`b = (0, H₁, H₁+H₂)`. `W = lcd x`.

**General criterion.** Suppose that for every `t ∈ ZMod p` some `t + a i + b j` is not a cube
in `ZMod p`. Then `p ∣ W`. This is `dvd_of_no_translate` for the integer form and
`rational_dvd_of_no_translate` for the rational form.

The proof takes the primitive numerators `y = W x`, with `y i j³ = y 0 0³ + W³(a i + b j)`. If
`p ∤ W`, put `w = W⁻¹` in `ZMod p`. Then `t = (y 0 0·w)³` is a translate whose nine shifts are
the cubes `(y i j·w)³`. No case analysis on `p` is needed. For `p ≡ 2 (mod 3)` and `p = 3`
every residue is a cube, so the criterion only ever applies to split primes.

**Certificate.** Two definitions and one lemma make the check kernel-friendly:

- `cubeMask p` is the bit mask of the cube residues.
- `noTranslate p s` checks that every `t < p` has some offset `o ∈ s` with bit `(t+o) % p` clear.
- `noTranslate_sound` proves that a passing check gives the hypothesis of the criterion.

The kernel's GMP-accelerated `Nat` operations evaluate the check.

**Eight-cube gaps** `(240597, 1147627)`, `(4118877, 231536907)`. The offsets match
`FixedGapGrid 240597 1147627 4118877 231536907` directly, with no transpose. Columns are
`b = (0, 240597, 1388224)` and rows are `a = (0, 4118877, 235655784)`. The nine sums are
`eightSums`, tied to `offs` by `eightSums_offs`.

| Lean | Statement |
|---|---|
| `eight_checks` | `decide +kernel`: no cube translate modulo each of the 21 primes 31, 37, 73, 97, 103, 157, 181, 193, 211, 229, 241, 271, 283, 313, 331, 337, 367, 379, 397, 421, 433 |
| `eightPrimes_prime` | each listed number is prime and `≡ 1 (mod 3)` |
| `eight_cube_prime_dvd` | each listed prime divides `lcd x` |
| `eight_cube_prod_dvd` | their product `1440089504613844538810842192961420432132281485001` divides `lcd x` |
| `eight_cube_lcd_ge` | `lcd x ≥ 1440089504613844538810842192961420432132281485001`, about `1.44·10⁴⁸`, with no assumption on split primes |
| `eight_cube_not_two_split` | no factorization `lcd x = I·A·B` with `I` free of primes `≡ 1 (mod 3)` and `A`, `B` each `1` or a prime power (`SplitPower`) |

The last theorem needs only 31, 37 and 73. All three divide `A·B`, but `A` and `B` together
have at most two distinct prime factors (`eq_of_dvd_splitPower`). It also needs neither
`B ≤ A` nor the spacing bound `eight_cube_bound`. So the eight-cube exclusion with at most
two split primes, previously a script result, is now a theorem.

**Script facts, not formalized.** An independent Python enumeration agrees with the
parent's pilot. The 21 listed primes are exactly the primes `≤ 433` with no cube translate of
the nine offsets. Every smaller prime outside the list has one. The Lean theorems use only
the listed primes and do not depend on this completeness.

**Build cost.** The certificate and file check in about 5 s once the imports are built. The
whole four-module chain takes under a minute.
