# Cube translates with a free scale

Lean file: [ScaleFreeOffsets.lean](../lean/ScaleFreeOffsets.lean). It imports
[NoCubeTranslate.lean](../lean/NoCubeTranslate.lean) for the cube mask and `noTranslate`, and
`ResearchClaims` for `SortedRootGrid`. It uses standard axioms only, with no `sorry` or
`native_decide` ([log](../evidence/scale_free_offsets_lean.log)). The log is a clean sequential build of
CubeRectangle → RationalGapDenominator → BoundedGapDenominators → NoCubeTranslate →
ResearchClaims → ScaleFreeOffsets on Lean 4.33.1, and the certificates take about 20 s. The
tables come from [scale_free_offsets.py](../evidence/scale_free_offsets.py)
([output](../evidence/scale_free_offsets.log)).

## Setting

[no_cube_translate.md](no_cube_translate.md) fixed the absolute gaps. Here only their ratios
are fixed. An integer grid has

```
y i j³ = y 0 0³ + M·a i + N·b j
```

with patterns `a = (0, V₁, V₁+V₂)` and `b = (0, H₁, H₁+H₂)`. The base `y 0 0` is arbitrary, and
so are the integer multipliers `M`, `N`. There is no positivity or distinctness assumption.
Fixing all four ratios gives the common scale `M = N = L`. Fixing only `H₁:H₂` and `V₁:V₂`
leaves independent axis scales.

## General results

- **`not_class`.** Let `p` be prime with `M ≡ c·u³` and `N ≡ m·u³ (mod p)`, where `u ≢ 0`.
  Dividing the grid by `u` gives a translate `t + c·a i + m·b j` that is a cube in all nine
  cells. So a kernel check that the list `sums a b c m` has no cube translate rules out that
  pair of classes. The multiplier enters only through its cube class.
- **Class cover.** `covers p reps` checks pairs `(c, c⁻¹)` that cover every nonzero residue as
  `c·u³`. `covers_sound` proves it.
- **Divisibility.**
  - `dvd_of_classes`: if every class of the common scale is excluded, then `p ∣ L`.
  - `cube_of_classes`: if every class except the cube class is excluded, then `L` is a cube mod
    `p`, with `0` allowed.
  - `dvd_of_pairs`: if every class of `M` paired with every nonzero ratio is excluded, then
    `p ∣ M` or `p ∣ N`.
- **Transfer (`common_scale`, `axis_scale`).** Take an additive integer grid whose gaps equal a
  rational `r` times the pattern. If the pattern is primitive, then `r` is an integer and the
  grid has the integer form above. Primitivity is supplied as Bezout coefficients: a four-term
  identity for the common scale, a two-term identity per axis. That is how the gcd of the
  integer offsets enters. With a non-primitive pattern, `r` may be a fraction whose
  denominator divides the gcd, and nothing is claimed for it.

## Eight-cube ratios

The rows have `H = (240597, 1147627)`, with gcd 1. The columns have
`V = (4118877, 231536907) = 3591·(1147, 64477)`. The gcd of all four is 1.

**Common scale (`eight_scale`, `sorted_common_scale`).**

| Primes | Conclusion | Certificate |
|---|---|---|
| 31, 37, 73, 97, 103, 157, 181, 193, 211, 229, 241, 271, 283, 313, 331, 337, 367, 379, 397, 421, 433 | all three classes excluded, so `p ∣ L` | `fullTable` |
| 13, 43, 61, 67, 79, 109, 127, 139, 151, 163, 199, 223, 277, 307, 349, 373, 409 | only the cube class survives: `L` is a cube mod `p` | `cubeTable` |
| 7 | the class `2·u³` is excluded: `L ≢ 2, 5 (mod 7)` | `noTranslate 7 …` |

The only other split prime below 434 is 19, and it excludes no class of the common scale. Hence the product
`1440089504613844538810842192961420432132281485001` of the 21 primes divides `L`.

For a sorted integer grid with rational common scale `r`, `r` is that integer `L` and
`L ≥ 1.44·10⁴⁸`. A rational grid reduces to this by multiplying by any common denominator `D`,
which replaces `r` by `D³r`. The 21 primes are the same ones as in the fixed-gap case: there
the scale is `W³`, so only the cube class was needed.

**Independent axis scales (`sorted_axis_scales`).** This is the stronger extension: it fixes only
the two axis ratios, as in `ResearchClaims.FixedTwoRatiosFinite`. Row scale `N` and column
scale `M` are taken against the primitive patterns `(240597, 1147627)` and `(1147, 64477)`, so
both are integers. The kernel excludes every pair (class of `M`, ratio `N/M`) at 19 and 73
(`pairTable`). Hence `19 ∣ M` or `19 ∣ N`, `73 ∣ M` or `73 ∣ N`, and `1387 ∣ M·N`.

## Script facts, not formalized

- With independent axis scales, 19 and 73 are the only split primes below 4000 that exclude
  every pair.
- With the common scale, the smallest multiplier `k` such that `L = 1440089504613844538810842192961420432132281485001·k`
  also passes the restrictions at the 17 cube primes and at 7 is `161428049`. That would raise
  the lower bound to about `2.3·10⁵⁶`. Certifying it needs a scan over `1.6·10⁸` values of
  `k`, so it is not done.
- Most split primes up to 3000 exclude all three classes of `L`, as expected for nine
  conditions of probability about 1/3 each against `p` translates. Translates become common
  only for `p` well above `3⁹ ≈ 2·10⁴`. A larger certified set would raise the lower bound at
  a kernel cost linear in the sum of the primes. It is not needed for the results above.
