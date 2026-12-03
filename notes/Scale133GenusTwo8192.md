# The scale-133 H₁ sieve through 8192

For the row equations `b³=a³+152551w³` and `c³=a³+8727992w³`, the admissible coefficient pairs at **every level 128, 256, 512, 1024, 2048, 4096 and 8192** are exactly `(0,0), (1,0), (0,1)`. The first pair is realized projectively by `(1,1,1,0)`; the other two by `(24,55,206,1)` and `(115,178,619,3)`. Here admissibility means that the same coefficient pair represents the reduced row in the two specified places at the relevant prime and satisfies the previous level's local conditions. These finite statements and their realizations have kernel proofs without a rank hypothesis. [All local levels](../lean/Scale133GenusTwo8192LocalLevels.lean) · [Realizations at 8192](../lean/Scale133GenusTwo8192Result.lean) · [Kernel transcript](../evidence/Scale133GenusTwo8192_kernel.log)

| Prime | Starting level | Final level | Candidate pairs across the three branches | Surviving pairs | Field abscissae covered by the atlas |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16927 | 128 | 512 | 48 | 3 | 16927 |
| 49297 | 512 | 8192 | 768 | 3 | 49297 |

For `E: Y²=X³+(3X−k)²`, with `k=4(8727992−152551)/152551`, the atlas checks each field abscissa. A nonsquare witness excludes both ordinates or a sum of two certified points gives one ordinate and negation gives the other. The kernel proves that 16896 and 24576 annihilate the respective full elliptic reductions. Multiplying by 33 and 3 therefore removes the unknown multiple of 512 and 8192. The row check covers every cube start, every possible value of `u=ab/(cw)` and the exceptional charts. It compares exact pairs of Mathlib elliptic points at the two places. [Finite group and scalar multiplication](../lean/Scale133GenusTwo8192Atlas.lean) · [Row coverage and coefficient test](../lean/Scale133GenusTwo8192Rows.lean)

For intermediate levels, the certificate expresses each atlas tile multiplied by the lower level and the projection scalar, on either coordinate axis of the pair of local groups, as a combination of the two lower-level anchor multiples. This extends every local representation at an intermediate divisor to the endpoint with its two digits preserved. Consequently the endpoint exclusion proves the intermediate exclusions with no global assumption and no extra field-wide sieve. [Tile certificates](../lean/Scale133GenusTwo8192Saturation.lean) · [Local extension](../lean/Scale133GenusTwo8192Intermediate.lean)

## Consequences for scale-133 rows

For every compatible rational base, the canonical primitive numerator product `abc` is coprime to `59058011815942256437 = 16927·49297·1999·4789·7393`. This follows from the integer gap equations and reducedness alone. At each of the five primes, the three starts `0, −152551, −8727992` cannot occur when `w` is a unit. If a prime divides `abc`, the gap equations force it to divide all four coordinates. [Primitive and compatible row theorems](../lean/Scale133GenusTwo8192Numerators.lean)

For a row with compatible coefficient representations at the ten checked primes, the three branches give these concrete conclusions.

| Pair | Divisibility or congruence |
| --- | --- |
| `(0,0)` | `78015633608859720753277 ∣ w` |
| `(1,0)` | `103ab ≡ 660cw (mod 330864131548608111223857009227863387)` |
| `(0,1)` | `1857ab ≡ 20470cw (mod 330864131548608111223857009227863387)` |

For an unknown positive row, the global mod-two upper bound and the ten pairs of specialization maps give `w > 10^9` using just these checked divisors. [Certified divisors and bound](../lean/Scale133GenusTwo8192Extra.lean)

## Inputs still needed for an unconditional bound of 10¹⁸³

1. On the first elliptic quotient over `F = ℚ(∛152551)`, prove `#(E(F)/2E(F)) ≤ 4`. Finite generation, rank at most two and trivial rational 2-torsion are one sufficient route. The existing certificate at 1321 supplies independence of the two anchors modulo 2 once the specialization maps are given. Repeated doubling supplies all required coefficient representations. An integral Mordell–Weil basis and a saturation argument at odd primes are unnecessary for this implication. [Mod-two span](../lean/Scale133GenusTwoLocalParity.lean) · [Global-to-local implication](../lean/Scale133GenusTwo8192Extra.lean)
2. For the arithmetic group, construct the two good-reduction homomorphisms above each of `571, 1213, 1321, 1741, 3517, 16927, 49297, 1999, 4789, 7393`. Identify the reductions of the row and both marked points with the stated charts, including the projective cases. The formal theorem accepts these maps as hypotheses on a common abelian group. [Specialization interface](../lean/Scale133GenusTwo8192Bridge.lean) · [Ten-prime interface](../lean/Scale133GenusTwo8192Extra.lean)
3. On the three respective branches, prove the remaining prime products divide `w`, `|103ab−660cw|` and `|1857ab−20470cw|`. The branch lists now have **46, 79 and 80** prime factors, with **91** distinct primes in their union. The formal lists give every prime by branch. Lean proves primality, strict ordering, union size and the identities with the exact residual cofactors. To discharge these hypotheses by the external sieve's route, the residual primes still need local branch checks and compatible specializations. [Explicit prime lists](../lean/Scale133GenusTwo8192Factors.lean) · [Exact residual products](../lean/Scale133GenusTwo8192Residual.lean) · [Conditional height theorem](../lean/Scale133GenusTwo8192Extra.lean)

The old level-128 residual counts were 51/84/85. The two lifting primes reduced them to 49/82/83, and the three additional primes 1999, 4789 and 7393 supply the remaining improvement. The height theorem applies to positive rows other than the two known starting cubes. The integral bound, nonzero abscissa separations and numerical height conversion were already formalized. [Original height conversion](../lean/Scale133GenusTwoHeight.lean) · [Unknown compatible bases](../lean/Scale133GenusTwoLocalHeight.lean)

## Reproduction

In this directory, `python3 -B Scale133GenusTwo8192Generate.py` reproduces the 90 sources containing field witnesses and closed checks. The kernel transcript gives the pinned Lean 4.33.1 version, source and object SHA-256 values, sequential command, axiom reports and peak sampled RSS plus swap. Each proof report uses only `propext`, `Classical.choice` and `Quot.sound`. The previous level-128 modules are imported from their checked build. [Generator](../evidence/Scale133GenusTwo8192Generate.py) · [Intermediate transcript](../evidence/Scale133GenusTwo8192_512.log) · [Final transcript](../evidence/Scale133GenusTwo8192_kernel.log)
