# Complementary cube differences at secant denominators

R39 uses lines 13 and 14 of [seeds-20000.txt](../evidence/seeds-20000.txt). Their
two translated triples are `(92,99,291),(29,60,288)` and
`(95,102,134),(23,60,116)`. R34–R36 fixed the `b=2241` seeds
and transposed secant controls. R37–R38 fixed the `(10621,6229477)`
seed and its transposed extension. The saved-seed
certificate covers denominator 1. This search uses only denominators
greater than 1. [Earlier integer scope](saved_seed_completion.md)

For aligned triples `(a,b,c),(d,e,f)` with successive cube differences
`H,J>0`, the target third triple `(X,Y,Z)` produces the cube-value grid

```text
 f³  b³  X³
 a³  Z³  e³
 Y³  d³  c³
```

`six_sums_iff` proves that its six sums agree exactly when
`X³+H=Y³` and `Y³+J=Z³`. For each curve separately, use its two
marked points `(y,x)` and their two reflections `(-x,-y)`. Take
all affine third intersections of the secants and tangents through
these four points, omitting directions with zero cubic coefficient.
The denominator generator takes the union of the reduced denominators
of positive pairs from those two sets, discarding denominator 1.
It uses one round. The generated points select the denominators. The
subsequent search includes **all** positive representations on both
curves at every selected denominator, at unrestricted numerator height.
[Generator and search theorems](../lean/WitnessComplementaryGapKeys.lean)

## Exact intersection

The three roots of a full completion have the same reduced denominator
`s`, since both cube differences are integers. On each curve, with gap
`G ∈ {H,J}`, clearing `s³` gives `B³-A³ = Gs³` and
`gcd(A,s)=1`. Every positive solution has `t=B-A>0` dividing
`Gs³`. Enumerate the divisors from the verified prime factorization and
recover the only possible `A` from
`4(Gs³/t)-t²=3(2A+t)²`. Check the cubic equality and coprimality.
Join the two lists at the common middle numerator, which is equivalent
to matching the middle cube on this scale. The scan also tests the
forced missing cube directly from each pair after checking positivity,
distinctness, and the six sums.

| Saved seed | Adjacent cube differences `H,J` | Denominators from `H` | Denominators from `J` | Pairs on `H,J` | Full joins |
|---|---|---|---|---|---|
| 13 | 191611, 23671872 | 921, 1748987 | 7 | 2, 1 | 0 |
| 14 | 203833, 1344896 | 6, 1918583 | 1677 | 2, 1 | 0 |

At every selected denominator exactly one roster is nonempty and contains
one pair. There is no full completion for either seed at these six
denominators. The exclusion is for the stated placement of the fixed
cells and the stated denominator sets. [Seed 13 scan](../evidence/WitnessComplementaryGapKeys.13.scan.jsonl)
· [Seed 14 scan](../evidence/WitnessComplementaryGapKeys.14.scan.jsonl)

## Eight-cube control

Seed 13 at denominator 7 has `Y=15012/7`, `Z=15024/7` and
`X³=(15012/7)³−191611`. The latter value is positive and is
not a rational cube. The eight specified roots are positive and distinct,
and all six sums agree with the forced value. The complete left roster
at denominator 7 is empty. This refutes the proposed implication that a
denominator permitting a positive eight-cube completion from the larger
adjacent gap must also admit a positive representation of the smaller
gap at that denominator, even with a different middle root.
[Control and exclusion](../lean/WitnessComplementaryGapKeys13.lean)

## Certificate and reproduction

`points_exact` and `keys_exact` specify the generator. `pairs_exact`
and `joined_exact` specify the complete intersection. In each seed
module, `checked` verifies every prime, factorization, exact pair
list, and empty join. `no_completion` takes arbitrary positive
rational roots at any generated denominator. [Seed 13](../lean/WitnessComplementaryGapKeys13.lean)
· [Seed 14](../lean/WitnessComplementaryGapKeys14.lean)
· [Pin, SHA-256 and axioms](../evidence/WitnessComplementaryGapKeys.kernel.log)

From `src` in the original environment with the shared lease active and Formal
Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).

An independent finite generator can use the reduced step ratio
`r=(Z−Y)/(Y−X)`. Write `t=Y−X` and `A=X/t`. Then
`H/t³=3A²+3A+1` and `J/t³=r(3(A+1)²+3r(A+1)+r²)`.
For each positive rational `r` with bounded numerator and denominator,
solve the resulting quadratic (or linear equation) in `A` and test
`t³=H/(3A²+3A+1)` exactly. The generator bounds a projective ratio
and lets the root denominators be determined by the equations.
