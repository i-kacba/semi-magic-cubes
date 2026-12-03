# Cubic contact with Euler's degenerate ellipse

Set `p=1−3q²/2+Bq³` with `B,q>0`. Take the row `M₀−M₁` and the column
`−M₀′+M₁′`. After canceling the contact at `q=0`, the eight roots are
polynomials divided by `W=2qJ(m²+m+1)`, where `H=−3/2+Bq`, `J=2B+qH²`
and `m=1+q³J`. Lean proves `W>0` and identifies each cleared polynomial
with the corresponding Euler cubic or secant root. The normalized corner
numerator `G` has `G(B,0)=18³`. [Lean](../lean/WitnessCornerTangent.lean)

## Ramification and the first forced correction

For all 19 reduced positive `B` of height at most 5, PARI finds a squarefree
numerator of degree 84. Each denominator factor has exponent three and the
pole at infinity has order 36. Riemann–Hurwitz gives 84 branch points and
genus 82 in each case. The factorization and genus calculation are
computational results. Exceptional parameters outside this list are unclassified.

The dominant root `u` begins with `3/(2Bq)` and the first correction for a
corner root would be `z−u=4B²q²+O(q³)`. Forcing `z=u+4B²q²` gives an exact
polynomial equation whose residual polynomial, after dividing by `q⁴`, has
degree 71 on each of the 19 fibers. PARI finds no positive rational root.
Seventeen of the fibers have a prime at which the residual polynomial has
no projective root. Factoring the other two gives one rational root in total,
`q=−1/2` at `B=1`, where `W=0`. These computations are separate from the
Lean certificate for the height box. [Script](../evidence/WitnessCornerTangent.py)

## Complete height box

Tested every reduced positive `B` of height at most 5 and reduced positive
`q` of height at most 36. Of 15,029 pairs, 19 have `Bq=3/2`, which gives
the earlier line `p=1`. For every other pair Lean proves that even the
normalized corner value is not a rational cube. The certificate evaluates
one integer polynomial after removing rational denominators by a cube scale
and checks its residues using separately verified tables of cubic residues.
[Integer scaling](../lean/WitnessCornerTangentInteger.lean) · [Certificate](../lean/WitnessCornerTangentCertificate.lean)

The exact Python search found 4,373 sets of eight positive distinct roots
with positive corners and no witness. Exactly one unordered primitive set
matches the 4,315 saved round-13 examples. The two smallest controls absent
from that list, by largest root, are below. Their layout is the additive
grid with the listed value in the last cell. Lean verifies the roots and
values and that the corners cannot be cubes. [Controls](../lean/WitnessCornerTangentCertificate.lean)

```text
B=3/5, q=1/2
  1959630  651636  2691540
  2299614 1699920  2889864
  4211239 4070335  C=86657647165723161919

B=1, q=1/2
  2623820  697275  3925400
  3269445 2582500  4261125
  4430469 4106344  C=129387980140741883709
```

## Next experiment

Fix the common sum to the cube `1` and construct a four-cycle of intersecting
triples on the Fermat cubic surface. There is a concrete starting edge at
`1/2`. The other two roots can be `2/3,5/6` or
`4381019/9979560,9226981/9979560`. Both pairs sum in cubes to `7/8`,
as checked by `cube_sum_edge` in Lean. The second pair comes from `3P` on
the elliptic model of the section. Use the other four root coordinates
to choose the two adjacent elliptic sections, and test equality of the
fourth intersection before attempting the missing corner. [Starting edge](../lean/WitnessCornerTangentCertificate.lean)

## Reproduce

From `src` in the original environment, through the shared slot.

See the [Lean replay instructions](../LEAN.md).
