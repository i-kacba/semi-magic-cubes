# Conics through the corner surface node

The difference-secant family in §8 of [the search record](witness_search.md) has a
quotient-plane node at `(a:b:c+d)=(1:1:2)`. Normalize the starting rectangle so `c+d=1`
and put `m=a+b`, `x=a-b`, `c-d=xy`. The conic through the node is

\[
  m=1+(r^2-1)x^2.
\]

The rectangle identity is exactly `y²=r²+A x⁴+B x²` for `x≠0`, with
`A=(r²−1)³/3` and `B=(r²−1)r²`. Both rational points `(0,±r)` lie above the node.
The elliptic model away from exceptional denominators is
`V²=(U+B)(U²−4r²A)`, with `x=2rV/(U²−4r²A)` and `y=Ux²/(2r)−r`.
`B²−4r²A=(r²−1)²r²(4−r²)/3`, so the positive parameters `r=1,2` are singular.
At `r=2` the quartic is `(2+3x²)²`. Euler's original line `p=1` gives this same
rectangle after `x=−q` and rescaling. This is a control for the geometry and was
omitted from the search. [Lean](../lean/WitnessCornerSurface.lean)

## Corner normalization and the obstruction at the node

Write `ℓ=(r²−1)(m²+m+1)` and multiply the eight roots by `xℓ`. For the two difference
secants, the scaled roots are polynomials in the inputs. The first scaled root
on each side limits at `x=0` to a signed `3(1−y)/2` and a signed `3(1+y)/2`.
Since `m³−1=x²ℓ`, the corner numerator written with denominator `(m³−1)³`
has the repeated factor `x³`. After dividing out that factor, a nonzero cube ordinate
over the node would be a sum of two nonzero rational cubes whenever `y≠±1`.
Lean applies Fermat's Last Theorem for exponent three. This rules out a rational
nonzero ninth leading coefficient over those directions. Individual specializations
away from the node remain a separate question. [Lean](../lean/WitnessCornerSurface.lean)

## Finite search

- **Complete box.** All 17 positive reduced `r` of height at most 5 other than 1 and 2,
  every nonzero reduced signed `x` of height at most 32, both ordinates of the quartic,
  and all four secant signs. The Lean certificate clears the square denominator, computes
  the only possible absolute ordinate by integer square root, and proves rejection of
  every positive distinct eight-root specialization. [Lean](../lean/WitnessCornerSurfaceCertificate.lean)
- **Elliptic pilot.** PARI reports rank two at `r=2/5` and rank one on seven of the other
  curves. Testing the returned generators with coefficients `−2,…,2` and torsion translates,
  together with the complete box, gives 52 positive eight-root specializations across signed
  placements. No ninth cube occurred. Generator coverage and these orbit counts are computational.
  [Script](../evidence/WitnessCornerSurface.py)
- **One recognized secant.** Five round-13 forms with only the row in the previous coefficient
  box share the rectangle proportional to `(a,b,c,d)=(93,163,36,172)`. The nodal conic through
  that rectangle has `r=61/35`, `x=−35/104`, `y=68/35`. Starting at this marked point gives
  eight signed abscissae for the first four multiples with torsion translates. Python finds four
  positive placements, all over the original abscissa up to sign. Lean reconstructs the first four
  multiples and their rational 2-torsion translates and certifies rejection of all signed lifts
  of this finite list. [Lean](../lean/WitnessCornerSurfaceSeed.lean)

## Next experiment

Use higher contact with `m=1`, so the two added sides have different pole orders. One explicit
Euler curve is `p=1−3q²/2+Bq³` with positive nonzero rational `B`. PARI series give
`x=q/2+O(q²)` and `m−1=2Bq³+O(q⁴)`. The four rectangle roots start with `3q`.
The row section begins with `3/(2Bq)` in both cells, while the other section begins with `−3`
in both cells. Inverting the latter gives positive signs for small positive `q`. The ninth value
then has a single dominant cube, so the two-pole Fermat argument does not apply. The residual
branch count and existence of a rational specialization on this curve remain open.

## Reproduce

From `src` in the original environment, through the shared slot.

See the [Lean replay instructions](../LEAN.md).
