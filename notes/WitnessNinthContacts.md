# Cubic contacts on the ninth-root curve

Keep two complete translated lines from each of the R51 controls and from the
catalogue pair $(32,135,183)$, $(129,166,202)$. In the sorted coordinates the
two lines have common gaps $0<H<K$. Varying the start $t=x^3$ of the third
line along $y^3-x^3=H$ preserves eight cubes. The last value is $t+K$. The
Latin permutation in `WitnessGapJoin.square` takes one start and one offset
from each of the three positions in every row and column. Each sum is the
sum of the three starts plus $H+K$. The third start is free to move on the
given curve. No complement-product level is imposed.
[Complete line inputs](WitnessProjectiveShift.md) · [Square construction](../lean/ThreeRationalTranslates.lean)

## Contact range

Require the ninth root on the two-shift cover
$y^3-x^3=D$, $z^3-x^3=E$. Use in turn each physical root as the denominator
$z$, keeping the two remaining labels in increasing order. The gaps $D,E$
follow those labels. Exchanging the numerator labels preserves both
$u=xy/z$ and $v=2x^3+D-u^3$. The chart equation is
\[
 v^2=F(u)=u^6+(4E-2D)u^3+D^2.
\]
At a positive lift, $t=(v+u^3-D)/2$, and the three values are
$t,t+D,t+E$. The equation gives $t(t+D)=u^3(t+E)$, so two rational
cube roots recover the third as $xy/u$.
[Exact lifting criterion](../lean/WholeSquareShiftLift.lean)

Use the two complete lines as marked points with distinct nonzero abscissae
$a,b$ and nonzero ordinates. For both relative ordinate signs interpolate
the cubic $p$ with the following four conditions in each case.

| Contact multiplicities | Interpolation conditions |
| --- | --- |
| 2,2 | Values and first derivatives at both marked points |
| 3,1 | Value and first two derivatives at $a$, value at $b$ |
| 1,3 | Value at $a$, value and first two derivatives at $b$ |
| 2,1,1 | Value and first derivative at $(0,D)$ or $(0,-D)$, values at $a,b$ |

Simultaneous sign reversal of all ordinates replaces $p$ by $-p$ and gives
the same $F-p^2$. Reversing the order of the marks interchanges the 3,1 and
1,3 cases. With the two relative signs and both zero marks this gives ten
cubics per chart, three charts per pair and 90 cubics in total. R41–42
interpolated parabolae on step-ratio quartics. R52 used the projection to
the diagonal plane cubic, and R53 used elliptic orbits at fixed complement
products. This scope uses the shifted genus-two sextic itself.
[Earlier quartic contacts](WitnessParabolicResidual.md) · [Plane projection](WitnessProjectiveShift.md) · [Common products](WitnessCommonProduct.md)

## Result

The kernel verifies that the product of the four forced factors divides
$F-p^2$ in every case. The remaining polynomial has degree at most two,
is nonzero, and has no rational root in any of the 90 cases. At the two
old abscissae both ordinates are checked separately, with the old starts
removed by value equality. Of the 36 marked branches, six give a distinct
start with all three values positive. Each fails the simultaneous rational
cube test. At $u=0$ a positive physical lift is impossible.
`no_complete_line` excludes a distinct positive full line from every contact
in this scope. Other rational points on the shifted sextics and other
interpolants remain open.
[Residual root coverage](../lean/WitnessNinthContacts.lean) · [Finite certificate](../lean/WitnessNinthContactsCertified.lean)
· [Exact scan](../evidence/WitnessNinthContacts.scan.jsonl)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessNinthContacts.kernel.log)
