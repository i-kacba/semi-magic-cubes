# A cubic quotient at fixed diagonal sums

Keep the two reflected secants from R58. In the starting rectangle
$(x,y;u,v)$ fix the diagonal sums $x+v=12$ and $y+u=13$.
The catalogue rectangle $(119,168;378,385)$ has this normalization
after division by 42. The ordinary steps $h=y-x$ and $k=v-u$
vary with $h-k=1$. The R58 weight search fixed both steps.
Scaling the roots multiplies the forced value by a cube, so the
normalization preserves cubeness for diagonal sums in ratio $12:13$.
[R58 construction](WitnessMovingWeight.md) · [Catalogue seed](../lean/SparseGapCompletion.lean)

## Transposition and cubic elimination

The cube rectangle gives
\[
 P(x)=yu=\frac{469+36x(12-x)}{39}.
\]
Both reflected chords have direction $(-13,-12)$ and cubic leading
coefficient $-469$. After reflecting their residual points again,
their two lower roots are
\[
 r=-y+\frac{39(13y^2-12x^2)}{469},\qquad
 c=-u+\frac{39(13u^2-12x^2)}{469}.
\]
Since $y,u$ solve $T^2-13T+P(x)=0$, the normalized roots $469r,469c$
are the linear forms $6122y-d,6122u-d$ with $d=5616x+6097$.
Transposition exchanges these two roots. Their sum and product depend
only on $x$, so $469^3(r^3+c^3-x^3)=F(x)$ for the cubic
\[
 F(x)=305538220400832-160362631929888x+
       27359898799104x^2-1520097539437x^3.
\]
The kernel checks the elimination and nonzero cubic discriminant.
A rational point $(x,z)$ on $z^3=F(x)$ returns to the rectangle
precisely when $169-4P(x)$ is a rational square. The two square
root signs exchange $y,u$ and transpose the resulting grid.
[Elimination and lifting equivalence](../lean/WitnessDiagonalSumQuotient.lean)
· [Cubic and discriminant](../lean/WitnessDiagonalSumQuotientCertified.lean)

## Rational points and physical lifts

Start at the exact quotient point $(6,-2814)$. Do four full rounds
of secants and tangents through the current affine points, retaining
earlier points and identifying exact repetitions. Then take every
secant through the seed and a point in the fourth roster, including
the seed tangent. The kernel checks the restrictions of the cubic to
the lines and proves that the recurrences include every rational
residual intersection on those lines. The leading coefficient of
$F$ is a rational noncube, so the cubic has no rational point at
infinity. The four rounds give cumulative
counts $1,2,3,5,9$ including the seed. The anchored round adds three
new points. Five of the twelve points satisfy $0<x<12$ and $z>0$.
All five have negative rectangle discriminant, excluding a lift even
over the reals in this range of tested points.
[Coverage and exclusions](../lean/WitnessDiagonalSumQuotientCertified.lean)
· [Exact points and tests](../evidence/WitnessDiagonalSumQuotient.scan.jsonl)

The control is on the physical conic of the original rectangle.
Starting at $(x,u-y)=(17/6,5)$, the line of slope $-7/3$ gives
$x=3449/1230$, $y=813/205$ and $u=1852/205$. The steps become
$1429/1230$ and $199/1230$. Both change and the two secants give
eight different positive roots. The rows and columns each sum to
$69900912823263515273827/191970219941703000$ when filled with the
forced value $69747393468668055428107/191970219941703000$, a rational
noncube. The least primitive root is 1,617,581. The example verifies
that changing both steps yields a positive eight-root grid on this slice.
[Control and primitive size](../lean/WitnessDiagonalSumQuotientCertified.lean)
· [Earlier crossing census, §19](witness_search.md)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessDiagonalSumQuotient.kernel.log)
