# Ninth-root sections with moving diagonal sums

Normalize the first diagonal sum to $1$, write the second as
$\mu$, and put $t=v-x$, $b=u-y$ and $k=\mu^3-1$.
The R61 rectangle equation is $3t^2-3\mu b^2=k$.
The positive branch inspected here has $0<t<1$, $k>0$ and
$k<3t^2$. The equality $k=3t^2$ would give $y=u$.
[Two reflected secants](WitnessDiagonalRatios.md)

Eliminate $b^2$ from the numerator of the forced ninth cell.
If the ninth root multiplied by $2k$ is $z$, its equation is
\[
 z^3=F(t,k)=
 (k^3+72k^2+270k+216)t^3-3k^3t^2
 -(21k^3+72k^2+54k)t-k^3.
\]
This keeps both $k$ and $t$ variable. The equal-sum locus
$k=0$ gives $z=6t$ and makes the reflected secant denominator zero.
The diagonal locus $t=0$ gives $z=-k$ and repeats the seed roots
$x=v$.
[Quotient and degenerations](../lean/WitnessMovingDiagonalSections.lean)

## Tangent in the changing-ratio direction

Fix $t>0$ temporarily and take the tangent to the cubic in
$(k,z)$ at $(0,6t)$. Its equation is
\[
 z=6t+\frac{5t^2-1}{2t}k.
\]
The residual after the double root satisfies
\[
 D(t)k+36t^2(3t^2+1)^2=0,\qquad
 D(t)=117t^6+24t^5+93t^4+8t^3+15t^2-1.
\]
For $t>0$, $D(t)\ge-1$. Any residual with $k>0$ therefore
has $k\ge36t^2$, contradicting the rectangle's real lift
condition $k\le3t^2$. This excludes the entire positive
branch of the tangent moving across diagonal sums. The
earlier quotient group-law sections moved along a fixed
diagonal-sum ratio.
[Global tangent exclusion](../lean/WitnessMovingDiagonalSections.lean)
· [Earlier sections](witness_search.md)

## Nine linear sections

Take $z=6t+\rho k$. The choice $\rho=-1$ includes both
degenerate loci. Eight further choices are the tangent slopes
$(5t_0^2-1)/(2t_0)$ at
$t_0\in\{1/5,1/4,1/3,1/2,2/3,3/4,4/5,5/6\}$.
After removing $k=0$ the equation is quadratic in $k$.
The linear coefficient $18t(\rho^2+4-4t^2)$ is positive for
$0<t<1$, so there is no identically zero specialization.

Each section covers every reduced $t=a/n$ with $0<a<n\le48$.
There are 711 values of $t$ and 6,399 section–parameter pairs.
The residual quadratic has 16 rational roots across this scope.
Eight have $k=0$. The other eight are the tangent residuals at the
eight marked $t_0$ and all lie outside $0<k<3t^2$. The section
through both degenerate loci contributes zero rational residuals
in the finite scope. Lean checks the exact roster via the
quadratic formula after clearing denominators.
[Coverage and exact roster](../lean/WitnessMovingDiagonalSectionsCertified.lean)
· [Scan](../evidence/WitnessMovingDiagonalSections.scan.jsonl)

## Chords from a repeated-row family

An independent starting family has $\mu=q^2$ for $1<q^3<2$.
Write $s=q^3$. Take
\[
 x=(2-s)/3,\quad y=(2s-1)/(3q),\quad
 u=(s+1)/(3q),\quad v=(s+1)/3.
\]
The ratio makes the reflected chord tangent at its reflected
second endpoint, giving the repeated row $(u,v,e)$.
The ninth root is $e$, so this is a family on the full cube cover
with known repetitions. The marked quotient point has
$t=(2q^3-1)/3$ and $z=(k+6)t-k$ for $k=q^6-1$.
The line from the diagonal point $(0,-k)$ to this mark factors as
\[
 ((k+6)t-k)^3-F(t,k)
   =6k(k+3)t\bigl(4(k+1)-(3t+1)^2\bigr).
\]
Besides the diagonal and the repeated-row mark its only residual
has $t=(-2q^3-1)/3<-1$. It gives a negative rectangle root.

Use the three marked intersections as fresh tangent origins.
For each reduced $q=a/n$ with $n<a<2n$, $a^3<2n^3$ and
$1\le n\le28$, take the three tangent residuals, the three chords
from the repeated-row mark to those residuals, and all six
unordered residual pairs including tangents. Check each resulting
point for the strict physical window, rational discriminant square,
then all nine positive distinct roots. The ratio varies with $q$ and
the ninth cube is imposed by the chord law before lifting.
There are 61 ratios and 732 operations. Of the resulting
points, 671 miss the positive window. The other 61 return
the repeated-row mark on the line through that mark and
its tangent residual. For example, $q=5/4$ returns
$(t,k,z)=(31/32,11529/4096,750327/131072)$, with positive
roots, six equal sums and the third row repeated. The crossed pairs of
tangent residuals give zero square-discriminant points in the
positive window.
[Chord coverage and repeated roots](../lean/WitnessMovingDiagonalSectionsRepeat.lean)
· [Finite verification](../lean/WitnessMovingDiagonalSectionsCertified.lean)

## Reproduction

Run in the original environment through the shared slot at the pinned checkout.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessMovingDiagonalSections.kernel.log)
