# The square-discriminant cover of the R59 cubic

The base curve is $z^3=F(x)$ from R59. The quadratic condition is
$b^2=D(x)$, where $b=u-y$ and $D=169-4P(x)$. Transpose the seed
rectangle to take $b>0$. At $b=0$ the two off-diagonal roots agree.
[R59 quotient and lift](WitnessDiagonalSumQuotient.md)

## Physical interval

Write $t=6-x$. Then $39b^2=144t^2-469$. Besides the rectangle roots
$6-t,(13-b)/2,(13+b)/2,6+t$, the signed secants give
\[
 r,c=\frac{5616t\mp3061b}{469},\qquad
 s,e=\frac{5653t\mp3042b}{469}.
\]
For $b>0$ the eight roots and $W=r^3+c^3-(6-t)^3$ are all positive
exactly when
\[
 \frac{\sqrt{469}}{12}<t<6
 \quad\Longleftrightarrow\quad 0<x<6-\frac{\sqrt{469}}{12}.
\]
Indeed, $r+c>0$ forces $t>0$. On that branch $t<6$ implies $b<13$
and $5616^2t^2>3061^2b^2$. The latter gives $r>0$ and hence $s>0$.
Also $c>6-t$, giving $W>0$. For distinctness, remove from this interval
the zeros of
\[
 \prod_{i<j}(a_i-a_j)\prod_i(W-a_i^3),
 \qquad (a_1,\ldots,a_8)=(x,y,u,12-x,r,s,c,e),
\]
with $b=\sqrt{D(x)}$. The control below shows that the remaining
set contains an open subinterval. Every full candidate is checked
for these equalities before integral scaling.
[Exact positivity equivalence](../lean/WitnessDiagonalCover.lean)

## The subgroup from the R59 seed

Take $P=(6,-2814)$ as the origin on the smooth projective cubic.
If $T$ is the third intersection of the tangent at $P$, the
collinearity rule is $A+B+C=T$ in this group. Thus adjoining residual
intersections from $P$ generates $\langle T\rangle$: a secant through
$P$ and the residual of $A,B$ gives $A+B$, and the tangent at $T$
gives $-T$. R59's first round verifies $T\ne P$.

The good reductions at 5 and 31 have 6 and 43 points, respectively.
For each prime dividing a rational torsion order, prime-to-characteristic
torsion injects under good reduction. The two counts, including the
cases of 5- and 31-torsion using the other prime, force the rational
torsion subgroup to be trivial. Over $\mathbb R$ the projection
$[x:z:w]\mapsto[x:w]$ is a continuous bijection to
$\mathbb{RP}^1$ since a real cube root is unique. The real elliptic
curve is therefore connected, and the infinite cyclic subgroup
$\langle T\rangle$ is dense. It meets the physical interval even after
the collision exclusions. This concerns the real discriminant window
and leaves its rational-square condition to the cover search.
[Checked reduction data](../lean/WitnessDiagonalCoverCertified.lean)

## Exact conic search

Use the conic point $(x,b)=(17/6,5)$ and write the secant slope
as $m/n$. Set
\[
 H=39m^2-144n^2,\quad J=-(390m+912n),\quad
 x=\frac{17H+6nJ}{6H},\quad b=5+\frac{mJ}{H}.
\]
Every rational point on the conic is represented. The two points at
$x=17/6$ are covered by the tangent slope $-152/65$ and the vertical
parameter $(m,n)=(1,0)$. For all represented points the homogeneous
sextic $G=(2H)^3 F(x)$ is integral, so a rational ninth cube requires
$G$ to be an integer cube. Homogeneity of degree six permits
rescaling by units when testing projective residue classes.
The kernel checks that $(0:1)$ passes the cube residue test
at each of the eight prime powers in the local scan.

The explicit height search takes every coprime pair with
$-64\le m\le64$ and $1\le n\le64$, and $(1,0)$. These 5,040 parameters
include 819 passing the positive rectangle test $0<x<6$, $b\ne0$.
All 5,040 fail one of the 20 declared cube residue tests. This
excludes a rational ninth cube over the entire stated height range,
including outside the positive window.
[Chart coverage](../lean/WitnessDiagonalCover.lean)
· [Finite search proof](../lean/WitnessDiagonalCoverCertified.lean)
· [Exact scan](../evidence/WitnessDiagonalCover.scan.jsonl)

The control at $m/n=-30/13$ tests whether passing the first nine
cube residue tests suffices on the positive branch. It has eight
distinct positive roots. The ninth-value form passes those tests
and 14 of the 20 in total, but the tenth test fails at 103.
The forced ninth value is
$117381300016759641199/271116398895048$. Each of the six sums is
$117608287993548715063/271116398895048$. The least primitive
root is 171,185.
[Control proof](../lean/WitnessDiagonalCoverCertified.lean)

## Reproduction

Use the R59 source dependencies in the original environment under the shared slot.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessDiagonalCover.kernel.log)
