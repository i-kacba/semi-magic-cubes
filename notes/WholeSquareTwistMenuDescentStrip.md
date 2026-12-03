# Ordinary gap classes on two-row strips

A positive rational $2\times3$ strip has two increasing roots in its
shared column. Normalize the first to $1$, and write the second as
$r>1$. Suppose the two signed cube gaps from this column lie in fixed
nonzero inequivalent classes $h,k$.

On each gap cubic, scale by the corresponding cube multiplier and
repeat the first pair to obtain a triple. Both triples have key
$(1,r,1)$. The existing product-cover input gives a finite set of
common keys and hence a finite set of $r$.
[Product-cover input](WholeSquareTwistCoupling.md)

For either gap, say $g_{0j}^3-1=h u^3$, put $T=(1/u)^3$. The
three rational roots $1/u,g_{0j}/u,g_{1j}/u$ have cubes
$T,T+h,r^3T+h$. They give the point

\[
W^3=T(T+h)(r^3T+h)^2.
\]

The branch points are $0,-h,-h/r^3,\infty$, including for $h<0$.
They are distinct because $h\ne0$ and $r>1$. Their respective
orders modulo three are $1,1,2,2$. Riemann–Hurwitz gives genus two
for the smooth projective model. Faltings gives the external
\(\texttt{FiniteSide}\) input. The gap is $h/T$, so the two sides
give a finite pair of gaps for each $r$. The signed cube equations
recover all cells. Primitive positive integer strips inject into
these normalized strips because the denominator of a common
rational scale divides every root of the source strip.
[Normalized and primitive finiteness](../lean/WholeSquareTwistMenuDescentStrip.lean)

## Coupling strips in a full grid

For fixed inequivalent classes on one axis, use the two parallel
strips through the first row. Both normalize by the same shared
column root. Their entries recover the whole normalized grid,
and their overlap identifies the scale. This proves the full-grid
finite-menu implication using the two-row input above.
[Parallel gluing](../lean/WholeSquareTwistMenuDescentStripGlue.lean)

For any two distinct strips among the six, their root contents
$d,e$ are coprime on a primitive full grid. Parallel strips cover
the whole grid. Crossed strips omit one cell, whose cube is an
integral combination of three covered cubes. A common prime of
the covered roots also divides the omitted root.

Suppose the two strip heights after dividing by $d,e$ are bounded
by $X,Y$. A root in the overlap is divisible by $de$, so $e\le X$
and $d\le Y$. Each covered root is at most $XY$. If the maximal
root $Z$ is omitted, its cube is less than $2(XY)^3$. Thus
$2Z<3XY$ for every choice of two distinct strips. A uniform bound
for the product of the two smallest primitive strip heights
would bound all full grids.
[Pairwise coprimality and height](../lean/WholeSquareTwistMenuDescentStripHeight.lean)

## What the ninth cube adds

In the fixed rectangle $1,10;9,12$, the crossed gaps are the
inequivalent classes $999$ and $728$. Extend the left strip by $Y^3=X^3+999$ and the top
strip by $W^3=Z^3+728$. The two strip parameters can be chosen
independently until the ninth value $X^3+Z^3-1$ must be a cube.
Infinitely many elliptic strip points in the indicated real
intervals follow from a positive nontorsion pair on each connected
real elliptic group. This is an external input.
[Positive pairs and elliptic recurrence](single_gap_limits.md)

For any finite menu, the genus-two moving-gap finiteness theorem
excludes only finitely many $X$ for either gap $X^3-1,X^3-9^3$,
and likewise for $Z^3-1,Z^3-10^3$. After fixing $X$, the ninth
cube condition excludes only finitely many $Z$ from the
construction of a counterexample. One can therefore choose all
four moving gaps outside the menu, with the ninth value positive,
distinct and a noncube. All eight marked rational roots lie between
$1$ and $31$, so both crossed seed classes and all real marked-root
ratios can stay bounded during this escape. Every two different
gaps on a common axis use at least one moving gap, including after
reversing signs.
[Finite-menu escape](../lean/WholeSquareTwistMenuDescentStripEscape.lean)

An all-grid menu requires a bound that uses actual simultaneous
completion, such as a uniform bound for the product of two
distinct primitive strip heights or for two inequivalent classes
on one axis. The crossed-strip argument provides finite fibers
after a strip is fixed. It leaves the parameter of that strip
unbounded as it varies.
