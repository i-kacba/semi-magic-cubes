# Searching on common products of edge complements

For two interior quotient roots $r,s$, put $Q=(1-r^3)(1-s^3)$.
When the two edges form a matching in the complement graph,
$Q$ is the product of the four normalized axial complements.
A three-edge path supplies one complete matching. Its missing
quotient, using the remaining known edge $r_0$, would have
cube $1-Q/(1-r_0^3)$.
[Complement graph](multiplicative_normalization.md)
· [Fixed-product sextic and finiteness](WholeSquareCornerComplementProduct.md)

R53 takes two product levels with one marked factorization,
the published perimeter and the smaller R51 control, and two
levels with two marked factorizations, the established
modulo-97 and local product shapes. The R51 mark uses the
matching that avoids its hole. The levels are held fixed and
two elliptic quotients supply the candidate ratios.
[Modulo-97 interior shape](WholeSquareProductShape.md)
· [Local interior shape](WholeSquareProductShapeLocal.md)
· [R51 control](../lean/WitnessMovedArmControl.lean)

## Two elliptic quotients

Order each physical pair $0<r\le s<1$. Set
$X=r/s$ and $Y=1+X^3-2r^3$. Their coordinates satisfy

\[
Y^2=X^6+(4Q-2)X^3+1.
\]

The two square-root signs recover tentative cube values
$s^3=(1+X^3-Y)/(2X^3)$ and $r^3=X^3s^3$.
Check that both values are in $(0,1)$ and test both for
rational cubes. The order $X\le1$ identifies reciprocal
ratios and exchange of the two factors.

On quotient sign $e=\pm1$, put $u=X+1/X$, $z=u+2e$
and $v=Y(X+e)/X^2$. Then
$v^2=z(z^3-6ez^2+9z+\alpha)$, with $\alpha=4(Q-1)$
for $e=1$ and $\alpha=4Q$ for $e=-1$.
The Weierstrass coordinates $W=3+\alpha/z$ and
$V=\alpha v/z^2$ lie on

\[
V^2=W^3+(-6e\alpha-27)W+\alpha^2+18e\alpha+54.
\]

A finite point with $W\ne3$ recovers $u=\alpha/(W-3)-2e$.
It yields $0<X\le1$ on the branch $u\ge2$ if $u^2-4$
is a rational square. Check $X=1$ explicitly. The point
$T=(3,\alpha)$ has order three by triple contact with
$V=\alpha-3e(W-3)$.
[Sextic, quotient and inverse](../lean/WitnessCommonProduct.lean)

For each sign take $P,2P,3P$ at every marked factorization.
For its ordered pair of distinct marks also take $P\pm R$,
$2P\pm R$ and $P\pm2R$. Translate each word by $0,T,-T$.
Simultaneous negation has the same recovered abscissa.
Merge identical ratios and factor pairs before pairing
factorizations.
[Exact finite words](../lean/WitnessCommonProductOrbit.lean)

## Physical probes

For two distinct factorizations write their four
complements as $L<M\le N<P$, with $LP=MN=Q$.
The extreme pair occupies the diagonal and the middle
entries occupy the other matching. Exchanging the middle
entries transposes the axes. Put $k=N/L$. If $t$ is the
smaller complement on the first axis, the four boundary
radicands are

\[
1-t,\quad 1-kt,\quad 1-L/t,\quad 1-M/t.
\]

Take $f\in\{1/4,1/2,3/4\}$ and put $s=1-f^3(1-P)$.
Test $t=s/k$ and $t=M/s$. Each choice pins one larger-axis
reciprocal root to a multiple of the smallest interior
quotient root. The interval $P<s<1$ puts both probes in
the positive range $M<t<1/k$. Check the other three
boundary radicands together. A lift supplies nine positive
cubical values for the distinctness and six-sum checks.
[Probe coverage and forced axes](../lean/WitnessCommonProductFibre.lean)

## Results

For each quotient sign the four levels give $36,36,9,9$
distinct elliptic points in the stated words and translates.
The recovered ratio counts, including the direct check
$X=1$, are $3,3,2,2$. Every successfully decoded ratio
gives one of the marked factorizations. The two levels
with a sole mark give no second factorization.

The two genuine second factorizations on the known shapes
give two distinct interior matrices. Their six probes
each have positive radicands, with exactly one rational
cube on the axes in every trial. The local interior shape
at the retained probe gives all four interior cubes and
exactly one boundary cube. Local solvability of that
shape for every finite set of primes leaves a separate
rational boundary problem.
[Exact scan](../evidence/WitnessCommonProduct.scan.jsonl)
· [Finite exclusion](../lean/WitnessCommonProductCertified.lean)
· [Selected positive probe](../lean/WitnessCommonProductControl.lean)

## What fixed-product finiteness already uses

The fixed-product argument uses seven roots. They are the
pivot, the four other roots on its axes, and the two
interior cells in one matching. Any single interior hole
leaves the other matching complete. For fixed $Q$,
smooth-sextic finiteness gives finitely many factor pairs
$(r,s)$ of the matching. For each of those, apply the
same finiteness to $1-r^3$ and $1-s^3$ to recover finitely
many ordered pairs of normalized axial roots. This fixes
the normalized axes and hence the primitive additive
values. Lean takes smooth-sextic finiteness as an input.

The positive eight-cube family with fixed rectangle and
varying neighbor in the complement graph has infinitely
many distinct primitive axes. Fix $u,U,v$ and vary
$V\in N(u)\setminus N(U)$. Its product $uUvV$ takes
infinitely many values in $(0,1)$. More generally any
infinite family of distinct primitive axes with a complete
matching forces the reduced denominator of $Q$ to be
unbounded. Thus a uniform denominator bound for full grids
requires information beyond the eight satisfied cube
conditions of these controls.
[Infinite family](multiplicative_normalization.md#one-vertex-has-dense-neighbors)
· [Seven-root reduction and finite denominators](../lean/WitnessCommonProductSeven.lean)

## Reproduction

Run in the existing shared compute directory in the original environment
with the parent lease at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessCommonProduct.kernel.log)
