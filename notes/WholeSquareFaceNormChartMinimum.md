# The exact cofactor over the nine complementary blocks

Let $g_{ij}$ be a sorted grid of positive, pairwise distinct integer roots
with additive cubes, using the primitive integral representative when
starting with rational roots. Put $Z=g_{22}$,
$A_{ij}=V_iH_j\prod_{r\ne i,s\ne j}N_{rs}$, and $G=\gcd_{ij}|A_{ij}|$.
Let $m_{ij}$ be the signed norm minor after division by the actual pivot
root and $T=\gcd_{ij}|m_{ij}|$. Write $D=\det(g)$, $Q=TKIBP$,
$d=\gcd(G,Q)$, and $Q'=Q/d$.
[Joint gcd and pivot cancellation](../lean/WholeSquareFaceNormJoint.lean)

## Which factors change under a different choice of card?

$G$ and $T$ already use all nine cards. For a physical permutation of the
rows or columns the signed gap and minor arrays are relabelled, up to signs.
Changing the comparison row or column for the gaps has no effect because
cube values are additive. Thus $G,T,|\Delta|$ are unchanged. Permuting
or exchanging axes also preserves $|D|$ and $|K|$. For $K$, the two adjacent
differences form an integral basis of the rank-two lattice of coefficients
summing to zero. A permutation changes that basis with determinant $\pm1$,
and transposition exchanges the two bases.

$I$ already multiplies over every pair on both axes. Minimum root depth at
a pair is independent of the order of its endpoints. $B$ already multiplies
over all nine rectangles. Swapping the two diagonals or reordering the
corners preserves the minima in its exponent. The omitted root stays
attached to its rectangle. $I$ and $B$ have disjoint support by the
coprimality theorem. $P$ is the only selected factor. Its exponents depend
on the six gaps and its eligibility checks both axes. The maximal eligible
set among primes dividing $\Delta$ is enough. All eligible primes outside
that set have exponent zero. This maximal selection gives a cofactor
dividing the one from any other eligible set.
[Pair incidences](../lean/WholeSquarePairContentHeightIncidences.lean) · [Rectangle budget](../lean/WholeSquareRectangleContentBudget.lean) · [Maximal selection](../lean/WholeSquareUncreditedGap.lean) · [Cofactor divisibility](../lean/WholeSquareFaceNormChartMinimum.lean)

In particular, $DG=\Delta T$. The equivalent formula
$E=\Delta/\gcd(\Delta,DKIBP)$ uses $D$ in place of $T$ when the divisor
is measured in $\Delta$. The two are one cancellation. The gcd retains
the truncation when factors overlap.
[Exact cancellation](../lean/WholeSquareFaceNormJointResidual.lean)

## Common and remaining parts of each card

Put $u_{ij}=|A_{ij}|/G=|m_{ij}|/T$ and
$R_{ij}=|A_{ij}|/\gcd(A_{ij},Q)$. Then
$$
 R_{ij}=E U_{ij},\qquad
 U_{ij}=\frac{u_{ij}}{\gcd(u_{ij},Q')},\qquad
 \gcd_{ij} U_{ij}=1,\qquad
 E=\gcd_{ij}R_{ij}.
$$
Thus the minimum of the valuations of the nine $R_{ij}$ is $v_p(E)$.
The numerical minimum of the integers $R_{ij}$ is at least $E$ and
need not realize those minima simultaneously. A large common exponent
appears in all nine $R_{ij}$. For the $U_{ij}$ the minimum at each prime
is zero, with the minimizing card allowed to depend on the prime.
Writing $\mathcal F=\prod_{ij}N_{ij}$, the exact product is
$$
 E^9\prod_{ij} U_{ij}
 =\prod_{ij}R_{ij}
 =\frac{\Delta^3\mathcal F^4}{\prod_{ij}\gcd(A_{ij},Q)} .
$$
Taking a ninth root after dropping $\prod U_{ij}$ loses exactly
$(\prod U_{ij})^{1/9}$. The normalized weight ratios retain the rectangle
relations. For $a_{ij}=v_p(A_{ij})$ and $n_{ij}=v_p(N_{ij})$,
$$
 a_{ij}+a_{k\ell}-a_{i\ell}-a_{kj}
 =n_{ij}+n_{k\ell}-n_{i\ell}-n_{kj}.
$$
A four-face block exponent is the sum of all nine exponents minus its
omitted row and column sums plus their intersection. Removing $G$
preserves the displayed difference.
[Reduction of the nine cards](../lean/WholeSquareFaceNormChartMinimum.lean) · [Weighted product](../lean/WholeSquareFaceNormJointResidual.lean)

## Exact complementary divisor and cubic cutoff

Let $c_{rs}$ be the ordinary signed cofactor of the root matrix. Define
$$
 L_{ij}=|V_iH_j|\prod_{r\ne i,s\ne j}|c_{rs}|,\qquad
 L=\operatorname{lcm}_{ij}L_{ij},\qquad
 M=\gcd(\Delta^2,QL).
$$
Since $c_{rs}N_{rs}=-V_rH_s$, each $L_{ij}$ is the exact complement of
$|A_{ij}|$ in $\Delta^2$. Consequently
$$
 GL=\Delta^2,\qquad u_{ij}=L/L_{ij},\qquad EM=\Delta^2 .
$$
Combining $GL=\Delta^2$ with $DG=\Delta T$ gives $TL=D\Delta$.
It follows that $M=\Delta\gcd(\Delta,DKIBP)$ exactly. The lcm assembles
the determinant contribution already present on the six gaps.

Equivalently, set $M_{ij}=\gcd(\Delta^2,QL_{ij})$. Then
$R_{ij}=\Delta^2/M_{ij}$, $U_{ij}=M/M_{ij}$, and
$M=\operatorname{lcm}_{ij}M_{ij}$. For any integer $C\ge1$ the necessary
and sufficient global criterion for the cubic bound is
$$
             \Delta^2\le CZ^3\,\gcd(\Delta^2,QL).
$$
Primewise the divisor on the right has exponent
$$
 \min\left(2v_p(\Delta),\ v_p(Q)+
   \max_{i,j}\left(v_p(V_iH_j)+\sum_{r\ne i,s\ne j}v_p(c_{rs})\right)\right).
$$
This criterion uses all nine roots through the ordinary cofactors and
through the previously credited factors. A uniform lower estimate on this
divisor yields $Z^7<C^{27}$ by the existing height theorem.
[Exact complement and bound](../lean/WholeSquareFaceNormChartMinimum.lean) · [Height cutoff](../lean/WholeSquareCubicCofactor.lean)

## What the actual ninth cube contributes

For the parity pair through $(i,j)$, write its two root products as
$x=g_{ij}\,\mathrm{diag}_{ij}$ and $y=g_{ij}\,\mathrm{anti}_{ij}$.
The exact factorization is
$$
 x^3-y^3=(x-y)(x^2+xy+y^2)=-g_{ij}^3 V_iH_j .
$$
The norm of the parity pair is $g_{ij}^2N_{ij}$ and the ordinary
difference is $g_{ij}c_{ij}$. Thus the signed product of the nine
differences of cubes is $-((\prod g_{ij})\Delta)^3$. On the eight-root
perimeter with nonzero gaps and values, the cube test on this resultant
recovers precisely the actual ninth cube. On the full grid cancellation
of the nine pivot powers leaves the identities $c_{ij}N_{ij}=-V_iH_j$
already used for $M$. The Hesse resultant extracts a primitive
phase-norm cube from $\mathcal F$. Its divisibility in that product
supplies no prescribed valuation in a selected four-face block.
[Exact pivot and product](../lean/WholeSquareFaceNormChartMinimum.lean) · [Perimeter cube equivalence](../lean/WholeSquareMixedCubicPerimeter.lean) · [Hesse resultant](WholeSquareHessePhaseResultant.md)

## Local checks at full depth

For every split prime $p$ and integer $s>0$, set the nine additive cube
values to $1+p^s(3i+j)$. They are positive and distinct integers. Over
$\mathbb Z_p$ choose the simple cube roots whose residues are
$\omega^{ij}$ with $\omega$ a nontrivial cube root of unity modulo $p$.
The ordinary determinant and the mixed determinant are units: they are
both $3\omega(\omega-1)$ modulo $p$. All ordinary face cofactors are
units too. Indeed any two distinct rows $i,k$ and columns $j,l$ give
the ratio $\omega^{(i-k)(j-l)}\ne 1$ between the diagonal products.
The polynomial Hensel lift has all nine roots at once.

Each of the six gaps has depth $s$: its depth is that of $p^s$ times
one of $1,2,3,6$, all units at $p$. The cube difference identity gives
$v_p(N_{ij})=2s$ in every face. Hence $v_p(\Delta)=6s$,
$v_p(G)=10s$, and $v_p(T)=4s$. The already credited factors $K,I,B,P$
are units at $p$. In particular the condition for $P$ fails because all
six axial gaps are divisible by $p$. All nine credited remainders
therefore have depth $6s=v_p(E)$, and all nine normalized $U_{ij}$
are units. The exponent in $G^9\mid\Delta^3\mathcal F^4$ is exactly
$90s$ on both sides. Thus the product of the normalized factors has no
forced positive valuation even at a prime of arbitrarily large common
depth. For any finite set of split primes, choose one positive $L$ with
the specified depths and replace the same nine values by $1+L(3i+j)$.
The lift works at every chosen prime on this single array of integer
cube values. The roots are taken separately in each $\mathbb Z_p$. Lean verifies the simultaneous lift and the unit certificates,
from which these orders follow.
[Simultaneous split-prime lift](../lean/WholeSquareFaceNormChartLocal.lean) · [Lift kernel](../evidence/WholeSquareFaceNormChartLocal.kernel.log)

The existing $31$-adic Hesse profile tests the other extreme needed here. Its
physical face depths are constant across each row and are $5n,6n,4n$.
The horizontal depths are all $6n$ and the vertical depths are $0,3n,0$.
In the three rows the weights have respective depths $26n,27n,28n$, so
six of the nine $u_{ij}$ have unbounded depth and the four-card valuation
differences all vanish after normalization. The physical determinant
has depth $3n$. To check $K$, use the original branches before the
optional column phase multiplication in the Hesse example. The adjacent
horizontal root differences, after division by their row scales, are
$(1,1)$ in the marked row and $(\zeta-1,\zeta^2-\zeta)$ in the third row
modulo 31. The second row's two differences have depth at least $6n$.
The leading mixed determinant is, up to sign, $31^{3n}(\zeta-1)^2$,
so $v_{31}(K)=3n$. The inert factors $I,B$ have zero depth, and the
condition for $P$ fails since several axial gaps are divisible by 31.
Hence $v_{31}(T)=8n$, $v_{31}(Q)=11n$, and $v_{31}(E)=15n$.
The $U_{ij}$ have depths $0,n,2n$ in the three rows, with multiplicity
three each. Transposition moves the same packets to columns. The
positive-depth phase factor is carried by three faces, all omitted by
each minimum-weight block in this example. Both examples concern full local
roots. A uniform estimate on the complementary divisor deficit for
primitive rational grids remains open.
[Existing Hesse profile](WholeSquareHessePhaseResultant.md#sharp-scopes) · [First coefficient certificate](../lean/WholeSquareHessePhaseSharp.lean)
