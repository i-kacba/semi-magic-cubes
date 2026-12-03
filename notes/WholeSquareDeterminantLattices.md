# The two rank-two lattices behind the determinant cofactor

Let $g$ be a positive, sorted, primitive integer root grid with additive
cubes. Write $a=g_{00}$, $Z=g_{22}$, $D=\det g$, $K=\det M$ with $M$ the
adjacent mixed-difference matrix, $F=DIBP$, and
$E=\Delta/\gcd(\Delta,KF)$. Both determinants are positive. Fix an eligible selection for $P$.
All gap and index identities below use the full grid.
[Mixed minor](../lean/WholeSquareMixedMinor.lean) · [Exact cofactor](../lean/WholeSquareFaceNormChartMinimum.lean)

## The strip lattice and the second Smith divisor

In the horizontal direction let $u_i=g_{i1}-g_{i0}$,
$v_i=g_{i2}-g_{i1}$, and $U(x)=x_0u+x_1v$. Write
$\Lambda=U\mathbb Z^2$, $n_0=u\times v$ and $N=\|n_0\|_2$.
Then
$$
 K=\mathbf 1\cdot n_0,\qquad D=g_{\cdot 0}\cdot n_0,\qquad
 (n_0)_i=\sum_j c_{ij}
$$
where $c_{ij}$ is the signed ordinary cofactor. Thus $u,v$ are independent.
The saturation of $\Lambda$ has primitive normal
$n_0/c$, where $c=\gcd_i|(n_0)_i|$. Its index over $\Lambda$ in the
sense $[\operatorname{sat}\Lambda:\Lambda]$ is $c$, the product of the
two nonzero Smith factors of the three-by-two strip matrix. The
covolume of $\Lambda$ is $N$. The integer $c$ divides both $D$ and $K$.
It can differ from the second determinantal divisor of $g$. The
components of $n_0$ have signs $(+,-,+)$ by the strict ordering of
the consecutive secants. This ordering also applies to the
transposed strip.

Let $d_2=\gcd_{ij}|c_{ij}|$. The Smith factors of the full primitive
matrix are $1,d_2,D/d_2$. In particular $d_2^2\mid D$, while
$d_2\mid K$ follows from the cofactor sum. For each $(i,j)$, the exact
cube rectangle identity $c_{ij}N_{ij}=-V_iH_j$ gives
$d_2\mid V_iH_j$. Multiplying along one transversal gives
$d_2^3\mid\Delta$. Hence
$$
 d_2^3\mid\gcd(\Delta,KF), \qquad
 \Delta d_2^3\mid\Delta\gcd(\Delta,KF).
$$
If $c_h,c_v$ are the strip contents on the two axes, both divide
$D$ and $K$. Thus the exact gcd also contains
$\gcd(\Delta,\operatorname{lcm}(d_2^3,c_h^2,c_v^2))$. Using the lcm
retains overlaps among these determinantal credits.
This part uses primitivity through the minors of the cofactor matrix:
their gcd is $D$ because $\operatorname{cof}(\operatorname{cof}g)=Dg$.

The magnitude of this guaranteed factor has a limitation on every
grid. Put $\Delta=d_2^3H$. The inequalities $d_2^2\le D\le3Z^3$
and $Z^8<\Delta$ give $Z^7<27H^2$. If the remaining credited part is
$J=\gcd(\Delta,KF)/d_2^3$, then $H=EJ$. The cubic bound $E\le CZ^3$
would therefore require $Z<27 C^2J^2$. A gain of at least order
$\sqrt Z$ must come from cancellation beyond $d_2^3$.
[Smith credit and size floor](../lean/WholeSquareDeterminantLattices.lean) · [Determinant and gap height](../lean/RootHeightCredit.lean)

## The explicit cubic direction and real lengths

Let $H_1,H_2$ be the two adjacent horizontal cube gaps and
$b=\gcd(H_1,H_2)$. The coefficient vector
$q=(H_2/b,-H_1/b)$ is primitive and annihilates the corresponding
cube differences. Its image $w=Uq$ is a positive curvature vector.
For each row $(x,y,z)=(g_{i0},g_{i1},g_{i2})$ the exact identity is
$$
 bw_i=(y-x)(z-y)(z-x)(x+y+z),\qquad
 0<w_i\le \frac{H_1H_2(H_1+H_2)}{9b\,x^5}.
$$
Indeed, the two secants have denominators $Q=y^2+xy+x^2$ and
$R=z^2+zy+y^2$, which are at least $3x^2$. Their difference is
$R-Q=(z-x)(x+y+z)$ and $x(R-Q)\le z^3-x^3$. Also
$u_i\le H_1/(3x^2)$. Thus the pair $(u,w)$ has an explicit bound
in the real strip on every grid, and the same result holds on the other
axis. The pair is independent. Its normal is $-(H_1/b)n_0$, and its
index in $\Lambda$ is exactly $H_1/b$. In particular
$$
 N \le \frac{\|u\|_2\|w\|_2}{H_1/b}
   \le \frac{H_1H_2(H_1+H_2)}{27}
       \sqrt{\sum_i g_{i0}^{-4}}\sqrt{\sum_i g_{i0}^{-10}} .
$$

For the three singular values in decreasing order,
$Z\le\sigma_1(g)\le3Z$ by the entry of maximum size and the Frobenius
norm. Therefore
$$
 \frac{D}{3Z}\le\sigma_2(g)\sigma_3(g)\le \frac{D}{Z}.
$$
The earlier determinant ratio $9aK<5D<9ZK$ consequently puts the
product strictly between $3aK/(5Z)$ and $9K/5$. These real size
estimates compare the product with the already credited determinants.
The existing
real family of integer cube values with anchors $30k+1,31k+1,34k+1$
(and integral Bézout relation for the first two) reaches quadratic
order in both areas. Divide the real root matrix by $k$ and let
$k\to\infty$. Its limit has base $30^3$, vertical unit gap $34^3-30^3$,
horizontal unit gap $31^3-30^3$, and the offset labels $(0,1,3)$ on
both axes. The nine values are distinct since the vertical unit gap
exceeds three times the horizontal one. The limiting real root matrix
has $D,K>0$, so $D\asymp Z^3$ and $N\asymp Z^2$ along the family.
Since $U/k$ has a positive least singular value bounded away from
zero, both successive minima of $\Lambda$ are of order $Z$ as well.
This comparison uses real roots and three primitive integral anchors.
Integrality of the other six roots lies outside this comparison.
[Curvature vector](../lean/WholeSquareDeterminantLattices.lean) · [Determinant ratio](WholeSquareDetRatio.md) · [Existing real family](WholeSquareTensorCurvature.md#an-exact-control-for-the-uncovered-range)

## The congruence lattice and the weighted minima criterion

Remove the already credited scalar once. With $n=\Delta/\gcd(\Delta,F)$
put
$$
 \Gamma=\{x\in\mathbb Z^2:n\mid(Mx)_0,\ n\mid(Mx)_1\}.
$$
The mixed difference map is the projection $M x=((Ux)_0-(Ux)_1,
(Ux)_1-(Ux)_2)$, so $U\Gamma$ is a sublattice of the actual strip.
Let $s_1\mid s_2$ be the positive Smith factors of $M$,
$s_1s_2=K$, $h_i=\gcd(n,s_i)$, and $h=\gcd(n,K)$.
The Smith changes on source and target are integral unimodular maps.
The target change preserves congruence in both coordinates, and the
source change gives two independent periods $n/h_1,n/h_2$. Hence
$$
 [\mathbb Z^2:\Gamma]=J_\Gamma=\frac{n^2}{h_1h_2},\qquad
 E=\frac n h,\qquad
 \eta=\frac{h_1h_2}{h^2},\qquad \eta J_\Gamma=E^2.
$$
Writing $r_i=n/h_i$, one has $r_2\mid r_1$ and
$r_1\mathbb Z^2\subseteq\Gamma\subseteq r_2\mathbb Z^2$ since unimodular
maps preserve scalar sublattices. In the coefficient Euclidean norm
this gives $r_2\le\lambda_1(\Gamma)\le\lambda_2(\Gamma)\le r_1$.
This also explains the distinction between the two-dimensional index
and $E^2$ without counting $D$ twice. Directly, the adjugate congruence
$M x\equiv0\bmod n$ gives $Kx\equiv0\bmod n$, so every entry of $x$
is a multiple of $E$. In particular for every independent pair
$x,y\in\Gamma$ the integer $|\det(x,y)|$ satisfies
$|\det(x,y)|^{27}> Z^{176}$ by the known lower bound on $E$.

Let $\lambda_1,\lambda_2$ be the Euclidean successive minima of
$U\Gamma$ in its real plane. Its covolume is $N J_\Gamma$. The
planar reduction inequality gives
$$
 E^2\le \frac{\eta}{N}\lambda_1\lambda_2
       \le \frac{2}{\sqrt3}E^2.
$$
For the lower bound a shortest independent pair has area at most the
product of its lengths and at least the covolume. For the upper bound
take a shortest nonzero vector, extend it to an integral basis and
reduce the other vector along the shortest one. The reduced projection
is at most half the shortest length, and the other vector is at least
as long as the shortest one. The angle therefore has sine at least
$\sqrt3/2$. This gives the stated bound for the product of the minima.

A uniform weighted length-product estimate of order $Z^6$ for an
independent pair in $U\Gamma$ is equivalent, up to this absolute
constant, to the requested bound. The exact minimum of the *weighted
area* of an independent pair is $E^2$. Integral Smith reduction
determines the weight and the area. A uniform height estimate for
that area still needs control of the residual congruences.
[Adjugate, area lower bound and Smith periods](../lean/WholeSquareDeterminantLattices.lean) · [Height lower bound](../lean/WholeSquareCubicCofactor.lean)

## The period of the explicit direction

For any $q\in\mathbb Z^2$, put $\rho_q=\gcd((Mq)_0,(Mq)_1)$.
The least positive multiple of $q$ lying in $\Gamma$ is
$t_q q$ with $t_q=n/\gcd(n,\rho_q)$. In particular, if $q$ is primitive,
$t_q$ is a multiple of $E$. Since $E>1$ on a full grid, a primitive direction
itself lies outside $\Gamma$. The horizontal cubic direction above and
$e_0=(1,0)$ give the independent pair $t_{e_0}u,t_q w$ in the actual
strip sublattice. Its exact weighted area is
$$
 \frac{\eta}{N}\operatorname{area}(t_{e_0}u,t_q w)
 =\eta\,\frac{H_1}{b}\,
     \frac{n^2}{\gcd(n,\rho_{e_0})\gcd(n,\rho_q)} .
$$
Thus the displayed quantity being at most $C^2 Z^6$ is a concrete
sufficient condition on this pair. There is also a restriction from
the opposite axis. For its analogous primitive cubic direction $q_v$,
the positive order-$(2,2)$ divided difference is $q_v^\top Mq$ in the
sign convention of the tensor curvature. Hence $\gcd(n,\rho_q)$ divides
that positive integer. If $b_v$ is the vertical adjacent-gap gcd,
its upper estimate yields
$$
 t_q\ge \frac{81 b b_v a^{11}}{20\,\gcd(\Delta,F)} .
$$
The existing fourth-order identity bounds the multiplier from below.
The upper estimate needed to use the explicit pair uniformly remains
open. These arguments work directly on full positive integer grids,
with no prime scan.
[Tensor curvature](WholeSquareTensorCurvature.md) · [Previous saturated congruence lattice](WholeSquareSaturatedLattice.md)

The earlier mixed-difference lattice varies all four entries of the
mixed block under nine rectangle congruences. Its saturation computes
a fixed divisor of the determinant polynomial. Here the block is
evaluated at the full grid and the rank-two lattice varies its integral
input vectors. The two-axis Eisenstein index instead belongs to the
coefficient lattice of the linear-factor ideal. The evaluated Smith factors $s_i$ and
the projection content $\rho_q$ are computed from the mixed block.
[Rank-four lattice](WholeSquareMixedLattice.md) · [Saturation](WholeSquareSaturatedLattice.md) · [Eisenstein index](WholeSquareBiaxialLinearIndex.md)

Lean checks the strip identities, the primitive Smith credit and its
size floor, the explicit curvature inequality, the remaining
congruences and ray periods, the area lower bound, and the two
Smith-coordinate periods and their weight. The applications of Smith normal form, singular values, and
the planar basis reduction above are written arguments.
[Lean](../lean/WholeSquareDeterminantLattices.lean) · [Kernel log](../evidence/WholeSquareDeterminantLattices.kernel.log)
