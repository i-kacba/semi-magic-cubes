# A fourth divided difference on the four adjacent rectangles

Write the horizontal adjacent cube gaps as $sa,sb$ and the vertical
ones as $tc,td$, with positive integer scales $s,t$ and positive
integer weights. The reduced weights use the gcd of the two gaps on
each axis. Let $U=s(a+b)$ and $V=t(c+d)$ be the outer cube spans, $P=(a+b)(c+d)$,
$x=g_{00}$, and $Z=g_{22}$. Put $m_{ij}=g_{i,j+1}+g_{i+1,j}-g_{ij}-g_{i+1,j+1}$
for the four adjacent rectangles.

The mixed difference of order $(2,2)$ on the cube coordinates gives
the signed integer

$$
J=bd\,m_{00}-ad\,m_{01}-bc\,m_{10}+ac\,m_{11}.
$$

If $\Delta$ is the product of the six axial cube gaps and $E_{22}$
is the order-$(2,2)$ Newton entry of the cube root, then
$stJ=-\Delta E_{22}$. The cube root has fourth derivative
$-\frac{80}{81}u^{-11/3}$. Applying the second divided-difference
bound on each axis gives

$$
 20\Delta \le 81st Z^{11}J,\qquad
 81st x^{11}J\le20\Delta .
$$

Thus $J>0$ even for real grids. For integer roots each $m_{ij}$
is a multiple of six, so $J\ge6$. Using
$16\Delta\le(UV)^3$ and $stP=UV$ gives
$1944x^{11}\le5P(UV)^2$. [Divided difference and integer floor](../lean/WholeSquareTensorCurvature.lean) · [Cancellation](../lean/WholeSquareTensorCurvatureCutoff.lean)

## Two absolute cutoffs

If $Z\le Lx$, $P\le K$, and $(UV)^5\le C Z^{27}$ for fixed
$C,K,L$, then

$$
1944^5 Z\le(5K L^{11})^5 C^2 .
$$

For comparable spans this includes exponent $27/10$ with bounded
reduced gap weights and bounded aspect $Z/x$. It extends beyond the
$8/3$ power threshold of the usual mixed minor in that regime.

There is also a criterion that does not use $Z$ as a hypothesis.
If $P^5(UV)^{10}\le C x^{54}$, put $B=5^5 C$. Then

$$
1944^5 x\le B,\qquad Z^3\le B^3+2C B^{54}.
$$

The first estimate follows by raising the curvature inequality to
the fifth power. The second uses $U,V\ge1$ and the corner identity
$Z^3=x^3+U+V$. These bounds use integer arithmetic and real calculus.
[Height cutoffs](../lean/WholeSquareTensorCurvatureCutoff.lean)

## An exact control for the uncovered range

Take an integer $n\ge1$ and $A=30n+1$, $H=(A+n)^3-A^3$,
$V_0=(A+4n)^3-A^3$. For $v=(0,1,3)$ let the nine values be

$$
  A^3+v_i V_0+v_j H.
$$

Their positive real roots are sorted, pairwise distinct and satisfy
all four rectangle equations exactly. Three roots are the integers
$A,A+n,A+4n$. The first two satisfy
$31A-30(A+n)=1$. All nine values are integers congruent to $1$
modulo $n$. The reduced weight pairs are both $(1,2)$, so $P=9$,
and $2Z<3x$. Every axial gap $G$ satisfies $G^3\ge n^9$,
while $Z\le46n$ and $(UV)^5\ge n^{30}$. The same fourth
difference satisfies $81\cdot46^{11}J\ge720n$.

This model escapes the critical scale and both curvature cutoffs
with fixed reduced ratios and bounded aspect. A proof using the
signed real estimate and the magnitude floor for $J$ therefore
needs another restriction to handle this range. The model fixes
three integral anchors and the additive integer cube values.
The remaining six real roots carry the unused integrality
conditions. [Exact control](../lean/WholeSquareTensorCurvatureControl.lean)
