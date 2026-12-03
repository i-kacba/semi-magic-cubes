# Adaptive ordinary slope denominators

Let $g$ be a sorted positive integral cube-additive grid with nine distinct roots, largest root $Z$, and primitive integral scale. A frame $(i,j)$ keeps the two rows other than $i$ and the two columns other than $j$ as corner indices. The two retained endpoints on each axis are in ascending order. Write $H,V$ for the lcms of the two horizontal and the two vertical reduced slope denominators in that frame. Put $N=\operatorname{lcm}(H,V)$ and $G=\gcd(H,V)$.

## Exact denominator budgets

In physical row $r$, let $d_r$ be the gcd of its two adjacent ordinary root steps. Let $a<b$ be the endpoints selected by the omission of column $j$. Reordering the triple changes the numerator and the span of the slope while leaving their gcd equal to $d_r$. Consequently the reduced denominator is $(b-a)/d_r$. The cube span $A_j=b^3-a^3$ is independent of the physical row. With $q_{rj}=a^2+ab+b^2$, put $X_{rj}=d_r q_{rj}$. Then
$$
\operatorname{den}(s_{rj}) X_{rj}=A_j,
\qquad
H X=A_j,
\quad
X=\gcd(X_{rj},X_{uj}),
$$
where $r,u$ are the retained rows. On the other axis the same calculation gives $VY=B_i$. Define
$$
R=\operatorname{lcm}(A_j,B_i),\qquad
D=\gcd\left(\frac{R}{A_j}X,\frac{R}{B_i}Y\right).
$$
The exact joined identities are
$$
ND=R,\qquad NG=HV.
$$
Thus the depth at each prime is both $v_p(R)-v_p(D)$ and $\max(v_p(H),v_p(V))$. At a fixed column choice the horizontal depth is the maximum of the two retained line depths. Omitting a row can strictly reduce the horizontal depth from the maximum over all three rows only when the omitted row carries its unique maximum. The corresponding vertical statement uses the transpose. Computing the cheapest choice separately at every prime would allow different omitted rows and columns. The product identity $\prod N_{ij}\prod D_{ij}=\prod R_{ij}$ uses all nine actual frames, with the two axes joined in each one. [Exact balances](../lean/WholeSquareOuterSlopeAdaptiveDepth.lean)

## The ninth root in a single frame

Let $M$ be the gcd of the four corner roots, $t=g_{ij}$ the omitted root, and $P$ the largest of the four corner roots. The denominator of each actual side midpoint normalized by $M$ divides the ordinary slope denominator on its line. Their horizontal and vertical lcms join to $M$, so $M\mid N$. The exact cubic for $t$ gives the stronger common-divisor statement $\gcd(M,t)\mid G$. Indeed that factor divides the overlap of the two normalized midpoint denominators. Each of those denominators divides its own ordinary slope pool. In particular $N$ divides $HV/\gcd(M,t)$ as an integer, and this removes the specified center factor in the upper bound for $N$. For the canonical frame $t=g_{11}$, and the same statement applies at every other omitted site. [Actual corner normalization and center identity](../lean/WholeSquareNineCornerCharts.lean) · [Transfer to ordinary slopes](../lean/WholeSquareOuterSlopeAdaptiveJoin.lean)

Clear the four slopes at denominator $N$ and call the resulting integer numerators $p_0,p_2,a_0,a_2$. Put $T=N+|p_0|+|p_2|+|a_0|+|a_2|$. Each of the eight perimeter readings, after multiplication by $N$, is at most $TP$. This follows by signed linear interpolation between its two corners. The last root is bounded using its exact cubic. For a corner $c$ and the two side midpoints $x,y$ incident to that corner,
$$
(Nt)^3+(Nc)^3=(Nx)^3+(Ny)^3\le2(TP)^3 .
$$
It follows that $NZ\le2TP$ in every frame, including a frame whose omitted root is the maximum. If $B$ is its existing signed squared directional budget, its actual peak satisfies $P^2\le M^2B$. Thus
$$
Z^2 N^2\le 4 T^2 M^2 B .
$$
The bound joins the horizontal and vertical readings at the same four corners before using the ninth equation. A uniform estimate $\min_{i,j} T_{ij}^2 M_{ij}^2 B_{ij}/N_{ij}^2\le K Z^s$ for any fixed $s<2$ gives $Z^{2-s}\le4K$. In particular the integral version at $s=1$ gives $Z\le4K$. [Full-frame bound and cutoff](../lean/WholeSquareOuterSlopeAdaptiveJoin.lean)

## Four choices retain the denominator exponent

A signed slope can grow when a short adjacent span is chosen as its denominator. One can uniformly limit this effect by retaining either the two extreme roots or the endpoints of the longer adjacent **cube** gap. The latter choice applies to every line in that direction at once. For $a<x<b$, if $b^3-x^3\ge x^3-a^3$ then $x-a\le4(b-x)$. Otherwise, if $x^3-a^3\ge b^3-x^3$ then $b-x\le x-a$. For the first bound, compare $4b$ to $5x-a$. The difference
$$
64(x^3-a^3)-\big((5x-a)^3-(4x)^3\big)
=144a^2(x-a)+84a(x-a)^2+3(x-a)^3
$$
is positive. The second bound uses $(2x-a)^3-2x^3+a^3=6x(x-a)^2>0$. Hence all absolute signed slopes are at most four on the two allowed choices per axis. The resulting four frames have $T\le17N$ and signed directional coefficient sizes at most $9H,9V$. With $C_0=34\cdot39366\cdot9^{23}$, the full-frame estimate gives
$$
Z^2\le C_0^2 M^2(HV)^{23}=C_0^2 M^2(NG)^{23}.
$$
This version retains both the actual corner content and the horizontal–vertical overlap. For primitive grids $M\mid N$ and $H,V\mid N$, so each of the four frames also gives $Z\le C_0 N^{24}$. The canonical frame is included. [Bounded signed choices and height](../lean/WholeSquareOuterSlopeAdaptiveSigns.lean)

A uniform $M^2(NG)^{23}\le K Z^s$ for some allowed frame, with fixed $s<2$, gives $Z^{2-s}\le C_0^2K$. If $M=O(Z^\mu)$, $N=O(Z^\alpha)$ and $G=O(Z^\gamma)$ on the same allowed frame, it is enough that $2\mu+23(\alpha+\gamma)<2$. Bounding $M$ and $G$ by $N$ recovers precisely $\alpha<1/24$.

A sufficient global input is that in at least one of these four frames $R^{25}\le K ZD^{25}$, equivalently $N^{25}\le KZ$. For a fixed rational exponent $a/b<1/24$, the corresponding target is $R^b\le K Z^a D^b$. A sufficient estimate using all four frames at once is $(\prod R)^{25}\le K^4 Z^4(\prod D)^{25}$, with the products over the same four frames. The exact balances and the ninth equation do not yet bound this ratio subcritically. The general nine-frame test above also remains open. [Equivalent norm-credit test](../lean/WholeSquareOuterSlopeAdaptiveDepth.lean) · [Integral cutoff](../lean/WholeSquareOuterSlopeAdaptiveSigns.lean)
