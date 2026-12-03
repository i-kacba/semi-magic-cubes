# Signed outer charts and the original ninth cube

Let \(g\) be a sorted primitive positive full grid. Set \(Z=g_{22}\). Index the nine corner charts by their omitted row and column \((i,j)\), allowing any order on the other two row or column indices. Write \(m_{ij}\) for the gcd of their four actual integral corner roots. Two charts whose omitted rows and omitted columns both differ share one corner. Their contents are coprime and their product divides that shared root. In particular both the \((0,0)\) and \((2,2)\) charts use the original ninth root \(g_{11}\) as a corner, and
\[
m_{00}m_{22}\mid g_{11},\qquad
\min(m_{00}^2,m_{22}^2)\le g_{11}\le Z.
\]
Thus one of these two charts gains a square-root bound on the exact clearing scale, including the omitted root. The \((0,0)\) chart extrapolates down on both axes and keeps \(Z\) as a corner. The \((2,2)\) chart extrapolates up on both axes and has \(g_{11}\) as its largest corner. [Chart product and scale saving](../lean/WholeSquareOuterSlopeCharts.lean)

## Exact scale for every ordering

Divide all nine roots by \(m=m_{ij}\), so the four corners are primitive integers. The two opposite horizontal side midpoints have the same reduced denominator \(d_h\), since their cubes differ by an integer difference of corner cubes. The opposite vertical side midpoints likewise have a common denominator \(d_v\). A cross through any corner has three integral roots and one midpoint from each axis. The cross spans the six row and column vertices, so primitivity recovers \(m=\operatorname{lcm}(d_h,d_v)\) on that cross. The omitted root has denominator dividing this lcm. In the cleared integral coordinates, if one adjacent side root is a unit and the other is zero modulo a prime dividing \(m\), the omitted root is also a unit by its exact cube equation. This includes the case when the two side denominator depths differ.

For an arbitrary signed slope \(s=(x-A)/(B-A)\) with integral endpoints \(A,B\), the denominator of \(x=A+s(B-A)\) divides the slope denominator. Applying this on both opposite sides gives
\[
d_h\mid\gcd(q_0,q_2),\quad d_v\mid\gcd(r_0,r_2),\quad
m\mid\operatorname{lcm}\bigl(\gcd(q_0,q_2),\gcd(r_0,r_2)\bigr).
\]
Here \(q_0,q_2,r_0,r_2\) are the four actual signed-chart slope denominators. The equal denominators and cubic completion hold with all endpoint signs and orderings allowed. [Exact chart denominators and omitted unit](../lean/WholeSquareOuterSlopeCharts.lean) · [Connected denominator recovery](../lean/WholeSquareConnectedDenominators.lean)

For a fixed triple the pair \((p,q)\) of coprime coefficients of a slope \(p/q\) transforms under the two generators as \((q-p,q)\) and \((q,p)\), up to a common sign. Its full coefficient height
\[
\max(|p|,|q|,|p-q|)
\]
is invariant. If the denominator is made small by taking two close endpoints with the third root outside their segment, this height equals the reduced denominator times \(\max(1,|s|,|1-s|)\). This is an obstruction to using only the decreased denominator on a fixed line. It applies to each of the selected lines of any genuine grid. It allows changes in the selected lines and changes in common-denominator factors between different lines. [Reordering certificates](../lean/WholeSquareOuterSlopeCharts.lean)

## Coefficient bounds in signed charts

Orient the two chosen endpoints increasingly on each axis. The omitted row or column may be below, between or above its two selected endpoints. In the primitive corner normalization use \((A,A+u;C,C+v)\) with positive \(A,u,v\) and \(C>A\). Let \(s=p/H,\ t=r/H\) be the two horizontal slopes at common denominator \(H\), and \(\alpha=a/V,\ \beta=c/V\) the vertical slopes at \(V\). They may be negative or greater than one. Put
\[
S=H+|p|+|r|,\qquad T=V+|a|+|c|,\qquad
P=ST.
\]
Take \(\delta_s=|p-r|\), \(\delta_t=|a-c|\). Both are positive. For the physical increasing labels this follows from strict secant comparison on the graph of \(x\mapsto(x^3+\Delta)^{1/3}\) for \(\Delta>0\). If the physical middle slope is \(x\in(0,1)\), omitting the lowest, middle or highest root gives respectively \(-x/(1-x)\), \(x\) or \(1/x\) when the selected endpoints are increasing. The first and last transformations reverse the strict comparison between parallel lines. The slopes avoid 0 and 1 because all entries are distinct. [Ordered secants](../lean/WholeSquareOuterSlopeFibers.lean) · [Reordering](WholeSquareOuterSlopeDenominators.md#relabelling-the-triples)

The prime-by-prime proof uses the three cleared cubics and the same quadratic cofactors with \(a-c\ne0\). Positivity of \(A,C,u,v\) gives the quadratic valuation comparison, including the prime 3. Thus
\[
u\ \big|\ K_1'K_2'(a-c)^4 L_Q^4 R_Q^2,\quad
|K_1'|\le S^4,\quad |K_2'|=9H^2\delta_s,\quad
0<L_Q,R_Q\le3T^2 .
\]
Here \(K_1'=r(r-H)(r^2-rH+H^2)\), \(K_2'=9H^2(p-r)\),
\(L_Q=(V-a)^2+(V-a)(V-c)+(V-c)^2\) and \(R_Q=a^2+ac+c^2\).
Consequently \(u\le6561H^2 S^4 T^{12}\delta_s\delta_t^4\).
The kernel theorem `signed_sharp_dvd` covers both signs. The grid bridge `signed_frame` obtains its hypotheses from the original entries in each ordering. [Signed prime splitting](../lean/WholeSquareOuterSlopePrime.lean) · [Primitive frames](../lean/WholeSquareOuterSlopeSignedGrid.lean) · [Coefficient arithmetic](WholeSquareOuterSlopeCertifiedHeight.md#specialization-and-the-smaller-exponent)

The two horizontal slope errors, using the common cubic ratio \(\kappa\), give \(v\le u\) and
\[
A|s-t|\le 2(1+|s|+|t|)^3u .
\]
For the vertical comparison write \(E=A+\alpha(C-A)\) and \(F=A+u+\beta(C+v-A-u)\). The actual positive midpoint roots satisfy \(F^3-E^3=(A+u)^3-A^3\), so \(0<F-E\le A+u\). The identity
\[
(\alpha-\beta)(C-A)=u-(F-E)-\beta(u-v)
\]
then gives \(|\alpha-\beta|(C-A)\le A+(1+|\beta|)u\), including either extrapolation sign. Multiplying by the common denominators gives
\[
A\le\frac{2S^3u}{H^2\delta_s},\qquad
C-A\le\frac{VA+Tu}{\delta_t}.
\]
Substitute the bound for \(u\) and use \(\delta_s\le S,\ \delta_t\le T,\ H\le S,\ V\le T\). This gives \(A\le13122S^7T^{16}\), \(C-A\le19683S^7T^{16}\) and \(v\le6561S^7T^{16}\). The largest corner \(C+v\) is at most \(39366 S^7T^{16}\). [Signed real inequalities](../lean/WholeSquareOuterSlopeSigned.lean)

## Product through the shared ninth root

The exact directional bound on the largest normalized corner is
\[
D=6561 S^4T^{12}\delta_t^3
  \left[2S^3(\delta_t+V)+H^2\delta_s(T+\delta_t)\right].
\]
Indeed \(v\le u\), \(A\le 2S^3u/(H^2\delta_s)\), and \(C-A\le (VA+Tu)/\delta_t\). Inserting the bound for \(u\) and collecting gives \(C+v\le D\). Write \(D_{ij}^\top\) for the value obtained by exchanging the axes. Both estimates hold for the same normalized corner maximum. [Directional bound and exact coefficients](../lean/WholeSquareOuterSlopeSignedBound.lean)

The raw maximum corner in the \((0,0)\) chart is \(Z\), and in the \((2,2)\) chart it is exactly \(g_{11}\). Consequently
\[
 Z^2\le m_{00}^2D_{00}D_{00}^{\top},\qquad
 g_{11}^2\le m_{22}^2D_{22}D_{22}^{\top}.
\]
The two chart scales have product dividing \(g_{11}\). With the positive integer \(q=g_{11}/(m_{00}m_{22})\), the displayed product gives
\[
 Z^2q^2\le J,\qquad J=D_{00}D_{00}^{\top}D_{22}D_{22}^{\top}.
\]
Thus \(g_{11}\) itself is the second target for the height argument. Its exact cubic identities enter both the primitive chart construction and the coprimality of the chart contents. Recovering a separate upper bound for the omitted \(Z\) in the upper chart would add an extrapolation factor. [Exact quotient and product](../lean/WholeSquareOuterSlopeSignedBound.lean) · [Ninth-root divisibility](../lean/WholeSquareOuterSlopeCharts.lean)

Specifically \(D\le39366 S^7T^{13}\delta_t^3\le39366 S^7T^{16}\). It follows that
\[
 Z^2\le 39366^4 P_{00}^{23}P_{22}^{23}
 \le (39366\cdot157464)^2 P_{00}^{23}P_{22}^{25}.
\]
These two bounds are kernel theorems under `SortedRootGrid g` and `Primitive g`, with coefficients from the exact signed slopes at their canonical lcm denominators. [Whole-grid inequalities](../lean/WholeSquareOuterSlopeSignedBound.lean)

## What the exact deltas give

With \(a_i=g_{i1}-g_{i0}\) and \(b_i=g_{i2}-g_{i1}\), horizontal signed slopes are \(-a_i/b_i\) in the lower chart and \((a_i+b_i)/a_i\) in the upper chart. Hence
\[
 \delta_{s,00}=H_{00}\frac{|a_1b_2-a_2b_1|}{b_1b_2},\qquad
 \delta_{s,22}=H_{22}\frac{|a_0b_1-a_1b_0|}{a_0a_1}.
\]
The vertical formulas use the transpose. Let \(\Delta\) be the product of these four exact positive integers. The directional upper bound gives \(J\le39366^4(P_{00}P_{22})^{20}\Delta^3\). Dropping positive summands in \(D\) gives \(D\ge13122S^7T^{12}\delta_t^4\), hence \(J\ge13122^4(P_{00}P_{22})^{19}\Delta^4\). The determinant saving therefore still depends on the simultaneous size of the coefficient budgets and the unused ninth-root factor \(q\).

A sufficient input on all primitive full grids is \(J\le K Z^{2-\epsilon}q^2\) for fixed \(K>0,\epsilon>0\). It would imply \(Z\le K^{1/\epsilon}\). The integer specializations \(J\le KZq^2\) and \(J\le KZ\) imply \(Z\le K\) in Lean. An upper estimate of order \(Z^{2-\epsilon}\) for \((P_{00}P_{22})^{20}\Delta^3/q^2\) would also suffice and allows one chart to offset the other. The full-grid equations and the verified divisibilities establish the lower bound \(Z^2q^2\le J\). A subcritical upper bound for \(J/q^2\) on all genuine grids remains open. [Conditional cutoff](../lean/WholeSquareOuterSlopeSignedBound.lean)

## Verification

Lean 4.33.1 in the original environment checked the signed prime specialization, the primitive chart construction, both full-grid inequalities and the conditional cutoff. The `#print axioms` outputs list only `propext`, `Classical.choice` and `Quot.sound`. FormalConjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The signed full-grid source SHA-256 is `c705a812e4f2b5d361998ed44a13e065a7b2187331319b46cd6fe6b7e8c1bacb`. [Full-grid kernel](../evidence/WholeSquareOuterSlopeSignedBound.kernel.log) · [Primitive frames kernel](../evidence/WholeSquareOuterSlopeSignedGrid.kernel.log) · [Signed prime kernel](../evidence/WholeSquareOuterSlopeSignedPrime.kernel.log) · [Chart denominators kernel](../evidence/WholeSquareOuterSlopeCharts.kernel.log) · [Signed inequalities kernel](../evidence/WholeSquareOuterSlopeSigned.kernel.log)
