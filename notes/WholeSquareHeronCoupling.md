# Heron discriminants on both axes

For a fixed column pair let \(a,b,c\) be its ordinary steps, and \(w,u\) the consecutive vertical steps in any marked column. With \(X=u^2(bc)^3\), \(Y=(u+w)^2(ac)^3\) and \(W=w^2(ab)^3\), the cleared discriminator is \({\cal D}=(W-X-Y)^2-4XY\). The pair \((0,1)\) with marked column 2 gives the existing integer discriminator. The reversal \((a,b,c,u,w)\mapsto(c,b,a,w,u)\) preserves \({\cal D}\). Scaling the two step families by \(S,K\) multiplies it by \(S^{12}K^4\). [Existing discriminator](../lean/WholeSquareCriticalHeronZero.lean)

## A quadratic saving from the other axis

A short transverse step \(u\) comes with two close parallel steps \(b,c\). The exact cancellation is
\[
 W-Y=a^3w^2(b-c)(b^2+bc+c^2)-u(u+2w)(ac)^3 .
\]
If \(0\le a,b,c\le S\), \(u,w\ge0\), \(u+w\le K\), \(u\le LK\) and \(|b-c|\le LS\), then \(|{\cal D}|\le40 L^2 S^{12}K^4\). After dividing by the two scales, \(X\le L\), \(X\le L^2\), \(Y\le1\) and \(|W-Y|\le5L\), giving the bound for every \(L\ge0\). The first transverse step \(w\) and \(|a-b|\) work by reversal.

Write \(m=g_{00}\), \(Z=g_{22}\), \(H,V\) for the full horizontal and vertical cube spans, and \(h,v\) for the minima of the two consecutive cube gaps on the respective axes. Define
\[
 S=H/(3m^2),\quad K=V/(3m^2),\quad
 L_h=h/H+2Zh/(3m^4),\quad L_v=v/V+2Zv/(3m^4).
\]
For a column pair with cube gap \(J\), the ordinary steps are at most \(J/(3m^2)\). The thin vertical step on any marked column is at most \(v/(3m^2)\). The corresponding horizontal steps differ by at most \(2ZJv/(9m^6)\) by the two-gap contrast estimate. The positive real mixed difference agrees with the sign of the integral mixed difference. All three column pairs share the same \(v\), and transposition gives the same \(h\) for all row pairs. Hence
\[
 |{\cal D}_h(J)|\le 40 L_v^2(J/(3m^2))^{12}K^4,\qquad
 |{\cal D}_v(J')|\le 40 L_h^2(J'/(3m^2))^{12}S^4 .
\]
For any \(n\) readings in each direction the product of their moduli is at most
\[
 \bigl(40^2(L_hL_v)^2(SK)^{16}\bigr)^n .
\]
Take \(n=3\) for the three unordered pairs and one marked line in each axis, or \(n=9\) for all marked lines. Retaining individual \(J,J'\) in the factors improves the estimate when the measured pair itself is thin. [Contrast band](../lean/WholeSquareWideEndpoint.lean) · [Integral mixed difference](../lean/CubeRectangle.lean) · [Lean coupling](../lean/WholeSquareHeronCoupling.lean)

For \(m\ge\kappa Z\), \(L_h\le (1+2/(3\kappa^4))h/H\) and \(L_v\le(1+2/(3\kappa^4))v/V\). Thus thin gaps give savings at power \(2n\) of each gap ratio. For a very small corner one can instead use \(S_J=J^{1/3}\), \(K=V^{1/3}\), and \(L=\max((v/J)^{1/3},(v/V)^{1/3})\). An ordinary step is at most the cube root of its cube gap. The mixed contrast is the difference of two positive vertical steps across the same gap, so its magnitude is also \(\le v^{1/3}\). This version still saves when \(v\ll \min(J,V)\). This cubic-root specialization uses the written argument. At constant relative gaps these estimates have their full homogeneous power of \(Z\).

## The simultaneous real obstruction

Consider the exact cube-value array at height 1
\[
 \frac1{64}\begin{pmatrix}7&20&36\\18&31&47\\35&48&64\end{pmatrix}.
\]
It is additive, has distinct entries and minimum below \(1/8\). The Lean certificate encloses all nine real roots at height \(10^9\) in intervals of length 1 by checking the integer endpoint cubes. It then uses integer intervals for \(X,Y,W\) to check \({\cal D}\le-1\) for each of the 18 readings. Homogeneity gives, for every real \(Z>0\), a sorted positive grid with \(Z>2m\), every axial gap \(\ge 11Z^3/64\), and every reading \({\cal D}\le -(Z/10^9)^{16}\). Strict negativity and positive lower normalized magnitudes persist on an open neighborhood by continuity. The six-reading product already has the full homogeneous power \(Z^{96}\) along this real family. [Lean certificate](../lean/WholeSquareHeronChamber.lean)

A cap for primitive integral grids in the large-gap regime requires an arithmetic input. For example, on this neighborhood the real lower bound \(P\ge cZ^{96}\) would turn an arithmetic bound \(P\le C Z^{96-\epsilon}\) for the six-reading product into a height cap. The example only establishes a real family. [Pinned audit](../evidence/WholeSquareHeronCoupling.kernel.log)
