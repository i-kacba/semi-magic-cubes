# Crossed cube gaps and the single-step correction

Let \(g\) be a sorted positive primitive integral grid, \(J=h^2s\) with \(s\) squarefree, and \(A\) the least positive square cover of \(N_1\). The fit at three removes the whole \(3^9\) from the chart for \(A\). Put
\[
 T=K\det(g)h,\qquad A=\operatorname{rem}(\Delta,T),\qquad
 \operatorname{rem}(x,y)=x/\gcd(x,y).
\]
Thus at every prime \(a=v_p(A)=(d-t)_+\), where \(d=v_p(\Delta)\) and \(t=w+\lfloor j/2\rfloor\) with \(w=v_p(K)+v_p(\det g)\) and \(j=v_p(J)\). The formula includes \(3\) and the nonunit layouts. [Unscaled cover and depth](../lean/WholeSquareQuarticCrossedCredit.lean) · [Ramified fit](../lean/WholeSquareRamifiedNumerator.lean)

## The exact step correction

Define \(E=\operatorname{rem}(A^3J,\Delta^3)\). This is the least positive integer with \(A^3J\mid\Delta^3 E\). Its exact prime depth is one when \(j=1,\ w=0\), and zero otherwise. To see the only possible overrun, if \(a>0\) then
\[
 3a+j-3d=(j\bmod2)-\lfloor j/2\rfloor-3w .
\]
If \(a=0\), then \(j\le3d\) since each of the three steps representing a gap divides that gap. The condition \(j=1,\ w=0\) itself implies \(a>0\): \(j\le3d\) forces \(d>0\), and \(t=0\). In particular \(E\mid J\), and with \(G=\gcd(A,s)\) one has \(E=G/\gcd(G,T)\). Each exceptional prime occurs exactly once. [Lean](../lean/WholeSquareQuarticCrossedCredit.lean)

## The common divisor of the two axes

For four distinct integer roots \((a,b;c,d)\) satisfying the rectangle equation, put \(H=b^3-a^3,\ V=c^3-a^3\). Use the three products of ordinary differences incident to \(b,c,d\):
\[
 X_b=(b-a)(c-b)(d-b),\quad X_c=(c-a)(c-b)(d-c),\quad
 X_d=(d-a)(d-b)(d-c).
\]
Then \(\gcd(H,V)\mid\operatorname{lcm}(|X_b|,|X_c|,|X_d|)\). The four-root Vandermonde is a linear combination of \(H,V,H+V\). Each coefficient is, up to sign, the Vandermonde divided by one \(X\). Multiplying by any common multiple of the three \(X\)'s and cancelling the nonzero Vandermonde proves the divisibility. This proof includes nonunit steps and all primes. [Lean](../lean/WholeSquareQuarticCrossedCredit.lean)

Let \(L\) be the lcm of these nine rectangle lcms. Let \(C\) be the lcm of the nine perpendicular gap gcds. Then \(C\mid L\) and \(C^2\mid\Delta\). If \(M_h,M_v\) are the lcms of the three gaps on each axis, \(C=\gcd(M_h,M_v)\). At a given prime this is the smaller of the two maximum gap depths. Let \(G_h,G_v\) be the adjacent-gap gcds. The two smaller depths on each axis agree, since its largest gap is a sum of the others. Consequently
\[
 U=\Delta/C^2
   =(G_hG_v)^2\,\frac{\operatorname{lcm}(M_h,M_v)}{\gcd(M_h,M_v)} .
\]
Lean verifies \(C\mid L\) and \(C^2\mid\Delta\) directly on a sorted grid. [Lean](../lean/WholeSquareQuarticCrossedCredit.lean)

## Using both credits together

Allocate \(I=\gcd(C^2,T)\) to the common factor first. The exact complementary factors are
\[
  F=C^2/I,\qquad
  R=\frac{U}{\gcd(U,T/I)},\qquad
  A=FR,\qquad R^3J\mid U^3 I^3E .
\]
The last divisibility follows by cancelling \(F^3\) from the corrected budget. At a prime write \(c=v_p(C),u=v_p(U),i=\min(2c,t)\). The depth of the remaining factor is \(r=(u-(t-2c)_+)_+\). The slack of the corrected norm budget after this cancellation is
\[
 3u+3i+v_p(E)-3r-j
   =3\min(2c+u,t)+v_p(E)-j .
\]
This is the same slack as before clipping, at every prime. The crossing identity and the exception have an exact joint use, and the norm credit is counted once. [Lean combined budget](../lean/WholeSquareQuarticCrossedCredit.lean)

The resulting numerical bounds are
\[
 A\ \le\ \min\!\left(\min_S Q,\ \frac{\Delta}{I},
                        \left(\frac{\Delta^3 E}{J}\right)^{1/3}\right)
     \ \le\ 3^6 Z^{12} E^{1/3}.
\]
The norm bound improves the earlier \((\Delta^3G/J)^{1/3}\) by the factor \((G/E)^{1/3}\). This is strict whenever \(E<G\). The common-factor cap \(\Delta/I\) improves the corrected norm cap when \(I^3>J/E\). Thus the improvement in both comparisons is explicit. The first comparison supplies a power of \(Z\) when \(G/E\) does, and the second when \(I^3E/J\) does.

For comparison with the current joint norm bound, write \(X\) for the actual weight in \(16N_1^{10}X^5<3^{120}Z^{239}\). Since \(N_1=A^2/G\), that bound gives
\[
 A < \frac{3^6}{16^{1/20}}\,Z^{239/20}G^{1/2}X^{-1/4}.
\]
The explicit envelope \(3^6 Z^{12}E^{1/3}\) is strictly smaller than this weighted envelope exactly when \(G^{30}>(16Z)^3 E^{20}X^{15}\). With \(E=G=X=1\), the joint norm envelope is smaller by the factor \((16Z)^{1/20}\). The two bounds therefore give a minimum with a precise comparison, and the crossing calculation alone yields no uniform improvement of the joint exponent. [Joint norm bound](WholeSquareNumeratorNormMedian.md) · [Lean weighted inequality](../lean/WholeSquareNumeratorNormCutoff.lean)

The unrestricted size estimate for the pooled star lcm is \(L\le W^{36}\), where \(W=Z-g_{00}\), by the product of the 36 ordinary pair differences. In contrast, the two full cube spans sum to \(Z^3-g_{00}^3\). On each axis the product of the three gaps is at most one quarter of the cube of the full span, giving \(C\le (Z^3-g_{00}^3)^3/32\le Z^9/32\). The known \(KZ^4<W^6\) gives \(W>Z^{2/3}\), so using \(W^{36}\) in place of \(C\) gives a weaker envelope throughout the admissible widths. [Width bound](../lean/WholeSquareAffineMinorResidual.lean)

In the existing Fourier local lift with all six gap depths equal to \(n\), the two determinants are units and \(v_p(J)=6n\). Then \(v_p(C)=n,\ v_p(U)=4n,\ v_p(I)=2n,\ v_p(F)=0,\ v_p(E)=0\), and \(v_p(R)=3n\). Thus the residual can carry the full cover depth even where the star lcm captures the shared gaps and the exceptional correction is a unit. This is a calculation on the local lift. [Local Fourier family](../lean/WholeSquareOmittedGapLocal.lean)

A uniform cubic bound still needs an estimate on \(R\) after its true overlap with \(T/I\). With the raw star upper bound substituted only for \(C\), the precise sufficient inequality is \(L^2R\le C_0 Z^3 I\). With the actual common divisor it is \(C^2R\le C_0 Z^3 I\). The weighted height cutoff also allows a factor \(B_0\sqrt{s}\) on the right, where \(B_0\) is the reduced denominator of \(\Delta/T\). A bound at either scale across all grids remains open.
