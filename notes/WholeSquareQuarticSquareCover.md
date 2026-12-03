# The least square cover of the split quartic numerator

On a sorted positive primitive root grid, let \(\Delta\) be the six-gap product, \(K\) the mixed minor, \(D=\det g\), and \(J\) the eighteen-step product. Write \(J=h^2s\) with \(h>0\) and \(s>0\) squarefree, and reduce \(\Delta/(3^9KDh)=A/B\) with \(A,B>0\). Then
\[
 N_{3^{18}}=\frac{A^2}{\gcd(A,s)},\qquad
 N_{3^{18}}\mid V^2\ \Longleftrightarrow\ A\mid V .
\]
The numerator identity follows by reducing \(A^2/(B^2s)\). At a prime of depth \(e>0\) in \(A\), the numerator has depth \(2e\) or \(2e-1\), both requiring depth \(e\) in \(V\). Thus \(A\) is the least positive cover, and \(A\mid Q\) for every eligible choice of \(S\) by the existing divisibility \(N_{3^{18}}\mid Q^2\). The real inequality keeps the reduced denominator and squarefree part:
\[
 (4Z^4 B)^2 s < (3^9 A)^2.
\]
In particular \(A\le C Z^3 B\sqrt{s}\) uniformly would suffice for the cutoff \(4Z<3^9 C\). On a primitive grid the separate ramified fit gives \(v_3(\Delta)\le v_3(KD)+\lfloor j_3/2\rfloor\). Thus the numerator of the unscaled fraction \(\Delta/(KDh)\) is a \(3\)-unit. Its reduced expression is \(A/B_0\) with \(B=3^9B_0\). In those coordinates the same inequality is \((4Z^4B_0)^2s<A^2\). [Lean](../lean/WholeSquareQuarticSquareCover.lean) · [Earlier numerator](../lean/WholeSquareQuarticNumerator.lean) · [Ramified fit](../lean/WholeSquareRamifiedNumerator.lean)

## A global upper estimate using the ordinary steps

Let \(j_p=v_p(J)\), \(d_p=v_p(\Delta)\), and let \(w_p=9v_p(3)+v_p(K)+v_p(D)\). The reduced numerator has exact depth \(a_p=(d_p-w_p-\lfloor j_p/2\rfloor)_+\) at every prime. Each of the three steps representing a given gap divides that gap, so \(J\mid\Delta^3\). Put \(G=\gcd(A,s)\). If \(a_p=0\), then \(j_p\le3d_p\) suffices for the following divisibility. If \(a_p>0\), then \(v_pG=j_p\bmod2\), and
\[
 3a_p+j_p=3d_p-3w_p-\lfloor j_p/2\rfloor+(j_p\bmod2)
 \ \le\ 3d_p+v_pG .
\]
Consequently
\[
 A^3 J\mid\Delta^3G,\qquad
 A^3\le G\prod_{\text{18 steps }y-x}(x^2+xy+y^2)\le G(3Z^2)^{18}.
\]
Equivalently \(A N_{3^{18}}\le\Delta^3/J\). The norm budget gives height exponent \(12\) for \(A/G^{1/3}\) with \(s\) varying over all grids. Together with the real lower bound it gives \(4B\sqrt{s}<3^{15}Z^8G^{1/3}\). A uniform inequality \(G\Delta^3/J\le C^3 Z^9 B^3s^{3/2}\) would suffice for the cubic cutoff with the weighted denominator. [Lean divisibility](../lean/WholeSquareQuarticSquareCover.lean)

The same valuation calculation sharpens the correction in writing. In the case \(a_p>0\), the difference \(3a_p+j_p-3d_p\) is \((j_p\bmod2)-\lfloor j_p/2\rfloor-3w_p\), which is positive exactly when \(j_p=1,\ w_p=0\). Thus \(A^3J\mid\Delta^3G_1\) already holds for \(G_1=G/\gcd(G,3KDh)\). Only a prime occurring just once in the eighteen-step product and absent from the determinant credit requires the correction, and its exponent is one.

## Combining crossed gaps at all primes

For each axis at a given prime, let \(R,C\) be the two largest depths and \(\rho,\gamma\) the two smallest depths. The least depth occurs twice in each triplet because the longest gap is the sum of the two shorter ones. Thus
\[
 d_p=2\min(R,C)+|R-C|+2\rho+2\gamma .
\]
Choose the rectangle of the two maximal gaps. If a positive integer \(L\) contains the ordinary diagonal products from all nine rectangles, the exact residual after removing the overlap with \(L^2\) is
\[
 v_p\!\left(A/\gcd(A,L^2)\right)=
 \big(2\min(R,C)+|R-C|+2\rho+2\gamma-w_p-\lfloor j_p/2\rfloor-2v_p(L)\big)_+ .
\]
An lcm of the diagonal products suffices. The exact formula includes nonunit roots and nonunit steps. The residual is supported on split primes, since \(A\mid Q\).

Here is the arithmetic of the shared term \(2m=2\min(R,C)\), allowing nonunit roots or steps. On the chosen rectangle \((a,b;c,d)\), let \(r\) be the least depth of a root and \(L_{\rm rect}=|(d-a)(c-b)|\). All four cubes agree modulo \(p^m\).

- If \(m\le3r\), then \(v_p(L_{\rm rect})\ge2r\) and \(j_p\ge4r\) because all four steps have depth at least \(r\). Thus \(2v_p(L_{\rm rect})+\lfloor j_p/2\rfloor\ge2m\).
- If \(m>3r\), the four roots have exactly depth \(r\). Divide each by \(p^r\) and put \(q=m-3r\). The four normalized unit roots have the same cube modulo \(p^q\). At a split prime, equality of a pair modulo \(p\) gives equality modulo \(p^q\), by the unit quadratic cofactor \(x^2+xy+y^2\equiv3x^2\). Any such ordinary difference has depth at least \(r+q\) before normalization. If there are \(c_0\) equal-residue edges and \(d_0\) equal-residue diagonals, then \(j_p\ge4r+c_0q\), \(v_p(L_{\rm rect})\ge2r+d_0q\), and their combined contribution is at least \(6r+2d_0q+\lfloor c_0q/2\rfloor\).
- If a diagonal repeats, the shared term is covered. If both diagonals have distinct residues, there are only three possible cube roots of a fixed nonzero residue, so one or two edges repeat. The remaining shared depth is at most \(2q-\lfloor c_0q/2\rfloor\). At \(31\) both diagonals repeat and the diagonal product already carries the depth \(2n\) of \(A\) in the existing model.

The same value family at \(31\) also realizes the one-edge case. Choose phases \((1,1,9;5,25,14;10,19,12)\) modulo \(31\). The two phase changes multiply cube roots by powers of \(5\), which has order three. The same simple-root Hensel argument lifts these phases. The only repeated residue is on edge \((0,0),(0,1)\). That step has depth \(n\), since its cube gap has depth \(n\) and its quadratic factor is a unit. All diagonal differences are units, and \(D\equiv21,\ K\equiv26\bmod31\) by their determinant formulas. The resulting local \(A\)-depth is \(2n-\lfloor n/2\rfloor\), entirely invisible to pooled diagonals. On an integer grid with this profile, the ordinary step supplies a nonzero multiple of \(31^n\) of size less than \(Z\). This phase calculation is written. [Existing value family](../lean/WholeSquareCofactorPivotLocal.lean)

An independent all-prime check is that the shared gap gcd divides the four-root Vandermonde, which is the product of those four steps and the two diagonals. Expanding in the cube column shows more: the same gcd divides the lcm of the three products of ordinary differences incident to \(b,c,d\). In each term the coefficient of a cube difference is the Vandermonde with the corresponding root omitted, and its product with that root's three incident differences is the full Vandermonde up to sign. Multiply the identity by the lcm and cancel the nonzero full Vandermonde. The lcm estimate and the residue analysis above are written calculations. Lean verifies the Vandermonde divisibility and the exact clipping formula. [Lean](../lean/WholeSquareQuarticSquareCover.lean) · [Unit diagonals](../lean/WholeSquareQuarticReadingDenominators.lean) · [Local family](../lean/WholeSquareCofactorPivotLocal.lean)

A larger integer pool covers the shared term uniformly. For each rectangle choose one ordinary diagonal and multiply it by each of the other five differences. Let \(L'\) be the lcm of the absolute values of all those products. If \(m\le3r\) its depth is at least \(2r\). Otherwise some pair of normalized residues repeats, and a product containing the repeated pair gives depth at least \(2r+q\). In either case \(2v_p(L')+\lfloor j_p/2\rfloor\ge2m\). Let \(G_h,G_v\) be the adjacent-gap gcds and \(M_h,M_v\) the lcms of the three gaps on each axis. Put \(U=\operatorname{lcm}(M_h,M_v)/\gcd(M_h,M_v)\). The exact clipping formula then gives the all-grid divisibility
\[
 A/\gcd(A,(L')^2)\mid (G_hG_v)^2U ,
\]
since the right-hand depth is \(2\rho+2\gamma+|R-C|\). This assembly uses the split support of \(A\) and the phase argument above. For an axial gap of depth \(e\) whose six endpoints are units, its three endpoint ratios are cube roots of unity modulo \(p^e\). If none equals \(1\bmod p\), two ratios use the same phase. Their difference vanishes modulo \(p^e\), so the corresponding ordinary \(2\times2\) root minor carries the full \(e\). The minor is nonzero on the sorted grid and has size at most \(Z^2\). Thus the one-axis excess also has an integral carrier in this case, with a choice among three minors for that gap. The calculation does not bound the combined size of those choices or the clipped ordinary differences at the scale \(Z^3B\sqrt{s}\).
