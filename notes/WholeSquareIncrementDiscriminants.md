# Gluing discriminants of opposite root increments

Let \(x_{ij}\) be the positive roots in additive order, and set \(Z=x_{22}\). Write \(R_{ij}\), \(i,j<2\), for the rectangle with northwest corner \(x_{ij}\) and southeast corner \(Z\). Each of the two matchings \(00,11\) and \(01,10\) uses the four outer arms \(x_{02},x_{12},x_{20},x_{21}\) once. Write \(U_D,U_C\) for the products of the four reduced increment numerators on the two matchings.

## Discriminants with their scale restored

In a rectangle \((A,B;C,D)\), define
\[
 h=D-C,\qquad k=D-B,\qquad m=B+C-A-D,\qquad W=B^2+C^2-A^2-D^2.
\]
The two pairs of ordinary steps are \((h+m,h)\) and \((k+m,k)\). The mixed cube identity gives
\[
 W=m(2A+m)-2hk,\qquad 3W^2=12h(h+m)k(k+m)-m^4.
\]
Both \(m\) and \(W\) are positive. On the additive cube-value rectangle they are the integrals of the negatives of the mixed derivatives of \(s^{1/3}\) and \(s^{2/3}\), respectively, with \(s=A^3+x+y\). The second density is the first times \(s^{1/3}\), giving \(A<W/m<D\).

Let \(g_h=\gcd(h,m)\), \(g_v=\gcd(k,m)\), and let \(M/N,P/T\) be the reduced long-to-short ratios. Then the positive normalized radical is \(w=W/(g_hg_v)\), so
\[
 3w^2=12MNPT-(M-N)^2(P-T)^2.
\]
Since the square of the reduced denominator of \(w\) divides \(3\), the radical is integral. The raw \(W\) and \(m\) telescope under horizontal and vertical cuts. In particular
\[
 (g_hg_vw)_{00}+(g_hg_vw)_{11}-(g_hg_vw)_{01}-(g_hg_vw)_{10}
 = W_{\{0,1\}\times\{0,1\}}.
\]
For \(R_{ij}\), the two short steps are \(h_j=Z-x_{2j}\) and \(k_i=Z-x_{i2}\); hence its weight is \(h_jk_i/(N_{ij}T_{ij})\). The same short step gives \(N_{0j},N_{1j}\mid h_j\) and \(T_{i0},T_{i1}\mid k_i\). When one cuts a span into two, the longer steps and shorter steps separately add. Its ratio is the weighted mean of the two subspan ratios with the shorter steps as weights. These identities use the actual step contents.

For any prime, the cube-gap factorization also gives
\[
 M=\frac{F(C,D)}{\gcd(F(A,B),F(C,D))},\qquad F(s,t)=s^2+st+t^2,
\]
with the transposed formula for \(P\). Thus the horizontal numerators of \(R_{0j}\) and \(R_{1j}\) both divide \(F(x_{2j},Z)\). The two vertical numerators that share a right step have the corresponding common bound. [Normalized rectangle test](../lean/PairedIncrementRatios.lean)

## A bound from the inert parts of the four arm gcds

For a positive integer \(n\), let \(I(n)=\prod_{p\equiv2\bmod3}p^{v_p(n)}\), including \(2\). For any such prime the Eisenstein norm valuation gives
\[
 v_p(y^3-x^3)=v_p(y-x)+2\min(v_p(x),v_p(y)).
\]
To compare two horizontal steps of a rectangle, put \(s=\min(v_p(C),v_p(D))\), \(t=\min(v_p(A),v_p(B))\). The equal cube gaps give
\(v_p(B-A)-v_p(D-C)=2(s-t)\).
If \(v_p(A)\ne v_p(B)\), then \(v_p(B-A)=t\) and the shared cube gap has depth \(3t\ge 3s\). If the two top corner depths agree, then \(t=v_p(B)\). Taking the positive part in either case gives the exact formula
\[
 v_p(M)=2\big(s-v_p(B)\big)_+,\qquad
 v_p(P)=2\big(\min(v_p(B),v_p(D))-v_p(C)\big)_+ .
\]
When \(v_p(M)=2e>0\), the top two roots have depth \(v_p(B)=s-e\), and the bottom two have depths at least \(s\). Both vertical steps therefore have depth \(s-e\), while \(v_p(g_h)=v_p(D-C)\ge s\). Consequently \(v_p(g_h)\ge v_p(g_v)+e\), with the transposed result for \(P\). In particular \(\sqrt{I(M)}\mid g_h\) and \(\sqrt{I(P)}\mid g_v\). For \(p\ge5\) this credit also follows from the inert norm \(((M-N)(P-T))^2+3w^2\). If \(p\mid M\), nonisotropy gives \(p\mid P-T\), and coprimality makes \(P,T\) units. The valuation of the norm then gives \(v_p(M)=2\min(v_p(P-T),v_p(w))\). The cube-gap proof also gives the credit at \(2\).

For either matching, multiplying the four step estimates gives
\[
 U\sqrt{I(U)} < Z^4.
\]
Primitivity turns this into a common bound for the minimum of the two products. Set
\[
 L=\operatorname{lcm}\big(
  I(\gcd(Z,x_{02})),I(\gcd(Z,x_{12})),
  I(\gcd(Z,x_{20})),I(\gcd(Z,x_{21}))\big).
\]
At an inert prime put \(\alpha_i=\min(v_p(Z),v_p(x_{i2}))\) and
\(\beta_j=\min(v_p(Z),v_p(x_{2j}))\). The exact local contribution is
\[
 v_p(M_{ij}P_{ij})=2|\alpha_i-\beta_j|.
\]
If \(p\mid Z\), at least one of the four arm roots is a unit. Otherwise all nine cube values would be zero modulo \(p\) by additivity, violating primitivity. When \(p\nmid Z\), all the capped depths are zero. Either way the minimum of the four capped depths is zero. The sum of the four cross distances is at least twice their range. Indeed the four distances form a cycle, and the two paths between a minimum and a maximum each have length at least the range. Thus
\[
 L^2\mid \sqrt{I(U_D)I(U_C)},\qquad
 \boxed{\min(U_D,U_C)<Z^4/L}.
\]
This gives a power saving on the full-grid slice \(L\ge Z^\delta\), uniformly with exponent \(4-\delta\) for every fixed \(\delta>0\). At split primes, the reduced numerator can retain the outer quadratic factor when its paired inner factor has smaller depth. Obtaining a bound on the smaller product in the remaining slice requires a further estimate there or on the long steps themselves. [Inert norm valuation](../lean/NonunitGapDeterminant.lean) · [Local cube-gap content](../lean/WholeSquareLocalGapContent.lean)

Equivalently, set \(A_i=I(\gcd(Z,x_{i2}))\) and \(B_j=I(\gcd(Z,x_{2j}))\). For either matching \(\pi\) of the row and column indices its exact inert radical is
\[
 \sqrt{I(U_\pi)}
 =\frac{A_0A_1B_0B_1}{\big(\gcd(A_0,B_{\pi(0)})\gcd(A_1,B_{\pi(1)})\big)^2}.
\]
Thus the two radicals have one common numerator in this expression and their quotient is a rational square. Substituting the larger radical sharpens the bound using the same four arm gcds.

The same estimate holds up to the factor \(3\) when the definition of \(I\) also retains the prime \(3\). To see this, for an edge with endpoint minimum depth \(t\), its cubed gap has depth \(v_3(y-x)+2t+\eta\), where \(\eta=1\) if \(v_3(y-x)>t\) and \(\eta=0\) otherwise. After stripping \(3^t\) this follows by evaluating \(F(x,y)\) when \(y=x+3u\), or reducing \(F\) modulo \(3\) when \(x\not\equiv y\). With the same \(s,t\) as above, if the top endpoint depths are unequal then the top cube gap has depth \(3t\), forcing \(s\le t\) and no numerator contribution. If the top endpoints have equal depth, then \(t=v_3(B)\). When \(s=t\), the common cube gap uniquely determines the step depth since \(e\mapsto e+\mathbf{1}_{e>t}\) is strictly increasing. When \(s<t\), the numerator depth is zero. When \(s>t\), it lies between \(2(s-t)-1\) and \(2(s-t)\). So the upper gcd credit still holds and each of the four distances in the product of matchings loses at most one unit of numerator depth. With \(L'\) formed using this enlarged prime set, this gives \(\min(U_D,U_C)<3Z^4/L'\).

## Eight roots and the available matching

The matchings each use \(Z\), all four arms, and two disjoint northwest corners. If the missing root is an arm or \(Z\), both matchings are affected. If it is one of the other four roots, the opposite matching remains available. In a rectangle with three rational roots, a rational ratio of opposite ordinary steps forces the fourth root rational, by solving one linear equation with nonzero step and ratio. Thus any affected rectangle in an exactly-eight-root grid lacks rational readings of its step ratios.

In the centre-missing family, the available matching is \(01,10\). The four corners stay \((1,10;9,12)\). The middle-row pair \((h,k)\) has \(k^3-h^3=999\), and the middle-column pair \((l,m')\) has \((m')^3-l^3=728\). The four ratios are
\[
 (k-h)/3,\quad (9-h)/(12-k),\qquad
 (m'-l)/2,\quad (10-l)/(12-m').
\]
Choose compact real intervals in the positive, strictly ordered chamber, with all nine values separated. Use the existing residue classes at \(73\) on the two curves. They keep the central value a noncube. Let \(D_1,D_2\) be the common denominators within each pair. The primitive scale is \(\operatorname{lcm}(D_1,D_2)\) because the corner root \(1\) is retained, and \(Z=12\operatorname{lcm}(D_1,D_2)\). [Chamber, congruences and primitive scale](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large)

On each plane Fermat cubic the difference ratio projects from the rational flex \(O\) at infinity, while the other ratio projects from \(Q_1=(9,12)\) or \(Q_2=(10,12)\). In each projection the pencil of lines has one fixed base point on the smooth cubic with multiplicity one, leaving degree two. The hyperplane divisor is equivalent to \(3[O]\). For each pair, the two ratios have height divisors \(2[O]\) and \(3[O]-[Q_i]\). With the canonical height attached to \([O]\) and its bilinear pairing \(\langle\cdot,\cdot\rangle\), their sum at \(P_i\) is
\[
 4\hat h(P_i)+2\langle P_i,Q_i\rangle+O(1).
\]
Here the translated point divisor has height \(\hat h(P_i-Q_i)+O(1)\). A bounded affine real chart gives \(\log D_i=3\hat h(P_i)+O(1)\), and the logarithmic height of each ratio is the log of its reduced numerator since it is greater than one. Consequently
\[
 \log U_C=\tfrac43\log(D_1D_2)
                 +2\langle P_1,Q_1\rangle+2\langle P_2,Q_2\rangle+O(1).
\]
In particular along unbounded sequences on these compact charts \(U_C\gg_\epsilon Z^{4/3-\epsilon}\). Fix the certified \(P_2=(316/57,550/57)\) and let \(P_1=P_{1,0}+nQ_1\), with the certified \(P_{1,0}=(183/14,207/14)\). Use a real interval for \(h\) around \(3\). At \(h=3\), the nine real roots have strict order \(1<h<l<*<9<m'<10<k<12\), by comparison of their cubes. This order persists on a small compact interval. The positive rational pair \(Q_1\) has infinite order. Take positive \(n\) divisible by the order of the reduction of \(Q_1\) at \(73\), and retain the indices landing in the chosen real interval. This leaves infinitely many \(n\to\infty\), keeps the ninth noncube, and gives \(\log(D_1D_2)=\log Z+O(1)\) with \(\langle P_1,Q_1\rangle=n\hat h(Q_1)+O(1)\). Therefore even \(U_C=O(Z^{4/3})\) fails on the available matching. The product \(U_D\) involves the irrational centre on this family. Any argument for an \(O(Z^{4/3})\) estimate on the smaller product in full grids must distinguish those grids from the available matching in this relaxation. [Infinite order of a positive pair](single_gap_limits.md) · [Height divisors and Néron–Tate pairing](https://doi.org/10.1007/978-0-387-09494-6)

The Lean certificate covers the raw and normalized discriminants, weighted gluing, the inert positive-part valuation, the exact rectangle depth and credit, the primitive arm test, and the matching comparison. The prime-product assembly, the extension at three and the elliptic height argument are written proofs. [Lean](../lean/WholeSquareIncrementDiscriminants.lean) · [Pinned audit](../evidence/WholeSquareIncrementDiscriminants.kernel.log)
