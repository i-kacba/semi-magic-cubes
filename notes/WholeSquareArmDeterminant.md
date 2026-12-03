# Two integral arm comparisons and the score threshold

Write the ordered roots as \((a,b,e;\ c,d,f;\ h,i,Z)\), and let \(k=T_{\mathrm{id}}/G_T\) and \(S\) be the lowest nonidentity score. Use \(L=\min(b,c)\), \(U=\min(f,i)\), and the actual separation bounds \(aS\le kL\), \(dS\le kU\). Write
\[
q_+=\gcd(f,i),\quad (F,I)=(f,i)/q_+,\qquad
q_-=\gcd(e,h),\quad (E,H)=(e,h)/q_-,
\]
\[
H_+=\max(F,I),\qquad H_-=\max(E,H),\qquad T=FH-EI.
\]
The two \(H_\pm\) are heights of reduced arm directions. They are invariant under integral homothety.

## A determinant for all integral grids

Put \(u=f-e>0\), \(v=i-h>0\). The two cube differences give \(u f^2<c^3-a^3<d^3\) and \(v i^2<b^3-a^3<d^3\). Consequently
\[
 \left|\frac{u}{f}-\frac{v}{i}\right|<\tau=(d/U)^3<1,\qquad h/i>1-\tau.
\]
Since \(fh-ei=fi(u/f-v/i)\) and \(fh/(q_+q_-)=FH\), this gives \((1-\tau)|T|<\tau H_+H_-\). The separation \(dS\le kU\) then yields
\[
 |T|S^3<k^3(|T|+H_+H_-).
\]
When \(T\ne0\), its integer absolute value is at least one, so \(S^3<k^3(1+H_+H_-)\). In particular \(S^3\ge k^3(1+H_+H_-)\) forces exact parallel directions.

If \(T=0\), the two normalized arm directions agree. Cancelling the upper chords gives
\[
 (Ic)^3-(Fb)^3=(I^3-F^3)a^3.
\]
Its right side is nonzero because \(f\ne i\). The distinct positive integers \(Ic,Fb\) have cube difference larger than the square of their maximum. Their maximum is at least \(H_+L\), so \(H_+^2L^2<|I^3-F^3|a^3<H_+^3a^3\). With \(aS\le kL\) and \(LS\le dS\le kU\) this gives
\[
 L^2<H_+a^3,\qquad S^4<k^4 H_+ U.
\]
The determinant test and its zero case together use the upper, outer and lower rectangles of the same integral array. [Lean](../lean/WholeSquareArmDeterminant.lean)

## Eliminating \(Z\) in the fast-score region

If \(Z^2\le B S^7\) for \(B>0\), the previous branches give
\[
\begin{array}{ll}
T\ne0:&Z^6<B^3 k^{21}(1+H_+ H_-)^7,\\
T=0:&Z^2<B^8 k^{56}H_+^{14}.
\end{array}
\]
In the parallel branch one first gets \(S<Bk^8H_+^2\) by squaring \(S^4<k^4H_+Z\). For example \(B=k=1\) and \(H_+,H_-\le2\) force \(T=0\), since \(S\ge2\) and \(S^3<5\) would be impossible. Then \(S<4\) and \(Z^2\le3^7\), hence \(Z<47\). This is a numerical cutoff under the displayed hypotheses.

With \(k,B\) bounded, an escaping sequence in this region must have \(H_+H_-\gg Z^{6/7}\) in the nonparallel branch, or \(H_+\gg Z^{1/7}\) in the parallel branch. In the slow-score region, a bounded \(H_+H_-\) and bounded \(k\) still bound \(S\) in the nonparallel branch. The existing bounded-nonidentity theorem gives finiteness of primitive grids in that slice using its stated geometric inputs. The parallel branch with bounded \(k,H_+\) improves the slow-score upper exponent to \(1/4\). [Explicit cutoff in Lean](../lean/WholeSquareArmDeterminant.lean) · [Bounded nonidentity coordinates](WholeSquareProjectiveTransversalFiniteness.md)

## An all-nine content restriction in the residual region

Let \(G_0\) be the canonical gcd of the eighteen products from different rows and columns. On a primitive grid write
\[
adZ=G_0^2 K_0,\qquad uv=G_0 J,\qquad
\Pi=G_T/G_0^2,\quad K_0=k\Pi.
\]
Here \(J,K_0,\Pi\) are positive integers. The exact mixed step identity yields
\(adZ J^2(fi)^4<K_0(bc)^6\) by bounding each chord norm below by the square of its larger root. The upper rectangle gives \(Z^4<4\max(f,i)^4\). Inserting \(bc\le d^2\) and \(dS\le kU\) gives the checked inequality
\[
 a Z^5 S^{11}J^2<4K_0 k^{11}U^7 .
\]
Thus \(\Pi/(aJ^2)>S^{11}/(4k^{12}Z^2)\). With bounded \(k,\Pi\), the exponent for \(S\) drops from \(2/7\) to \(2/11\). At \(S\gg Z^{2/7}\) with bounded \(k\), the normalization surplus satisfies \(\Pi/(aJ^2)\gg Z^{8/7}\). These assertions use divisibility of the product of the two integer steps by \(G_0\), and the primitive grid's exact transversal factorization. [Mixed step content](../lean/WholeSquareIdentitySteps.lean) · [Exact transversal surplus](WholeSquarePrimitiveTransversalCharts.md) · [Residual bound](../lean/WholeSquareArmDeterminant.lean)

## The two algebraic approximations and uniformity

The moving targets are \(\alpha_+=(F^3+I^3)^{1/3}\) and \(\alpha_-=(E^3+H^3)^{1/3}\). Both are positive irrational pure cubics, by Fermat at exponent three. The approximants are \(Z/q_+\) and \(Z/q_-\). On a primitive grid the integer vector \((Z,q_+,q_-)\) is primitive with sup norm \(Z\). A prime common to its entries divides five physical roots. The upper and outer cube equations force the prime into \(d,a\); the two short cube equations then force it into \(c,b\). This checks all nine roots.

Let \(L_+=\alpha_+q_+-Z\), \(L_-=\alpha_-q_--Z\), both positive. The three forms \(Z,L_+,L_-\) are linearly independent on the three-dimensional vector even when \(\alpha_+=\alpha_-\). The two positive cube norm defects are \(d^3\) and \(a^3\). Difference-of-cubes factorization gives
\[
 \frac{(ad)^3}{36Z^3}< ZL_+L_- <\frac{(ad)^3}{9Z^3}
 \le\frac{k^9 U^6}{9S^9Z^3}.
\]
The last step uses both separations, since \(aS^2\le k^2 U\) and \(dS\le kU\). A strict power saving in the actual linear product is equivalent, up to changing its constant, to \(ad\ll Z^{1-\eta}\) for some \(\eta>0\), or \(G_T k\ll Z^{2-\eta}\). The upper estimator from separations alone cannot certify this for bounded \(k\). Indeed the earlier inequality \(S^7Z^3<4k^9 U^5\) bounds that estimator from below by \( (Z/S)^{3/5}/(9\cdot4^{6/5}k^{9/5})\), which is at least a constant times \(Z^{3/7}\) for bounded \(k\). [Primitive vector and linear forms in Lean](../lean/WholeSquareArmDeterminant.lean) · [Earlier score budget](../lean/WholeSquarePivotWeight.lean)

A finite menu of the two targets together with \(ad\ll Z^{1-\eta}\) suffices for qualitative finiteness. For one fixed pair, Schmidt gives finitely many proper rational subspaces for the primitive vector when \(ZL_+L_-\ll Z^{-3\eta}\). On an escaping subsequence the normalized vector tends to \((1,\alpha_+^{-1},\alpha_-^{-1})\), since \(a,d\ge1\) and \(ad\ll Z^{1-\eta}\). A rational plane through this limit gives a relation \(\alpha_-^{-1}=r+s\alpha_+^{-1}\) with rational \(r,s\), \(s\ne0\). Cubing and comparing coefficients in the cubic basis forces \(r=0\). Any such plane imposes \(\alpha_+q_+=\alpha_-q_-\) on its vectors, contrary to \(a<d\). Therefore no exceptional plane admits an escaping subsequence. This application uses the fixed-form theorem as an external input. [Schmidt, fixed algebraic forms](https://doi.org/10.2307/1970824)

The amounts of uniformity in the approximation theorems are different.

- Roth controls reduced denominators for each fixed irrational target. For these moving cubics, \(h(\alpha_\pm)=\frac13\log(\alpha_\pm^3)=\log H_\pm+O(1)\) by the monic minimal polynomial, whereas \(h(Z/q_\pm)\le\log Z\). A count for a fixed target gives no common denominator threshold as these coefficients vary. [Roth](https://doi.org/10.1112/S0025579300000644)
- Evertse–Ferretti's quantitative fixed-system theorem bounds the number of subspaces and retains the height \(H_{\mathcal L}\) of the forms in its threshold. Quang's moving hyperplanes require a fixed number field and set of places, nondegeneracy and \(h(L_j)=o(h(\mathbf x))\). In the fast-score region with bounded \(k\), at least one of the two moving forms has height at least \((1/7)\log Z-O(1)\). The small-height hypothesis therefore fails there on escaping sequences for this pair of forms. The slow-score region does not force any of these hypotheses. [Evertse–Ferretti, Theorem 2.1](https://arxiv.org/html/1008.2340) · [Quang, Theorem 2.4](https://arxiv.org/html/1610.08391)
- Runge requires integral values of a specified rational function and enough pole components relative to the places used, even in the versions that vary the number field and place set. Here reducing \(Z/q_\pm\) supplies neither a fixed denominator-prime menu nor a common pole count for curves of moving coefficients. [Levin, §1](https://arxiv.org/html/0805.1345)

For an absolute cutoff by the determinant argument, the open inputs are a uniform upper control of the primitive arm heights and a further arithmetic bound in the slow parallel region. The conditional Subspace argument has separate inputs, a small content ratio and a fixed target menu.

[Lean declarations](../lean/WholeSquareArmDeterminant.lean) · [Pinned kernel audit](../evidence/WholeSquareArmDeterminant.kernel.log)
