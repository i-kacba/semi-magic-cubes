# Original line contents and denominators on the nine Fermat sections

Use the original semimagic layout and write its common sum as \(T=c k^3\), with \(c>0\) cube-free. Let \(r_i,s_j\) be the root gcds of the rows and columns. Every line content divides \(k\). On each axis the three contents are pairwise coprime. A common divisor of two parallel lines divides the roots of the third because the transverse sums all equal \(T\), and primitivity then gives one. The least denominators of the six triples after dividing by \(k\) are \(b_i=k/r_i, b'_j=k/s_j\). In fact **any two entries on a line already give its least denominator**. A power \(m\) dividing \(k\) and those two integer roots has \(m^3\mid T\), so it divides the third root by the line equation as well. This works over all primes and at every crossing. [Lean](../lean/WholeSquareLineSectionDenominators.lean)

## What survives in the elliptic denominators

At a crossing with shared root \(w\), put \(S=T-w^3=C K^3\), with \(C\) cube-free. Let \((x,y),(u,v)\) be the two complementary pairs, and let \(a=\gcd(x,y), a'=\gcd(u,v)\). Dividing by \(K\) puts both pairs on the Fermat model \(X^3+Y^3=C\) of that crossing. Their common denominators there are \(A=K/a, B=K/a'\). Define
\[
 h=\gcd(k,w)=\gcd(K,w),\qquad e=K/h,\qquad b(w)=k/h .
\]
The two gcds defining \(h\) agree because for any divisor \(m\) of \(w\), \(m^3\mid T\) is equivalent to \(m^3\mid S\). Taking the denominators at the common level gives
\[
 b_i=b(w)\frac{A}{\gcd(e,A)},\qquad
 b'_j=b(w)\frac{B}{\gcd(e,B)},\qquad
 G_{ij}:=\gcd(b_i,b'_j)
   =b(w)\gcd\!\left(\frac{A}{\gcd(e,A)},\frac{B}{\gcd(e,B)}\right).
\]
For example, the row content is \(\gcd(w,a)=\gcd(h,a)\). The divisor-lattice identity \(\operatorname{lcm}(K/h,K/a)=K/\gcd(h,a)\) gives its displayed denominator after cancellation. Taking the gcd of the two formulas proves the crossing identity. Equivalently, the second factor is the part of \(\gcd(A,B)\) left after division by \(\gcd(e,\gcd(A,B))\), prime by prime. These equations identify exactly the factor outside an estimate for the intrinsic Fermat gcd. [Lean](../lean/WholeSquareLineSectionDenominators.lean)

If \(p\mid k\) and \(p\nmid w\), then \(p\nmid S\), so \(K,A,B\) are units at \(p\). The crossing gcd still contains the entire \(p\)-power of \(k\) through \(b(w)\). If every cell is a unit at \(p\), this happens in all nine sections simultaneously.

## Exact criterion from two crossings

Two different columns have coprime contents, hence \(\operatorname{lcm}(b'_j,b'_{j'})=k\). For any row \(i\),
\[
 \operatorname{lcm}(G_{ij},G_{ij'})=b_i,\qquad
 \frac{T}{r_i^3}=c\,\operatorname{lcm}(G_{ij},G_{ij'})^3 .
\]
Transposition gives the same formula on columns. Thus a bound on \(c\) and on the two full crossing gcds sharing **one original line**, chosen per grid, gives precisely the bounded normalized line needed for the previous fixed-line theorem. Each such pair on a given line divides that line's denominator. The criterion remains equivalent if a bound on \(c\,\operatorname{lcm}(G_{ij},G_{ij'})^3\) itself is supplied. [Two-crossing identity](../lean/WholeSquareLineSectionDenominators.lean) · [Fixed-line finiteness](WholeSquareRowSectionPoles.md)

For the small-content branch, \(G_{ij}=k/\operatorname{lcm}(r_i,s_j)\ge k/(r_i s_j)\) at every crossing. For example, an estimate \(G_{ij}\le M k^\eta\), \(r_i s_j\le D k^\delta\) at just one crossing, with \(\eta+\delta<1\), gives \(k^{1-\eta-\delta}\le MD\). Together with \(c\le C_0\) this gives an absolute bound \(T\le C_0(MD)^{3/(1-\eta-\delta)}\). In particular the estimate would cover all grids with all six contents bounded. Its required gcd is the **full** \(G_{ij}\). An estimate on \(\gcd(A,B)\) leaves \(b(w)\) free at the same crossing. When \(k=1\) every line content equals one, and an estimate on \(k\) leaves the whole cube-free common sum \(c\) free.

On the Hesse branch \(Q>Z^3\) the existing six equations have \(c\in\{1,2\}\) and identify \(k\) with the product of the three scales on either side. The saturated cell gcd is \(\operatorname{lcm}(U_i,V_j)\) with the removed scales of that construction. The full column content is \(\gcd_i\operatorname{lcm}(U_i,V_j)=V_j\), since it divides \(k\) and the \(U_i\) are pairwise coprime. Thus the saturated cell gcd is \(\operatorname{lcm}(r_i,s_j)\), giving \(b(w)=G_{ij}\) and clipped gcd one. The bound using seven weights applies to that branch under its own hypotheses. The crossing identity applies on the ordinary branch as well, including all six contents equal to one. [Hesse equations and seven-weight theorem](WholeSquareXiaoHesseFermat.md)

## Applicability of the index and gcd theorems

The two section points at one crossing are on the same elliptic curve over \(\mathbb Q\). That curve and its marked subgroup vary with \(S\), and across the nine crossings they need not have the same twist or the same rank. No equal-index or rank-one assertion for these points follows from the six common sums. The geometric and arithmetic saturation indices already studied are for different pairs of Jacobian marks, with no established divisibility linking those indices to \(b(w)\) or to \(G_{ij}\). [Nine same-level sections](WholeSquareTransversalSum.md) · [Marked index and its scope](WholeSquareBiaxialMarkedIndex.md)

- Everest–Ingram–Stevens Theorem 1.1 uses the homogeneous \(W\)-coordinates of multiples of one nontorsion rational point on a fixed cube-free Fermat twist. It gives primitive divisors in that sequence. It supplies neither an identification of the two points in terms of a generator nor an upper bound on their common divisor. [Everest–Ingram–Stevens](https://arxiv.org/abs/math/0703553)
- Barańczuk–Naskręcki–Verzobio Theorem 1.1 starts with one fixed point on an abelian variety isogenous over its number field to a power of an elliptic curve. The coordinates of its isogeny image must generate a rank-one group. Outside a finite, input-dependent set their common reduction sequence can itself be an elliptic divisibility sequence on multiples of a fixed integer. The conclusion therefore allows large gcds even for eligible dependent points, while the grid gives no such fixed orbit as \(w,T\) vary. [Barańczuk–Naskręcki–Verzobio](https://arxiv.org/html/2309.09699)
- Silverman's Proposition 9 is conditional on Vojta's conjecture for a blowup at the identity of a fixed abelian variety. The constants and exceptional translates do not give a changing-twist, all-grid upper bound. Even on fixed curves the ordinary identity denominator measures one flex. The Fermat denominator measures all three points at infinity. At a good split prime a pair with nonintegral coordinates can approach either of the other flexes: if scaled unit roots \(X_0,Y_0\) satisfy \(X_0+Y_0\not\equiv0\), the quadratic factor \(X_0^2-X_0Y_0+Y_0^2\) absorbs the cancellation. Under the standard abscissa \(12(X^2-XY+Y^2)\) the image then has integral abscissa and reduces to a nonidentity flex. An identity-gcd estimate would need the corresponding torsion translates as well. Even an intrinsic estimate including all three flexes leaves the factor \(b(w)\). [Silverman, Proposition 9](https://arxiv.org/html/math/0407415) · [Use on fixed corner models](WholeSquareEllipticDenominatorGcd.md)

There is an unbounded same-section gcd even at one genuine crossing with five distinct positive rational roots. On \(X^3+Y^3=7\) use the nontorsion positive point \(P=(4/3,5/3)\). In the real circle choose an open arc of positive affine coordinates. For a sufficiently large fixed integer \(m\), multiplication by \(m\) maps that arc onto the circle. An open subarc then has both points \(R,[m]R\) positive. Infinitely many multiples \(R=[n]P\) lie there. Their two unordered pairs are disjoint since sharing one root would give the same pair, hence \([mn]P=\pm[n]P\). Neither pair contains 1 since that would require a rational cube root of 6. The positive arc is bounded in the two affine coordinates, so the common denominator \(W_n\) is unbounded on these multiples. Equation (2) of Everest–Ingram–Stevens gives \(W_n\mid W_{mn}\). Multiplying these two pairs by 3 and adjoining the common root 3 gives two distinct triples of common level \(216\). A bounded ratio of indices on a fixed rank-one orbit therefore allows unbounded intrinsic gcd even on positive disjoint pairs. The other seven incidences are additional conditions. [Positive-point nontorsion](WholeSquareMatchedProjection.md#why-raw-point-counts-do-not-close-the-problem) · [Divisibility sequence, equation (2)](https://arxiv.org/html/math/0703553)

## Distinct local controls with all six contents one

Take the cyclic Latin array \(B\) of the cube values \(27,64,125\) and let
\[
 M=\begin{pmatrix}1&2&-3\\4&7&-11\\-5&-9&14\end{pmatrix},\qquad
 V=n^3 B+D M .
\]
Take \(D>0\) divisible by the product of the six absolute determinants of the first two coefficient pairs on each line. These are \(10,52,990,44,198,1294\). Then take \(n\equiv1\pmod D\) large enough for \(n^3>28D\). The six sums are \((6n)^3\), and all nine values are positive and distinct. A prime dividing a full line divides its determinant times \(D\), hence divides \(D\). Reduction then gives two distinct elements of \(27,64,125\), which are coprime. Thus the six integer value gcds, and therefore their cube-contents, are one. [Exact value table](../lean/WholeSquareLineSectionControl.lean)

For any prescribed finite set of primes, additionally take \(D\) divisible by a sufficiently high power of each, so all nine values are cubes over all prescribed completions by Hensel at the corresponding \(n(3,4,5)\). For example, at \(p\) it suffices to take \(v_p(D)>2v_p(3)+4\max_{a\in\{3,4,5\}}v_p(a)\). For any finite set of fresh inert primes \(p>14\) coprime to \(D\), the congruence on \(n\) is compatible with prescribed positive depths at all of them by the Chinese remainder theorem. Each cell is a unit at these primes because all entries of \(M\) are nonzero and of absolute value at most 14. Each unit is a cube there, and every complementary level \(T-V_{ij}\) is a unit there. These are nine simultaneous local Fermat sections with no intrinsic denominator contribution at any of the fresh primes of the common scale.

The entries in this distinct table are integer values. For fixed \(D\) and sufficiently large \(n\), its upper left value \((3n)^3+D\) lies strictly between \((3n)^3\) and \((3n+1)^3\). The construction supplies local cubes at every selected place and leaves global cubeness as the extra condition. Allowing repeated roots across lines gives complete cube tables with the same failure of a content bound. The positive pairs on \(X^3+Y^3=7\) already give triples \((1,X,Y)/2\) with cube sum 1 and unbounded common denominator. Clearing each triple at its least denominator gives a primitive integral triple. The associated cyclic Latin table has each line content one and common sum the cube of that denominator. [Positive-point nontorsion and real density](WholeSquareMatchedProjection.md#why-raw-point-counts-do-not-close-the-problem)

An absolute bound for the full distinct grids still requires an estimate that uses the simultaneous global rational lifts. In the crossing formulation this means controlling the common-root factor as well as the intrinsic Fermat factors, together with the cube-free part of the common sum on the ordinary branch.
