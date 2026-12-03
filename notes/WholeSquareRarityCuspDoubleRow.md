# Counting two distinct rows by their common translation

Let the first two rows of a sorted positive distinct integer root grid be \(x_j,y_j\) for \(j=0,1,2\). Write \(X=g_{22}\), \(a=g_{21}-g_{20}\), \(b=X-g_{21}\), and \(E=a+b\). The horizontal cube gaps are \(P=x_1^3-x_0^3\), \(Q=x_2^3-x_1^3\), with span \(S=P+Q\). Set \(D=y_j^3-x_j^3>0\) and \(d_j=y_j-x_j\). Additivity makes \(D\) independent of \(j\). There is no common-content hypothesis. [Lean](../lean/WholeSquareRarityCuspDoubleRow.lean)

## Exact use of the two rows

The bottom row gives \(P=(X-b)^3-(X-a-b)^3\) and \(Q=X^3-(X-b)^3\). On both upper rows the contrast \(aQ-bP=abE(3X-a-2b)\) is identical because the coefficients \(b,-E,a\) sum to zero. Subtracting the two readings of this contrast therefore imposes no extra equation on \(D\). The actual integrality constraint is that \(D\) has three ordered representations by positive cube differences. The ordinary steps decrease, with \(d_j-d_\ell\ge6\) for \(j<\ell\), by the strict mixed difference and the congruence modulo six. The cap \(y_2\le T\) gives the strict budget \(D+S<T^3\), since \(y_2^3=D+S+x_0^3\). [Earlier contrast](../lean/WholeSquareRarityCuspSteps.lean) · [Translation and strict budget](../lean/WholeSquareRarityCuspDoubleRow.lean)

Put \(d=d_1,\ e=d_2\), \(x=x_1,\ y=x_2\). Exact equality of the two rightmost vertical differences gives
\[
 U_0^2-9de V_0^2=N,\qquad
 U_0=3d(2x+d),\quad V_0=2y+e,\quad N=3d(e^3-d^3)\ne0.
\]
For fixed \(d,e\), passing from \((x,y)\) to \((U_0,V_0)\) is injective. Once the translated pairs are given, two positive divisor labels determine the whole grid. The label \(b\mid Q=y^3-x^3\) determines the bottom right pair, because its cube difference with fixed step is strictly increasing in the positive start. The label \(d_0\mid D\) determines \((x_0,y_0)\) the same way. Then \(P=x^3-x_0^3\) fixes \(g_{20}^3=g_{21}^3-P\). The contrast recovers the same height when \(a,b\) are supplied, or serves as the equivalent first-gap equation once \(b,Q,X\) are fixed. The successful reconstruction counts each actual grid once and has no separate label for \(a\) or \(X\). The Lean cardinal inequality weights any finite cover of the pairs by \(\tau(Q)\tau(D)\). [Norm identity and weighted reconstruction](../lean/WholeSquareRarityCuspDoubleRow.lean)

## Uniform relative count

In \(Z\le X<2Z\) the norm constant satisfies \(0<|N|\ll Z^4\). If \(9de\) is a square, integer factorization counts \(O(\tau(|N|))\) pairs. Otherwise \(\alpha=U_0+V_0\sqrt{9de}\) is an algebraic integer in a real quadratic field. Its principal ideal has norm \(|N|\), so there are at most \(\tau(|N|)\) possible ideals, uniformly in the field. At a split prime the exponent of an ideal of a prescribed norm has at most the ordinary divisor multiplicity. Ramified and inert primes give at most one choice per exponent. Generators of one such ideal with this norm differ by units of norm one. The two conjugate sizes of an eligible generator are \(O(Z^2)\), and its positive embedding is at least a constant times \(Z^{-2}\) by the nonzero integer norm. A real quadratic unit of norm one with positive embedding \(>1\) has integral trace at least three, so successive generators in this interval have a uniformly bounded-below ratio. Hence the number of eligible generators per ideal is \(O(\log(2Z))\). This gives \(O_\varepsilon(Z^\varepsilon)\) grid labels per \((d,e)\) after the two extra divisor factors. The argument allows square as well as nonsquare products and content one. [Ideal norms and unit structure](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Finite transfer](../lean/WholeSquareRarityCuspDoubleRow.lean)

The exact step budgets are
\[
 27d^3P^2<D^3,\qquad 27e^3 S^2<D^3.
\]
Indeed \(D>3d_j x_j^2\), \(x_1^3>P\), and \(x_2^3>S\). If \(D\le H,\ P\ge V,\ S\ge W\) with positive \(H,V,W\), the two step counts are bounded by \(\max(0,\lceil H/(3V^{2/3})\rceil-1)\) and its analogue for \(W\). In particular the count over **all** bottom steps is
\[
 N_Z(D\le H,\ P\ge V,\ S\ge W)
 \ll_\varepsilon Z^\varepsilon \frac{H^2}{(VW)^{2/3}} .
\]
This already sums over heights and step pairs. If \(g_{21}\ge X/2\), then \(P>aX^2/4\) and \(S>EX^2\). For all \(a\ge Y,\ E\ge L\), take \(V=YZ^2/4,\ W=LZ^2\), giving
\[
 N_Z\ll_\varepsilon Z^{-8/3+\varepsilon}H^2(YL)^{-2/3}.
\]
The condition \(g_{21}\ge X/2\) is automatic in the separated cusp \(2T^3\le X^3,\ y_2\le T\): the bottom span is \(S<T^3\), so \(g_{20}^3=X^3-S>X^3/2\). One may take \(H\) from a cap on \(T^3-S\), which is the exact excess available to the first start and the translation. No such restriction is needed in the version with \(P\) and \(S\) specified directly. [Integral step budgets](../lean/WholeSquareRarityCuspDoubleRow.lean)

At \(T\le AZ^{2/3}\), the new bound beats the preceding \(Z^{2\beta/3+\varepsilon}\) count when \(H\le Z^{4/3+\beta/3-\eta}\), where \(\beta=1/2+1/\sqrt6\) and \(\eta>0\). At \(T=Z^\theta\), use the minimum of the preceding \(Z^{(6+\beta)\theta-4+\varepsilon}\) and \(Z^{4\theta/3+\varepsilon}\) bounds with the new one. With \(H=Z^\nu,\ a\ge Z^\alpha,\ E\ge Z^\lambda\), the new exponent before the \(\varepsilon\) loss is \(2\nu-8/3-2(\alpha+\lambda)/3\) when the bottom middle root is at least \(X/2\). On the interior portion with \(P,S\gg Z^3\), it is \(2\nu-4\), which improves \(4/3\) for \(\nu<8/3\). The cumulative \(H\)-bound covers all smaller offset windows at once, and transposition gives the same bounds on the other axis. At \(D\asymp Z^3\) the new interior bound has exponent \(2\) even for \(P,S\asymp Z^3\). [Previous cusp and interior counts](WholeSquareRarityCuspSteps.md) · [All-box estimate](WholeSquareRarityCount.md)

The relative count can use any pair of rows as the two translates. The two labels are then the ordinary step across the last two columns of the remaining row, a divisor of \(Q\), and the translation step in the first column, a divisor of \(D\). The lower row of the pair still has its second and third cubes above \(P\) and \(S\), respectively. The same norm and step budgets therefore apply to any vertical gap with the perpendicular first gap and span. Transposition covers any horizontal gap, so one may take the least of the six gaps and pay at most a factor six for its position. This uses the existing rows and columns. [Reconstruction for arbitrary ordered rows](../lean/WholeSquareRarityCuspDoubleRow.lean)

## Effective bounds and the remaining offsets

On the square branch write \(d=kr^2,\ e=ks^2\) with positive integers \(k,r,s\) and \(r>s\). Such a representation exists exactly when \(de\) is a square, by comparing the parity of the prime exponents. Completing squares gives
\[
 3\big(s(2y+e)-r(2x+d)\big)\big(s(2y+e)+r(2x+d)\big)
    =k^2(r^6-s^6).
\]
The first factor in parentheses is a positive integer. The second exceeds \(2rx\), so \(6rx<k^2r^6\) and \(36x^2<d^5\). Using \(D>3d x^2\) and \(4x^3>aX^2\) when \(g_{21}\ge X/2\) gives the checked bound \(a^4X^8<D^5\). Thus \(D\le B X^\sigma\) gives an effective cutoff on this branch for every \(\sigma<8/5\), including content one. On both square classes the earlier critical-gap theorem already gives an effective cutoff for \(D^3\le C X^4\), because \(D\) itself is the first vertical gap. [Square-branch inequality](../lean/WholeSquareRarityCuspDoubleRow.lean) · [Earlier all-gap theorem](WholeSquareCriticalGapPolynomial.md)

For nonsquare \(de\), a nonempty norm equation can have unbounded positive pairs at fixed \(d,e\) through its unit orbits. The earlier two-pair Pell construction exhibits this before imposing either horizontal closure. The norm count controls each orbit up to a height, and the two extra divisor labels reconstruct any full solution in that cover. A height cutoff at fixed \(a,b\) for the remaining offsets needs a bound on encounters of those orbits with the actual horizontal gaps \(P(X),Q(X)\) and the third translate. For example, when \(A^3>3E\), choose positive real cube starts \(uX^2\) and \((u+v)X^2\), with \(u+v<A^3-3E\) and \(v\) away from \(3a,3b,3E\). Their six translated real cube roots are distinct for large \(X\), their two gaps are the exact bottom quadratics, and \(D=vX^2\). Thus the cap, contrast and positive shift alone permit offsets of order \(X^2\), outside the improved counting range. The arithmetic restriction concerns the six simultaneous integral roots, including the third vertical representation. In the interior a global improvement still needs simultaneous closure estimates for offsets of cubic order and for other shapes outside the relative count. [Existing two-pair Pell construction](WholeSquareParallelNoSpan.md) · [Interior closure criterion](WholeSquareRarityCount.md)

## Rearranging the actual entries

Suppose \(y_2^3\le M\) and \(2M\le X^3\). The first six entries are at most \(M\), and the last row lies strictly above \(X^3-M\). For any rearrangement of the same distinct cubes that again gives an additive grid, sort both axes. It has the same least and greatest cubes \(m,X^3\). The outer rectangle implies that the lower-left and upper-right cubes sum to \(X^3+m>2M\). Consequently one of them exceeds \(M\), and its entire far row or column consists of the three greatest cubes. After transposition if needed, this recovers the largest row in sorted order. Its ordered gaps with the least cube recover the first row. The three remaining values recover the middle row in sorted order. Cubing is injective on the integers, so this applies to arbitrary permutations of the actual cube values, even a permutation special to one input. [Pointwise rearrangement theorem](../lean/WholeSquareRarityCuspDoubleRow.lean)

The only consecutive pair of gaps in that separated orientation is the ordered pair in the isolated greatest triple. The outer span is its sum, strictly larger than each member. A horizontal gap cannot equal a vertical gap even numerically, since equality of the two differences would make the two opposite cells of their rectangle coincide. Thus reordering cannot supply the double-row estimate for a mixed pair of gaps or introduce a new separated orientation from an interior grid. Permuting the four additive gap parameters to create a different layout can require new cubes and is a different operation. [Disjointness of axis gap values](../lean/WholeSquareRarityCuspDoubleRow.lean) · [Increment correspondences and new cube tests](WholeSquareIncrementCorrespondence.md)

Lean checks the offset, strict order, norm equation, arbitrary-row reconstruction, weighted counting transfer for the first two rows, step caps, square branch and rearrangement. The quadratic-ideal multiplicity, uniform unit count, and asymptotic comparisons are written deductions. [Lean](../lean/WholeSquareRarityCuspDoubleRow.lean) · [Pinned audit](../evidence/WholeSquareRarityCuspDoubleRow.kernel.log)
