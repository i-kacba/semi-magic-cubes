# Unrestricted linked-gap counts

Let \(N(X)\) count labelled primitive physical grids that have at least one linked nonzero signed gap \(L=b^3-c^3\), with \(|L|\le X\) and \(X\ge1\). The two products \(b,c\) are taken in the same pair of physical rows, or the same pair of physical columns after transpose. Their labels can vary by grid. Write \(Z\) for the largest root, \(k=|b-c|\), \(M=\max(b,c)\), and \(G=\gcd(b,c)\). For every \(\varepsilon>0\),
\[
  N(X)\ll_\varepsilon X^{2/5+\varepsilon},
  \qquad
  N(X;\ k\ge K,\ G\ge Q)
     \ll_\varepsilon\left(\frac{X}{\max(K,Q)}\right)^{2/5+\varepsilon}
\]
for integers \(K,Q\ge1\). The marks in the filtered count must satisfy all filters simultaneously. The same proof allows nonprimitive grids, using the existing count of positive integral anchors with variable content. The bound applies to each sign of the raw discriminant, including square raw discriminants. The external input is Heath–Brown's Fermat cubic surface bound away from the lines. [Anchor transfer and external theorem](WholeSquareDeterminantCount.md#a-rectangle-bound-with-an-exact-transfer-to-the-full-grid) · [Heath–Brown, Acta Arithmetica 79 (1997), 17–30](https://doi.org/10.4064/aa-79-1-17-30)

## The short additive rectangle

Fix a physical comparison rectangle and permute rows and columns to position its largest root \(A\) at the upper left. Use the root labels
\[
\begin{pmatrix} A&x&e\\ a&y&f\\ p&q&\ell\end{pmatrix},
\qquad \{b,c\}=\{Aa,xy\}.
\]
The six equal sums give the identities
\[
 A^3-q^3=y^3-e^3,\qquad e^3+\ell^3=a^3+y^3,\qquad
 f^3-q^3=p^3-e^3=x^3-a^3.
\]
The corner cube sum is \(S+\ell^3\), where \(S\) is the common line sum, so \(Z^3<S<4A^3\) and \(Z<2A\). For distinct positive integers \(u,v\), \(|u^3-v^3|>\max(u,v)^2\).

Take a positive integer \(T\) with \(M^3\le T^5\). If \(A\le2T\), every root is below \(4T\). Otherwise \(a^3<T^2\), since \(A^3a^3\le T^5\) and \(A>T\), and \(8a^3<A^2\) since \(8T^5<A^5\).

- If \(2q\ge A\), the \(A,q\) and \(q,f\) gaps give \(A^2<a^3+y^3\) and \(A^2/4\le q^2<x^3+a^3\). Hence \(T^2<2y^3\) and \(T^2<2x^3\). The cap \(x^3y^3\le T^5\) gives \(x^3,y^3<2T^3\). The equations for \(e,\ell,p\) give \(e^3,\ell^3<3T^3\) and \(p^3<4T^3\). All six roots off the matching \((A,f,q)\) are at most \(4T\).
- If \(2q<A\), the \(A,q\) identity gives \(A<2y\). Thus \(y>T\) and \(x^3<T^2\), so \(|x^3-a^3|<T^2\). The two gaps realizing this difference force \(f,q,p,e<T\). Together with \(a,x<T\), this bounds the six roots off the matching \((A,y,\ell)\).

Under the fixed physical-to-additive cell map \((i,j)\mapsto(1-i-j,i-j+2)\) in \(\mathbb F_3\), a physical matching is a full additive row or column. Indeed every permutation of \(\mathbb F_3\) has slope \(1\) or \(-1\). The complementary six cells are two entire additive rows or two entire additive columns. After sorting both axes, the upper-left additive rectangle has height at most \(4T\). For example, if two additive rows are bounded, the two smallest sorted rows are bounded by monotonicity in a common row order. There are at most \((3!)^2\) original labelled grids per sorted additive grid. The same reasoning applies to a transposed physical comparison.

The factorization \(|L|=k(b^2+bc+c^2)\) gives \(M\le\sqrt{|L|/k}\). For all comparisons with \(k\ge K_0=\max(K,Q)\), use the same \(T=\lceil(X/K_0)^{3/10}\rceil\) when \(K_0\le X\); the stratum is empty otherwise. The positive sorted additive rectangle sits on the Fermat cubic surface off its lines by distinctness. Its two positive axial gaps are at most \((4T)^3\). Each full grid with that anchor is determined by one divisor choice from each axial gap: they recover the two far pairs, and the last cube value is forced. Thus the anchor fibre is \(O_\varepsilon(T^\varepsilon)\) even without a height bound on the other five cells. Heath–Brown and summation over the content of each anchor give \(O_\varepsilon(T^{4/3+\varepsilon})\) full grids. Substituting \(T\) proves the stated count, with no sum over \(k\) or \(D\). The Lean implication `gap_additive_strip` takes the integral budget \(|L|^3\le k^3 T^{10}\) and gives the complementary strip for every physical rectangle position. [Physical-to-additive chart](../lean/AdditiveGrid.lean) · [Two-gap reconstruction](../lean/WholeSquareDeterminantCount.lean) · [Short-anchor count](WholeSquareRarityCount.md#bounds-for-the-eight-root-set)

## Direct support, gcd and minimum-root refinements

Put \(n=\min(b,c)\). Exactly \(|L|=k(3n^2+3nk+k^2)\). For \(k\le H\), the number of unordered pairs with \(0<|L|\le X\) is at most
\[
 \sum_{1\le k\le H}\left\lfloor\sqrt{X/(3k)}\right\rfloor
 \le \frac{2}{\sqrt3}\sqrt{XH}.
\]
The bound follows by summing \(1/\sqrt{k}\le2(\sqrt{k}-\sqrt{k-1})\). In particular \(H=X^{1/3}\) covers all allowable pairs. For a common-factor filter \(G\ge Q\), divide both products by their actual gcd and use \(X/G^3,H/G\) in place of \(X,H\). Summing gives at most \((4/\sqrt3)\sqrt{XH}/Q\), since \(\sum_{G\ge Q}G^{-2}\le2/Q\) by comparison to \(2(1/G-1/(G+1))\). The same count with both signs has twice the constant. Setting \(H=X^{1/3}\) yields \(O(X^{2/3}/Q)\) unordered pairs.

For a chosen pair, factoring \(b,c\) and using the first two row sums gives at most \(\tau(b)\tau(c)\tau(|\Delta|)\) choices, where \(\Delta\) is the nonzero shared-column cube difference. The height bound \(3Z^2<|L|\) from the gap-height module gives \(|\Delta|\le Z^3<X^{3/2}\), while \(b,c\le Z^2<X\). Thus the support estimates give the height-free \(O_\varepsilon(X^{2/3+\varepsilon})\) count even without the cubic-surface estimate. The four-choice fibre at a prescribed signed \(L\) gives the same conclusion by summing only the attained gap values. These divisor bounds use \(\tau(n)\ll_\varepsilon n^\varepsilon\). A finite union over the selected labels and orientation preserves each upper bound. [Signed-gap divisor fibre](WholeSquareHeronLinkedTraces.md#a-subpower-fibre-over-one-signed-gap) · [Height cutoff and factorization](../lean/WholeSquareHeronTraceGapHeight.lean)

For the additional filter \(\min g_{ij}\ge m\) let \(W=\max(m,\sqrt3)\). The same height module gives \(kW^2 Z^2<|L|\). The contribution at \(k>H\) is \(O_\varepsilon(X^\varepsilon(X/H)^{2/3}W^{-4/3})\) by the existing unrestricted box count in height \(Z\). The direct support bound handles \(k\le H\). Balancing at \(H=X^{1/7}Q^{6/7}W^{-8/7}\) gives a second bound \(O_\varepsilon(X^{4/7+\varepsilon}(QW)^{-4/7})\). If \(H<1\) the small-step part is empty and the displayed large-step bound still applies. This bound can be taken in minimum with the short-anchor bound on the same filtered grid set.

For a dyadic shell \(B\le Z<2B\) and \(k\ge K_0=\max(K,Q)\) another useful expression is
\[
 N_B\ll_\varepsilon X^\varepsilon\min\!\left\{B^{4/3},
     (X/K_0)^{2/5},\ \frac{X}{QWB},\ \frac{X^{2/3}}Q\right\}.
\]
The unsigned pair-support part uses \(H=X/(W^2B^2)\) and has explicit constant \(4/\sqrt3\) before the divisor fibres. There are no grids in this shell if \(K_0 W^2 B^2\ge X\) or if \(K_0^3B^8\ge 2^{20}X^3\). Also the short strip excludes \(m>4\lceil(X/K_0)^{3/10}\rceil\).

## Independent height inequality and remaining range

The second shell cutoff follows from the uniform stronger lower bound \(k^3 Z^8<2^{20}|L|^3\). In the same positioned rectangle, if \(A\le64a^3\) then \(A^4\le64(Aa)^3\). Otherwise \(A^2<2y^3\). For \(2q\ge A\) the \(q,f\) gap then gives \(A^2<8x^3\). For \(2q<A\) one has \(A^3<2y^3\), and the \(y,\ell\) gap gives \(A^2<8e^3\), hence \(A<8e^2\). The \(p,e\) gap gives \(A<16x^3\). Either branch gives \(A^4\le64(xy)^3\). Combining with \(Z<2A\) gives \(Z^4<1024M^3\); multiply its square by \(k^3\) and use \(|L|\ge kM^2\).

The results constrain grids admitting a small *absolute* linked gap. A universal upper bound on the minimum nonzero gap of each grid remains open. On the height shell \(B\le Z<2B\), the unrestricted short-anchor count gives a power saving over \(B^{4/3+\varepsilon}\) for \(X\le B^{10/3-\eta}\), at any fixed \(\eta>0\). This leaves larger gaps including the natural \(Z^6\) upper scale. The cutoff criterion from one uniformly bounded nonzero gap is the separate gap-height theorem.

Lean checks the integral product and spacing budgets, the placement-independent small matching and additive strip, and the two elementary summations with their constants. Heath–Brown, the divisor asymptotic, sorting, and the assembly of the asymptotic counting bounds are written arguments using the already checked anchor reconstruction. [Lean](../lean/WholeSquareHeronGapCount.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronGapCount.kernel.log)
