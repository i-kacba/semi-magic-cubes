# Scale-free Heron height cycles

Write \(D=d u^6\) for the signed discriminant of a positive primitive integral grid, and let \(Z\) be its largest root. For any choice of \(\delta^6=d\), normalize the reduced rational marks \((X,Y)\) by
\[
  w=X/(4\delta^2),\qquad v=(Y/\delta^3-4)/8,\qquad v^2+v=w^3.
\]
Use absolute logarithmic Weil height \(h\) and the nine labelled rectangle positions. All bounds below work for both signs of \(d\) and every Mordell–Weil rank. In Lean the heights are expressed in the common number field with weight \([K:\mathbb Q]\), which cancels at the last inequality. [Fixed model](WholeSquareHeronRankOneCutoff.md) · [Lean](../lean/WholeSquareHeronFixedHeightCycle.lean)

## Four positions and the cycle threshold

Two ordinates \(a,b\) of any row or column complete the third by
\[
  c=-\frac{(a+1)(b+1)}{a+b+1},\qquad h(c)\le h(a)+h(b)+\log4 .
\]
The physical packet identities exclude the zero denominator. Thus \(h(v)+\log4\) obeys the additive propagation rule used by the existing mask costs. If a mask \(S\) of known positions has every \(h(v)\le M\) in \(S\), each completed position costs at most its mask cost times \(M+\log4\) in the shifted height. If \(T\) is the total cost, then \(\sum h(v)\le T(M+\log4)-9\log4\). For any four positions whose complement is a spanning tree, the audited costs give \(T\in\{16,18\}\). The same cost bound \(T\le18\) holds whenever the complementary incidence graph is a forest. [Existing masks and cycle test](../lean/WholeSquareHeronFourPositions.lean)

The degree-ten homogeneous inverse for fourth powers uses the square of five distinct abscissae in each entry. At a place, the log of the largest inverse monomial is bounded above by twice the sum of the nine positive abscissa logs. The common scaling factor drops out by the product formula. Primitivity gives
\[
  4\log Z\le2\sum_{rc}h(w_{rc}),\qquad
  6\log Z\le2T(M+\log4)-27\log2 ,
\]
where the second inequality uses \(3h(w)\le2h(v)+\log2\) at each entry. In particular \(\log Z\le 6M+\frac{15}{2}\log2\) if the complement is a forest. Above this bound, the entries with \(h(v)>M\) contain a rectangle or a six-cycle in the row-column incidence graph. [Inverse and kernel-checked height transfer](../lean/WholeSquareHeronFixedHeightCycle.lean)

The improved primitive inverse also sharpens the two-parallel-packet argument. Each cyclic packet has \(h_2\le1\,221\,748\), so two parallel cyclic packets give \(6\log Z\le8\cdot1\,221\,748+21\log2\) and \(\log Z<1\,629\,000\). A single cyclic packet still gives the qualitative whole-grid conclusion. [Packet cap and scope](WholeSquareHeronRankOneCutoff.md)

## Finite-place subtraction

For a position \(e\) let \(S_e\) consist of \(e\) and the four positions in its complementary rows and columns. Use omitted-row and omitted-column indexing here. Put \(Q_k=v_k(v_k+1)=w_k^3\). The exact projective identity is
\[
                 6\log Z=h\!\left(\left[\prod_{k\in S_e}Q_k\right]_e\right).
\]
There are five factors, so the archimedean overhead relative to \(2\sum h(v)\) is at most \(5\log2\). At a finite place above \(p\), write \(b=\nu_p(D)\), \(A=\sum_{ij}\nu_p(g_{ij})\), and \(R_k=\sum_{\mathrm{rect}(k)}\nu_p(g_{ij})\) for the sum in the four-root product. Then
\[
 \nu_p(Q_k)=3R_k-b,\qquad
 \max_e\sum_{k\in S_e}(-\nu_p(Q_k))=5b-6A.
\]
The second equality uses \(\sum_{k\in S_e}R_k=2\nu_p(g_e)+2A\) and \(\min_e\nu_p(g_e)=0\). Moreover \(2\log^+|v_k|_p=(b-3R_k)_+\log p\), including at \(p=2\), by the integral equation \(v(v+1)=w^3\). Thus the amount to subtract from \(2\sum h(v)+5\log2\) at \(p\) is exactly
\[
         \Delta_p=\left(\sum_k(b-3R_k)_+-5b+6A\right)\log p\ \ge0.
\]
The weights above \(p\) sum to one under absolute normalization. If all roots are \(p\)-units then \(\Delta_p=4b\log p\). If \(p\nmid D\) then \(\Delta_p=6A\log p\). Let \(G=\prod_{ij}g_{ij}\), let \(D_0\) be the part of \(|D|\) supported at primes coprime to \(G\), and let \(G_0\) be the part of \(G\) supported at primes coprime to \(D\). The resulting strengthened inequality is
\[
          6\log Z+4\log D_0+6\log G_0
                    \le2T(M+\log4)-31\log2.
\]
In particular a high-ordinate cycle already follows when \(\log Z+\frac23\log D_0+\log G_0>6M+\frac{41}{6}\log2\). This can strengthen the obstruction when a large part of either \(D\) or the root product is supported away from the other. The signed projective identity and valuation multiplicities are checked in Lean. The local norm estimates and the assembly of this subtraction over the places are written. [Exact projective identity and valuation multiplicities](../lean/WholeSquareHeronFixedHeightCycle.lean)

## Canonical heights and the remaining input

For \(\widehat h\) in the half-abscissa convention, \(h(v)\le 3\widehat h+\frac12\log(333/4)\) on the fixed cubic. Thus \(\log Z>18B+3\log(333/4)+\frac{15}{2}\log2\) forces a cycle on which every \(\widehat h>B\). This comparison gives a lower bound on canonical height in the cycle without an independence assertion. If the archimedean contribution to \(h(v_k)\) is at most \(C\), a cycle with \(h(v_k)>M\) forces \(\sum_p(b-3R_k)_+\log p>2(M-C)\) at each edge. This weighted estimate charges depth as well as primes. [Point-height comparison](WholeSquareHeronRankOneCutoff.md#a-bound-for-the-entire-cyclic-packet)

For an absolute cutoff at arbitrary rank it would suffice to find, in every grid, a tree-complement mask whose normalized ordinates satisfy \(M\le(\frac16-\epsilon)\log Z+O(1)\) uniformly, or to bound the height of at least one edge in every cycle at the corresponding threshold. With the finite-place subtraction the same criterion compares \(M\) with \(\log Z+\frac23\log D_0+\log G_0\). The available rank and finite-support statements leave this incidence-dependent upper estimate open. [Pinned audit](../evidence/WholeSquareHeronFixedHeightCycle.kernel.log)
