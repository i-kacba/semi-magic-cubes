# Height from two rectangle defects

Let \(g\) be a positive, sorted, primitive integer root grid with nine distinct entries and additive cubes. Set \(Z=g_{22}\), \(m=g_{00}\), \(S=Z^3-m^3\), let \(G\) be the gcd of the three vertical and three horizontal cube gaps, and put \(M=S/G\). Each rectangle \(e\) has four roots \(A,B,C,D'\), in row order, and \(q_e=AD'/(BC)\). For distinct rectangles \(e,f\), let \(a/b=(1-q_e^3)/(1-q_f^3)\) in lowest terms with \(a,b>0\), and set \(D=\max(a,b)\). The primitive-grid reduction covers the original existence question. [Primitive reduction](../lean/PrimitiveRootGrid.lean) · [Integral shape](WholeSquareRectangleDefectShape.md)

## Bounds for all 36 unordered pairs

The theorem `reduced_bound` gives
\[
  G\le D M^2,\qquad Z^3\le 2D M^3.
\]
Multiplying by the appropriate power of \(G\) gives \(G^3\le D S^2\) and \(Z^3G^3\le2D S^3\). On any collection of grids for which one pair per grid satisfies \(D M^3\le C Z^2\) with the same integer \(C\), `height_cutoff` gives the searchable height range \(Z\le2C\). Producing such a \(C\) for the full family remains open. [Grid bounds](../lean/WholeSquareRectangleDefectHeight.lean)

To see the height estimate, write \(P=Z^3\). The shape theorem gives positive integers \(r,s\le M^2\), offsets \(u,v,w,x\in[0,M]\) with \(\{u,v\}\ne\{w,x\}\) as multisets, and \(\gcd(G,P)=1\). With \(U=br\) and \(V=as\), clearing denominators gives
\[
 U(P-Gw)(P-Gx)=V(P-Gu)(P-Gv).
\]
If \(U>V\), reduction modulo \(G\) gives \(G\mid U-V\). Since \(P-GM=m^3>0\), the same identity gives \(U(P-GM)^2\le V P^2\). Expanding and using \(G\le U-V\) yields \(P<2UM\). Interchanging the rectangles handles \(V>U\). At \(U=V\) the identity gives \((w+x-u-v)P=G(wx-uv)\). Both differences are nonzero since the pairs are distinct. Hence \(G\le2M\), \(P\le M^2\), and \(M\ge2\) suffices for the stated bounds. [Integral proof](../lean/WholeSquareRectangleDefectBound.lean)

For fixed offsets and weights the same equation is a polynomial in \(P/G\) of degree at most two with at least one nonzero coefficient. Every primitive rational solution forces its integral discriminant to be a square, and three distinct translations cannot satisfy the same polynomial. These statements fix both the normalized data and the defect proportion. [Coefficient, discriminant and root-count lemmas](../lean/WholeSquareRectangleDefectBound.lean)

## Repeated ratios and the shifted cube classes

If \(q_e=q_f\), then \(D=1\). From \(S<Z^3\) one gets \(G^3\le S^2<Z^6\), hence \(G<Z^2\). Also \(Z^3\le2M^3\). Thus \(G\ge Z^2\) forces nine distinct rectangle ratios. For the nine classes of \(q_e^3+2\) modulo rational cubes, rank at most two means their prime valuation vectors modulo three span a space of dimension at most two. The theorem `repeated_ratio` forces two distinct positions to have equal \(q\) on this locus. It follows that \(G\ge Z^2\) rules out this entire locus. Neither estimate gives an absolute upper bound for \(Z\) when the normalized span varies freely. [Shifted classes](../lean/WholeSquareSixShiftGlobal.lean) · [Rank and height](../lean/WholeSquarePlaneDefectHeight.lean) · [Pinned kernel audit](../evidence/WholeSquareRectangleDefectHeight.kernel.log)
