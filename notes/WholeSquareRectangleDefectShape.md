# Common integral coordinates for two rectangle defects

Let \(g\) be a positive, sorted, primitive additive grid of cubes. Write \(Z=g_{22}\), \(m=g_{00}\), and let \(G\) be the gcd of the three vertical and three horizontal cube gaps. Each axis is measured on its first line and additivity transports the gaps to every parallel line. Every cell cube is congruent to \(m^3\bmod G\). In particular \(GM=Z^3-m^3\) for an integer \(M\ge2\), since the width is the sum of the two outer axial spans, each a positive multiple of \(G\). A prime dividing \(G\) and \(Z^3\) would divide all nine roots, so \(\gcd(G,Z^3)=1\).

For any distinct rectangles \(e,f\), let \(r,s\) be their mixed gaps divided by \(G^2\). These are products of positive normalized axial gaps, so \(1\le r,s\le M^2\). For each rectangle, take the distances of the upper-right and lower-left cubes from \(Z^3\) and divide by \(G\). Call them \(u,v\) in \(e\) and \(w,x\) in \(f\). All belong to \([0,M]\). They determine the corresponding cells because the nine roots are distinct. The two cells of the opposite diagonal determine the rectangle, with their row order fixing their orientation. Thus \(\{u,v\}\ne\{w,x\}\) as multisets.

For the root ratio \(q\) of each rectangle, the cube identity gives
\[
 1-q_e^3=\frac{G^2r}{(Z^3-Gu)(Z^3-Gv)},\qquad
 1-q_f^3=\frac{G^2s}{(Z^3-Gw)(Z^3-Gx)}.
\]
If positive integers \(a,b\) satisfy \(b(1-q_e^3)=a(1-q_f^3)\), then clearing the denominators and cancelling \(G^2\) gives
\[
 b r (Z^3-Gw)(Z^3-Gx)=a s (Z^3-Gu)(Z^3-Gv).
\]
The case \(q_e=q_f\) uses \(a=b=1\). Lean packages the grid data and the clearing identity in `Shape` and constructs it in `shape`. [Lean](../lean/WholeSquareRectangleDefectShape.lean)

Every primitive grid gives these data for every distinct pair. Since both defects are positive rationals, the relation always has positive integral coefficients. Uniform control of their reduced heights for some pair on every grid, or another way to cover grids with large coefficients, remains open. [Ratio definitions and range](../lean/WholeSquareMixedCubicBand.lean) · [Primitive reduction](../lean/PrimitiveRootGrid.lean)
