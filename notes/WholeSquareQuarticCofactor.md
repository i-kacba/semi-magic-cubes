# A quartic lower bound for the full cofactor

Let \(g\) be a sorted primitive grid of nine distinct positive integer roots with additive cubes. Put \(Z=g_{22}\). For every eligible set \(S\) of primes, let \(E=\mathrm{afterInert}(g,S)\) be the remaining factor of the product of the six axial cube gaps after the determinant, incidence and inert extractions. Then
\[
                        4Z^4<E.
\]
If one such choice on each grid satisfies \(E\le CZ^3\) for the same explicit \(C\), every grid has \(4Z<C\). The choice may depend on the grid. A uniform upper estimate remains open. [Formal statements](../lean/WholeSquareQuarticCofactor.lean) · [Definition of the cofactor](../lean/WholeSquareDoubleLineCofactorAspect.lean)

## Six gaps and eighteen root differences

Write \(\Delta\) for the product of the six cube gaps and \(J\) for the product of the eighteen ordinary root differences across those pairs of parallel lines. Put \(K=\mathrm{minor}(g)\), \(D=\det(g)\) and \(A=g_{11}g_{12}^2g_{21}^2\). The existing simultaneous divisibility for the extracted prime powers gives
\[
                 \Delta^2\le E^2(KD)^2 J.
\]
The gcd in the cofactor accounts for overlapping prime powers before estimating their sizes. [Arithmetic inequality](../lean/WholeSquareCofactorStepBudget.lean)

Take rows \(i<k\). Set \(d_j=g_{kj}-g_{ij}\), \(y_j=g_{kj}\), and \(H=g_{kj}^3-g_{ij}^3\), independent of \(j\). Positivity gives \(d_0<y_1\) and \(d_j y_j^2<H\). Therefore
\[
                    d_0d_1d_2\,y_1y_2^2<H^2.
\]
On each of the two axes the upper line indices of the three pairs are \(1,2,2\). Multiplying over all six pairs gives \(J(AZ^4)^2<\Delta^2\), so \(AZ^4<EKD\). [Pair and grid bounds](../lean/WholeSquareQuarticCofactor.lean)

Put \(e=g_{11}, u=g_{12}, v=g_{21}\), and let \(x,y\) be the northwest and southeast adjacent mixed root differences. All four adjacent mixed differences are positive. Hence \(K<xy\), \(x<e\), and \(e+y<\min(u,v)\). Thus \(4K<4ey\le(e+y)^2<uv\). In the expansion of \(D\) along the first row, its first and third summands are negative by the opposite-product inequality on sorted cube rectangles. This gives \(D<g_{01}u g_{20}<euv\). Consequently \(4KD<A\), which gives the claimed strict bound. [Determinant comparison and height](../lean/WholeSquareQuarticCofactor.lean)

## Removing a proposed cubic factor

For every positive integer \(V\le CZ^3\), putting \(R=E/\gcd(E,V)\) gives \(4Z<CR\). A proof that a particular factor \(V\) absorbs all but a uniformly bounded part of \(E\) would therefore suffice for an explicit height cutoff. The size of the remaining factor must be controlled over the full rational grids. [Remainder bound](../lean/WholeSquareQuarticCofactor.lean)

Four consecutive axial cube increases on a path from \(g_{00}\) to \(Z\) each exceed or equal \(10^7\), by the earlier exhaustive certificate for three-start gaps. Since \(341^3<4\cdot10^7\), this gives \(Z\ge342\) and \(1368Z^3<E\). As a result \(E\) cannot divide the cube of any positive integer at most \(11Z\). [Ten-million gap certificate](../lean/SparseGapCompletion.lean) · [Numerical bounds](../lean/WholeSquareQuarticCarrier.lean)

For any of the nine cells \(c\), put \(L_c=\sum_{ij}g_{ij}-3g_c\). The two off-diagonal pairs \((g_{02},g_{20})\) and \((g_{12},g_{21})\) each sum to more than \(Z\) by their rectangle equations. Adding \(Z\) and the other four positive entries gives \(\sum g_{ij}>3Z\). Thus \(0<L_c<9Z\) and
\[
 E\nmid L_c^3,\qquad
 4Z<729\,\frac{E}{\gcd(E,L_c^3)} .
\]
This measures the portion that any argument assigning prime powers to a single center would still need to account for. [Center markers](../lean/WholeSquareQuarticCarrier.lean)

The width \(W=Z-g_{00}\) gives a second estimate. Combining \(D<euv\) with the weighted bound gives \(uvZ^4<EK\). The established inequality \(KZ^4<W^6\) therefore gives \(uvZ^8<EW^6\). Neither estimate assumes a nontrivial common ordinary step. [Width estimate](../lean/WholeSquareQuarticCarrier.lean) · [Mixed minor estimate](../lean/WholeSquareAffineMinorResidual.lean)
