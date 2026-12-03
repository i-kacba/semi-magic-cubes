# Six axial twists and the height of a primitive grid

Let \(Z\) be the largest root of a primitive, sorted, positive integral additive cube grid. For each of its six axial gaps write \(D_s=d_s m_s^3\), where \(d_s\) is a positive cube-free integer. The three pairs \((b,a)\) representing that gap give three marked points \((b/m_s,a/m_s)\) on \(X^3-Y^3=d_s\). Let \(q_s\) be the least common multiple of the six reduced affine-coordinate denominators on that curve. Put \(D=\prod_s d_s\) and \(Q=\prod_s q_s\). Then
\[
                         Z^{12}<D Q^4 .
\]
The six models exist simultaneously for every primitive grid. [Six cube-free models and height inequality](../lean/WholeSquareBiaxialDescentCubic.lean) · [Marked-point coordinates and denominators](../lean/WholeSquareBiaxialDescent.lean)

**Where the fourth power comes from.** Since \(q_s\mid m_s\), the integer \(c_s=m_s/q_s\) divides all six roots on strip \(s\). The six \(c_s\) are pairwise coprime. A prime in \(c_s\) cannot divide any of the three outside roots, since a complete row and column of zeros modulo that prime would force the entire grid to vanish. For every perpendicular gap \(t\), the strip gives \(c_s^3\mid D_t\). Cube-freeness of \(d_t\) gives \(c_s\mid m_t\), so the outside pair on twist \(t\) retains the full factor \(c_s\) in **both** denominators. In particular \((\prod_s c_s)^3\mid Q\). Combining \(\prod_s D_s=D(\prod_s c_s)^3 Q^3\) with the earlier \(Z^{12}<\prod_s D_s\) proves the bound. [Cross-axis divisibility](../lean/WholeSquareBiaxialDescentCubic.lean) · [Six-gap geometric bound](../lean/WholeSquareUniformGap.lean)

For arbitrary positive integral twist representatives, the same coordinate convention gives \(Z^9<DQ^3\). More generally, if any positive \(c_s\) divides the six roots of its strip and \(D_s=c_s^3 E_s\), then \((\prod_s c_s)^2\) divides the root determinant and \(Z^9<\prod_s E_s\). Each strip contributes a factor to two rows or two columns of the determinant. Pairwise coprimality combines these divisors. [Determinant and arbitrary-model estimates](../lean/WholeSquareBiaxialDescent.lean)

**Why doubling gives no descent.** For \(0<a<b\), the tangent double at \((b,a)\) has positive lower coordinate exactly when \(b^3<2a^3\). Even in that chamber, independent rational rescaling of every doubled pair cannot glue the four edges of a single ordered rectangle with distinct cells. Write \(A,B,C,D'\) for its cube values in row order, and \(u\) for the product of the original and proposed roots at \(A\). Eliminating the two paths from \(A\) to \(D'\) gives
\[
                 6u(D'-A)(B-C)(BC-AD')=0 .
\]
For \(A+D'=B+C\), the last factor is \((B-A)(C-A)>0\). Thus every nonzero proposed value at \(A\) fails. This also excludes a positive grid whose doubled pairs, after independent rescalings, would produce a given positive target grid. The certificates prove the plane-cubic chord and tangent identities directly. [Tangent model and rectangle obstruction](../lean/WholeSquareBiaxialDescentMap.lean)

**Missing implication.** A grid-independent \(K\) with \(DQ^4\le KZ^{11}\) on the six cube-free models would give the explicit cutoff \(Z<K\). The upper estimate is open. Finiteness for individual fixed fibers leaves the twist classes and the marked denominators free to vary. Even a common finite list of \(d_s\) would still leave \(Q\) uncontrolled in this argument. No grid witness, unconditional global height bound or common finite class list follows here. [Conditional cutoff](../lean/WholeSquareBiaxialDescentCubic.lean) · [Same-gap and rank results](axial_marked_rank.md) · [Primitive-row fibers](../lean/PrimitiveRowFibers.lean) · [Edge-product gluing](edge_product_grid_gluing.md) · [Literature audit](WholeSquareLiterature.md)

The transcript records the pinned Lean revision, source hashes and printed axiom reports for all three modules. [Kernel transcript](../evidence/WholeSquareBiaxialDescent.kernel.log)
