# Six distinct unordered Heron shapes on a physical square

Let \(g\) be a \(3\times3\) grid of distinct positive rational roots, with \(m_{ij}=g_{ij}^3\) and a common sum \(S\) of each row and column of \(m\). Each retained pair of original rows supplies the three columnwise root products. Each retained pair of columns supplies the transposed triple. These are the six product triples attached to the even and odd transversals, respectively. Their images under permutation and positive rational scaling have **cardinality six**. Primitivity is unnecessary. [Transversal dictionary](WholeSquareHeronTransversalIsogeny.md) · [Lean](../lean/WholeSquareHeronSixShapes.lean)

For a triple \(p\), the signed Heron quantity
\[
 D(p)=2\sum_j p_j^6-\left(\sum_j p_j^3\right)^2
\]
is symmetric and homogeneous of degree six. All six physical triples have the same \(D=-\operatorname{disc}(m)\), nonzero by the existing Fermat-three argument. Hence a permutation and positive scale \(t\) matching two such triples would have \(t^6=1\) and \(t=1\). Cubing their entries then gives an exact matching between two triples of products in \(m\). [Common discriminant and nonvanishing](../lean/WholeSquareUnitaryCubes.lean) · [Transpose identity](../lean/WholeSquareUnitaryMordellLedger.lean)

For two distinct retained row pairs, write \(X\) for the shared row and \(Y,Z\) for the two other rows. A matching permutation \(\pi\) gives \(A_i=X_iY_i=X_{\pi i}Z_{\pi i}\). A fixed column would give \(Y_i=Z_i\) since \(X_i\ne0\). Otherwise \(\pi\) is a \(3\)-cycle, and the column sums and the sum of \(X\) give
\[
 A_i+A_{\pi^{-1}i}=X_i(S-X_i)
                   =X_i(X_{\pi i}+X_{\pi^{-1}i}).
\]
The unique solution is \(A_i=X_iX_{\pi i}\). Indeed the homogeneous system forces consecutive entries to be negatives of each other and a cycle of odd length forces all three to vanish. Thus \(Y_i=X_{\pi i}\), a repeated value. Transpose for retained column pairs.

For a mixed matching, the product of the three matched entries is the same. Multiplying it by the product of the omitted row or omitted column gives the total product of all nine entries in either case. Cancellation gives equal omitted-line products. Those lines share their pivot and both sum to \(S\). After removing the pivot the two off-pivot pairs have equal sum and equal product, so they are the roots of the same monic quadratic. This forces a repeated value in disjoint cells.

## A certificate excluding a sextic class

Fix a signed representative \(d\ne0\). Suppose a certified complete list of unordered shapes covers every positive rational triple with \(D(p)=d\). If a physical grid had \(D=d t^6\) for \(t>0\), dividing each of its six product triples by \(t\) would give six different entries of the list. A list with at most five distinct shapes therefore excludes the entire class, for either sign of \(d\). This applies in particular to a complete four-shape list. The hypothesis is a covering bound, so extra entries are harmless if the upper bound survives.

One can obtain such a list from a certified complete cover of the ordered reduced packets of the fixed twist. A physical packet has three abscissae \(x_{ab}=4ab,\ x_{ac}=4ac,\ x_{bc}=4bc\) for the reduced positive products \(a,b,c\). Its unordered projective shape is the shape of the three reciprocal abscissae, since in the opposite order they are \((a,b,c)/(4abc)\). Taking reciprocal abscissae on a cover of the physical packets and deduplicating by permutation and positive scale produces a cover of every physical shape. If the starting cover is for all admissible fixed-twist packets, it also covers the shapes of all positive rational triples with \(D(p)=d\), by their explicit packet map. This test needs a completeness certificate for the chosen list. The existing qualitative fixed-twist finiteness supplies no explicit list of size at most five. [Fixed-twist packets and finite transfer](WholeSquareHeronFixedTwist.md)

The isogeny mark \(R_\pi=(12H,-36N)\) records \(H=s_1^2-s_2\) and \(N=s_1H-s_3\) for the elementary symmetric functions \(s_i\) of the triple. The six-shape count concerns the triples themselves. For example, over the reals one can hold \(H,N\) fixed and vary \(s_1\) near that of a triple with three distinct positive entries. The cubic with coefficients \(s_1,\ s_1^2-H,\ s_1H-N\) still has three distinct positive roots and gives the same mark. The separate lower bound on the number of \(R_\pi\) and the generic rank calculation therefore concern a different invariant. [Isogeny coordinates and rank](WholeSquareHeronTransversalIsogeny.md)

Lean represents a shape by the finite permutation orbit of the triple divided by its sum. It verifies the equivalence with positive scaling and permutation, the common nonzero-discriminant comparison, all physical nonmatching cases, `packet_shapes_card` with cardinal exactly six, and `class_menu_ge_six` for every covering finite list. The reciprocal-abscissa conversion above is a written identity. [Pinned kernel audit](../evidence/WholeSquareHeronSixShapes.kernel.log)
