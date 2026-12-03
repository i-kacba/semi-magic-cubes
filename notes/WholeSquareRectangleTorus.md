# The torus quotient by rectangle products

The four anchored ratios give an irreducible threefold in a four-dimensional torus. Its ordered locus is nonanomalous, but every rational point of that locus has multiplicative rank at least two. The bounded-height theorem at dimension three requires rank at most one for exact subgroup intersections. The rational determinant locus itself has unbounded height, so using the theorem's small height cone for full grids would need a further arithmetic assertion about their lifts.

## The quotient and its exact image

On the projective root torus normalize \(x_{00}=1\), and set
\[
r_{ij}=\frac{x_{00}x_{ij}}{x_{i0}x_{0j}},\qquad A_{ij}=r_{ij}^3,\qquad
L_{ij}=1-A_{ij}\quad (i,j\in\{1,2\}).
\]
Extend \(r_{ij}\) by one on the two axes. Then \(x_{ij}=r_{ij}x_{i0}x_{0j}\) in the normalized chart, so on the ambient torus these four characters form the quotient by row and column scaling. All other rectangle ratios are Laurent monomials in the four \(r_{ij}\). For a transversal \(\sigma\), its product is \(\prod_i x_{i0}\prod_j x_{0j}\prod_i r_{i\sigma(i)}\). Conversely, \(r_{ij}\) is the ratio of the two transversals sharing the complementary cell of its rectangle. Thus this is the same fibre as in the earlier six-product description. [Canonical model and transversal fibres](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Earlier S-unit argument](WholeSquareMovingUnits.md)

Write \(a_i=1-x_{i0}^{-3}\) and \(b_j=1-x_{0j}^{-3}\). The anchored additive cube equation is equivalent to \(L_{ij}=a_i b_j\). Hence the image lies in the hypersurface
\[
Y:\quad (1-r_{11}^3)(1-r_{22}^3)=(1-r_{12}^3)(1-r_{21}^3)
\quad\subset\mathbb G_m^4.
\tag{1}
\]
Conversely, over an algebraically closed field of characteristic zero, every point of \(Y\) is in the image. Factor the rank-at-most-one matrix \(L\) as \((a_i b_j)\) with \(a_i,b_j\ne1\). This can always be done by scaling a rank-one factorization, excluding finitely many scalars, and by taking zero factors in rank zero. Extract cube roots of \((1-a_i)^{-1},(1-b_j)^{-1}\) to recover the four normalized axes and put \(x_{ij}=r_{ij}x_{i0}x_{0j}\). Every anchored equation then holds. [Factorization and converse](../lean/WholeSquareRectangleTorus.lean)

Equation (1) is geometrically irreducible. Over \(K(r_{11},r_{12},r_{21})\), with \(K\) algebraically closed, the expression for \(r_{22}^3\) has a simple pole at \(r_{11}=1\). It is therefore a noncube, and the cubic in \(r_{22}\) is irreducible over that field. After clearing denominators the cubic is primitive: any common factor of its leading and constant coefficients would divide both \(1-r_{11}^3\) and \((1-r_{12}^3)(1-r_{21}^3)\). Gauss's lemma also excludes components supported at \(r_{11}^3=1\). Thus the dimension is three. There is no global multiplicative relation with constant right hand side. For instance, setting \(r_{11}=0\) with \(r_{12}^3=r_{21}^3=1/2\) gives \(r_{22}^3=3/4\) and a nonzero derivative with respect to \(r_{22}\). The affine hypersurface is smooth there, and \(r_{11}\) has order one on the local zero divisor while the other coordinates are units. Permute the rows and columns to treat the other three coordinates. Each such valuation forces its exponent in a hypothetical monomial relation to vanish.

## Fibres and exceptions

For \(L\ne0\), use a nonzero entry as pivot. In the chart \(L_{11}=L\ne0\), put \(M=L_{12}\), \(N=L_{21}\), \(P=L_{22}\) and \(k=N/L\). All value-axis factors are
\[
 a_1=t,\quad a_2=kt,\quad b_1=L/t,\quad b_2=M/t.
\]
At root level the four boundary conditions are
\[
 x_{10}^3=(1-t)^{-1},\quad x_{20}^3=(1-kt)^{-1},\quad
 x_{01}^3=t/(t-L),\quad x_{02}^3=t/(t-M).
\tag{2}
\]
The remaining roots are \(r_{ij}x_{i0}x_{0j}\). This holds over any field containing the given data, on the stated chart with all denominators nonzero. When the shape is rational, (2) is its exact four-cube lift test. [Fibre factors in Lean](../lean/WholeSquareRectangleTorus.lean#L25) · [Full reconstruction and arithmetic of the four conditions](WholeSquareFibreArithmetic.md)

For a positive ordered shape write \((A,B,C,D)=(A_{11},A_{12},A_{21},A_{22})\). The inequalities are
\[
0<D<\min(B,C)\le\max(B,C)<A<1,
\]
so \(B=C\) is allowed. Equivalently the two complement axes are strictly increasing. Formula (2) has positive ordered roots precisely on \(M<t<1/k\). This interval is nonempty because \(kM=P<1\). Pairwise collisions between incomparable entries exclude only finitely many real parameters. Their equations identify a nonzero difference of row-axis cube functions with a nonzero difference of column-axis cube functions. The row differences have a pole among \(1,1/k\) and the column differences among \(L,M\), and those sets are disjoint. Thus none is an identity. This proves that the positive distinct real image is the entire ordered chamber of (1). The corresponding field-valued statements require the cube conditions in (2).

The four radicands in (2) have private simple poles at \(1,1/k,L,M\) on this chamber. Over an algebraic closure, Kummer theory makes the cover connected of degree 81, with branch points those four plus \(0,\infty\), each with inertia of order three. Riemann–Hurwitz gives genus 82. In rank-one boundary fibres, let \(m\) be the number of distinct nonzero row coefficients and distinct nonzero column coefficients in a scaled factorization, counted separately. The same pole argument works for these \(m\) radicands. A pole cannot be shared between the two orientations since that would give \(L_{ij}=1\), forbidden in the torus. Zero factors give constant axes and duplicate coefficients give identical radicands. There are \(3^{4-m}\) geometric components, each of degree \(3^m\) and with \(m+2\) branch points of index three. Its smooth completion has genus \(1+3^{m-1}(m-1)\) for \(m=2,3,4\). The cases \(m<4\) have a repeated axial cube. If \(L=0\) the fibre is the union of the two branches with both row or both column factors zero. Each branch is a union of nine copies of \(\mathbb G_m^2\) over the algebraic closure, meeting the other branch at the 81 choices of four cube roots of one. These rank-zero fibres have no ordered lift. [Earlier genus-82 computation](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

## Nonanomalous geometry and the rational rank obstruction

For a threefold in a four-dimensional torus, an \(s=3\) anomalous subvariety inside a coset of dimension \(h\) must have dimension \(h\), so the entire positive-dimensional coset is contained in the threefold. Any such coset through a point contains a translate of a nontrivial one-parameter subtorus through that point. On this translate (1) is an identity of products of two Laurent binomials \(1-A_i z^{e_i}\) on each side, with \(A_i\in(0,1)\) and integral exponents \(e_i\). Take a factor with maximal \(|e_i|>0\) and evaluate at \(z=A_i^{-1/e_i}\zeta\) for \(\zeta\) a primitive root of order \(|e_i|\). Some factor on the other side must vanish. Its modulus equation gives the same radius and its phase equation forces \(|e_i|\) to divide the absolute value of the other exponent. Maximality gives equality of the absolute values, and \(A_i<1\) means the radius fixes the sign. Thus the exponents and coefficients are equal. Cancelling those factors also pairs the remaining two coefficients. Conversely matching opposite-side pairs gives a coset by fixing the two root-coordinate ratios to their current cube-root phases. Within \(0<A,B,C,D<1\), the anomalous locus is exactly \(\{A=B,\ D=C\}\cup\{A=C,\ D=B\}\). It misses the entire ordered chamber, including \(B=C\) when the other inequalities are strict. [Habegger, definition and Theorem 1.2](https://www.research-collection.ethz.ch/handle/20.500.11850/107140) · [Kühne, definition (1) and Theorem 2](https://arxiv.org/abs/1703.03891)

Nevertheless no rational point of the ordered chamber has rank zero or one. Rank zero would make all four coordinates one. A positive rational group of rank one is cyclic by the valuation lattice. Cubing preserves rank, so in rank one write \((A,B,C,D)=(q^a,q^b,q^c,q^d)\) with \(q\in\mathbb Q\cap(0,1)\) and \(0<a<b,c<d\). Equation (1) implies
\[
 (A-B)(A-C)=(1-A)(BC-AD)>0
 \quad\Longrightarrow\quad a+d>b+c.
\]
Expand (1) and divide by \(q^a\). This gives
\[
q^d+q^{b-a}+q^{c-a}-q^{d-a}-q^{b+c-a}-1=0.
\]
The leading coefficient is one and all the remaining exponents are strictly less than \(d\), even if \(b=c\). The integral rational-root theorem forces \(q\) to be an integer. This proves exclusion for the entire rational ordered determinant locus, hence for every rational lift. [Rank obstruction in Lean](../lean/WholeSquareRectangleTorus.lean)

Consequently at codimension three the exact subgroup locus contains no eligible rational quotients. At \(s<3\) the threefold itself is anomalous, and at \(s>3\) the exact subgroup condition is stronger. There is no threshold at which the exact bounded-height theorem applies to a full rational grid. A concrete geometric control of rank four comes from the previous degree-three completions with eight rational roots. The private valuations at the primes for the four interior cells (\(17,29,41,23\)) give the diagonal matrix \(\operatorname{diag}(3,3,3,1)\) on the four cube quotients. The other cells on each quotient are units at the private prime. The fourfold's incidence equations permit maximum quotient rank even with eight rational roots. [Private prime certificate and degree-three completion](WholeSquareMovingUnits.md#what-the-moving-primes-do-to-the-nine-cell-height)

Every surjective monomial map \(T\to\mathbb G_m^j\) for \(1\le j<4\) maps \(Y\) dominantly onto the target. Otherwise the generic fibre of \(Y\) would have dimension at least \(3-(j-1)=4-j\), equal to the kernel dimension. It would contain a whole kernel coset through a generic point, contrary to the nonempty nonanomalous open. In particular projecting to three monomials gives a full-torus closure, and the exact threshold there is the torsion locus. A positive rational torsion image would equal the identity, forcing the original point into the one-dimensional kernel, again excluded by the rank bound. [Anomalous dimension criterion](https://www.research-collection.ethz.ch/handle/20.500.11850/107140)

## Height cones and the remaining rational lift

Even with rational quotient coordinates, the ordered determinant locus has unbounded height. The difference cubic \(X^3-Y^3=7\) has positive rational point \((2,1)\). Its positive pair gives a nontorsion point on the associated Mordell curve, whose real group is a circle. The existing density argument therefore gives infinitely many rational pairs in every open subarc. Fix \((x,b)=(73/38,17/38)\) and vary \((y,d)\) with \(0<d<b\). The rational quotient vector \((x/2,b,y/2,d)\) is ordered and satisfies (1), since \(1-(x/2)^3=(1-b^3)/8\) and \(1-(y/2)^3=(1-d^3)/8\). The quotient heights are unbounded by Northcott. In particular the determinant and rationality of the four quotient coordinates cannot imply membership in the height cone on which Habegger bounds height. The shapes have positive real lifts. Rational lifting requires four simultaneous rational cubes in (2). [Difference-curve density and external inputs](single_gap_limits.md) · [Ordered determinant check](../lean/WholeSquareRectangleTorus.lean)

One can also quantify failure of proximity on the control with eight rational roots. In the prior private-prime table the polynomials \(B(n)\) and \(U_2(n)\) have simple zeros at \(n=0\bmod17\) and \(n=0\bmod29\), respectively. The differences \(B(17)-B(0)\) and \(U_2(29)-U_2(0)\) are nonzero modulo the corresponding squared primes. Hensel lifting and CRT give arbitrary \(k\ge1\) with both valuations exactly \(k\) and all other raw polynomials units at those two primes. Keep the other private congruences and the ninth noncube congruence at 31. With \(n\) between one and two times the combined modulus, \(\log n\le(k+1)\log(17\cdot29)+O(1)\). Thus \(h(r)=O(k)\) for \(h(u)=h(1:u_1:u_2:u_3:u_4)\), because each rational cube ratio has numerator and denominator of degree at most twelve in \(n\). [Residue and first-difference checks](../lean/WholeSquareRectangleTorus.lean)

In the same four coordinates the valuation vectors of \(r\) at 17 and 29 are \(k e_1\) and \(k e_2\). For any factorization \(r=ab\) with \(a\in T^{[3]}\), all valuation vectors of \(a\) lie on a common rational line (or are zero), given by the character lattice of the subgroup. This holds also when \(a,b\) are algebraic. A line cannot come within sup distance \(<1/2\) of both \(e_1\) and \(e_2\): the first approximation would force the absolute first coordinate of its direction to exceed the second, and the second would force the reverse. Hence at every place above one of the two primes the absolute valuation of some coordinate of \(b\) is at least \(k/2\). With standard normalized place weights,
\[
5h(b)\ \ge\ h(b)+h(b^{-1})\ \ge\ (k/2)\log17.
\]
The first inequality uses \(h(b^{-1})\le\sum_i h(b_i)\le4h(b)\) by the product formula. Also \(h(a)\le h(r)+4h(b)\). These inequalities give a positive lower bound for \(h(b)/(1+h(a))\), uniform in \(k\) and in the choice of rank-one subgroup. The control satisfies all cube equations over a cubic field with eight rational coordinates. It does not supply a full rational point. [Line-separation inequality in Lean](../lean/WholeSquareRectangleTorus.lean)

A finite collection of rational quotient shapes would give finitely many full rational grids by Faltings on (2) and primitive normalization. In particular a bound on quotient height would suffice for finiteness, without yielding an effective list from Faltings alone. Laurent's torus Mordell–Lang theorem also gives a finite shape menu on the ordered chamber for a fixed finite-rank rational group containing all four ratios, since there is no positive-dimensional coset there. No such common group, bound, or small-cone approximation for full rational lifts is supplied by (1). The needed additional input concerns the rational points of the moving four-cube fibre. [Faltings](https://doi.org/10.1007/BF01388432) · [Laurent](https://doi.org/10.1007/BF01388597)

The Lean declaration list covers the cell factorization, fibre reconstruction, rank-zero factor split, order, rational cyclic exclusion, the ordered rational determinant control, the two simple-root residues and the valuation-line inequality. Irreducibility, dimensions, the classification of cosets, Kummer ramification, the height argument, and the named Diophantine theorems use the written proofs and external inputs above.

All eleven declarations passed with Lean 4.33.1 in the original environment using the shared slot and the pinned Formal Conjectures and mathlib revisions. Their axiom lists contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. [Source SHA-256 and kernel output](../evidence/WholeSquareRectangleTorus.kernel.log)
