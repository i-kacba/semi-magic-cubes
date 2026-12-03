# Dominant elliptic graph sections on either tie

The three-dimensional cosets from the rank-two anomaly calculation contain exactly eighteen graph surfaces that dominate the profile surface. All are boundary sections with a constant axial point at \(O\) or at one of the two flexes. Thus none meets the full physical lift on either tie. Only anomalous curves in two-dimensional cosets remain. The argument uses the six elliptic boundary curves of the profile surface and works over the algebraic closure, including all CM directions and all translates. [Previous dimension reduction](WholeSquareTieAnomalous.md#finite-families-of-the-remaining-graphs)

## What specializes along the profile boundary

Use the fixed elliptic curve \(E:Y^2=X^3+1\), put \(f=Y+1\), and write \(S=(0,1)\) with \(3S=0\). The map \(f:E\to\mathbb P^1\) branches exactly over \(0,2,\infty\), with points \(-S,S,O\) respectively, all of ramification index three. The three profile marks are \(A,B,D'\), with \(u=f(A),v=f(B),w=f(D')\) and \(uvw=-8\). The axial points are \(F_1,F_2,F_3\) with \(p=f(F_1),q=f(F_2),j=f(F_3)\). On the affine chart
\[
 T=u/2,\quad pq=vj,\quad
 p+q+\frac{T-1}{2}pq=2+Tv,\quad
 (p-2)(q-2)=T(pq-2v).
\]
The last two equations are equivalent. Also \(Tv=-4/w\). [Ordinate model and degree-nine fibre](WholeSquareTieAnomalous.md#equations-and-the-projection-to-the-profile) · [Equivalent equations in Lean](../lean/WholeSquareTieGraphSections.lean)

Let a surface \(Y\) in the closure of this model dominate the profile surface and lie in a translate of a three-dimensional abelian subgroup. The projection of the subgroup to the first \(E^3\) is an isogeny, by the dimension reduction. In particular it is finite étale. Use this isogeny to read a \(3\)-by-\(3\) matrix of axial homomorphisms from the profile factors in \(\operatorname{End}(E)\otimes\mathbb Q\). Translations do not affect that matrix. The six boundary curves of the profile surface are obtained by fixing one coordinate at \(-S\), one at \(O\), and varying the third in \(E\). Their inverse images in the coset are elliptic translates. Dominance and properness ensure that some component over each of these curves is contained in \(Y\). On the normalization of \(Y\), specialize at the generic point above such a component. The varying \(f\)-value is a nonconstant function with the same three branch values, since the elliptic map onto the varying profile factor is étale. An axial \(f\)-value is generically finite, different from \(0,2\), if its coefficient in that column is nonzero. Its branch values on this line are also exactly \(0,2,\infty\).

First suppose both first and second axial coefficients in one column are nonzero. At the listed boundary both axial ordinates would specialize to ordinary varying values:

- In the \(A\)-column, use \(v=\infty,w=0\). The equation \(p+q+(T-1)pq/2=2+Tv\) has finite left side and a pole on the right.
- In the \(B\)-column, use \(u=0,w=\infty\). The shifted-product equation has nonzero left side and zero right side.
- In the \(D'\)-column, use \(u=\infty,v=0\). Here \(Tv\) is a unit. The term \((T-1)pq/2\) has a pole with no cancelling term.

Thus the two rows have disjoint support. The argument involves poles and zeros on the normalization, and requires no assumption that the projective profile surface is smooth along those curves.

## Each nonzero coefficient is a cubic phase

In the following computation suppose \(p\) varies in a column and \(q\) is constant there. It applies with the axes exchanged as well.

**The \(A\)-column.** At \(v=\infty,w=0\), \(q\) must have a pole to supply the pole of \(Tv\). At the other line \(v=0,w=\infty\), if \(q\) is finite the residue equation is
\[
 p=\frac{2-q}{1+(u-2)q/4}.
\]
The values \(q=0,2\) make \(p\) constant. Otherwise the displayed Möbius map sends \(u=2\) to \(2-q\), which is finite and is neither 0 nor 2. This contradicts the branch set. Thus \(q\) has a pole on both lines. Dividing the sum equation by \(q\) at \(v=0,w=\infty\) gives \(p=-4/(u-2)=f(A-S)\).

**The \(B\)-column.** At \(u=0,w=\infty\), a pole of \(q\) would give \(p=2\) by division of the shifted-product equation by \(q\). So \(q\) is finite, and the same equation gives \(q=2\). At \(u=\infty,w=0\), a pole of \(q\) would give \(p=0\) by division by \(Tq\). Then \(q\) is finite there as well, and division by \(T\) gives \(pq=2v\). The resulting scaling of \(v\) has to fix the finite nonzero branch value 2. Thus \(q=2\) and \(p=v=f(B)\).

**The \(D'\)-column.** At \(u=\infty,v=0\), a pole of \(q\) contradicts the sum equation divided by \(Tq\). Division by \(T\) with \(q\) finite gives \(q=0\). At \(u=0,v=\infty\), a pole of \(q\) gives \(p=2\) by division of the sum equation by \(q\). For finite \(q\) the sum equation specializes to
\[
 p(1-q/2)+q=2-4/w .
\]
The case \(q=2\) contradicts variation of \(w\). The resulting Möbius map sends \(0\) to \(\infty\), \(\infty\) to \(2\), and \(2\) to \(2-2/(1-q/2)\). The last must be 0. Hence \(q=0\) and \(p=2-4/w=f(D'+S)\).

These are ordinary identities on the elliptic lines. Two maps to \(E\) with the same \(f\) differ by a fixed power of the deck automorphism \(\zeta\). Indeed their ordinate functions coincide and their abscissae have the same cube. The values \(f(P-S)=-4/(f(P)-2)\) and \(f(P+S)=2-4/f(P)\) follow from the chord addition formulas. Thus every nonzero coefficient of either axial row is a power of \(\zeta\), with its indicated translation on the boundary. In particular the matrix entries of both rows are actual endomorphisms of \(E\), although initially the isogeny only defined rational endomorphism coefficients. Subtracting the resulting sums of profile projections from each row leaves a homomorphism of zero differential on a connected group, so only a constant translate remains. [Branch matching and residue identities in Lean](../lean/WholeSquareTieGraphSections.lean) · [Flex arithmetic](../lean/WholeSquareTieTorusFlexPoints.lean)

Compare the values of the opposite constant row on the two lines of each occupied column. For a column occupied by the first row, the second axial point is the same at both lines, namely \(O,S,-S\) according to the column. In the other two profile positions the two lines interchange \(-S,O\). Each coefficient of the opposite row sends \(S\) either to \(S\) or to zero. Since \(S\ne O\), the two other bits in the opposite row therefore agree. If both rows were nonempty, an occupied column of the first row would force both other columns into the second. An occupied column of the second would force both other columns into the first, contradicting disjointness. One entire axial row is constant. [Flex-bit comparison and finite support lemma](../lean/WholeSquareTieGraphSections.lean)

## The eighteen sections

If both axial ordinates were constant and finite, the shifted-product equation would contradict independence of \(T,v\) on the base. If the second axial point is constant and the first moves, the only possibilities are the following. The two rows can be interchanged in each case.

| \(F_2\) | \(F_3\) | \(F_1\) | Axial parameters \((x,z)\) |
|---|---|---|---|
| \(O\) | \(O\) | \([\zeta^i](A-S)\) | \((0,\infty)\) |
| \(S\) | \(S\) | \([\zeta^i]B\) | \((L,1)\) |
| \(-S\) | \(-S\) | \([\zeta^i](D'+S)\) | \((TL,1/T)\) |

For finite \(q\), substitution gives \(p=v,j=2\) at \(q=2\), and \(p=2+Tv,j=0\) at \(q=0\). Recovering \(x,z\) gives the two finite rows. At the generic profile, \(q=\infty\) forces \(z=\infty,x=0\) in the compactification, and \(p=-2/(T-1),j=\infty\). These statements also cover any surface already contained in the polar locus of one axial ordinate, by specializing the vertical fibre over the generic profile. The table gives actual graphs, since they are attained at the indicated points of each compactified vertical fibre and each displayed axial map is a homomorphism plus torsion translation. The three phases \(i=0,1,2\), either axis order and the three rows give eighteen distinct surfaces, twelve with finite axial ordinates. Each finite row makes one of the four physical radicands vanish identically. The pole rows fail the finite nonzero complement chart. None carries the generic nine-root lift with nonzero physical roots. This proof excludes complex as well as real directions and arbitrary translates. [Boundary reconstruction and count in Lean](../lean/WholeSquareTieGraphSections.lean)

## Remaining curves for rank two

The subsequent two-axis test removes the moving families and reduces the fixed curves to a full-lift genus budget. [Fixed rank-two curves](WholeSquareTieRankTwoCurves.md)

Every index-four anomaly meeting the physical chart is now a curve in a two-dimensional coset. Its projection to the two-dimensional abelian profile direction is finite, since the group projection is an isogeny. This includes any profile curve even when the profile varies. The finite list of directions from the earlier argument still applies. A fixed graph curve with \(\zeta\)-invariant normalization and quotient of genus at least two contributes finitely many physical points by cubic descent and Faltings. Non-invariant fixed curves contribute finitely many points outside the finite twist-class menu, using their intersections with a rotated curve. [Curve-only dimension consequence in Lean](../lean/WholeSquareTieGraphSections.lean) · [Descent for fixed curves](WholeSquareTieAnomalous.md#restricting-the-remaining-graphs-by-descent)

For a fixed direction, parameter curves in the quotient of \(E^6\) by that direction with abelian span at least three have finitely many physical parameters by Habegger and Northcott. The same cubic descent applies to each of the finitely many parameter curves. A non-invariant component reduces to finite intersections. An invariant one of quotient genus at least two has finitely many physical parameters. If a surviving parameter curve spans just one abelian dimension, it is itself an elliptic translate. The inverse image of that translate is a three-dimensional coset, so a family over it cannot give a surface that dominates the profile base by the preceding classification. Also a parameter curve constant in the further profile quotient confines the image to a fixed profile curve. Consequently varying families that can still dominate the profile base must have parameter curve of span exactly two, stable under diagonal \(\zeta\), of quotient genus at most one, and nonconstant in the further profile quotient. Control of these families and of the fixed low-genus quotient curves remains an arithmetic input for an absolute rank-two bound.

## Rank one and the untied comparison

For both ties the rank-at-most-one bound already controls \(h(T)+h(L)\) absolutely. Northcott gives finitely many pairs \((T,L)\), which recover the profile via the interior cubes. The full fibre at each physical pair is a smooth degree-81 Kummer cover on completion, of genus 82. Faltings and the unique primitive normalization therefore give finitely many complete grids in this layer. In fact the height bound in \(E^6\) also bounds \(h(x)\), so Northcott alone gives finiteness of the tuples and the same reconstruction. For an explicit enumeration from a supplied profile list, dependence of the three vertical marks modulo torsion gives the earlier effective relative bound for the parameter \(x\), and the four cube tests complete the procedure. No numerical absolute Habegger constant or profile list is extracted here. Faltings supplies the fixed-fibre finiteness implication without a cutoff. [Finiteness transfer in Lean](../lean/WholeSquareTieGraphSections.lean) · [Effective relative height](WholeSquareTieDemjanenko.md)

In the untied eight-mark model at joint rank one the index is seven. The anomalous subvarieties here are precisely positive-dimensional cosets contained in the model, since the inequality is \(\dim Y\ge\dim H\). It suffices to exclude elliptic cosets meeting the physical chart. Write \(k,m=M/L>1\) for the slopes and \(b_0,b_1=f(B_0),f(B_1)\) for the first two profile ordinates at \(L,M\) on the \(k\)-target. On an elliptic coset with both slopes constant the affine map \(b_1=m b_0+2(m-1)/(k-1)\) cannot preserve \(0,2,\infty\) if \(b_0\) varies, since \(m>1\). So \(L\) is constant. A nonconstant axial parameter would then give \(z=L/x\), which sends the branch value \(x=\infty\) to \(z=0\), outside the second branch set \(\{1/m,1,\infty\}\). Thus the coset is constant.

There is a similar obstruction if only one slope is constant. By interchanging axes suppose \(k\) is constant, and put \(d=2/(k-1)>0\). Then
\[
 b_1+d=m(b_0+d).
\]
Here \(k\ne2\) by Euler's rational cube-progression theorem on the actual first axis. On an elliptic coset, the zeros of any nonconstant \(b_i+d\) are simple since \(-d\) lies away from the three branch values, while its poles have order three. The zeros and poles of the moving \(m=f(A_m)/2\) all have order three. Therefore the two \(b_i+d\) both move, and their zero sets coincide. The three points of \(E\) above \(f=-d\) are a single \(\zeta\)-orbit, with no translation stabilizer. Indeed a nonzero stabilizer would be the order-three subgroup of their differences, invariant under \(\zeta\). This would give \((\zeta-1)^2P=0\) for a point \(P\) of the orbit, hence \(3P=0\). The fibre has a real point with \(f<0\), whereas the real 3-torsion consists of \(O,\pm S\).

It follows from equality of the zero sets that the kernels of the two nonconstant maps from the elliptic direction to \(E\) agree. Their induced affine automorphism of \(E\) preserves the three-point fibre. A power of \(\zeta\) preserves \(f\), and after removing it no nontrivial translation can preserve this fibre. The other possible linear part is negation. In that case the sum of the three points shows the translation is 3-torsion. Sending \(P\) to one of \(\zeta^i P\) would give \(6P=0\). The only negative finite \(f\)-value on real 6-torsion is \(-2\), at \((2,-3)\). Doubling \((2,3)\) gives \(S\), and these two points together with \(O,(-1,0),\pm S\) exhaust the real 6-torsion. So this case would require \(k=2\). Thus the two ordinates agree and \(m=1\), a contradiction. [Shifted identity and simple-zero arithmetic in Lean](../lean/WholeSquareTieGraphSections.lean)

### Both slopes moving

The shared corner gives the four-factor identity
\[
 (a-2)b_1=(b-2)d_1,\qquad
 a=f(A_k)=2k,\quad b=f(A_m)=2m ,
\]
where \(d_1=f(D_1)\) is the corresponding profile ordinate at \(kL\) on the \(m\)-target. At the physical point \(a,b>2\) and \(b_1,d_1<0\). Each moving factor \(f\) or \(f-2\) has a triple zero and pole separated by a flex. The CM maximal-kernel argument extends to these four factors. Here is the extra step needed at four.

Work on an isogenous elliptic parameter \(E\) and divide zero and pole multiplicities by three. Let \(K\) be a maximal kernel of size \(N\) and sum the terms with kernel \(K\). If its fibre is unbalanced, the other opposite-sign fibres must cover it, each different kernel contributing at most \(N/3\) points. The only possible coverage is three such fibres, each meeting it in \(N/3\) points. In \(\mathbb Z[\zeta]\) the common divisor of each smaller multiplier with the top multiplier is the latter divided by \(1-\zeta\), up to a unit. The quotient has norm three. There is no Eisenstein element of norm two, and every element of norm three is associated to \(1-\zeta\). Therefore the three lower kernels are exactly this common kernel. After dividing it out, the top kernel is \(E[1-\zeta]=\{O,S,-S\}\) and each lower multiplier is a unit. A lower term has its zero and pole in the same coset of this three-element subgroup, so contributes zero total on the top fibre. The top term contributes a nonzero total. This contradicts the divisor identity. Thus each kernel group balances separately, by removing maximal groups in turn. Within a group the oriented edges are on translates of \(\{O,S,-S\}\). Two balancing edges give a pair, three a triangle, and four give two pairs. [Index-three saturation and cycle count in Lean](../lean/WholeSquareTieGraphSections.lean)

The pairing constants follow from branch sets. Proportional factors of the same type have ratio one. Between \(f-2\) and \(f\) the ratio is \(-1\). Reciprocal \(f-2,f\) factors have product \(-4\), since the latter's finite nonzero branch value 2 must map to \(-2\). A product of three moving \(f\)-factors that is constant has value \(-8\) by the earlier flex triangle, or by multiplying \(f(P), f(P+S), f(P-S)\).

If both \(b_1,d_1\) are constant, the two moving factors \(a-2,b-2\) cancel, hence \(k=m\), a tie. If just \(d_1\) is constant, rewrite the identity as \(f(-A_k)b_1 f(A_m-S)=4d_1\). Thus \(d_1=-2\). The symmetric case gives \(b_1=-2\). A real physical normalized mark of \(f\)-value \(-2\) has \(X=2\). Its original rational abscissa is \(2\sqrt[3]{c}^{\,2}\), with \(c=4k(k-1)\) or \(4m(m-1)\). Rationality of both the square and cube of the real cube root forces \(c\) to be a rational cube. The target would then be \(E(\mathbb Q)\), which has only one positive abscissa. The two boundary abscissae are distinct and positive on either ordered axis. This excludes the constant case. [Rational points of \(E\)](multiplicative_normalization.md) · [Split condition in Lean](../lean/WholeSquareTieGraphSections.lean)

If all four factors move, a same-side pair gives \((a-2)b_1=-4\) and hence \(k m L=0\). Across sides a same-type pair gives \(k=m\). The only remaining pairing gives \(a-2=-d_1,\ b-2=-b_1\), so
\[
 (k-1)(m-1)=1-kmL,\qquad b_0=-\frac{2k(m-1)}{m(k-1)}.
\]
With \(t(P)=f(P)/(2-f(P))\), this is exactly
\[
 t(S-B_0)t(-A_k)t(A_m)=1.
\]
If \(B_0\) is constant, the two-moving cancellation gives \(b_0=-2\), already excluded. Otherwise the three-moving triangle gives \(f(A_m)=f(-A_k+S)\) or \(f(-A_k-S)\), up to a phase that fixes \(f\). The two possibilities give \(m=k/(k-1)\) or \(m=1/k\). The first makes \(kmL=0\) and the second violates \(m>1\). This finishes the elliptic-coset exclusion on the untied physical chart. [Crossed-entry and chamber calculations in Lean](../lean/WholeSquareTieGraphSections.lean)

Thus the untied eight-mark model has bounded height at joint marked rank at most one by Habegger at index seven, followed by Northcott in degree at most nine. Its ordinates recover the full chart and the primitive grid. Together with the tied rank-one result this gives finitely many full grids in the respective rank-one layers, with an absolute height bound. The distinct-twist case already has joint marked rank at least two by the earlier argument. [Untied subgroup and degree comparison](WholeSquareTieAnomalous.md#comparison-with-the-untied-chamber)

Lean checks the residue algebra, the support contradiction, the boundary coordinates, and the finite-fibre and dimension implications. The elliptic boundary normalizations, branch comparison and height inputs are given as written proofs. [Lean](../lean/WholeSquareTieGraphSections.lean) · [Pinned audit](../evidence/WholeSquareTieGraphSections.kernel.log)
