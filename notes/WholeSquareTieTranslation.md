# The primitive translation on the two physical ties

Use the indices of the mixed cubic band. Index 2 omits the last line, and index 0 omits the first line. Divide the four consecutive cube gaps by their positive common gcd \(G\). Write \(a,c\) for the row gaps, \(b,d\) for the column gaps, \(R=a+c\), \(C=b+d\), \(M=R+C\), and \(t=m^3/G\). The cube table in units of \(G\) is \(t+S_{ij}\), where
\[
 S_{ij}=r_i+s_j,\qquad r=(0,a,R),\qquad s=(0,b,C).
\]
The shape test takes these normalized gaps as input. The supplied gaps determine this whole additive offset table. [Ratio convention](../lean/WholeSquareMixedCubicBand.lean) · [General rectangle coordinates](../lean/WholeSquareRectangleDefectShape.lean)

## Both linear equations

For \(q_{22}=q_{00}\), the inverse defect \(q^{-3}-1\) uses the product of the northwest and southeast cubes in the denominator. The two defects are \(ab/[t(t+a+b)]\) and \(cd/[(t+a+b)(t+M)]\). Cancel the positive center to get
\[
 ab(t+M)=cd\,t,\qquad t=\frac{ab M}{cd-ab},\qquad cd>ab .
\]
In particular \((Z/m)^3=cd/ab\).

For \(q_{20}=q_{02}\), the ordinary defect \(1-q^3\) uses the product of the other two corners. The defects are \(ad/[(t+C)(t+a+b)]\) and \(cb/[(t+R)(t+a+b)]\). The equation and solution are
\[
 ad(t+R)=cb(t+C),\qquad
 t=\frac{cb\,C-ad\,R}{ad-cb}.
\]
It follows that \((g_{20}/g_{02})^3=cb/(ad)\). If \(ad=cb\), positivity forces \(R=C\), which would give \(g_{20}=g_{02}\). Thus the identity case is ruled out by the distinct entries. For each tie every admissible normalized shape has at most one translation. Lean uses the existing affine expressions for the differences of transversal cubes to establish the two equivalences with the physical ratios. [Affine directions](../lean/WholeSquareParityDirectionHeight.lean) · [Lean orientations](../lean/WholeSquareTieTranslation.lean)

There is an extra test involving only the four gaps. Take \(N_1,D_1\) and \(N_2,D_2\) to be the displayed numerators and denominators before reduction. Their resultant is
\[
 N_1D_2-N_2D_1=RC\bigl(ac(d-b)-bd(c-a)\bigr).
\]
If the last factor vanishes, either admissible tie forces the other linear tie equation. The known exclusion of a double physical tie then rejects the shape entirely. This removes a polynomial locus independently of upper bounds or prime support. [Double tie exclusion](../lean/WholeSquareParityDirectionHeight.lean) · [Lean resultant](../lean/WholeSquareTieTranslation.lean)

## Exact nine-cube test

Write the candidate translation in lowest terms \(t=U/V>0\), \(V>0\). Its nine integer numerators are
\[
 P_{ij}=U+VS_{ij}.
\]
In general the gcd of these nine expressions is \(\gcd(U,V)\) when the four gaps have content 1. The base is \(U\), and differences along the two axes give \(Va,Vb,Vc,Vd\). Taking their gcd gives \(V\), proving the claim in both directions. Thus the raw numerators before reducing a positive-denominator translation have precisely the gcd of its numerator and denominator. After reduction the nine numerators have gcd 1.

If a primitive integral grid has this shape and translation, \(V\mid G\) since \(t=m^3/G\). All physical cubes are \((G/V)P_{ij}\). Every prime divisor of \(G/V\) would divide every physical root, so \(G=V\). Conversely, if the nine positive integers \(P_{ij}\) are cubes, their unique positive roots give a sorted primitive grid on the required tie. The shape itself is tested for positive gaps, content 1 and nine distinct offsets. The explicit test on an integer \(P>0\) can search for \(x^3=P\) in \(1\le x\le P\), or use an integer cube-root algorithm. This gives at most one primitive grid per shape and tie, without geometric finiteness hypotheses. [Lean equivalence and uniqueness](../lean/WholeSquareTieTranslationPrimitive.lean)

For the diagonal tie, write \(Z=kn,\ m=kd'\) with \(n,d'\) coprime. Set \(\Delta=n^3-d'^3\). On the other tie order the two incomparable roots by size and write them \(kn,kd'\), so their normalized positive difference is \(L=|R-C|\). In the diagonal case put \(L=M\). In either case
\[
 L=k^3 B,\qquad \Delta=G B,\qquad \gcd(k^3,G)=1 .
\]
Each reduced numerator is coprime to \(V\), so any common factor of the two roots is coprime to \(G\). The comparison of their cubes gives the displayed splitting. In particular \(k^3\mid M\) in the diagonal case and \(k^3\mid |R-C|\) in the other case. More generally the cube of the gcd of any two physical roots divides their exact normalized offset difference. Here \(B=\gcd(L,\Delta)\), so the reduced corner ratio also computes \(G=\Delta/\gcd(L,\Delta)\). [Lean scale splitting](../lean/WholeSquareTieTranslationHeight.lean)

## Height and the arithmetic still needed

On the two ties the raw top numerator \(N+DM\) before choosing the denominator sign is \(cdM\) or \(adC-cbR\), respectively. In both cases \(4|N+DM|\le M^3\) by \(4xy\le(x+y)^2\) for the respective products. Reducing the fraction only decreases the top numerator. Therefore \(4Z^3\le M^3\) on every primitive tied grid, and a bound on normalized span gives an effective finite search. In the other direction \(M=(Z^3-m^3)/G<Z^3\), so bounded normalized span is exactly equivalent to bounded height for these lifts.

An alternative finite reduction needs a bound on just one normalized gap and a finite menu for the reduced corner ratio of the appropriate tie. For a chosen gap \(J\) its actual cube gap is \(GJ\le\Delta J\), and the existing fourth-power estimate gives \(Z^4<(\Delta J)^3\). A bound on the product \(\Delta\min(a,b,c,d)\) therefore suffices. This allows the other three shape coordinates to vary. [Height in Lean](../lean/WholeSquareTieTranslationHeight.lean) · [Axial height estimate](../lean/WholeSquarePrimitiveFiniteness.lean)

Corner conditions and content alone still allow unbounded shapes. For the diagonal tie take \(a=1,\ c=2,\ d=4b\) and \(b=(k^3-3)/5\), with \(k\equiv2\bmod5,\ k\equiv1\bmod7\) and \(b>3\). The gaps have gcd 1 and nine distinct offsets. Then \(M=k^3\), \(t=k^3/7\) is reduced, and the corner numerators are \(k^3,(2k)^3\). But the first row-direction neighbor has numerator \(k^3+7\), strictly between \(k^3\) and \((k+1)^3\) for \(k\ge2\). This example explains why the remaining seven cube tests enter the exact criterion. It uses no test of a fixed search interval.

Earlier tied parity and four-arm models use transversal products and marked ratios as their coordinates. They may retain moving gap parameters even with some marked ratios fixed. The reconstruction here tests the full four-gap shape directly. The class-3 conditions for the center arms in the rank-two reduction also become shape tests. For example, at \((1,0)\), test that \((2+P_{01}P_{22}/(P_{02}P_{21}))/3\) is a rational cube. The other three tests use the same cross ratio of the appropriate corner numerators. A bound on the shapes passing the tests, or the smaller joint menu above on those shapes, remains open. [Transversal model](../lean/WholeSquareTieTorus.lean) · [Four-arm model](WholeSquareMixedCubicTieGeometry.md) · [Rank-two reduction](../lean/WholeSquareSixShiftGlobal.lean) · [Pinned audit](../evidence/WholeSquareTieTranslation.kernel.log)
