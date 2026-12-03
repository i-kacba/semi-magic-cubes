# Normalized root-difference height on both score ties

Let \(g\) be a sorted positive primitive full grid, with smallest root \(m=g_{00}\) and largest root \(Z=g_{22}\). Write \(g_{ij}=m+Dh_{ij}\), where \(D>0\) divides all root differences and \(N=h_{22}=(Z-m)/D\). In particular one may take \(D\) to be the gcd of the root differences. On either transversal tie,
\[
 D^2<3N,\qquad Z^2<12N^3.
\]
If \(3\nmid D\) the bounds become \(D^2<N\) and \(Z^2<4N^3\). [Lean](../lean/WholeSquareTieDifferenceHeight.lean)

## The two translated identities

Take the triples \(a,b\) of offsets \(h_{ij}\) on the tied transversals. Write \(s_a,e_a,p_a\) for the three elementary symmetric functions of \(a\), and similarly for \(b\). Set
\[
 U=s_a-s_b,\qquad V=e_a-e_b,\qquad W=p_a-p_b,\qquad
 Q=s_a^2+s_as_b+s_b^2-3e_b.
\]
The tied physical root products give
\[
 m^2U+mDV+D^2W=0. \tag{1}
\]
The four additive square identities imply equal sums of cubes along the two transversals. Indeed \(g_{ij}^3=A_i+B_j\), and every transversal uses each index on either axis once. The difference of the two cube traces minus three times the difference of the products, divided by \(D^2\), gives
\[
 U\bigl(3m(s_a+s_b)+DQ\bigr)=3(3m+Ds_a)V. \tag{2}
\]
If \(U=0\), (2) gives \(V=0\) and (1) gives \(W=0\). Then \(a,b\) are the root multisets of the same monic cubic. The two cycles use disjoint entries, as do the two adjacent swaps. Injectivity of the nine physical roots therefore excludes equal multisets. This handles the vanishing quadratic coefficient of the tie expansion and excludes an identically zero tie equation on the normalized offsets. [The two sorted score ties](../lean/WholeSquareCyclicGrowth.lean)

The two quadratic expressions in \(m/D\) cannot be proportional on a physical tie. Put \(H=3V-U(s_a+s_b)\). Equation (2) gives
\[
 (3m+Ds_a)H=DU(s_b^2-3e_b).
\]
The right hand side is nonzero since \(U\ne0\) and \(s_b^2-3e_b=\tfrac12\sum_{i<j}(b_i-b_j)^2>0\). Thus the remaining linear equation has nonzero coefficient \(3H\) and determines \(m/D\) for the normalized offsets.

## Divisibility and the exponent

Primitivity gives \(\gcd(m,D)=1\). Reducing (1) modulo \(D\) gives \(U=Du\). Substituting this in (2) yields
\[
 9mV=3D\bigl(um(s_a+s_b)-s_aV\bigr)+D^2uQ.
\]
Thus \(3\mid D^2uQ\) and hence \(3\mid DuQ\), by primality of 3. Dividing the displayed equation by 3 and reducing modulo \(D\) gives \(D\mid3V\). On substituting \(U=Du\) in (1) and dividing by \(D\), we have \(D\mid mu+V\). It follows that \(D\mid3u\), so
\[
 D^2\mid3U.
\]
If \(3\nmid D\), cancel 3 and obtain \(D^2\mid U\).

Swap the two triples if necessary so \(U>0\), and put \(C=3\), or \(C=1\) if \(3\nmid D\). Since \(s_b^2-3e_b=\tfrac12\sum_{i<j}(b_i-b_j)^2\), we have \(Q\ge0\). Both sides of (2) are strictly positive, giving \(V>0\). By (1),
\[
 m^2U<D^2(p_b-p_a),\qquad D^2\le CU.
\]
Therefore \(m^2<C(p_b-p_a)\). All offsets lie in \([0,N]\), so \(D^2\le C(3N-s_b)\) and \(3p_b\le N^2s_b\). For the latter, bound the product by \(N^2b_i\) for each index and add. Consequently
\[
 3m^2+D^2N^2<3CN^3.
\]
The identity \(4(3m^2+D^2N^2)-3(m+DN)^2=(3m-DN)^2\) now gives \(Z^2<4CN^3\).

## The forced difference of two mixed differences

Put \(M_{ij}=h_{i,j+1}+h_{i+1,j}-h_{ij}-h_{i+1,j+1}\) for the adjacent rectangles. Each is positive by strict concavity of the positive cube root applied to the additive cube rectangle. Direct substitution of the two cycles gives \(U=M_{01}-M_{10}\). Substitution of the two adjacent swaps gives \(U=M_{00}-M_{11}\). Positivity and telescoping give
\[
 0<|U|<\sum_{i,j=0}^1 M_{ij}
   =h_{02}+h_{20}-h_{00}-h_{22}\le N .
\]
Thus the two mixed differences in question differ by a nonzero multiple of \(D^2/\gcd(D^2,3)\), with difference strictly smaller than \(N\) in absolute value. This proves the stricter bound on \(D^2\) above and excludes equality of the relevant mixed differences on each tied chamber. [Adjacent differences](../lean/WholeSquareMixedDistortion.lean)

This is a three-halves-power bound in the full normalized width. A uniform bound on that width would enumerate the primitive grids effectively by a finite box. The two translated identities give a lower bound on the width for a grid of given height. Its absolute bound remains open. [Kernel replay](../evidence/WholeSquareTieDifferenceHeight.kernel.log)
