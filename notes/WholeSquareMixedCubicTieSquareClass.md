# Square and cube residues on the four-arm tie

Use the aligned axes for the two possible ties. Let \(P\) be the pivot root and \(H\) the common transversal gcd. On the two axes the offsets in units of \(P^3\) are
\[
 0,g(X),g(TX),\qquad 0,g(Z),g(TZ),\qquad g(a)=a/(1-a),\quad XZ=L .
\]
On the first axis the signed three-gap product is
\[
 g(X)g(TX)(g(TX)-g(X))
 =\frac{T(T-1)X^3}{((1-X)(1-TX))^2}.
\]
The product of both signed triples is \(L^3Q^2\), with
\[
 Q=\frac{T(T-1)}{(1-X)(1-TX)(1-Z)(1-TZ)}.
\]
The aligned product has the sign of \(L\). The rank-preserving pairing has \(L>0\), and reversal has \(L<0\). The physical product uses the absolute value, because a permutation changes a three-point Vandermonde by its sign and additivity transports the gaps to the pivot axes. Restoring \(P\) multiplies the product by \(P^{18}\), and passing to \(I\) divides it by \(H^6\). Thus \([I]_2=[|L|]_2=[R|R-S|]_2\). [Aligned cube model](WholeSquareMixedCubicTieGeometry.md) · [Physical product in Lean](../lean/WholeSquareMixedCubicTieSquareClass.lean)

## Exact prime residues

Take primitive Fermat coordinates \((A,U,C),(B,V,D)\), with \(A,B,C,D>0\) on the positive root chart. Put
\[
 \Delta=A^3D^3-B^3C^3,\quad M=\gcd(|U|,|V|),\quad
 N=e(CV/M)^3-d(DU/M)^3,\quad G=\gcd(|N|,deM^3).
\]
Using \(R=(A/C)^3\) and \(R-S=\Delta/(CD)^3\) gives the two exact square factors
\[
 |L|=R|R-S|\left(\frac{1-R}{R(R-S)}\right)^2,\qquad
 R|R-S|=AD|\Delta|\left(\frac{A}{C^3D^2}\right)^2.
\]
Together with \(\Delta=M^3N\) and \(|N|=G\operatorname{den}(b)^3\), this proves, for every prime,
\[
 \boxed{\quad [I]_2=[\,AD M G\operatorname{den}(b)\,]_2,\qquad [R-S]_3=[G]_3.\quad}
\]
The parity in the first formula includes four moving factors besides \(G\). Changing the signs of the aligned offsets affects neither formula. [Exact content](WholeSquareMixedCubicTieContent.md) · [Square factors in Lean](../lean/WholeSquareMixedCubicTieSquareClass.lean)

Here is a prime-by-prime version of the first formula. Set \(\alpha=\nu_p(A)+\nu_p(D)\) and \(\beta=\nu_p(B)+\nu_p(C)\). If \(\alpha<\beta\), the parity is zero. If \(\alpha>\beta\), it is \(\alpha-\beta\) modulo two. If \(\alpha=\beta\), write \(\nu_p(\Delta)=3\alpha+j\); the parity is \(j\bmod2\). These cases include primes at which one of \(R,S\) has a pole. Equivalently for unequal \(p\)-orders of \(R,S\), the parity is zero when \(\nu_p(R)<\nu_p(S)\), and is \(\nu_p(R)-\nu_p(S)\) modulo two in the opposite order. For equal orders it is the excess order of \(R-S\). [Parity lemmas](../lean/WholeSquareMixedCubicTieSquareClass.lean)

At \(p\nmid3de\), outside the simultaneous flex reductions \(R=S=1\) the factor \(G\) is a unit. Equal-depth diagonal collisions then have \(3\mid j\), leaving the parity of \(j/3\). At an ordinary unit diagonal this is exactly the parity of \(\operatorname{den}(b)\). On the simultaneous flex reduction \(A,D\) are units. Unequal approach depths leave the parity of their minimum, with zero cubic residue. Equal depths \(m\) with \(\nu_p(R-S)=3m+k\) give the following:

- For \(0\le k<3m\), the square parity is \(m+k\bmod2\), the cubic residue is \(k\bmod3\), and \(b\) is a unit.
- At \(k=3m\) both residues are zero.
- For \(k>3m\), the cubic residue vanishes and the square parity is still \(m+k\bmod2\). The denominator of \(b\) accounts for the excess \(k-3m\) in multiples of three.

In particular, at every good prime in the support of \(\operatorname{cf}_3(G)\), the factors \(A,D,\operatorname{den}(b)\) are units. The simultaneous square contribution there is exactly the parity of \(MG\). [Flex valuation window](WholeSquareMixedCubicTieContent.md#which-exceptional-intersections-contribute)

The same distinction is visible on the resolved model. On the product of the Fermat curves, the divisor of \(R(R-S)\) is
\[
 B_\infty+3D_{R=0}-6D_{R=\infty}-3D_{S=\infty},
\]
where the \(D\)'s denote reduced coordinate fibres and \(B_\infty\) is the pulled-back diagonal. The strict components with odd coefficient are \(B_\infty,D_{R=0},D_{S=\infty}\). At the pure blowup centres over \((0,0),(\infty,\infty),(0,\infty)\) the exceptional orders are \(6,-6,0\), respectively. Over \((1,1)\) the orders \(3,4,5,6\) give odd coefficients on \(E_0,E_{i,2}\). The cubic residues instead use \(E_{i,1},E_{i,2}\). The strict diagonal is still odd after the middle cube and four axial cubes, since these covers have odd ramification indices. This divisor computation concerns the geometric function field. Specializations to rational points may have even contact. [Resolution charts and cubic weights](WholeSquareMixedCubicTieContent.md#which-exceptional-intersections-contribute)

## Simultaneous local residues

At a good inert prime, use the full local flex controls from the content calculation. Inside the range \(0<k<3m\) their square and cube residues are given by the two columns below. The choices have \(3m-k\ge2\), so all four axial radicands can be principal units.

| \(m\) | \(k\) | \(\nu_p(I)\bmod2\) | \(\nu_p(G)\bmod3\) |
| --- | --- | --- | --- |
| 2 | 1 | 1 | 1 |
| 3 | 2 | 1 | 2 |
| 1 | 1 | 0 | 1 |

A separate ordinary diagonal prime can carry only the square residue. Take a good inert prime \(q>3\), set \(R=2,\ S=2+q^3\), and use
\[
 T=2(1+q^3),\quad L=-1/(2q^3),\quad b^3=2+q^{-3},\quad
 X=-q^{-6},\quad Z=q^3/2.
\]
All units are cubes at \(q\). In particular the two marked cubes, the two marked auxiliary radicands, and the unit part of \(b^3\) are cubes. The four axial radicands have orders \(-6,-6,0,0\), so their roots also exist. Here \(G\) is a unit and \(\nu_q(I)\) is odd. Together with the cubic-only flex choice \((m,k)=(1,1)\) at a different good inert prime, this gives the two residues on separate primes. Weak approximation on \(R,S,X\) imposes these open local conditions alongside either real ordered chamber. These are simultaneous local tests on the full lift equations. [Full local flex controls](WholeSquareMixedCubicTieContent.md#what-the-four-axial-roots-add) · [Ordinary diagonal calculation in Lean](../lean/WholeSquareMixedCubicTieSquareClass.lean)

## The remaining arithmetic input

For fixed \(d,e\), the exact formulas give the moving bounds
\[
 \log\operatorname{sf}(I)\le \log(ADMG\operatorname{den}(b)),\qquad
 \log\operatorname{cf}_3(G)\le \log(de)+3\log M.
\]
They do not give a uniform bound for the smaller of the two residues on full rational lifts. For such an alternative one needs a global restriction on the odd contacts with the strict diagonal, the two coordinate fibres, and \(E_0,E_{i,2}\), on the lifts where the reduced cubic contacts on \(E_{i,1},E_{i,2}\) grow. Bounding those cubic contacts unconditionally also suffices. The common support examples leave room for both residues even at one prime, and the ordinary diagonal adds square primes that the gcd cannot measure. [Existing fixed square-class reduction](../lean/WholeSquareTieTorus.lean) · [Existing cubic-class reduction](WholeSquareMixedCubicTieContent.md)

Lean checks the physical Vandermonde product, the square-class identities, valuation parities, the paired congruences, and the ordinary diagonal formulas. The divisor interpretation and the existence of the simultaneous local lifts use the written chart and Hensel arguments. [Lean](../lean/WholeSquareMixedCubicTieSquareClass.lean) · [Pinned kernel log](../evidence/WholeSquareMixedCubicTieSquareClass.kernel.log)
