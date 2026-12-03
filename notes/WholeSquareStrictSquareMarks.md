# Three oriented rectangle square classes in the strict chamber

Let the even scores be \((k,u,v)\), the odd scores \((p,q,r)\), with \(k<p<q<u<v<r\). The triples have equal products and equal sums of cubes. All scores are positive rational numbers, considered up to common scaling. Each edge in their bipartite graph corresponds to a physical rectangle. A mark directed from \(s\) to \(t\) specifies the rational square class of \(f(s/t)\), where \(f(x)=x(1-x^3)\). Its elliptic coordinate is \(X=t/s\) on \(dY^2=X^3-1\). A finite menu permits both signs and may depend on the position. The nine-root lifting theorem gives finitely many primitive full grids for each eligible projective profile. [Elliptic chart and earlier four-class result](WholeSquareVandermondeCover.md) · [Fixed projective fibre](WholeSquareCanonicalPrimitive.md)

Three marks suffice for every strict grid in either of the following placements, with unrestricted \(D=\operatorname{sf}(I)\).

* Choose any even and odd central vertices. Mark any **three of the four edges pointing into those vertices**, omitting the edge between them. The possible projective profiles are finite.
* Choose a **perfect matching** between the two triples. Mark each edge in either direction. The possible ratios on this matching, and hence the primitive full grids, are finite. On the score image alone the remaining fibre is a diagonal plane cubic. A finite menu for \(D\) gives finiteness of profiles there as well.

Both constructions require only positivity and disjoint opposite-parity triples. They can therefore be used on every native grid, including a same-parity tie. The placement census below uses strict ordering.

At fixed \(D\), two natural outgoing marks at \(k\) and any mark on an edge not incident to \(k\) give finitely many profiles. Genuine opposite outgoing stars also give finite profiles, but they generically require **four** raw marks. A single mark in the reverse direction on a completed star fixes that rectangle ratio. The resulting full-grid argument uses another marked rectangle and the nine-root lift. The exact placement counts below distinguish these conclusions. The least sufficient number established here is three. Whether two, one or zero suffice arithmetically remains open.

## Four incoming edges

Write the two central scores as \(e,o\) and the other scores as \(e_2,e_3,o_2,o_3\). The four elliptic coordinates are
\[
 x=e/o_2,\quad y=e/o_3,\quad z=o/e_2,\quad w=o/e_3.
\]
The two score triples, up to scale and order, are \((xy,z,w)\) and \((zw,x,y)\). Equality of their cube sums is exactly
\[
 (x^3-1)(y^3-1)=(z^3-1)(w^3-1).
\]
Any three classes therefore provide the fourth. In the fixed product of the four elliptic curves, identify their complex models with \(E:Y^2=X^3-1\) by rescaling ordinates. Each irreducible piece has \(Y_1Y_2=\pm Y_3Y_4\). We use Mordell–Weil and Mordell–Lang on the closure of the eligible marked rational points. It is a finite union of abelian translates. A positive-dimensional component through an eligible point contains an elliptic translate through it, by complete reducibility in a product of elliptic curves. On this direction at least one projection moves. Each moving projection is an isogeny followed by a translation. Precompose with an isogeny from \(E\) to the source, so every homomorphism part is an Eisenstein integer. [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7) · [Formal incoming reduction](../lean/WholeSquareStrictSquareMarks.lean)

The possible local orders of each ordinate are \(-3,0,1\). In a two-term sum, two poles give \(-6\), one gives \(-3\) or \(-2\), and zero poles give a nonnegative order. The multiplicities of pole fibres therefore agree on the two sides. Take an origin fibre of maximum size \(F\) on either side. Each opposite pole fibre of size at most \(|F|\) is either equal to \(F\) or meets it in at most \(|F|/3\) points. Indeed a nonempty intersection is a coset of the intersection of two Eisenstein-stable kernels. A proper subgroup of this form cannot have index two since an order-two quotient admits no action of \(\zeta\) satisfying \(1+\zeta+\zeta^2=0\). Equivalently a proper divisor of an Eisenstein kernel has index at least three. Constants contribute empty pole fibres. Two proper intersections cannot cover \(F\). The matching opposite maps have equal origin fibres, so they differ by an origin-preserving automorphism of \(E\). Such automorphisms preserve \(X^3\). At a positive point this gives equality of two abscissae from opposite sides, impossible since they occur as opposite-parity scores in the reconstructed triples. Mordell–Lang leaves just finitely many profiles.

## Matching ratios and four-cycle ratios

Let \(T=(0,i)\) on \(E\). The chord formulas for \(X(P\pm T)\) give \((-2\mp2iY(P))/X(P)^2\). In particular
\[
 X(P)X(P+T)X(P-T)=4,\qquad
 \int_{E(\mathbf C)} \log |X|\,d\mu=\tfrac13\log 4
\]
for Haar probability measure. Logarithmic singularities are integrable. Any nonconstant elliptic homomorphism followed by a translation pulls back the same mean. At a positive rational base point every constant abscissa is a positive rational different from one.

On a perfect matching the product of the three natural ratios is one. On an elliptic translate in the fixed marked product this reads \(\prod X_i^{\epsilon_i}=1\) for \(\epsilon_i=\pm1\). With all three moving the signed count is odd and the logarithmic mean cannot vanish. With two moving the third must equal one or an irrational \(4^{\pm2/3}\). With just one moving the product cannot be constant. Thus only finitely many ratio triples occur. Any two distinct fixed rectangle ratios imply finiteness for primitive full grids. [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean)

For fixed matching ratios \(a_i=e_i/o_i\) put \(t_i=o_i^3,\ A_i=a_i^3\). The plane cubic maps to the line \(\sum(A_i-1)t_i=0\) by coordinatewise cubing. Its three nonzero coefficients make it smooth. On the line, \(I=e_2(A_it_i)-e_2(t_i)\) is a quadratic form. Its two simple zeros are the two assignments \(A_i t_i=t_{\sigma(i)}\) with \(\sigma\) a three-cycle. Each has a unique projective solution in the torus because \(\prod A_i=1\). A common solution would give all \(t_i\) equal and every \(A_i=1\). The form is nonzero since at a generic point of the line the two triples have different multisets: the only possible permutations on the torus are these two. The cubing map has nine unramified preimages over each zero. The double cover for \(I/(D o_1^6)\) has exactly eighteen simple branch points and genus ten. Faltings gives finite profiles for fixed \(D\). The diagonal cubic alone generally needs separate arithmetic. [Faltings](https://doi.org/10.1007/BF01388432)

There is an explicit infinite strict score family with fixed matching ratios. For \(x^3+y^3=9\) take \(e=(1,2x,2y)\), \(o=(x,y,4)\). For \(x>1\) sufficiently close to one and \(y>0\), the strict order is \(1<x<y<2x<2y<4\). The matching ratios are always \(1/4,2,2\), and the invariant in this normalization is \(63(x^3-1)(8-x^3)\). There are infinitely many such rational points. The birational substitution \(X=108/(x+y),\ Y=324(y-x)/(x+y)\) identifies this cubic with \(Y^2=X^3-34992\). The point \((1,2)\) maps to \(P=(36,108)\), with \(2P=(252,-3996)\) and \(X(4P)=87948/1369\). Its numerator is 36 modulo 37, so the Nagell–Lutz theorem gives infinite order. The multiples of \(P\) are dense in the single real elliptic circle, in particular on the indicated side of \((1,2)\). These yield distinct projective profiles and hence distinct primitive integer normalizations. Even all six oriented marks on this matching stay fixed, whereas their \(D\) leave every finite menu by the genus-ten result. Only finitely many of the profiles admit rational full lifts. [Arithmetic of the example](../lean/WholeSquareStrictSquareMarks.lean)

A four-cycle in the score graph has a monomial relation with four exponents \(\pm1\) in the marked abscissae, in any orientations. All four moving again requires balanced signs by the mean. For two factors on each side, orders \(-2,0,1\) of \(X\) determine the pole count, since the possibilities are \(-4\), \(\{-2,-1\}\), and \(\{0,1,2\}\). The same maximal-fibre proof gives an opposite pair with equal abscissae. In natural ratio coordinates their signed contributions cancel. For adjacent edges this repeats a same-parity score. At opposite corners it equates the products of the two even and two odd scores, forcing the missing opposite-parity scores equal. Both are excluded.

If one to three coordinates move, the product of the constant rational factors must be \(4^{-m/3}\) where \(m\) is the signed number of moving factors. Rationality implies \(3\mid m\) by the valuation at two. Two moving with opposite signs again have matching pole fibres. The remaining case consists of three factors with the same sign and constant product. At a pole of any one, the other two must both be zero. A maximal pole fibre must be covered by the two fibres of each other factor at \(\pm T\). The preceding index bound forces identical kernels and identification of that pole fibre with one such zero fibre for each. After common reparametrization the three maps have arguments \(P,P+T,P-T\) up to automorphisms. Indeed the latter two translates cannot coincide up to automorphism after the common linear parts are removed, since their joint pole would have order four and a single zero has order one. Cubing removes the rotations of the three abscissae. At the rational point, set the first coordinate to \(x>0\), absorbing its rotation in the common parameter. If \(x^3<1\), both translated abscissae before rotation are negative real and have negative cubes. If \(x^3>1\), they are conjugate. For both cubes to be real they must agree, giving \(Y=0\) or \(Y^2=3\) by the chord formula. The first is excluded and the second requires \(x^3=4\), impossible over \(\mathbf Q\). This rules out the three moving factors. The four ratios determine the missing pair of scores up to finitely many choices by their product quotient and cube sum. The equal quotient case would repeat opposite-parity scores. Thus a marked four-cycle gives finite profiles without a hypothesis on \(D\).

Two fixed ratios sharing an endpoint also give finite profiles without \(D\). Normalize their common endpoint to one and call the fixed opposite scores \(a,b\), the remaining same-parity scores \(u,v\). Then
\[
 (u^3-a^3b^3)(v^3-a^3b^3)=a^3b^3(a^3-1)(b^3-1).
\]
As a cubic cover of the \(u\)-line it branches at six simple places, the roots of \(u^3=a^3 b^3\) and of \(u^3=a^3+b^3-1\). The latter constant is nonzero by Fermat's theorem at exponent three for nonzero positive rationals. The two triples are disjoint since \(a,b\ne1\). This gives genus four. For two disjoint fixed ratios the third matching ratio is fixed and the preceding genus-ten result applies at fixed \(D\).

## Two outgoing marks and a third mark

The signed star identity fixes the product of the three outgoing classes to \([D]\) or \([-D]\), according to parity. Two outgoing marks therefore give a whole star. Reversing an edge costs \([-s/t]\) by \(f(s/t)=-(s/t)^5 f(t/s)\). In particular a pair of completed stars at opposite vertices involves both central orientations. The rank test below shows that three raw oriented marks never determine both outgoing stars.

Normalize a completed star vertex to one. Write \(A,B,C\) for its three opposite scores, all elliptic abscissae. Let the third mark involve \(A\) and another score of the first parity, \(U\). Put \(t=U/A\). The missing score is \(V=BC/t\). The third elliptic abscissa is either \(t\) or \(1/t\). Both orientations reconstruct the projective profile, including rationally along an elliptic translate. The exact transverse equation is
\[
 (B^3-t^3)(C^3-t^3)=t^3(t^3-1)(1-A^3).
\]
For the orientation \(X=1/t\) it becomes \(((XB)^3-1)((XC)^3-1)=(1-X^3)(1-A^3)\).

**Any fixed transverse ratio.** Assume \(t\) is constant positive rational and \(t\ne1\). On an elliptic direction the right side is a constant times a square. The poles of \(B^3-t^3\) have even order. Its zeros on a moving projection are simple over the six points \(H=\{X^3=t^3\}\). The same applies to \(C\), so either both are constant or their preimage sets of \(H\) coincide. A constant factor equal to zero would force \(A=1\) at the eligible point. When both are constant the displayed identity fixes \(A\) as well.

The translation stabilizer of \(H\) is trivial. Its order divides six and it is stable under \(\zeta\). An even order would give a stable subgroup of order two (the two-primary part has order two), impossible. A subgroup of order three stable under \(\zeta\) must be \(\ker(1-\zeta)=\{O,\pm T\}\), since \(\zeta\) acts trivially on a cyclic group of order three. For \(P\in H\), equality of \(X(P+T)^3,X(P-T)^3\) would give \(Y(P)=0\) or \(Y(P)^2=3\). These require \(t^3=1,4\). Equal preimage sets now imply equal kernels: every element of either kernel translates \(H\) to itself under the other map. The two maps differ by an automorphism and a translation preserving \(H\). The translation is zero because all origin-preserving automorphisms already preserve \(H\). Hence \(B^3=C^3\), excluded in the strict chamber. This proves finite profiles for a whole star plus a fixed ratio off that star.

**Smallest pivot.** For a star at \(k\) the three twists are positive. On a real elliptic direction \(A,B,C\ge1\) wherever finite. From \(UV=ABC\), \(1+U^3+V^3=A^3+B^3+C^3\) one obtains \(U,V\ge1\). For example \((U^3-1)(V^3-1)\) is the sum of the three pairwise products and the triple product of \(A^3-1,B^3-1,C^3-1\), and \(U^3+V^3\ge2\).

The directions used for real arguments can be chosen over \(\mathbf Q\): take the closure of the eligible rational points, whose components have dense rational points, then use complete reducibility over \(\mathbf Q\) in the ambient product of rational elliptic curves. A nonconstant real elliptic map takes the identity component of the real circle onto the full connected real target. All the target models here have a single component. Thus a negative twist for the fourth mark would take negative abscissae on a real open arc, contrary to positivity of both \(t\) and its inverse. For a positive twist with abscissa \(1/t\), one has \(1/t\le A\). Any two moving positive-twist abscissae have identical distributions on Haar probability measure of the circle, since real isomorphisms to \(E\) preserve \(X\). A strict inequality at the eligible point rules out two moving projections. If \(A\) is constant, it cannot bound the unbounded moving abscissa from above. Hence \(t\) is constant.

For a positive twist with abscissa \(t\), the transverse equation places \(t\) between \(B\) and \(C\) at all real regular points, strictly at the eligible point since \(A,t\ne1\). On the positive real elliptic model \(X\) is strictly monotone from its pole to its unique nonzero real two-torsion point on a half-circle. After the same increasing continuous reparametrization of \([1,+\infty]\), the abscissae become \(\cos(2\pi(ms+c))\), where \(s\in\mathbf R/\mathbf Z\). If the middle function \(x\) varies, then \(\int(b-x)(c-x)<0\). For three moving cosines with not all absolute frequencies equal, orthogonality and Cauchy–Schwarz give a nonnegative integral: at most one pair has nonzero inner product, of absolute value at most \(1/2=\int x^2\). If one outer term is constant and the other varies, the same computation applies; two constant outer terms strictly inside \((-1,1)\) cannot bracket the full range. If all absolute frequencies agree, at a maximum of \(x\) one outer term must have the same maximum, so its phase agrees up to sign and the two functions coincide. This contradicts strictness. The fixed-ratio argument finishes all orientations.

**Other real pivots.** With abscissa \(t>1\) at the eligible point, its positive twist has \(t\ge1\) throughout the real circle. If \(A>1\) and at least one of \(B,C\) is on a positive twist, betweenness still holds. When only one is positive it bounds \(t\) from above. If \(A<1\) and exactly one of \(B,C\) is positive, the transverse product is nonnegative, so that positive abscissa is bounded above by \(t\). Identical Haar distributions exclude strict domination of two moving abscissae. A constant upper bound excludes a moving one, and a constant lower bound strictly greater than one fails at its minimum. These sign tests are included in the enumeration.

At a mixed star with other signs, the minimal valuation on each side of the cube sum can occur at different indices. For example orders \((a,b,c;d)=(0,-2,1;1)\) for \((A,B,C;t)\) give orders \((0,1,-2)\) on the first parity and \((0,-2,1)\) on the second. Both products have the same order. No equality of the three opposite orders follows. This is a local order pattern, with no assertion of a global parametrization.

**Two opposite completed outgoing stars.** Their central ratio is fixed up to finitely many possibilities by the two orientations and the fixed genus-two twist previously proved. Write \(o/e=a\), set \(e=1\), and put \(B,C=o_j/e\), \(M,N=e_i/o\) for the other four elliptic abscissae. Then \(1+a^3(M^3+N^3)=a^3+B^3+C^3\). If all four move, each \(X^3\) is \(2/5\) plus the derivative of an elliptic function on the source. Indeed \(\partial(XY)=5X^3-2\) for the invariant derivation \(\partial X=2Y\) on \(E\), and isogeny multipliers are nonzero constants. A nonzero constant cannot be the derivative of an elliptic function. This gives \(1+4a^3/5=a^3+4/5\), impossible. If one abscissa is constant, it fixes a ratio off the other completed star (use the opposite star to that containing the constant). The fixed transverse argument then excludes the direction. Two same-parity completed stars use the earlier two-row proof. [Earlier theorem](WholeSquareVandermondeCover.md)

## What the square classes force

Label the even permutations by \(c=r+i\) and the odd ones by \(c=-r+j\) modulo three. Their common physical cell has row \(r=i-j\), column \(c=-i-j\). Use nine root bits indexed by \((i,j)\) and six bits for the complementary row and column gaps. The two orientations of a mark have the same two gap bits and differ in their root bits. The root bits of \(E_{ij}\) are the other two cells on even matching \(i\). Those of \(O_{ij}\) are the other two on odd matching \(j\). This follows from the factorization of the difference of the two cubed transversal products at their shared cell. Overall signs are rational constants.

After normalizing a pivot root to one, the other eight generic cell divisors and the six generic axial coincidences test their respective parities independently. Each root vector has even weight, so dropping the pivot bit loses no information about a vanishing sum of root bits. Before the sign cover these are independent divisor tests. Adjoining \(\sqrt{\Delta/D}\) kills exactly the all-six-gap character modulo geometric squares. Equivalently, on the original field a class that becomes square on the quadratic extension is either already square or the defining class. Thus the span test is exact for generic square-class consequences on the full signed family. It also gives actual signed rational products of the input classes and \(D\) on specializations, since matching exponents cancel in explicit monomials with the same divisor bits. The eighteen marks have rank eight modulo the sign character. One basis is E00, E01, E10, E11, E20, E21, O00, O10. The kernel checks independence and generation, and the absence of a two-outgoing-star completion on all nineteen three-mark orbit representatives. Generic rank does not determine specialization at arithmetic points. [Physical factors and divisor argument](WholeSquareVandermondeCover.md) · [Executable span and placement tests](../lean/WholeSquareStrictSquareMarks.lean)

For a raw set of marks take every one of the eighteen signatures lying in the binary span of the given signatures and the six-gap character. The resulting set is denoted by \(C\). Apply these tests to \(C\).

1. Profiles are finite if \(C\) contains all four incoming arms, a perfect matching in any orientations, a four-cycle in any orientations, or two complete outgoing stars.
2. A complete outgoing star together with a doubly oriented edge off that star gives a fixed transverse ratio. Two distinct doubly oriented edges give two fixed ratios. Both tests give finite profiles.
3. For one complete star apply the real tests above to each off-star mark. At \(k\) every such mark works. At other vertices use the displayed sign conditions for an abscissa \(t>1\).
4. A doubly oriented edge and any mark on a different physical edge give finite full grids by the fixed-corner theorem. Profiles without nine rational roots need the separate tests above.

These rules classify the placements covered by these proofs. A placement at which they all fail retains an arithmetic question. Three outgoing marks at one vertex are equivalent to two at fixed \(D\). With two outgoing marks and one mark on a different source, the closure always has four marks and just one completed star. If the third points back along the completed star, this is a fixed ratio on that star, and test 4 works. If it lies on a transverse edge there is no generic upgrade to five or six elliptic coordinates. The real argument proves finiteness for the indicated positions within that class. Three distinct origins can instead close the four incoming arms, without using \(D\).

The following are exact counts for the stated tests at fixed \(D\). They count subsets of the eighteen oriented marks in the physically ordered strict chamber. A column entry counts sufficient hypotheses. No bounded coefficient menu is assumed to occur on a hypothetical grid. There are 19 and 61 orbits under independent index permutations and parity exchange before imposing native order. The position-sensitive test is run on each member of each orbit.

| Raw marks | Outgoing multiplicities | Placements | Finite profiles | Finite full grids |
|---:|:---|---:|---:|---:|
| 2 | all | 153 | 0 | 0 |
| 3 | 3 | 6 | 0 | 0 |
| 3 | 2+1 | 270 | 60 | 114 |
| 3 | 1+1+1 | 540 | 84 | 192 |
| **3** | **all** | **816** | **144** | **306** |
| 4 | 3+1 | 90 | 20 | 38 |
| 4 | 2+2 | 135 | 135 | 135 |
| 4 | 2+1+1 | 1620 | 1107 | 1509 |
| 4 | 1+1+1+1 | 1215 | 621 | 891 |
| **4** | **all** | **3060** | **1883** | **2573** |

If every raw mark is in the natural even-to-odd orientation, 24 of 84 triples and 96 of 126 quadruples pass the profile tests. For triples these are the six perfect matchings and the eighteen choices of two marks at the least even pivot and one elsewhere. For quadruples the contributions from source multiplicities 3+1, 2+2 and 2+1+1 are 6, 27 and 63. In the last case the singleton columns can be distinct, which supplies a matching after closure, or the doubled source can be the least pivot.

In the orbit tables \(Eij\) denotes even \(i\) to odd \(j\), and \(Oij\) its reverse. Index zero is used for \(k,p\); index one for \(u,q\); and index two for \(v,r\). Each orbit includes all relabellings. Its two right columns give the number of placements certified by the tests. The function `markCases` distinguishes the individual ordered placements.

<details><summary>3 raw marks, 19 orbits</summary>

| Representative | Placements | Finite profiles | Finite full grids |
|---|---:|---:|---:|
| E00 E01 E02 | 6 | 0 | 0 |
| E00 E01 E10 | 72 | 12 | 12 |
| E00 E01 E12 | 36 | 6 | 6 |
| E00 E01 O00 | 36 | 0 | 36 |
| E00 E01 O02 | 18 | 0 | 18 |
| E00 E01 O10 | 72 | 28 | 28 |
| E00 E01 O12 | 36 | 14 | 14 |
| E00 E10 E20 | 6 | 0 | 0 |
| E00 E10 E21 | 36 | 0 | 0 |
| E00 E10 O00 | 36 | 0 | 36 |
| E00 E10 O01 | 72 | 0 | 0 |
| E00 E10 O20 | 18 | 0 | 0 |
| E00 E10 O21 | 36 | 36 | 36 |
| E00 E11 E22 | 12 | 12 | 12 |
| E00 E11 O00 | 72 | 0 | 72 |
| E00 E11 O01 | 72 | 0 | 0 |
| E00 E11 O02 | 72 | 0 | 0 |
| E00 E11 O20 | 72 | 0 | 0 |
| E00 E11 O22 | 36 | 36 | 36 |

</details>

<details><summary>4 raw marks, 61 orbits</summary>

| Representative | Placements | Finite profiles | Finite full grids |
|---|---:|---:|---:|
| E00 E01 E02 E10 | 36 | 6 | 6 |
| E00 E01 E02 O00 | 18 | 0 | 18 |
| E00 E01 E02 O10 | 36 | 14 | 14 |
| E00 E01 E10 E11 | 18 | 18 | 18 |
| E00 E01 E10 E12 | 36 | 36 | 36 |
| E00 E01 E10 E20 | 36 | 6 | 6 |
| E00 E01 E10 E21 | 36 | 36 | 36 |
| E00 E01 E10 E22 | 72 | 72 | 72 |
| E00 E01 E10 O00 | 72 | 12 | 72 |
| E00 E01 E10 O01 | 72 | 12 | 72 |
| E00 E01 E10 O02 | 72 | 12 | 72 |
| E00 E01 E10 O10 | 72 | 72 | 72 |
| E00 E01 E10 O11 | 72 | 72 | 72 |
| E00 E01 E10 O12 | 72 | 72 | 72 |
| E00 E01 E10 O20 | 72 | 28 | 28 |
| E00 E01 E10 O21 | 72 | 72 | 72 |
| E00 E01 E10 O22 | 72 | 72 | 72 |
| E00 E01 E12 E22 | 18 | 3 | 3 |
| E00 E01 E12 O00 | 72 | 12 | 72 |
| E00 E01 E12 O02 | 36 | 6 | 36 |
| E00 E01 E12 O10 | 72 | 72 | 72 |
| E00 E01 E12 O12 | 36 | 36 | 36 |
| E00 E01 E12 O20 | 72 | 72 | 72 |
| E00 E01 E12 O22 | 36 | 14 | 14 |
| E00 E01 O00 O01 | 18 | 18 | 18 |
| E00 E01 O00 O02 | 36 | 36 | 36 |
| E00 E01 O00 O10 | 36 | 36 | 36 |
| E00 E01 O00 O11 | 72 | 28 | 72 |
| E00 E01 O00 O12 | 72 | 28 | 72 |
| E00 E01 O02 O10 | 72 | 28 | 72 |
| E00 E01 O02 O12 | 36 | 36 | 36 |
| E00 E01 O10 O11 | 36 | 36 | 36 |
| E00 E01 O10 O12 | 72 | 72 | 72 |
| E00 E01 O10 O21 | 36 | 36 | 36 |
| E00 E01 O10 O22 | 72 | 72 | 72 |
| E00 E01 O12 O22 | 9 | 9 | 9 |
| E00 E10 E20 O00 | 18 | 0 | 18 |
| E00 E10 E20 O01 | 36 | 36 | 36 |
| E00 E10 E21 O00 | 72 | 0 | 72 |
| E00 E10 E21 O01 | 72 | 0 | 0 |
| E00 E10 E21 O02 | 72 | 72 | 72 |
| E00 E10 E21 O20 | 36 | 0 | 0 |
| E00 E10 E21 O21 | 36 | 36 | 36 |
| E00 E10 E21 O22 | 36 | 36 | 36 |
| E00 E10 O00 O01 | 36 | 0 | 36 |
| E00 E10 O00 O11 | 72 | 0 | 72 |
| E00 E10 O00 O21 | 72 | 72 | 72 |
| E00 E10 O01 O02 | 36 | 36 | 36 |
| E00 E10 O01 O12 | 36 | 0 | 0 |
| E00 E10 O01 O20 | 72 | 0 | 0 |
| E00 E10 O01 O22 | 72 | 72 | 72 |
| E00 E10 O21 O22 | 9 | 9 | 9 |
| E00 E11 E22 O00 | 36 | 36 | 36 |
| E00 E11 E22 O01 | 72 | 72 | 72 |
| E00 E11 O00 O11 | 18 | 18 | 18 |
| E00 E11 O00 O12 | 72 | 0 | 72 |
| E00 E11 O00 O22 | 36 | 36 | 36 |
| E00 E11 O01 O10 | 18 | 18 | 18 |
| E00 E11 O01 O12 | 72 | 0 | 0 |
| E00 E11 O01 O22 | 72 | 72 | 72 |
| E00 E11 O02 O21 | 36 | 0 | 0 |

</details>

## Two marks and the height still needed

For two raw marks the span test produces only the original two classes, except for two outgoing marks at a common vertex, where it completes just that star. A whole star projects dominantly onto the product of its three elliptic factors: for general \(A,B,C\) the missing two scores have known product and known sum of cubes, hence exist over the algebraic closure. Their two cubes solve a quadratic, and compatible cube roots can be chosen. Two distinct physical edges also have a dominant two-coordinate image. When their edges meet this follows from a star projection, allowing reciprocals. For disjoint edges take normalized \(e_1=1,o_1=a,e_2=b o_2,e_3=(a/b)o_3\); the remaining cube sum is \((b^3-1)o_2^3+((a/b)^3-1)o_3^3=a^3-1\). Adjoining the fixed-class square root is finite and dominant over the algebraic closure. These product images alone yield no proper Mordell–Lang locus. For two opposite orientations of one edge there is a fixed ratio, but only one. At fixed physical corner with nonzero fixed gaps \(h,v\), exterior row and column starts \(s,t\), and fixed starting cube \(b\), the sign condition still contains the moving factors \((s-b)(s-b-v)(t-b)(t-b-h)\), times \(hv\). The ninth-root condition remains. None of these geometric observations disproves finiteness of the rational lifts.

For two incoming arms at the same vertex the residual family is explicit. In the incoming chart put \(X=x^3,Y=y^3,Z=z^3,W=w^3\), using the even triple first. Then
\[
 I(Z-1)=(X-1)(Y-1)(X-Z)(Y-Z).
\]
Set \(a=X-1,\ b=Y-1=d_y v^2,\ \lambda=b/a,\ s=(Z-1)/a\). For \(I=DJ^2\) this gives
\[
 (D/d_y)\big(sJ/(av)\big)^2=s(s-1)(s-\lambda),\qquad
 z^3=1+as,\qquad w^3=1+b/s.
\]
The Legendre equation and both rational cube conditions recover the signed score profile on this open. The two fixed elliptic marks prescribe the square class of \(\lambda\). Its value varies dominantly as \(x,y\) vary on their fixed elliptic product: the other two cube conditions and the sign introduce finite extensions of the rational \(s\)-line over the generic pair. The Legendre invariant \(256(1-\lambda+\lambda^2)^3/(\lambda^2(1-\lambda)^2)\) therefore varies. Fixing the two classes and \(D\) leaves a nonisotrivial elliptic family even on the score image. [Invariant and Legendre equation](../lean/WholeSquareStrictSquareMarks.lean)

There is a height target independent of \(D\). On an eligible grid let \(W\) be the minimum of the largest absolute squarefree representative among three raw labels, over the incoming triples, oriented matchings, and raw triples consisting of both orientations of one edge and any mark on another edge. Every grid admits all the indicated placements. If \(N\) is the largest primitive score then \(W\le N^4\), since \(s(t^3-s^3)\) represents \([f(s/t)]\). Conversely a bound for \(W\) gives finite menus at finitely many placements and, by the three results, finitely many primitive full grids, hence bounded heights of all nine roots. Finiteness of such grids is therefore equivalent to an absolute bound on \(W\). For profiles without a full lift, the incoming triples give the analogous unconditional criterion. At bounded \(D\) one can minimize over every placement counted in the appropriate column of the table. These implications are ineffective. The known inequalities \(27N^3<4I\) and \(N<3B_*^8\) still supply no upper bound for \(W\) independent of the grid. [Intrinsic heights](WholeSquareScoreDoubleBranch.md) · [Earlier four-mark target](WholeSquareVandermondeCover.md)

In fact two arbitrary fresh primes obstruct **all eighteen** oriented marks simultaneously in the local lifting tests, even with both separate normalized axis classes fixed. Choose distinct primes \(l,m>3\) away from \(D\), set \(\alpha=l/(l+m),\ \beta=1/3\), and use \(U=\alpha(1-\alpha)h^2,\ V=D\beta(1-\beta)j^2\) in the earlier signed chart \(1+U r_i+V c_j\). Give \(h,j\) valuation one at both primes. Choose the two scales off the finitely many algebraic collision loci. The leading mixed coefficients in the two possible score ties are proportional to \(\alpha-\beta\) and \(1-\alpha-\beta\), respectively, both nonzero for the chosen primes. The products on the two axes have square classes 1 and \(D\), respectively. At \(l\) the three gaps on the first axis have orders \((4,3,3)\); at \(m\) they are \((3,4,3)\), in the order \(U\alpha,U(1-\alpha),U\). Every gap on the other axis has order two. All nine cube values are near 1 at each prime, so each has a local unit cube root. For every omitted physical row one of the two totals with its complementary column gap is odd. Root factors are units in either orientation, hence every marked class ramifies at one of the two fresh primes. The parameters also give positive real roots. This constructs simultaneous local lifts of one rational additive cube-value table. The existence of nine rational cube roots remains the global arithmetic requirement.

The Lean module checks the normalized score equations, twist completion, subgroup counting inequalities, local orders, several individual generic closures, the algebraic inputs to the real and complex arguments, and the reductions to profile and grid finiteness. The full placement totals are evaluated by Lean and independently enumerated with integer bit operations. Mordell–Lang, the analytic arguments on elliptic translates, the geometric ramification calculations, and Faltings are written proofs. In `incoming_three_profiles` the hypothesis `geometry` is the finite coset cover and its cross-equality alternative proved above. An unconditional bound for \(D\) or \(W\), an effective height cutoff, and finiteness with arbitrary two marks remain open. [Lean module](../lean/WholeSquareStrictSquareMarks.lean) · [Toolchain, source hash and axiom audit](../evidence/WholeSquareStrictSquareMarks.kernel.log)
