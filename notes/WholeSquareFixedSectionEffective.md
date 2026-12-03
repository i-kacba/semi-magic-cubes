# Effective bounds for a fixed rectangle and bounded ninth section

Fix the primitive corner shape \((a,b,c,d)\) and use the inversion chart
\[
 \begin{pmatrix}
 sa&sb&U\\
 sc&sd&V\\
 X&Y&e
 \end{pmatrix},
 \qquad 0<a<\min(b,c),\quad d>\max(b,c).
\]
Here \(s\) is the common corner scale, and all symbols in the array are positive integer roots. Put \(\Delta_b=b^3-a^3,\ \Delta_c=c^3-a^3\). Use the two primitive triples
\[
 (X',Y',H)=(X,Y,s)/h,\qquad
 (U',V',J)=(U,V,s)/j.
\]
The assumed bounded-section reduction supplies \(1\le N\le B\) and
\[
 X'^3J^3+U'^3H^3-a^3H^3J^3=N^3,\qquad es=hjN .
\tag{1}
\]
The finite-menu and integral-points theorem are separate inputs. This note takes the shape and the bound on \(N\) as supplied. [Inversion and section budget](../lean/WholeSquareProjectiveTransversalBudget.lean) · [Integral section on the abelian surface](WholeSquareCanonicalAbelianIntegral.md)

## The primitive scale and the effective nonminimum branch

Primitivity makes \(\gcd(h,j)=1\). Any prime common to \(h,j\) divides \(s\) and all four exterior roots. It then divides \(e^3=X^3+U^3-(sa)^3\), hence \(e\), contradicting primitiveness. As \(s=hH=jJ\), there is a positive integer \(k\) with
\[
 s=hjk,\qquad H=jk,\qquad J=hk,\qquad
 k=\gcd(H,J),\qquad N=ek .
\tag{2}
\]
Thus \(s=\operatorname{lcm}(H,J)\), \(k\mid N\), and \(e=N/k\le B\). Both pairs have denominators in lowest terms with exactly the displayed \(H,J\). For example a prime dividing \(X',H\) would also divide \(Y'\) by the first pair equation, against primitivity of that triple.

If the omitted row or column comes after the corresponding first corner index in the sorted grid, then \(X>sa\) or \(U>sa\). For \(X>sa\), the integral cube-gap inequality gives
\[
 s^2\le X^2<X^3-(sa)^3<e^3\le N^3 .
\]
The other case interchanges \(X\) and \(U\). Let \(M=\max(s,e)\). Then \(M^2\le N^3\), and the other two corner relations give
\[
 Y^3+U^3=e^3+(sb)^3,\qquad V^3+X^3=e^3+(sc)^3.
\]
They imply \(X\le Y<(d+1)M\) and \(U\le V<(d+1)M\). Including the corners and \(e\), this gives \(Z<(d+1)B^{3/2}\). The Lean integer box is \(Z<(d+1)B^2\), with the corner scale at most \(B^2\). If both omitted indices come after the first corner indices, \(e>sa\) already gives the stronger \(M\le B\).

For each nonidentity transversal except the transposition \((1\ 2)\) in zero-based sorted indices, one can choose an inversion of this kind. The transposition \((1\ 2)\) only has the inversion with retained rows and columns \(1,2\), making its complement the original minimum \(x_{00}\). The order and all six permutations are checked in Lean. Thus once a shape is effectively supplied, the four other nonidentity choices have a searchable box, including mixed orientations in which the complement is neither the maximum nor the minimum. [Primitivity, permutation check and bounds](../lean/WholeSquareFixedSectionEffective.lean)

There is an exact simplification of the common transversal gcd at a fixed \(N\). The six products, divided by \(s h j\), are
\[
 adN,\ bcN,\ dX'U',\ cY'U',\ bX'V',\ aY'V'.
\]
For the inverted transversal the primitive score is \(bcN\) divided by the gcd of these six integers. Once \(N\) is specified, the score restriction is a finite congruence test on the side numerators modulo \(N\gcd(ad,bc)\). This follows by reducing the last four entries modulo that gcd of the first two. Thus the bounded score adds a finite residue filter on a fixed section. [Complementary factors in Lean](../lean/WholeSquareFixedSectionEffective.lean)

## What fixing \(N\) does to the geometry

Set
\[
 (P,Q,U_*,V_*,R)=(X'J,Y'J,U'H,V'H,HJ).
\]
Every such grid yields an integral point of the affine surface
\[
 Q^3-P^3=\Delta_b R^3,\qquad
 V_*^3-U_*^3=\Delta_c R^3,\qquad
 P^3+U_*^3-a^3R^3=N^3 .
\tag{3}
\]
To distinguish the normalized points inside this surface, the two triple gcds are exactly
\[
 J=\gcd(P,Q,R),\qquad H=\gcd(U_*,V_*,R),\qquad HJ=R .
\tag{4}
\]
Conversely, an integral point of (3) satisfying (4) and the original positivity and distinctness conditions gives the indicated primitive triples. Put \(k=\gcd(H,J)\). The four displayed numerators in (3) and \(R\) are divisible by \(k\), so \(k\mid N\). Scaling the primitive pairs by \(s/H,s/J\), where \(s=R/k\), gives the original root chart with \(e=N/k\). If a prime divided every root, the primitive corner shape would make it divide \(s\). One of \(H,J\) attains its full exponent in \(s\), and the corresponding two reduced numerators are units there. Thus the recovered grid is primitive. The root-order and transversal-score checks can be applied directly to this recovered grid.

Homogenize (3) in \(\mathbf P^5\) by replacing \(N^3\) with \(W^3\) and use the slice \(W=N\) for integral coordinates. The chart \(R=1\) is the connected four-radical cover of the \((t,W)\)-plane with radicands
\[
 t,\quad t+\Delta_b,\quad a^3+W^3-t,\quad c^3+W^3-t .
\]
They have private simple zeros, giving independent Kummer classes over an algebraic closure. The chart is two-dimensional. The equations at \(R=0\) have dimension one, so they add no surface component. In particular specifying \(N\) gives the affine chart of a surface. A finite list of curves would require a further restriction on the integral points, beyond these equations.

The boundary \(W=0\) has **one geometrically irreducible component**. In the chart \(R=1\) it is the cover in the variable \(t=P^3\) with four radicands
\[
 t,\quad t+\Delta_b,\quad a^3-t,\quad c^3-t .
\]
The finite branch points \(0,-\Delta_b,a^3,c^3\) are distinct. At each one, the corresponding simple zero gives index three, and at infinity the common simple poles give index three as well. The degree is \(3^4=81\), so Riemann–Hurwitz gives \(2g-2=-162+5\cdot54=108\), or \(g=55\). In the projective model \(R=W=0\) forces \(P\ne0\). Setting \(P=1\) gives \(Q^3=1\), \(U_*^3=V_*^3=-1\), precisely 27 points, smooth by the three independent derivatives in \(Q,U_*,V_*\). There is no extra boundary component here. The same irreducible curve describes the divisor \(F=0\) on the abelian surface up to normalization. In the original product chart a side denominator can vanish on the divisor only if the other denominator also vanishes, at the nine pairs of poles. [Clearing and boundary radicands in Lean](../lean/WholeSquareFixedSectionEffective.lean)

The direct Runge criterion needs more than one component even for the archimedean place alone. Requiring \(W=N\) and keeping the full section integral is adequate for the affine model (3). Removing \(R=0\) as a second boundary would additionally require \(R\) to be an \(S\)-unit. Equation (2) bounds the common denominator factor only. [Levin, curve criterion Theorem 2 and higher-dimensional criterion Theorem 4](https://arxiv.org/html/0805.1345#S2)

Finite étale isogeny covers of the ambient abelian surface also keep the boundary geometrically irreducible. Over \(\mathbb C\), consider the two degree-nine Galois covers of the \(t\)-line, from the first and second elliptic factors. Their respective finite branch pairs are \(\{0,-\Delta_b\}\) and \(\{a^3,c^3\}\), with infinity shared. Every loop on the first compact elliptic curve can be represented by a lift of a word in meridians about its two finite branch values. Indeed, first remove its branch preimages and project the loop to the three-punctured projective line, whose fundamental group is generated by those two meridians. Choose representatives avoiding the other two branch values. Such a word lifts to a closed loop on the common four-radical cover, since it lifts closed on the first cover and both its generators have trivial monodromy on the second. Its image in the second compact elliptic curve is null-homotopic, since each meridian is over an unramified value on that factor and its small lift bounds a disk after filling the puncture. Interchanging the factors now gives surjectivity of the fundamental group of the normalized boundary onto that of the product. Pulling back a connected finite étale cover along this map remains connected. In particular multiplication covers of the ambient product do not split the normalized pole divisor. This is specific to those étale covers of the product. [Covering Runge hypotheses, Levin §3](https://arxiv.org/html/0805.1345#S3)

## The minimum cell and the arithmetic still needed

For \(e\) minimum the two side values satisfy \(0<X/s,U/s<a\). With \(x=(X/s)^3\), the other normalized cube equals \(a^3+N^3/(HJ)^3-x\). Fix any \(0<x<a^3\). As \(HJ\to\infty\), both normalized cubes stay strictly between the minimum cube and \(a^3\). The remaining side values have the fixed cube increments. Avoiding finitely many crossing equalities gives real ordered distinct arrays approaching the smooth boundary. Hence the real minimum condition permits proximity to \(W=0\) while the two side pairs stay in bounded affine regions.

At a good rational prime \(p\nmid 3acN\) the section and the primitive triples allow arbitrary depth in one denominator with the other a unit. Set \(H=p^m\) and \(J=1\) locally, and take \(U'\equiv a\bmod p\) with \(U'\ne a\). Then \(U'^3+\Delta_c\equiv c^3\bmod p\) has a unit cube root \(V'\) by Hensel. The required cubes for \(X'\) and \(Y'\) are
\[
 N^3+(a^3-U'^3)H^3,\qquad N^3+(b^3-U'^3)H^3,
\]
both congruent to \(N^3\bmod p\), again unit cubes locally. The first triple is primitive at \(p\), and the second has unit denominator. The choices transpose for the other denominator. The same argument works at distinct good primes with the opposite denominator held at any prescribed unit at each prime, after dividing the local variables by that unit. Thus the local section equations permit new primes in either denominator, even after fixing all coefficients and \(N\). They give no lifts over \(\mathbb Q\).

An effective bound on **the smaller of the two intrinsic denominators** is necessary and sufficient for an effective enumeration of this fixed-shape, bounded-\(N\) slice. For sufficiency, enumerate the orientation for which \(H\) is bounded. The positive integer difference equation gives \(Y'^2\le\Delta_b H^3\) and \(X'<Y'\), so there are finitely many explicit triples to try. For each, the remaining unknowns contain the binary cubic equation
\[
 H^3 U'^3+(X'^3-a^3H^3)J^3=N^3 .
\tag{5}
\]
Distinctness gives \(X'/H\ne a\), and the difference \(a^3-(X'/H)^3\) is a noncube by Fermat at exponent three. The binary form in (5) is irreducible over \(\mathbb Q\), so effective Thue theory enumerates its integral solutions. Recover \(V'\) by cubing and testing the second pair equation. Use (2) to recover the scale, the four original roots, and \(e\). An effective enumeration conversely bounds both intrinsic denominators. A computable fixed prime support for at least one denominator would also suffice: on that elliptic factor all three Eisenstein linear factors of \(Y'^3-X'^3=\Delta_b H^3\) would be \(S\)-units. Their linear dependence gives an effective two-variable unit equation after division by one factor, or one can use effective \(S\)-integral points for that elliptic curve. [Binary Thue bounds, Bugeaud–Győry](https://doi.org/10.4064/aa-74-3-273-292) · [Effective unit and superelliptic inputs in the earlier denominator treatment](WholeSquareTwoShiftEffectivity.md)

If one primitive triple is supplied, even the full remaining pair lies on an explicit projective curve obtained by homogenizing (5) and the pair-difference equation. In the chart \(J=1\), with \(w\) the homogenizing coordinate, it is the two-radical cover
\[
 U'^3=(N^3/H^3)w^3+a^3-(X'/H)^3,\qquad
 V'^3=(N^3/H^3)w^3+c^3-(X'/H)^3 .
\]
The constants are nonzero and distinct for an eligible grid. There are exactly nine geometric points removed by \(w=0\), since both cubics have nonzero constant values there and \(J\ne0\). Both radicands have three simple and disjoint zeros in the \(w\)-line, and their poles at infinity have order three. The resulting smooth projective curve has genus ten by Riemann–Hurwitz. Over \(\mathbb Q(\zeta_3)\) the nine removed points may form one orbit when the two constant cube classes are independent. Equation (5) avoids relying on the number of rational Runge components. This gives a finite effective curve calculation once at least one primitive triple belongs to an effective menu. Fixing \(N,a,b,c,d\) alone leaves both triples variable in the minimum branch.

The arithmetic and finite permutation checks are in Lean. All fourteen audited declarations passed in the original environment with the pinned Lean 4.33.1, Formal Conjectures and mathlib, using only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The Kummer, fundamental-group, Runge, Hensel and effective Thue arguments are written inputs. [Lean](../lean/WholeSquareFixedSectionEffective.lean) · [SHA-256 and kernel output](../evidence/WholeSquareFixedSectionEffective.kernel.log)
