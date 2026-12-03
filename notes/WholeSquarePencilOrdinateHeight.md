# Heights and pole constraints for the six pencil ordinates

The six ordinates recover the primitive square and impose a square-divisibility bound on the common fractional part that the ordinate differences cannot see. For a fixed normalized twist, the six-ordinate locus through physical rational points has Mordell–Lang components of dimension at most one. For each fixed negative normalized twist the cubic ratios eliminate the remaining elliptic components up to finitely many primitive grids. This is qualitative. The positive twists and an unconditional upper bound on the moving twist, the denominator support, or \(S\) remain open.

## Normalization and comparison with the Heron models

Use the separated additive order \(g_{ij}^3=P_i-Q_j>0\). Write \(S=\sum P_i-\sum Q_j\), \(E_k=e_k(P)-e_k(Q)\), and \(\delta=E_2^2-4SE_3\). The raw line-product pencil has \(v^2=4S u^3+\delta\). On the short integral model use
\[
       X=4S u,\qquad Y=4S v,\qquad Y^2=X^3+B,\qquad B=16S^2\delta.
\]
We have \(Z^3<S\le3Z^3\), since a complete transversal in the additive order can be chosen to contain the largest root and its cubes sum to \(S\).

For comparison with the original order, use a rectangle with value entries \(a=P_0-Q_0,\ b'=P_1-Q_2,\ c=P_1-Q_1,\ d'=P_2-Q_0\). Its Heron reading has \(t=S(a+b'+c+d')-S^2-ad'-b'c\). Expanding gives
\[
             \delta=t^2-4ab'cd'=-J.
\]
Thus the pencil and the nine Heron marks share the invariant \(\delta=-J\), including nonsingularity by the earlier \(J=0\) exclusion. Their short models have coefficients \(16S^2\delta\) and \(16\delta\), respectively. The factor \(S^2\) must be retained when taking the sixth-power-free part. Multiplying all roots by \(a\) multiplies \(P_i-Q_j\) and \(S\) by \(a^3\), \(\delta\) by \(a^{12}\), and \(B\) by \(a^{18}\). Hence it does not change the normalized twist. [Pencil–Heron identity](../lean/WholeSquarePencilOrdinateHeight.lean) · [Earlier Heron invariant and sign scope](WholeSquareUnitaryMordellLedger.md)

Write \(B=b d^6\) with \(b\ne0\) signed and sixth-power-free, \(d>0\). Normalize by \(x=X/d^2,\ y=Y/d^3\), and call the three \(P\)-ordinates \(Y_i\) and the three \(Q\)-ordinates \(T_j\) on \(E_b:y^2=x^3+b\). Then
\[
       Y_i-T_j=\frac{8S^2}{d^3}g_{ij}^3,\qquad
       \Lambda=\sum Y_i-\sum T_j=(2S/d)^3 .
\]
The marks all have \(x>0\), all six ordinates are distinct, and every \(Y_i>T_j\). For the six normalized marks there is the exact moving polynomial relation
\[
    \prod_j(t-T_j)-\prod_i(t-Y_i)=\Lambda(t^2-b). \tag{1}
\]
Indeed, at \(t=Y_i\) the product of the three differences is \((2S/d)^3 x_i^3=\Lambda(Y_i^2-b)\), using the raw abscissa \(4S\) times the row-product root. These two polynomials have degree at most two and agree at the three distinct \(Y_i\). In particular
\[
 e_2(Y)=e_2(T),\qquad e_3(Y)+b\sum Y_i=e_3(T)+b\sum T_j. \tag{2}
\]
The proof of (1) does not assume integral normalized marks.

## Exact denominator and height budgets

Put \(g_0=\gcd(d^3,8S^2)\), \(D=d^3/g_0\), and \(A=8S^2/g_0\). For primitive roots the joint denominator of the nine differences is exactly \(D\) and the primitive integer coordinate vector for their simultaneous height is
\[
           (D,(A g_{ij}^3)_{i,j}).
\]
Here \(\gcd(A,D)=1\) and \(\gcd(g_{ij})=1\). This gives
\[
    h(1,(Y_i-T_j)_{ij})=\log\max(D, A Z^3)\ \ge\ 3\log Z. \tag{3}
\]
The ordinates also recover the primitive grid uniquely. Two grids giving the same profile have proportional vectors of root cubes, hence proportional positive rational root vectors. Primitivity forces the factor to be one. [Primitive-profile injection](../lean/WholeSquarePencilOrdinateHeight.lean)

Let \(D_y\) be the joint denominator of all six ordinates. Fix an ordinate \(T_0\), put \(z=D T_0\), and write the six cleared ordinates as \(z+a_i,z+c_j\) with integer \(a_i,c_j\). Then \(D_y=D\operatorname{den}(z)\), because the cross differences also generate all differences within each side. The coefficient \(b\) in (2) becomes \(bD^2\) after clearing. Put \(\Lambda_D=D\Lambda=A S\). Expanding the quadratic relation gives \(e_2(a)-e_2(c)=-2z\Lambda_D\). Inserting this into the cubic relation gives
\[
          (z^2-bD^2)\Lambda_D=e_3(a)-e_3(c)\in\mathbb Z.
\]
A reduced rational numerator is coprime to its denominator, so
\[
                   (D_y/D)^2\ \mid\ A S . \tag{4}
\]
In particular outside primes dividing \(2S\) the normalized ordinate denominator has exactly the same depth as the difference denominator. The denominators of \(x,y\) at any bad denominator prime have exponents \(2e,3e\), by the negative valuation in \(y^2=x^3+b\). Thus \(D_y\) is a perfect cube. Formula (4) includes nonunit marks and distinguishes the common denominator from that sampled by pairwise differences. It permits moving primes in \(D\) and in \(S\). [Translated-coefficient and denominator certificate](../lean/WholeSquarePencilOrdinateHeight.lean)

Write \(\widehat h\) for the Néron–Tate height normalized by \(2\widehat h(P)=\lim 4^{-n}h(x(2^nP))\). Uniformly in signed \(b\ne0\),
\[
                 h(y(P))=3\widehat h(P)+O(1+\log|b|).
\]
For example, the duplication map on \(x\) uses the coprime binary quartics \(X^4-8bXZ^3\) and \(4Z(X^3+bZ^3)\), with resultant of absolute value \(4^4 3^6|b|^4\). The homogeneous Bézout identities bound the height defect of this degree-four map by \(O(1+\log|b|)\). This follows by clearing the resultant in the identity for \(X^7\) and \(Z^7\), with coefficients bounded by the Sylvester minors, and using the resultant to bound the common divisor of the two evaluations. Telescoping the duplication estimate proves the \(x\) comparison. Finally \(2h(y)=h(x^3+b)=3h(x)+O(\log(1+|b|))\) by translation by the integer \(b\). The comparison also covers torsion. [Heights and duplication](https://doi.org/10.1007/978-0-387-09494-6)

Locally, \(h(1,(Y_i-T_j))\) is bounded by the sum of the six individual ordinate heights, with \(\log 2\) only at the real place. Consequently (3) gives
\[
          \log Z\le \sum_{M\ {\rm marked}}\widehat h(M)+O(1+\log|b|).
\]
Conversely all six raw ordinates are \(O(Z^9)\), and \(d^3\le\sqrt{|16S^2\delta|}=O(Z^9)\). These inequalities follow by fixing \(Q_{\max}=0\), where all \(|P_i|,|Q_j|\le Z^3\), and bounding the polynomial coefficients in their displayed degrees. Thus \(h(y(M))\le9\log Z+O(1)\). On fixed \(b\), a uniform canonical-height cap is equivalent to a height cap on the primitive grids. It is an effective reduction if a cap is given. Alternatively, a finite menu of \(b\)'s and a fixed finite prime support for \(D_y\) give effective finiteness by the effective \(S\)-integral hyperelliptic theorem, with \(y=0\) handled directly. By (4) fixed support of \(D\) together with \(2S\) suffices. The exact fixed-\(J\) result uses integral four-root marks on a different model and does not give such a support bound for this pencil. [Bérczes–Evertse–Győry, hyperelliptic Theorem 2.2](https://arxiv.org/html/1301.7168#S2) · [Moving denominators on the earlier twist](WholeSquareUnitaryScale.md)

## A fixed twist has only zero- and one-dimensional Mordell–Lang components in the physical chamber

Let \(V_b\) be the closure in \(E_b^6\) of the affine two-equation locus (2). Mordell–Lang gives finitely many translates of abelian subvarieties covering \(V_b(\mathbb Q)\). For the Zariski closure of rational points one can choose rational translates and abelian subvarieties defined over \(\mathbb Q\): the irreducible components with dense rational points are Galois invariant and contain rational points. For a component that contains a physical point, use that point as origin of the translate. An abelian subvariety of \(E_b^6\) is isogenous over \(\mathbb Q\) to \(E_b^r\) by complete reducibility, and \(\operatorname{End}_{\mathbb Q}(E_b)=\mathbb Z\). Thus its six coordinate points pull back to affine homomorphisms
\[
                 M_i(s)=[n_i]\cdot s+A_i,\qquad
                 n_i\in\mathbb Z^r,\quad A_i\in E_b(\mathbb Q).
\]
The nonzero linear forms span all \(r\) directions. No two ordinate functions coincide because their values at the physical point are distinct. [Faltings, Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7) · [Rational endomorphisms and complete reducibility](https://www.jmilne.org/math/CourseNotes/AV.pdf)

Consider a component of the poles of an ordinate. It is a translate of the connected kernel of a primitive integral direction \(E_b^r\to E_b\). For all ordinate functions having that component as a pole, the normal pole order is three. If their signed multipliers in the common direction are \(n,n'\), their leading coefficients in an invariant local parameter are proportional to \(1/n^3,1/{n'}^3\). Equal multipliers and a shared pole would give identical functions. Thus the difference of any two functions that share this pole still has pole order three. The same holds for the difference between a polar and a finite function.

For two functions finite at a pole component, one can test equality order along an integral one-dimensional transverse direction, chosen with distinct speeds for distinct linear maps and nonzero speed for each moving map. At a shared finite ordinate with \(x\ne0\), the two abscissae differ by at most a cube-root-of-unity factor. In an additive local elliptic parameter, \(dy/ds=3x^2\). The speeds are integers, so equal derivatives at a common ordinate with \(x\ne0\) force equal speeds and equal abscissae, hence identical maps. This also covers a constant/moving pair. At a common flex \((0,y_0)\), \(y=y_0+4b s^3+O(s^6)\) before applying the speed, so a finite difference there has order three. In particular a finite difference is of order at most one at \(x\ne0\), and has order at most three at \(x=0\). Constants at a physical point have \(x>0\). These order comparisons also hold at a general point of any pole component, using a transverse curve there.

Let \(r_P,r_Q\) count the polar functions from the two lists at a pole. Equation (1) evaluated at a polar mark implies that \(\Lambda\) has pole order three. If \(r_Q=3\), evaluating (1) at a finite \(P\)-mark would give order \(-9\) on the product side and at least \(-3\) on the other side. Thus \(r_P=3\). If \(r_Q=2\), at a finite \(P\)-mark the product has order \(-6+\operatorname{ord}(Y_i-T_j)\) for the third, finite \(Q\)-mark. When \(x_i\ne0\) the finite difference has order at most one, too small to balance \(-3\). When \(x_i=0\), the product still has order at most \(-3\) while the other side has order at least zero. Thus \(r_Q=2\) again forces \(r_P=3\), now contradicting the preceding implication by symmetry. Interchanging the two lists leaves just the patterns \((1,0),(0,1),(1,1),(3,3)\).

Assume \(r\ge2\). A \((3,3)\) component would make all six maps parallel, which is impossible. At a unilateral pole \((1,0)\), both other \(P\)-maps must take flex values \(x=0\) on the pole component, by (1). Thus all three \(P\)-maps are nonconstant and parallel. The analogous statement holds for \(Q\). There are now two possibilities.

**All poles paired.** Within each direction, the pole fibers are disjoint on each side and their unions coincide. In the elliptic quotient they are cosets of \(E_b[n]\). A coset of largest degree \(n^2\) can be covered by at most three opposite cosets. Unless one equals it, each intersection has cardinal at most \(n^2/4\), since its size is \(\gcd(|n|,|m|)^2\) and a proper divisor of \(n\) is at most \(n/2\). Therefore one opposite coset equals it. Repeating matches all moving functions, which have equal translation data up to simultaneous sign. The matching ordinate has to be the negative, because positive matches would give equal ordinates at the physical point. If there are two moving marks per side, the two constants must also be negatives by the first relation of (2). The sum of the two moving ordinates is nonconstant because there are two independent directions. There cannot be just one moving mark per side when \(r\ge2\).

With all six functions paired by negatives, the second relation of (2) gives \(e_3(Y)+b\sum Y=0\). At a pole of \(Y_1\) it gives \(Y_2Y_3=-b\) on that component. Choose \(Y_1\) so at least one of the other directions is nonparallel. Its restricted ordinate is then a nonconstant elliptic quotient function, with triple poles and simple zeros. The zeros are simple because \(y=0\) implies \(x^3=-b\ne0\) and \(dy/ds=3x^2\ne0\). A product of it and either a constant or another such function cannot be a nonzero constant on the component. This is a contradiction.

**A unilateral pole.** Its side is wholly parallel as above. Since \(r\ge2\), the other side has a direction not parallel to it, giving a unilateral pole in that direction and forcing that side to be wholly parallel too. The two directions are independent, so each side's \(e_2\) is the same constant \(C\) by (2). Each moving mark has real poles because \(E_b(\mathbb R)\) is connected and multiplication by a nonzero integer is surjective there. At a real unilateral pole the other two marks on the same side are real flexes, which is impossible for \(b<0\).

For \(b>0\), evaluate \(C\) at a real pole of any one ordinate on a side, with signed multiplier \(n_i\). The finite parts of the other two ordinates must have opposite signs or \(C\) would have a pole. The expansion at a flex is \(y=y_0+4b s^3+O(s^6)\), and at identity \(y=-s^{-3}+O(s^3)\), for \(ds=dx/(2y)\). Hence
\[
    C=-b-4b\frac{\sum_{j\ne i} n_j^3}{n_i^3}
    \quad\text{for all three }i.
\]
Summing after multiplying by \(n_i^3\) gives \(C=-9b\) if their sum is nonzero and \(C=3b\) otherwise. But on a physical square the \(P\)-products increase with \(P\), and the \(Q\)-products decrease with \(Q\). Their middle ordinates therefore satisfy \(Y_1>0>T_1\) in indices \(0,1,2\). As every \(Y_i>T_j\), at least one side has all three ordinates of the same strict sign. All their magnitudes exceed \(\sqrt b\), since their abscissae are positive. That side has \(e_2>3b\), a contradiction. [Lean sign and pole-coefficient arithmetic](../lean/WholeSquarePencilOrdinateHeight.lean)

This proves the dimension-one reduction for fixed \(b\) with either sign, using only the two symmetric identities and the physical order. It does not impose finite denominators or require a Mordell–Weil rank assumption.

## Remaining elliptic components

On a one-dimensional component, all nine ratios \((Y_i-T_j)/(Y_k-T_\ell)\) are rational cubes at exact grids. A zero of such a ratio of order prime to three ramifies the cyclic cubic cover of the elliptic component. Riemann–Hurwitz and Faltings give finiteness for that component. One sufficient geometric test is an ordinary crossing \(Y_i=T_j\) with nonzero abscissa at which some other cross difference is nonzero. The derivative comparison above makes that zero simple. The test can be checked after pullback by an isogeny from \(E_b\), which is unramified. [Curve finiteness, Faltings](https://doi.org/10.1007/BF01388432) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

A necessary condition for an infinite family on an elliptic component is therefore that every ordinary cross-ordinate zero is shared by all nine differences. It already rules out every component with a constant mark. With two constant marks, a moving mark on the opposite side takes the ordinate of one of them at ordinary points by surjectivity. If both constants are on that opposite side its difference with the second constant remains nonzero there. If there is a constant on each side the constant cross difference is itself nonzero. Either way a ratio ramifies.

If there is just one constant mark \(M_0\), suppose it lies on the \(P\) side. Each opposite mark of multiplier \(m_j\ne0\) attains its ordinate at exactly \(3m_j^2\) ordinary points on the parameter elliptic curve over \(\overline{\mathbb Q}\). This is the preimage of the three distinct CM translates \(\mathcal U=\{M_0,\zeta M_0,\zeta^2 M_0\}\), where \(\zeta(x,y)=(\zeta_3x,y)\). If all these zero sets coincide, then \(|m_j|\) have the same value. Two of their signed multipliers agree. Their translations are distinct rational points, so equality of their preimages implies that a nonzero rational translation preserves \(\mathcal U\). It would send the rational point \(M_0\) to another rational point in that set, impossible since \(x(M_0)>0\) and its two nontrivial CM translates are nonrational. Hence some cubic ratio ramifies in this case too.

### Fixed negative normalized twist

Suppose \(b<0\) and a remaining elliptic component contains infinitely many exact grids. All six marks move by the preceding constant-mark test. Pull back to the real circle of \(E_b\) and start from the physical separated point. At every finite real ordinate the abscissa is nonzero, and equality of real ordinates is equality of the real curve points. Every real crossing before the first pole is therefore ordinary. Such crossings must be shared by all six marks, and their zeros are simple, so all cross inequalities reverse together at a crossing. Thus the two lists stay separated in one or the other order in the intervals up to the first pole.

There are no real flexes, so the first pole is paired with pattern \((1,1)\) or \((3,3)\). In the first case, the polar mark on the higher side tends to positive infinity and that on the lower side to negative infinity. In the second case, choose a point near the pole with strictly ordered marks within each list. Equation (1) makes \(x\) increase with the ordinate on the higher side and decrease on the lower side as long as separation holds. The middle ordinates therefore have the two strict signs, one positive and one negative, as in the dimension-two proof. Since both are polar, this again produces a cross pair with opposite signed multipliers.

For any cross pair with opposite signed multipliers \(n,m\), its real angle equations agree at \(|n|+|m|\) parameters. At most \(\gcd(|n|,|m|)\) of them are common poles because the intersection of two pole sets is empty or a coset of the common kernel on the circle. Thus there is at least one ordinary real crossing. Every such crossing is common to all six marks. Their six signed multipliers are distinct: two maps with the same signed multiplier and distinct translations never agree at a real parameter.

Let \(G>0\) be the gcd of their pairwise multiplier differences. The real angles of all six points agree on an empty set or a single coset of the order-\(G\) subgroup of the circle. Indeed this is the simultaneous solution set of the five angle equations against one fixed mark. There are at most \(G\) common ordinary crossings. For every opposite cross pair we therefore have
\[
        |n|+|m|\le G+\gcd(|n|,|m|),
        \qquad |n|,|m|\le G .
\]
All six multipliers are congruent modulo \(G\). If one side has a uniform sign, the existence of an opposite cross pair makes all three on that side participate in such pairs. They would be distinct congruent integers in one of \([1,G]\) or \([-G,-1]\), impossible. If both sides have both signs, all six participate. With no zero multiplier there are at most two values in \([-G,G]\) in a single nonzero-or-zero congruence class, again impossible. Thus some cubic ratio ramifies on every elliptic component that could contain infinitely many exact grids. Faltings gives qualitative finiteness of primitive grids for this fixed negative \(b\), using the profile injection to return to grids.

For \(b>0\) real flex crossings introduce another case in the circle count and can break separation before the first pole. A remaining infinite component must have six moving marks and only shared ordinary crossings, and the cube-root cover for \(\Lambda\) must also be unramified since \(\Lambda=(2S/d)^3\) at exact grids. The positive all-moving elliptic components, a finite menu of sixth-power-free coefficients, and an effective global bound remain open. No step above uses the separate transversal isogeny descent.

Lean verifies the pencil–Heron identity, the translated coefficient equation, the shared denominator budget, recovery of primitive roots, the same-sign side, the constant coefficient arithmetic at unilateral poles, and the two final real-circle arithmetic bounds. All nine declarations passed in the original environment with the pinned compiler. The Mordell–Lang and Faltings applications, local expansions, real circle counts, and canonical-height arguments are written here. [Pinned Lean 4.33.1, SHA-256 and axiom output](../evidence/WholeSquarePencilOrdinateHeight.kernel.log)
