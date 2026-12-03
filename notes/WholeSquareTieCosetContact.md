# Fixed tie curves with dependent parity marks

On either tie there are finitely many primitive full grids with aligned marked rank at most two and surviving parity marked rank one. This closes both axial Kummer ranks zero and one in the dependent part of the fixed-curve residue. For either parity rank, the remaining directions must have three nonzero, pairwise distinct coefficients in their primitive integer profile relation. [Fixed graph reduction](WholeSquareTieRankTwoCurves.md) · [Dependent marked reduction](WholeSquareTieMarkedDependence.md#the-dependent-part-of-the-fixed-rank-two-residue)

## Setup and the contact cubic

Write \(C\) for the normalized fixed anomalous curve in a translate of an abelian surface of \(E^6\), where \(E:Y^2=X^3+1\). Write \(C_0\) for the normalization of its profile image in \(E^3\), \(U=C/\langle\zeta\rangle\) for the diagonal cubic quotient and \(\widehat U\) for the full root lift. The direction of the abelian profile plane is defined by a primitive integer relation
\[
 [\alpha]A+[\beta]B+[\gamma]D'=\tau .
\]
Indeed the projection of the direction to the profile is an isogeny, its annihilator over \(\mathbb Q(\zeta)\) is a line, and complex conjugation preserves this line in the real directions relevant to infinitely many physical points. Ratios of its coefficients are rational. The projection \(C\to C_0\) is finite étale. It is a component of the pullback of the curve by the isogeny of the abelian cosets. Normalizing gives an étale cover of \(C_0\). The profile spans an abelian surface because the physical elliptic cosets have already been excluded. Every low-genus case has a good branch, since \(b_c\ge6\) and \(b_a\le3\) over a rational \(U\), while \(b_c\ge3\) and \(b_a=0\) over an elliptic \(U\). [Real directions and graph types](WholeSquareTieAnomalous.md#finite-families-of-the-remaining-graphs) · [Branch budget](WholeSquareTieRankTwoCurves.md#the-numerical-obstruction-on-the-fixed-curves)

Assume henceforth that the normalized parity image on the cover splitting \(K\) is the torsion elliptic coset from the dependent-mark reduction. Write its maps as \(P_r=[a]P+s_r,\ P_s=[b]P+s_s\) with \(a,b\ne0\), \(a\) odd and \(b\) even. The earlier finite-class, height and reduction arguments remove the other dependent cases. Set \(q=a/b\). The ratios of the pullbacks of the invariant differential from the two parity marks are given by \(a,b\). This comparison holds on every further cover since both pullbacks acquire the same local factor.

At any branch of \(C/U\), the three profile points are one of the three allowed cyclic orderings of \(-S,S,O\), with \(S=(0,1)\). A cyclic permutation of the opponent scores cycles the three profile points and applies the same flex translation to the two parity marks. Use the parity parameter \(z=(T-1)/(1-TL)\). In the first cyclic step the three cubed scores \((P,Q,R)=(1+Lz,1-TLz,1-TL)\) change to \((R,P,Q)\). Thus \(T'=z/T,\ z'=-1/T\), cycling the profile ordinates \((2T,-2/z,-4/(T(-2/z)))\). This places the branch under consideration in the order \((A,B,D')=(-S,S,O)\), where \(T\to0\) and \(z\to-1\). The contact calculation is therefore the same for all three allowed nodes. [Parity mark formulas](WholeSquareParityDenominatorSupport.md#a-second-mark-on-either-tie) · [Cyclic parameter calculation in Lean](../lean/WholeSquareTieCosetContact.lean)

Use invariant local parameters \(\ell_0,\ell_2,\ell_\infty\) for the profile at these three points. Their tangent on the normalized profile sheet satisfies \(\ell_\infty=\epsilon\ell_0\) to first order for some \(\epsilon\in\mu_3\). On the curve the orders of \(\ell_0,\ell_\infty\) agree, since the product of the three profile ordinates is \(-8\) and the ordinate at \(S\) is a unit. The order of \(\ell_0\) is denoted by \(m\), and that of \(\ell_2\) by \(n\). The expansions \(T\sim 2\ell_0^3,\ z+1\sim 2\ell_2^3\), together with
\[
 f-\tfrac12=\frac{2T+z+1}{2(z-1)},\qquad
 g=\frac{z^2-T^2}{T^2(z^2-1)},
\]
give \(f\to1/2,\ g\to\infty\). On the parity elliptic coset, the repeated mark is therefore a nonzero 2-torsion point and the singleton is \(O\). Let \(l_r,l_s\) be its two invariant local parameters. Then \(l_s/l_r\to b/a\), \(f-1/2\sim (3X_r^2/2)l_r\) and \(g\sim -1/(2l_s^3)\). The relation \(X_r^3=-1\) gives
\[
 \lim g(f-\tfrac12)^3=-\frac{27q^3}{16}.
\]
This derivation can take place on a simultaneous lift of \(C\) and the parity split cover. Orders are multiplied by the same ramification index on that lift, and the limit of a rational function on \(C\) is unchanged.

If \(m\ne n\), the profile formulas give order \(9\min(m,n)-6m-3n\) for the same product. Its finite nonzero limit implies \(m=n\). At least one of the three profile parameters has order one on the branch by transversality, so all three do. Set \(\rho=\lim\ell_2/\ell_0\ne0\). Taking the leading coefficients in the profile formulas gives
\[
 \lim g(f-\tfrac12)^3
 =\left(-\frac1{16\rho^3}\right)
   \left(-\frac{2+\rho^3}{2}\right)^3
 =\frac{(2+\rho^3)^3}{128\rho^3}.
\]
After a cubic phase rotation \(r=\xi\rho\), comparison gives
\[
 r^3+6qr+2=0.
\]
At a node the letters \(\alpha,\beta,\gamma\) in the tangent relation are read in the order of its zero, middle and pole coordinates. In particular \(\beta\rho=-(\alpha+\gamma\epsilon)\), with \(\beta\ne0\). If the middle coefficient were zero, the relation at a branch with all three local orders one would force the coset tangent plane to equal the sheet tangent plane, which the earlier transversality proof excludes. Hence \(\rho\in\mathbb Q(\zeta)\). [Transversality and branch weights](WholeSquareTieRankTwoCurves.md#the-numerical-obstruction-on-the-fixed-curves) · [Contact algebra in Lean](../lean/WholeSquareTieCosetContact.lean)

## Two restrictions from the fixed Mordell curve

The contact cubic has no root in \(\mathbb Q(\sqrt{-3})\setminus\mathbb Q\). Indeed write such a root as \(x+y\sqrt{-3}\), with \(y\ne0\). The imaginary and real coefficient equations yield \(2q=y^2-x^2\) and \(x(x^2+3y^2)=1\). Consequently
\[
 \bigl(y(3x^2+y^2)\bigr)^2=1+(2q)^3.
\]
The ordinate on the left is nonzero. The rational points of \(Y^2=X^3+1\) with nonzero ordinate have \(X=0\) or \(X=2\). Thus \(q=0\) or \(q=1\). These contradict the nonzero indices and the odd/even pair, respectively.

The same curve excludes three distinct rational roots of the contact cubic. If they were \(x,y,z\), Vieta gives \(x+y+z=0\), \(xyz=-2\), hence \(xy(x+y)=2\). The point
\[
 \left(-xy,\frac{xy(x-y)}2\right)
\]
is on \(Y^2=X^3+1\) with nonzero ordinate and nonzero abscissa. Its abscissa must be two. This gives \(xy=-2,\ x+y=-1,\ z=1\), so one of \(x,y\) equals \(z\).

At a branch with nonreal sheet phase \(\epsilon\), the first restriction puts \(\alpha+\gamma\epsilon\) on a phase line \(\xi\mathbb Q\) in the Eisenstein field. In the basis \(1,\epsilon\) this happens precisely when \(\alpha=0,\ \gamma=0\), or \(\alpha=\gamma\). If all three coefficients are nonzero and they are not all equal, at most one of the three allowed nodes can therefore have nonreal branches. Each good tuple contributes at most one branch on each sheet. The good branch cap improves from nine to five, so the existing low-genus budget forces \(g(C)=4\). [Rational points of the fixed Mordell curve](https://doi.org/10.1007/s11139-025-01209-0) · [Branch budget and both reductions in Lean](../lean/WholeSquareTieCosetContact.lean)

## Repeated nonzero coefficients

Whenever \(g(C)=4\), the étale projection \(C\to C_0\) has degree one. Indeed \(C_0\) spans an abelian surface, so it has at least two independent holomorphic one-forms pulled back from that surface. If it had genus two, these would be all its holomorphic forms and diagonal \(\zeta\) would act by the same scalar on both. It would therefore act trivially on the canonical degree-two map to \(\mathbb P^1\), impossible for a nontrivial automorphism of order three. The projection has \(g(C_0)\ge3\), so \(3=g(C)-1=\deg(C/C_0)(g(C_0)-1)\) gives degree one.

The lower bound \(g(C_0)\ge3\) holds for either parity rank. Suppose two coefficients agree and all three are nonzero. Write \(P,Q\) for the two equal-coefficient points and \(R\) for the third. The base \((P+Q,R)\) is an elliptic coset, with both projections nonconstant. Intersect the line through \(P,Q\) and \(-(P+Q)\) with the cubic \(E\), and write its intercept as \(b_0\). Vieta gives the product of the three \(Y+1\) ordinates as \((b_0+1)^3\). On \(C_0\) this says
\[
 (b_0+1)^3=-8\,\frac{f_E(-(P+Q))}{f_E(R)},\qquad f_E=Y+1 .
\]
The two functions on this elliptic base have triple zero and pole divisors. The intercept therefore gives a trivial or étale cubic extension of the elliptic function field. Over it the line is determined by the intercept and the known third point. The two remaining abscissae are roots of a quadratic. A degree-one component would be elliptic, already excluded in the physical profile. Hence the quadratic is irreducible on the component in question and its involution swaps \(P,Q\). The swap commutes with diagonal \(\zeta\) and sends each fixed branch in an allowed cyclic ordering to one in a reversed ordering.

Let \(d=\deg(C/C_0)\). For \(d=1\) or \(2\) every point above a reversed fixed branch on \(C_0\) is fixed on \(C\), since a permutation of at most two points of order dividing three is trivial. Such branches are forbidden on \(C\). For \(d\ge3\), the genus bound \(g(C)\le10\) and \(g(C)-1=d(g(C_0)-1)\) give \(g(C_0)\le4\). Diagonal \(\zeta\) has at most \(g(C_0)+2\le6\) fixed branches on \(C_0\) by Riemann–Hurwitz. At most three have allowed orderings by the swap. Each has at most one good lift, since the isogeny fibre has distinct graph tuples and the good graph tuple over a given profile is prescribed. Thus the good branch cap is three. The low-genus budget gives \(g(C)=4\), contradicting \(d\ge3\) and \(g(C_0)\ge3\). This removes all these directions for either parity rank. [Vieta and projection bounds in Lean](../lean/WholeSquareTieCosetContact.lean)

## Three distinct nonzero coefficients with dependent parity marks

For three nonzero pairwise distinct coefficients only the real sheet can occur at every allowed node. The projection \(C\to C_0\) has degree one at genus four, so there is at most one fixed branch over each node, including the bad branch count. Thus \(b_c\le3\). The low-genus budget forces \(g(U)=1,\ b_c=3,\ b_a=0\), and every one of the three nodes occurs. Put \(s=\alpha+\beta+\gamma\). The real sheet gives \(\rho=1-s/\beta\) when the middle coefficient is \(\beta\), with the corresponding formulas at the two other nodes. Each \(\rho\) is real rational and nonzero, so the only phase rotation making it rational is the identity. If \(s\ne0\), the three values are distinct rational roots of the same contact cubic, already excluded. If \(s=0\), the abelian plane direction contains the diagonal elliptic subgroup. The flex triangle \((A,A-S,A+S)\) through a good node lies in that plane and in the profile surface. It lies on the real sheet there, since the flex translations preserve the invariant local parameters. By transversality it is the unique local profile branch on that sheet, forcing \(C_0\) to be the flex triangle. That profile is outside the physical chart. [Three-branch budget in Lean](../lean/WholeSquareTieCosetContact.lean) · [Excluded flex triangles](WholeSquareTieAnomalous.md#elliptic-cosets-in-the-profile-surface)

## One zero coefficient at either parity rank

Two coefficients cannot vanish because the profile projections are nonconstant. With one zero coefficient, the two coupled profile maps are \([m]P+\sigma,\ [n]P+\tau\) on an elliptic parameter, for coprime nonzero integers \(m,n\). Choose its origin over a good branch. Then \(\sigma,\tau\) are flexes fixed by \(\zeta\), and diagonal \(\zeta\) induces multiplication by \(\zeta\) on the parameter. Write the two ordinates \(u,v\) in the \(Y+1\) convention. The third ordinate is \(w=-8/(uv)\), and \(C_0\) has the extension given by an abscissa satisfying \(X_w^3=w(w-2)\).

First suppose \(|m|\ne|n|\). The function \(H=uv+4\) has at most two cancellations of a triple zero against a triple pole. Each cancellation prescribes both elliptic points in the pair, hence has at most one solution on the parameter by coprimality. At a canceled place the limiting product \(uv\) is \(-4(m/n)^3\) or \(-4(n/m)^3\), so \(H\) is nonzero. Here the leading coefficients of \(f_E\) at its zero and pole in invariant parameters are \(4\) and \(-1\). Thus the pole degree of \(H\) is at least \(3(m^2+n^2)-6\ge9\), and all its zeros occur where \(u,v\) are regular units.

Every zero of \(H\) has order at most two. To see this, differentiate with respect to the invariant differential of the elliptic parameter. The cubes of \(u'\) and \(v'\) are \(27m^3(u(u-2))^2\) and \(27n^3(v(v-2))^2\). The sum \((u'v)^3+(uv')^3\) is divisible by \(H'\). At a zero of \(H\) of order \(k\), substituting \(v=-4/u\) in this sum changes it by terms vanishing to order at least \(k\). The resulting expression is \(27\cdot64/u\) times
\[
 n^3(u+2)^2-m^3(u-2)^2 .
\]
This polynomial is nonzero at \(u=2\) and has no multiple root. At any of its roots occurring where \(H=0\), the map \(u\) is unramified because \(u\notin\{0,2,\infty\}\). For \(k\ge3\) the resulting expression would have order at least two, a contradiction. Thus there are at least five distinct zeros of \(H\), each with order prime to three. They ramify the cubic cover for \(X_w\). Riemann–Hurwitz over the elliptic parameter gives \(g(C_0)\ge6\). Since \(g(C)\le10\), the étale projection \(C\to C_0\) must have degree one. [Product derivative and projection bounds in Lean](../lean/WholeSquareTieCosetContact.lean)

A branch of \(C_0\) fixed by \(\zeta\) lies above one of the three fixed points of the elliptic parameter. Its two coupled points both lie in \(\{O,S,-S\}\). If exactly one is \(S\) and the other is \(O\) or \(-S\), the third ordinate has order \(3\) or \(-3\) at the base place. The abscissa has order \(1\) or \(-2\), respectively. The cubic cover is locally unramified and all three branches are fixed, since these orders are \(1\) modulo three and the action on the base parameter and the abscissa is multiplication by \(\zeta\). If the two coupled points are both \(O\) or both \(-S\), the orders of the abscissa are \(2\) or \(-4\), so the three branches are permuted freely. If both are \(S\), the third ordinate is \(-2\). For the pair \(O,-S\) the cancellation gives a finite nonzero third ordinate different from \(2\), since the indices have different absolute values. In these last cases the abscissa is finite and nonzero and the branches are again permuted freely.

At most two base fixed places have exactly one coupled point equal to \(S\). On the fixed group of order three a nonzero index modulo three acts bijectively and a zero index gives a constant; the indices cannot both vanish modulo three. Thus \(b_c\le6\). The budget and \(g(C_0)=g(C)\ge6\) force \(g(C_0)=7,\ g(U)=1,\ b_c=6,\ b_a=0\). At the two fixed base places every fixed branch must have the permitted cyclic ordering. In that ordering the two coupled points have the same prescribed nonzero flex difference at both places. Hence \(m\equiv n\bmod3\), and their restrictions on the fixed group differ by that same flex at all three places. A cancellation at \(O,-S\) prescribes both coupled points in the fixed group, so its parameter lies in the fixed group by coprimality. At most one cancellation is possible because the two orientations have opposite flex differences.

The genus-seven cubic cover over the elliptic parameter has six branch places. Since all zeros of \(H\) have order one or two and ramify, its degree is at most twelve. With at most one cancellation this gives \(3(m^2+n^2)-3\le12\). The absolute indices are therefore \(1,2\), and their signs are opposite by the congruence modulo three. Take the degree-one map as \(P\) and the other as \([-2]P+\delta\), where \(\delta=\pm S\). Put \(y=Y(P)\). The double has ordinate \((y^4+18y^2-27)/(8y^3)\). Applying the two flex formulas shows that the numerators of \(H\), after removing common factors and constant multipliers, are
\[
 9y^4+16y^3+18y^2-27,\qquad y^4+10y^3+54y-81 .
\]
Their respective denominators are \((y+3)^3(y-1)\) and \((y-3)^3\). Both numerators avoid \(y=\pm1\), the finite branch values of \(Y\) on \(E\), and they avoid the corresponding denominator roots. Neither polynomial is a constant times a quadratic square. In the first, the cubic coefficient forces a nonzero linear term of the quadratic while the linear coefficient of the quartic forces its constant term to be zero. In the second, the cubic and linear coefficients force the two lower monic quadratic coefficients to be \(5,27/5\), incompatible with the zero quadratic coefficient of the quartic. Therefore \(H\) has a simple zero. With pole degree at least twelve and every zero of order at most two, this gives at least seven branch places. This excludes the last unequal-absolute-index case. [Doubling, polynomial coefficients, and genus arithmetic in Lean](../lean/WholeSquareTieCosetContact.lean)

With equal absolute coefficients, one possibility is that the two coupled points differ by a fixed flex. At a good tuple this flex is nonzero. The product equation then forces the third point to be the remaining flex translate, up to a cubic phase, giving an excluded elliptic profile. The other possibility is that the two points sum to a fixed flex \(\tau\). Since two times the diagonal order-three shift is nonzero, at most one of the three good tuples is present. The budget again forces \(g(C)=4\), independently of the parity rank. On writing the coupled points as \(P,-P+\tau\) and \(u=f_E(P)\), the options \(\tau=O,S,-S\) give the free ordinate respectively as \(8/(u(u-2)),-4(u-2)/u^2,-2\). The constant case is outside the physical profile. In the first case \(w(w-2)\) has six simple zeros at \(X(P)^3=4\), with the other orders divisible by three. In the second the six simple zeros are over \(u^2+2u-4=0\); the quadratic has distinct roots away from \(0,2,\infty\), and all other orders are divisible by three. Both cubic covers have genus seven, again excluding \(g(C)=4\). [Flex formulas](../lean/WholeSquareTieTorusFlexPoints.lean) · [Radicands in Lean](../lean/WholeSquareTieCosetContact.lean)

## The diagonal direction at either parity rank

Assume all three coefficients agree. A good tuple exists in every low-genus case, so \(A+B+D'=O\). The three points are collinear. Their \(Y+1\) product is \(-8\), and the real pencil selected by Vieta has intercept \(-3\). The line \(Y=m_0 X-3\) gives the cubic
\[
 X^3-m_0^2 X^2+6m_0 X-8=0,\qquad
 \operatorname{disc}=4(m_0^6-432).
\]
The slope map \(m_0=(Y+3)/X\) on \(E\) has three simple poles at \(O,S,-S\), so it has degree three and is unramified at infinity. Its irreducible cubic has six simple discriminant zeros and Galois group \(S_3\). The normalization of the ordered line triples is its degree-six Galois closure. Riemann–Hurwitz gives genus four, from six simple transposition branch values. Over infinity it has six distinct unramified branches, one per ordered permutation of \(O,S,-S\). All six are fixed by diagonal \(\zeta\).

For each good tuple in the graph there is at most one branch, since the étale projection is a local isomorphism and each of the three corresponding profile tuples has a single branch on this pencil. Thus there are at most three good branches and the low-genus budget gives \(g(C)=4\). The étale projection to the genus-four pencil then has degree one. It would lift all six fixed branches, including the three reversed orderings that contradict the cube tests on \(C/U\). This excludes the diagonal direction for either parity rank. [Pencil discriminant and genus obstruction in Lean](../lean/WholeSquareTieCosetContact.lean)

## Arithmetic scope and audit

The dependent class now has no low-genus full-lift residue on the finite list of fixed graphs. Faltings on the higher-genus full-lift components, together with the preceding height and fixed-class reductions, gives finiteness of the dependent layer. The parity rank-two layer can still have low-genus residual curves of axial Kummer ranks zero and one with three nonzero, pairwise distinct profile coefficients. A varying pair of independent parity marks gives no fixed differential ratio \(b/a\) in the contact calculation.

Lean checks the chart and leading-coefficient identities, the two rational-point deductions with the fixed Mordell classification as an explicit hypothesis, the branch numerics, the product derivative calculation and the pencil discriminant. The normalizations, differential and valuation interpretations, the arithmetic height reductions, classification of the fixed Mordell points and Faltings are written inputs. [Lean](../lean/WholeSquareTieCosetContact.lean) · [Pinned audit](../evidence/WholeSquareTieCosetContact.kernel.log)
