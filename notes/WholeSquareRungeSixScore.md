# Six exact Runge scores on one integral perimeter

Let \(T=g_{10}^3+g_{01}^3-g_{00}^3\) be the missing central cube value, and let \(I=(L,U)\) be the intersection of the two outer-slope windows. Assume the integral eight-root perimeter gives ordered, positive, distinct additive values. The maximum is \(Z=g_{22}\). Write \(S=B^9R_d(D)^3R_d(V)\) for the score at an anchor line of root content \(d\), where \(B=\Delta/d^3\), \(\Delta\) is its raw outer cube gap, and \(R_d(j)=d^3/\gcd(d^3,j)\). An exterior anchor compares the middle line and the opposite exterior line. A middle anchor compares the two exterior lines. [Score and terminal cutoff](WholeSquareRungeTerminal.md) · [Outer windows](../lean/WholeSquareCenterSlopeFilter.lean)

**Exact limitation for the six scores.** At every finite central cubic precision, the attainable horizontal and vertical score triples have Cartesian-product image once the two middle contents are fixed at that precision. The gluing uses one integer candidate in all four moving reduced determinants of each kind. An integral candidate inside the real window remains an additional condition. The real cube root gives even one rational moving Vandermonde difference if and only if \(T\) is an integer cube. These statements leave the quartic inequality on genuine full grids open. [Finite-precision gluing](../lean/WholeSquareRungeSixScoreClosure.lean) · [Cubic equivalence](../lean/WholeSquareRungeSixScoreCenter.lean)

## Why the exact scores have coprime periods

For an integer candidate \(t\), let \(x,z\) be the endpoints of its middle row, \(w=z-x\), and set \(F(t)=(t-x)w(z-t)\). For either exterior row anchor, \(d,B\) and its opposite exterior row are fixed. The two moving projective points are the lowest fractions \((t-x)/w\) and \(F(t)/d^3\). Take their integer minors with the fixed reduced points from the opposite row, then apply \(R_d\) before taking their powers. Copies of these definitions in the vertical direction use the same \(t\). Reversing the order of the shifted rows changes the signs of both minors and preserves the score. [Entry point and comparison to the original chart](../lean/WholeSquareRungeSixScoreCenter.lean)

For three primitive integer pairs \(P,Q,R\) write \([P,Q]=P_xQ_y-Q_xP_y\). If \(aQ_x+bQ_y=1\), then
\[
 [P,R]=(aR_x+bR_y)[P,Q]+(aP_x+bP_y)[Q,R].
\]
Consequently the three gcds of any two of their three minors are equal. In particular the gcd of the two moving reduced slope determinants on an axis divides the fixed exterior slope determinant with no loss from the row widths. The same holds for the three product minors **at a single common scale**. To compare two product scales, replacing each point \([e:c]\) by \([ke:c]/j\), with \(j=\gcd(ke,c)=\gcd(k,c)\), multiplies the minor by \(k/(j_1j_2)\). The exterior anchors in the actual six scores generally use different scales. [Primitive triangle](../lean/WholeSquareRungeSixScore.lean) · [Scale identity](../lean/WholeSquareRungeSixScoreCenter.lean)

More explicitly, let \(u=\gcd(d_0,d_2)\), \(k_i=(d_i/u)^3\), and \(m_i=\gcd(d_i^3,V_i)\) for the two moving product determinants. Writing \(F_i\) for the integer raw product on exterior line \(i\), one has the perimeter-only divisibility
\[
 \gcd\!\left(\frac{m_0}{\gcd(m_0,k_0)},\frac{m_2}{\gcd(m_2,k_2)}\right)
 \ \Bigm|\ \frac{F_0-F_2}{u^3}.
\]
Indeed reducing the scaled pairs costs factors \(j_1,j_2\mid k_i\); the old minor then divides \(k_i\) times the minor at scale \(u\). Thus \(m_i/\gcd(m_i,k_i)\) divides the new minor. Apply the primitive triangle at scale \(u\), where both exterior values are integers. The simpler cross-multiplied consequence is \(\gcd(m_0,m_2)\mid k_0k_2(F_0-F_2)/u^3\). All of these statements transpose. This constrains simultaneous determinant cancellation on the two exterior anchors of one axis. Their common controlling integer can grow on both axes at once in the control family below. [Change-of-scale divisor and weighted triangle](../lean/WholeSquareRungeSixScoreClosure.lean)

Let \(c=d_0d_2\) be the product of the horizontal exterior contents. Factor \(w=A C\) with all primes of \(A\) dividing \(c\) and \(\gcd(c,C)=1\). Choose \(n\) with \(A\mid c^n\). One valid period for both horizontal scores is \(c^{6+n}\). To see the exact effect of division, write the two reduced slopes at \(t,u\) as \(P,Q\). Then \(w[P,Q]=P_yQ_y(t-u)\). If \(d^3 A\mid t-u\), it follows that \(d^3\mid C[P,Q]\), hence \(d^3\mid[P,Q]\). For the two reduced product points at this same anchor, \(d^3[P',Q']=P'_y Q'_y(F(t)-F(u))\), and \(F(t)-F(u)=w(t-u)(z+x-t-u)\). Thus \(d^6\mid t-u\) gives \(d^3\mid[P',Q']\). The primitive triangle now preserves the exact gcd of each minor with \(d^3\) against the fixed exterior point. These arguments work for every integer \(t,u\), including those outside the real window. [Exact score period](../lean/WholeSquareRungeSixScore.lean)

For a primitive perimeter the horizontal and vertical exterior content products are coprime. If a prime divided an exterior row and an exterior column, cube additivity from their intersection would force all nine values to be zero modulo that prime and hence all eight perimeter roots divisible. On a genuine primitive grid this is also the perpendicular-content theorem. Thus the two axis periods have disjoint prime supports. [Full-grid coprimality](../lean/WholeSquareRungeSixScoreCenter.lean)

Fix **any** \(K>0\). Suppose \(a^3\equiv b^3\equiv T\bmod K\). There is an integer \(t\) preserving the two exterior row scores of \(a\), the two exterior column scores of \(b\), and \(t^3\equiv T\bmod K\). Factor \(K=A'C'\), where \(A'\) is supported on horizontal content primes and \(C'\) is coprime to them. Enlarge the horizontal period by powers of horizontal primes until it contains \(A'\). Multiply the vertical period by \(C'\). The enlarged periods are coprime, so CRT on \(a,b\) proves the assertion. If \(G=\gcd(g_{10},g_{12})\) and \(J=\gcd(g_{01},g_{21})\), include \(G^3,J^3\) in \(K\). The congruence fixes both middle contents because \(e\mid G\) satisfies \(e\mid t\) precisely when \(e^3\mid T\). Both middle scores are therefore preserved as well. This works for an arbitrary extra modulus, including all growing opposite-strip cubic tests for the specified perimeter, **provided both profiles are independently attained by candidates passing the test**. [Four- and six-score gluing](../lean/WholeSquareRungeSixScoreClosure.lean)

There need not be a representative of the resulting progression in \(I\). With the fixed perimeter, the exact remaining condition is that a glued class has a representative in \(I\) with cube \(T\). If \(L^3<T<U^3\) and \(K\ge U^3-L^3\), any representative in \(I\) passing the cubic congruence already gives equality. Both integers \(t^3,T\) belong to the same open interval of length at most \(K\). The CRT period used above is a multiple of the entire cubic modulus. Once it reaches this exact-cube threshold it is at least \(3L^2(U-L)\) and is strictly larger than the root window for \(L\ge1\). Thus an automatic interval hit from the length of one residue class cannot be combined with cube recovery by this bound. [Window cutoff](../lean/WholeSquareRungeSixScoreCenter.lean)

For a fixed perimeter there is also a target-dependent finite test for existence alone. The congruence \(z^3\equiv T\bmod T^2\) is soluble precisely when \(T\) is an integer cube. Indeed \(z^3=T(1+kT)\), and the factors are coprime. This criterion does not identify a prescribed representative with the real cube root. In the escaping family below the modulus is fixed first and the perimeter varies. [Target-square criterion](../lean/WholeSquareRungeSixScoreClosure.lean)

## What the central cube contributes to the moving determinants

Over the reals put \(t=\sqrt[3]{T}>0\), \(s=x+z\) and \(q=xz+F(t)/w=st-t^2\). The four exterior-anchor comparisons use this same root. For middle-column endpoints \(y,v\) one has the cross-axis identity
\[
 {F_h(t)\over z-x}-{F_v(t)\over v-y}
 =(x+z-y-v)t+yv-xz.
\]
Along a single axis the two adjacent raw product differences telescope to the fixed exterior difference. All four moving raw slope differences are affine in \(t\). In fact a single moving product satisfies
\[
 q^3+3sTq+T^2-s^3T=0,\qquad
 (s^2-q)t=T+sq,\qquad (s+t)(s^2-q)=s^3+T .
\]
The inverse denominator is \(s^2-st+t^2>0\). It follows that even one rational difference between \(F(t)\) and a known rational exterior product recovers a rational \(t\). A rational number whose cube is the integer \(T\) is integral. Conversely an integral center gives integral raw differences on both axes. The same equivalence for one raw slope difference follows from its nonzero linear coefficient. For a noncube, all four slopes and all four product differences involving the true real center are individually irrational. The other four determinants of the two middle anchors use the eight exterior roots. [Resolvent, inverse and integral criterion](../lean/WholeSquareRungeSixScoreCenter.lean)

## A simultaneous eight-cube control at arbitrary prescribed finite precision

Fix any \(K\ge1\). There are primitive integral eight-cube perimeters at unbounded \(Z\), with maximum a marked cube, for which \(T\) is a noncube. They admit a **single surrogate integer** \(t\in I\) passing \(t^3\equiv T\bmod K\) and \(0<|t^3-T|\ll KZ^2\). The nine putative roots are positive, distinct and ordered. All six raw score formulas evaluated on this integer array satisfy, simultaneously for every \(\epsilon>0\),
\[
 S_\ell\gg_\epsilon Z^{27/2-\epsilon}.
\]
All twelve reduced minors diverge in absolute value. Even granting the entire absolute value of both minors as credit leaves, on every line,
\[
 \frac{B_\ell^9d_\ell^{12}}{|D_\ell|^3|V_\ell|}
 \gg_\epsilon Z^{9-\epsilon}.
\]
The surrogate satisfies three exact independent perimeter cubics and the fourth cubic to the stated precision. It violates that fourth cubic over the integers. [Underlying eight-root geometry](WholeSquareRungeTerminal.md) · [Integral determinant floor](../lean/WholeSquareRungeSixScoreCenter.lean)

Use the fixed corners \((1,10;9,12)\) and middle-side pairs \(k^3-h^3=999\), \(m^3-l^3=728\), arranged as \((1,l,10;h,*,k;9,m,12)\). Use fixed compact interior intervals for \(h,l\), away from all collisions. For each of the two elliptic curves take the positive nontorsion points \((1,10),(1,9)\) as generators. Multiples with indices \(1\bmod e\), for suitable \(e\), stay as close to those base points as desired at the primes of \(K\). This follows from the open finite-index subgroups in the compact \(p\)-adic elliptic groups and also applies at bad reduction. In particular \(h,l\) are integral and congruent to \(1\bmod K\) there. Each index progression remains dense in its real elliptic component, which here is the entire connected real curve. [Positive nontorsion and real density](single_gap_limits.md) · [Elliptic local groups, Chapters VI–VII](https://doi.org/10.1007/978-0-387-09494-6)

First fix such an interior \(h\) with \(0<h^3-1<728\). Among infinitely many admissible \(l\) there is one for which \(l^3+h^3-1\) is a noncube in \(\mathbb Q\). Indeed, otherwise infinitely many \(x=l^3\) give rational points on the genus-two quotient
\[
 v^3=\frac{x(x+728)}{x+h^3-1}.
\]
Its four distinct branch points are \(0,-728,1-h^3,\infty\), all totally ramified. Faltings gives finiteness for this one fixed curve. Choose such a pair and write \(T_0=l^3+h^3-1\). Its noncubeness gives a prime \(p\) with \(3\nmid v_p(T_0)\), and \(p\nmid K\) since \(T_0\equiv1\bmod p'\) at every \(p'\mid K\). Preserve that valuation in a product of open \(p\)-adic neighborhoods of the chosen pair. Restrict each index to a progression through its chosen index staying in this new neighborhood and the original neighborhoods at \(K\). [Genus-two quotient](WholeSquareShiftCurve.md) · [Faltings, Endlichkeitssätze für abelsche Varietäten](https://doi.org/10.1007/BF01388432)

Within the two progressions choose independent returns to the fixed real intervals with comparable log denominators, \(\log u/\log v\to1\), where \(u=\mathrm{den}(h)=\mathrm{den}(k)\) and \(v=\mathrm{den}(l)=\mathrm{den}(m)\). The plane hyperplane section at the rational flex is \(3O\), so the log denominators are \(3n^2\hat h(P)+O(1)\) on these compact affine intervals. Returns have bounded index gaps on each progression. Choosing near a common target height makes the log denominator errors \(O(\sqrt{\text{target}})\). Clear by \(L_0=\mathrm{lcm}(u,v)\); then \(Z=12L_0\), the eight entries are primitive and the scaled target \(T=L_0^3T_0\) remains a noncube. Here \(T_0\) now denotes the varying value in the selected neighborhoods. At primes of \(K\), \(L_0\) is a unit and \(T\equiv L_0^3\bmod K\). Take the nearest integer to \(\sqrt[3]{T}\) in the class \(L_0\bmod K\). Its distance is at most \(K/2\), giving the asserted cube defect. Slope separation puts the true real center at a distance \(\gg L_0\) from both sides of \(I\) on the compact intervals. All slope and product separations survive this perturbation for large \(L_0\). [Height and compact-interval proof](WholeSquareRungeTerminal.md) · [Slope ordering](WholeSquareOuterSlopeFibers.md)

Every one of the six contents is \(\ll L_0/\min(u,v)\), even for **every** surrogate value at the middle. For the exterior lines use a fixed old numerator and a side root with reduced denominator \(u\) or \(v\). For the middle lines use only their two endpoints. The gcd of the two primitive numerators of a side pair has cube dividing 999 or 728 respectively. Each line contains a marked root of size \(\gg L_0\), so all six individual primitive heights are \(\gg\min(u,v)\). Both gaps are fixed positive constants times \(L_0^3\), so \(B^9\gg \min(u,v)^{27}\), and \(\min(u,v)\ge Z^{1/2-o(1)}\). At least one line in each compared pair is exterior. Its normalized slope denominator is at least \(u\) or \(v\), and every slope separation stays \(\gg1\). Thus every \(|D|\gg\min(u,v)\). All raw products on the two compared lines differ by \(\gg L_0^3\), giving \(|V|\gg(L_0/d)^3\) after rescaling and reducing. [Content estimates for the same perimeter](WholeSquareRungeTerminal.md)

Finally \(|D|\le Z^2\) since the two reduced slope pairs have both coordinates at most \(Z\). Each raw Vandermonde is between zero and \(Z^3\), so each numerator of the corresponding fraction \(F/d^3\) is at most \(Z^3\) and its denominator at most \(d^3\). Hence \(|V|\le Z^3d^3\). These elementary inequalities give the general floor
\[
 \frac{B^9d^{12}}{|D|^3|V|}\ \ge\ \frac{\Delta^9}{ Z^9d^{18}}.
\]
For the present family this is \(\gg (Z/d)^{18}\gg_\epsilon Z^{9-\epsilon}\). Applying the construction with \(K=\mathrm{lcm}(1,\ldots,j)\), choosing each \(Z_j\) sufficiently large, gives a single sequence passing every fixed precision eventually, with central defect \(Z_j^{2+o(1)}\) as an upper bound. These choices do not establish that the surrogate passes its own changing opposite-strip moduli or solves the central cubic. The finite-precision gluing theorem treats those moduli conditionally on the existence of the individual candidates. [Cross-multiplied floor](../lean/WholeSquareRungeSixScoreCenter.lean)

## The same obstruction with an actual integral central cell

One can keep the central equation itself exact and move the unique failure to a perimeter cell while keeping the maximum a cube. Take the same two elliptic curves, choose \(9<h<11\) in a compact interval and \(1<l<10\), avoiding collisions. The sorted array now has the form
\[
  \begin{pmatrix}1&l&10\\9&m&12\\h&*&k\end{pmatrix}.
\]
The central cell is \(m\), with \(m^3=l^3+9^3-1\) exactly, and \(k\) is the marked maximum. The missing value is \(h^3+l^3-1\) at \((2,1)\). In the genus-two argument the two gaps \(728,h^3-1\) are still positive and distinct, with their order reversed. The same congruence, noncube, height and surrogate construction applies. The four separated exterior slope denominators from the proof are now those on rows 0 and 1 and columns 0 and 2. On these columns the slopes are \(8/(h-1),2/(k-10)\); the reduced denominators are \(\gg u\) since the numerators of \(h,k\) are units modulo \(u\) and their real gaps stay bounded away from zero. Each compared pair still contains at least one of these four lines. Contents use the same pairs of marked endpoints as before. Both outer gaps are \(\asymp Z^3\) and \(Z=kL_0\asymp L_0\). The strict window for the **actual** central root \(mL_0\) persists after perturbing the exterior entry by at most \(K/2\).

Thus an exact central cube and a marked maximum are compatible with all six escaping score formulas if one exterior equation is imposed only modulo any preassigned \(K\). Transposition puts the sole failure at \((1,2)\) instead. With the original central hole all three exterior equations were exact. Neither arrangement supplies a full nine-cube counterexample. [Elliptic control and ordering](WholeSquareRungeTerminal.md) · [Raw floor applying to all six scores](../lean/WholeSquareRungeSixScoreCenter.lean)

The algebra, exact normalized score periods, finite-precision CRT, middle-content determination, inverse from a rational product and the cube-window cutoff have kernel proofs. The infinite control uses the elliptic heights, compact local groups and Faltings as written external inputs. [Pinned sources and declarations](../evidence/WholeSquareRungeSixScore_kernel.log)

