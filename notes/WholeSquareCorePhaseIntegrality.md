# A fixed-core integrality test using one Eisenstein factor

For a sorted primitive grid write \(g_{ij}=d_i e_j c_{ij}\), and put \(C=\max c_{ij}\). Choose increasing rows \(i<k\), and let \(u/v=d_k/d_i\) in lowest terms with \(u,v>0\). Put \(A_j=c_{kj}\), \(B_j=c_{ij}\), and
\[
 F_j=(A_j u)^3-(B_j v)^3>0.
\]
Use any of the three row pairs, or transpose. The existing fixed-core enumeration recovers the grid from \(u,v\). The earlier integral models of the fixed defect profile take the prime support of one **whole** marked form as input. The Runge strip arguments use different charts, with denominators from normalized widths and tests for missing phase types. The test below needs the support of only **one linear factor** of a marked \(F_j\). [Fixed-core enumeration](WholeSquareFixedCoreEnumeration.md) · [Earlier S-integral models](WholeSquareEffectiveDefectProfile.md#exact-bad-places-and-conditional-effectivity-from-one-factor) · [Runge strip analysis](WholeSquareRunge.md)

## Extracting the fixed part

The common vertical gap gives \(e_j^3F_j=N\) for a single integer \(N\). Set \(E=\operatorname{lcm}_j e_j\). Taking the lcm of the cube divisibilities and then the gcd of their complements gives
\[
 F_j=D b_j^3,\qquad
 b_j=E/e_j,\qquad
 D=N/E^3=\gcd(F_0,F_1,F_2).
\]
Equivalently the \(b_j\) have gcd one, since at each prime at least one \(e_j\) attains the largest depth. For \(j\ne l\),
\[
 \gcd(F_j,F_l)\mid \big|A_j^3 B_l^3-A_l^3 B_j^3\big|.
\]
Indeed the gcd divides this determinant times each of \(u^3,v^3\), which are coprime. Thus the **entire** common factor \(D\) divides the gcd of the three nonzero minors, a stronger statement than support of its cube-free part. The complementary factors \(b_j\) have no such divisibility by the minors. [Exact content and determinant divisibility in Lean](../lean/WholeSquareCorePhaseIntegrality.lean)

Work in \(K=\mathbb Q(\zeta)\), where \(\zeta^2+\zeta+1=0\). Define the nine linear factors
\[
 L_{j,h}=A_j u-\zeta^h B_j v,\qquad h=0,1,2,\qquad F_j=\prod_h L_{j,h}.
\]
Take \(S_C\) to contain the infinite place and primes of \(K\) above the rational primes dividing 3, the core entries and the nonzero minors of the entrywise cube matrix \(M=(c_{ij}^3)\). The factors are pairwise coprime away from \(S_C\). For two forms from different columns, their determinant, up to a unit, is \(A_j B_l-\zeta^h B_j A_l\) for some \(h\). The product of its three variants is the corresponding cubed minor. For two phases from one column the determinant is \(A_j B_j\) times a difference of two roots of unity, supported above 3. At any prime of \(K\) the two values can have a common divisor only dividing their determinant, by the Bézout identity for the same \(u,v\). Inert good rational primes can occur only in the rational phase, because a nonreal \(\zeta\) cannot be a ratio of two nonzero elements of the prime field there.

It follows that \(v_{\mathfrak p}(L_{j,h})\equiv0\bmod3\) away from \(S_C\). The Eisenstein integers are norm-Euclidean. Choose generators of the primes in \(S_C\), reduce their exponents modulo three, and allow the finite group of units. This gives
\[
 L_{j,h}=\gamma_{j,h}z_{j,h}^3,\qquad z_{j,h}\in\mathbb Z[\zeta],
\]
where the nonzero \(\gamma_{j,h}\) lie in a finite, computable menu from the fixed core table. This extraction fixes coefficients and leaves the cube factors \(z_{j,h}\) variable.

## Exact denominators and an effective conditional bound

Fix a column \(j\) and order its phases as \(h_0,h_1,h_2\). Suppress \(j\) in the subscripts. There is a fixed relation \(L_2=aL_0+bL_1\) with \(a,b\ne0\), since the three forms have distinct roots. In the ordering \(0,1,2\), \(a=-\zeta\), \(b=-\zeta^2\). For each choice of the three \(\gamma\)'s the affine chart
\[
 x=z_1/z_0,\qquad y=z_2/z_0,\qquad
 \gamma_2 y^3=a\gamma_0+b\gamma_1 x^3
\]
is an open part of a smooth plane cubic of genus one. A populated twist is an elliptic curve after choosing any rational point as origin. Its deleted divisor is \(z_0=0\) on the projective curve. The polynomial on the right is a separable cubic. At every \(\mathfrak p\notin S_C\), the exact affine denominator depth is
\[
 \max(0,-v_{\mathfrak p}(x),-v_{\mathfrak p}(y))
   =v_{\mathfrak p}(z_0)=\tfrac13 v_{\mathfrak p}(L_0).
\]
If the right side is positive, both numerators are units by the determinant test. If it is zero, both ratios are integral. Thus there is no cancellation from passing to the two affine coordinates. The two charts formed by normalizing the other phases have the same formula for their own factors.

Suppose that for at least one of the tested phases the rational primes below its prime divisors outside \(S_C\) are bounded by a supplied \(Q_0\). Enlarge \(S_C\) by the primes up to \(Q_0\), and take the maximum of the bounds in Bérczes–Evertse–Győry, Theorem 2.1, over the finite coefficient menus. This bounds \(h(x)\) effectively. In fact \(L_1/L_0=(\gamma_1/\gamma_0)x^3\) recovers \(u/v\) by the inverse Möbius map of an invertible coefficient matrix. For \(L_0=\alpha u-\beta v\), \(L_1=\lambda u-\mu v\), the inverse at \(r=L_1/L_0\) is \(u/v=(\beta r-\mu)/(\alpha r-\lambda)\). The standard height bound for this linear fractional map gives \(h(u/v)\le 3h(x)+O_{\rm core}(1)\) with computable constants. The checked bound \(Z\le u^4 C^7\) and the existing generator now give an effective height cutoff and enumeration for that subfamily across all row and column pairs. One can take a maximum over the finite tables with prescribed core bound \(C\), whenever \(Q_0\) is available uniformly.

This condition asks for less support information than bounding the primes of \(F_j\). A cap on the rational phase only leaves the two nonreal factors unrestricted. A cap on a nonreal phase leaves the rational factor unrestricted, although its conjugate has the same underlying rational support. The effective theorem requires actual \(S\)-integrality of \(x,y\), including their ordinary cube denominators. [Bérczes–Evertse–Győry, Theorem 2.1](https://arxiv.org/html/1301.7168v1#S2) · [Root height bound](../lean/WholeSquareRelativeContentHeight.lean)

## Why the third row leaves this divisor exposed

On the projective \(w=u/v\) line, \(F_j(w)=A_j^3 w^3-B_j^3\). The full fixed-core curve over this line has three cube radicals. One is the remaining row coordinate, whose cube can be taken as \(a_0+b_0w^3\), with nonzero coefficients. The other two have cubes \(F_0/F_1,F_0/F_2\) by the perpendicular gap. The three zeros of the row polynomial and the nine zeros of the \(F_j\) are all distinct, by the separated row and column branch triples in the parameter \(w^3\). The completed degree-\(27\) cover of the \(w\)-line has inertia three at the nine phase zeros. The third row and both perpendicular readings are already present here.

Adjoining the two normalized phase ratios to this full curve gives a geometrically connected étale cover of degree nine, for each fixed coefficient twist. To check connectedness over the algebraic closure, record cube classes by their orders modulo three at the twelve zeros on the \(w\)-line. The existing two column radicals have constant orders within each group of three, with the three group coefficients summing to zero. The row radical has private support on the three other zeros. The two added ratios have independent orders supported on the selected group \(j\) alone. Consequently their span intersects the earlier span only at zero. The extension over the full curve is étale because the pulled-back orders of both phase ratios are already divisible by three at every zero and pole. This is the tame Kummer check in characteristic zero.

Above \(L_{j,h_0}=0\) there are nine geometric points on the full curve, each with order three for \(L_1/L_0\) as a pole. The degree-nine cover has \(81\) geometric points there and \(x,y\) each has a simple pole. They are exactly the pullback of the affine chart's deleted divisor. A further finite cover retaining the third row, other phase conditions cannot make these pulled-back poles disappear. For a local check, a point of this divisor is defined over a finite extension of \(K\). At completely split primes of that field away from the finite bad reduction set, the point specializes to a smooth rational point over the completion and a uniformizer gives arbitrary pole depth on nearby full local lifts. At these good contacts the two other column contents have equal positive depth and all row contents are units after primitive normalization. The core stays a unit there. This is compatibility with the full local equations, with no assertion of global rational points of unbounded height.

Thus the fixed coefficient menu and the third-row equation alone have not supplied support for even one normalizer. The new missing input is a bound on primes of one selected phase factor, or another arithmetic way to avoid the deleted divisor on the actual rational lifts. The analysis gives no unconditional cutoff for all tables. [Fixed-core branch geometry](WholeSquareFixedCoreFibre.md) · [Existing exact core-depth test](WholeSquareProfileContentInverse.md#both-axes-at-fixed-profile)

Lean checks the gcd and cube-content extraction, the cyclotomic splitting and linear relation, the affine cubic, the Möbius inverse, and the denominator-depth comparison. The Euclidean factorization, divisor and ramification computation, and effective height theorem enter the written argument. [Lean](../lean/WholeSquareCorePhaseIntegrality.lean) · [Pinned kernel audit](../evidence/WholeSquareCorePhaseIntegrality.kernel.log)
