# Signed secant heights on the full pair chart

On an actual additive grid the exact gap characters give a blockwise Gram matrix. Its diagonal and its sums and differences within a block can be read from rational numbers with a fixed absolute height error. At a good prime of the difference of two root steps, all of the denominator cancels in one secant and none of it cancels in the other. The parallelogram identity controls their sum after summing over places and including the archimedean terms. The off-diagonal Gram entry uses their difference.

The two complete horizontal packets give an additional estimate on actual rational grids. Every choice of signs for their diagonal subgroup directions gives an isolated intersection. The exact mixed heights then give a uniform upper bound for the grid height in terms of **the smallest signed sum of the six pair-difference heights**. A bounded value of that sum yields an absolute cutoff. There is no uniform upper bound for that sum from the secant identities or the parallelogram identity. [Full-signature pair chart and mixed inequality](WholeSquarePairMixedBezout.md) · [Earlier unsigned difference fibres](WholeSquareLineDifference.md)

## Two real secants and the signed height ledger

Let \((a,b)\), \((c,d)\) be two positive root pairs with common positive gap \(D=b^3-a^3=d^3-c^3\). Put
\[
 u=b-a,\qquad v=d-c,\qquad m=a+b,\qquad n=c+d,\qquad e=u-v,\qquad w=\sqrt[3]{D}>0 .
\]
When two gap labels have equal oriented cubic class, rationally rescale their root pairs to a common \(D\) and clear denominators jointly. This leaves their points on the fixed elliptic curve unchanged. Different oriented characters have zero pairing even if the pure cubic fields agree. A coincident point in one packet gives its own diagonal pairing directly. Otherwise \(e\ne0\), since the common-gap identity with equal steps gives \(m^2=n^2\) and both sums are positive.

On \(E_1:Y^2=X^3-432\) write
\[
 P=(12w/u,36m/u),\qquad Q=(12w/v,36n/v).
\]
This is the fixed normalization of the rational curve \(Y^2=X^3-432D^2\). The identity \(u(3m^2+u^2)=4D=v(3n^2+v^2)\) makes \(12w/u=(9m^2+3u^2)/w^2\). Standard addition of the two Weierstrass points gives
\[
 X(P\pm Q)=\frac{N_\pm}{w^2e^2},\qquad
 N_\pm=9(nu\mp mv)^2-\bigl(9(m^2+n^2)+3(u^2+v^2)\bigr)e^2 .
\]
Both \(N_\pm\) are positive because both points are finite and real on \(E_1\), where \(X^3\ge432\). Also \(N_--N_+=36mnuv>0\). Their **cubed** abscissae are rational, \(X(P\pm Q)^3=N_\pm^3/(D^2e^6)\). [Coordinate algebra](../lean/WholeSquarePairSecantGram.lean) · [Fixed curve normalization and torsion](WholeSquareLineDifference.md#reconstructing-from-the-two-differences)

For integer pairs define
\[
 C_\pm=\gcd(N_\pm^3,D^2e^6),\qquad
 C_P=\gcd(1728D,u^3),\qquad C_Q=\gcd(1728D,v^3).
\]
All use positive gcd. The numerator dominates the denominator in each of these projective abscissae. Common integral rescaling multiplies the rational projective numerator and denominator by the same factor, so these reductions are independent of the chosen clearing. The uniform comparisons are
\[
 \begin{split}
 6\hat h(P\pm Q)&=3\log N_\pm-\log C_\pm+O(1),\\
 6\hat h(P)&=\log(1728D/C_P)+O(1),\qquad
 6\hat h(Q)=\log(1728D/C_Q)+O(1).
 \end{split}
\]
Use \(\hat h=\frac12 h(X)+O(1)\) on the one fixed model and \(h(X^3)=3h(X)\). An explicit bound on each displayed error is \(7\log3456+\log(8!)\), using the degree-four duplication abscissa with coprime forms \(X^4+3456XZ^3,\ 4Z(X^3-432Z^3)\). The Sylvester-adjugate height comparison and telescoping give the same absolute bound over the fields used here. The determinant terms cancel by the product formula. [Resultant height estimate on a fixed duplication model](WholeSquareTieDemjanenko.md#a-uniform-relative-height-bound)

Consequently the Gram entry within one oriented character is
\[
 24\,\langle P,Q\rangle
   =3\log(N_+/N_-)-\log(C_+/C_-)+O(1).
 \tag{1}
\]
The archimedean logarithm is strictly negative. The parallelogram law gives
\[
 3\log(N_+N_-)-\log(C_+C_-)
   =2\log(1728D/C_P)+2\log(1728D/C_Q)+O(1).
 \tag{2}
\]
Thus (2) fixes the product of the cancellations within a bounded factor. The unmeasured term in (1) is their signed quotient and its comparison with the archimedean log ratio. The full Gram matrix can be computed to arbitrary precision for supplied marks by further duplication. That computation does not supply a uniform spectral bound. [Polarization algebra](../lean/WholeSquarePairSecantGram.lean)

## Exact prime-power allocation

Write \(F_a=a^3,F_b=b^3,F_c=c^3,F_d=d^3\). The rectangle gives a vertical gap and a common sum
\[
 U=F_c-F_a=F_d-F_b,\qquad S=F_a+F_d=F_b+F_c=F_a+F_c+D.
\]
At a prime \(p\) away from \(6Duvmnabcd\), suppose \(k=v_p(e)>0\). From the common-gap identity,
\[
 3u(m-n)(m+n)=-(u-v)(3n^2+u^2+uv+v^2).
\]
One of \(n-m,n+m\) is divisible by \(p^k\). The two cannot both be divisible by \(p\) because \(p\nmid2m\). If \(n\equiv m\bmod p^k\), then \(N_+\) is divisible by \(p^{2k}\) and \(N_-\) is a unit. If \(n\equiv-m\bmod p^k\), the roles reverse. For the divisibility, rewrite \(nu\mp mv=u(n\mp m)\pm m(u-v)\). For the unit, use its residue when \(u=v\). In the first case \(v_p(C_+)=6k,\ v_p(C_-)=0\), and in the second the two valuations are reversed. Equivalently, one sign has zero local naive denominator height and the other contributes \(k\log p\) in the normalization of \(\hat h\). At good reduction the canonical local height makes the same assignment. At every remaining prime the exact gcd rule is
\[
 v_p(C_\pm)=\min\{3v_p(N_\pm),\,2v_p(D)+6v_p(e)\}.
\]
It includes the common divisors before primitivizing the pair. [Divisibility and nonzero opposite residue](../lean/WholeSquarePairSecantGram.lean)

In the \(n\equiv m\) case both endpoints in the second row are congruent to their first-row counterparts. With \(Q_x=a^2+ac+c^2,\ Q_y=b^2+bd+d^2\), the exact relation is
\[
 e\,Q_xQ_y=U(Q_y-Q_x).
\]
At those residues \(Q_x,Q_y,Q_y-Q_x\) are units, because they reduce to \(3a^2,3b^2,3(b-a)(a+b)\). Thus \(v_p(U)=k\). In the other case replace the second pair by \((-d,-c)\). Its step is unchanged, its residues match the first pair and its start difference is \(-S\). Thus \(v_p(S)=k\). At an inert good prime the converse holds for either branch: cubing on units is invertible, so \(p\mid U\) or \(p\mid S\) forces the corresponding endpoint congruence. The two divisibilities are disjoint at such a prime since \(p\mid U,S\) would give \(b\equiv-a\). Hence for the good inert part
\[
 v_p(C_+/C_-)=6\bigl(v_p(U)-v_p(S)\bigr).
 \tag{3}
\]
At split primes the endpoint phases must also match for the cancellation. Across the six lines the \(U\)'s are the common perpendicular gaps. The same \(S\) occurs on transposing the rectangle, and a good prime of \(S\) cancels the subtraction abscissa denominator in both directions. Equation (3) and the gcd rule account for the contributions of these common data to (1). [Quadratic step identity and diagonal sum](../lean/WholeSquarePairSecantGram.lean)

Both local allocations persist with all nine roots over \(\mathbb Q_5\). Use first cube values \(1,8,27\), and vertical starts \(0,5^k,2\cdot5^k\) for the plus cancellation, or \(0,5^k-9,2\cdot5^k\) for the minus cancellation. Take \(k\ge3\). All nine values are units and have cube roots in \(\mathbb Q_5\), since cubing is invertible modulo five and Hensel lifts unit roots. The second row endpoints in the first two columns are congruent to \((1,2)\) or \((-2,-1)\), respectively. The quadratic step relation gives depth \(k\) in both cases. Both tables are positive, distinct and additive in their cube values. This is a local calculation with all six line equations. It supplies no rational nine-root specialization. [Unit table](../lean/WholeSquarePairSecantGram.lean)

## All signed diagonal directions isolate on actual grids

Use \(A_i,B_i\) for the three marks of pairs \(01,02\) and keep the two \(12\)-marks as individual factors. For either triple choose signs \(\epsilon_i\in\{1,-1\}\), with \(\epsilon_0=1\) since simultaneous reversal gives the same direction. Consider the translate obtained by moving \(A_i\) along \(\epsilon_i R\), \(B_i\) along \(\eta_i T\), and allowing each \(12\)-mark to move freely. This is a four-dimensional auxiliary subgroup translate. The two shared-start equations ask for matching ratios of the two normalized first-root coordinates.

On the fixed Fermat model let \(\ell\) be that first-root function. Use the quotient \(E'\) by the order-three subgroup of its flex translates from the unsigned difference argument. The cubed function \(t=\ell^3\) descends and has divisor \(3a_*-3b_*\) with \(a_*,b_*\) distinct points of \(E'[3]\). In either packet write its three projected points as \(Q_i\), and \(d_i=Q_i-\epsilon_i Q_0\). The two functions to compare on \(E'\) are
\[
 F_i(R)=t(\epsilon_iR+d_i)/t(R)\qquad(i=1,2).
\]
Cubing the ratios is necessary for the negative signs to descend. The four support points of \(\operatorname{div}F_i/3\) are the zeros \(b_*,\epsilon_i(a_*-d_i)\) and poles \(a_*,\epsilon_i(b_*-d_i)\).

Any sum or difference of two distinct positive marks of that raw gap lies on its rational twisted curve and is nonzero. Its rational torsion divides six and has no element of order three, as in the earlier unsigned argument. In particular its nine-multiple is nonzero, and its image on \(E'\) is outside the three-torsion subgroup. This proves that the four support points in each ratio are distinct. The only common pole of the two ratios is \(a_*\), and their only common zero is \(b_*\). With equal signs, a coincidence of extra poles or zeros would force two distinct triple marks to differ by the kernel of the quotient. With opposite signs, it would force the sum of two marks to project to \(2a_*\) or \(2b_*\). The preceding torsion test excludes both. [Torsion on the gap curve](WholeSquareLineDifference.md#reconstructing-from-the-two-differences) · [Kernel signed pole and torsion-projection implications](../lean/WholeSquarePairSecantGram.lean)

The image of \((F_1,F_2)\) has normalization \(E'\). In fact the degree to its normalization divides three by the unique common pole, whose order in both functions is three. If the degree were three, the map would be totally ramified at \(a_*,b_*\). Each \(F_i\) would descend to a degree-two function on the normalization, with simple poles and zeros at the images of the two common support points. The other zero and pole would give two further totally ramified points. Their combined ramification with the first two is at least eight, above the Riemann–Hurwitz maximum six for a degree-three map from an elliptic curve. Thus the image has bidegree \((6,6)\) and is birational to \(E'\).

If the two packet images agreed, their common zero and pole would give an isomorphism of their normalizations fixing \(a_*,b_*\). It would preserve the divisor of \(t\), and its finite order would make its multiplier on \(t\) a root of unity. The matched anchor ratio is the positive number \(H_{01}/H_{02}\) strictly below one, so this is impossible. The two distinct images have finite intersection, bounded by 72. At each physical match the triangle equations then give finite choices of the two remaining coordinates as in the full pair chart. Thus the signed diagonal translate meets the fourfold in an isolated point at every actual full grid. [Unsigned quotient and common support argument](WholeSquareLineDifference.md#reconstructing-from-the-two-differences) · [Ramification count in Lean](../lean/WholeSquarePairSecantGram.lean)

## Universal reverse budget and the missing upper estimate

Put \(\mathcal H=\sum_i\hat h(P_i)\) for all eight marks. Let \(\mathcal D_{\epsilon,\eta}\) sum the three signed pair differences \(\hat h(\epsilon_i A_i-\epsilon_j A_j)\) and their three analogues for \(B\). Let \(\mathcal D_*\) be its minimum over the choices of signs. In the signed diagonal translate the maximal minors have absolute value one exactly when they use both \(12\)-coordinates, one \(A\)-coordinate and one \(B\)-coordinate, so \(\Delta=9\). The nonzero five-index Plücker heights are the signed difference of the doubled packet. Summing the mixed coefficient over the three choices of the other packet index gives weights \(15,15,13\) on pairs \(01,02,12\), in both triple packets. The mixed Bézout inequality therefore proves, for each sign choice,
\[
 \mathcal H
 \le 81\bigl(15(D^A_{01}+D^A_{02}+D^B_{01}+D^B_{02})
               +13(D^A_{12}+D^B_{12})\bigr)+O(1).
\]
The notation \(D^A,D^B\) here denotes the signed difference heights. In particular
\[
 \mathcal H\le1215\,\mathcal D_*+O(1),\qquad
 \log Z\le21870\,\mathcal D_*+O(1).
 \tag{4}
\]
For the root estimate, the \(A\)- and \(B\)-marks recover the normalized root entries by ratios of their left and right affine coordinates against the pivot left coordinate. Each such affine coordinate has logarithmic height \(3\hat h(P_i)+O(1)\) by its degree-three hyperplane map. Bounding the height of the projective vector by the sum of its normalized coordinate heights gives \(\log Z\le18\mathcal H+O(1)\). [Mixed-height inequality](WholeSquarePairMixedBezout.md#the-available-absorption-criterion) · [Weights and root budget in Lean](../lean/WholeSquarePairSecantGram.lean)

On each triple the trace on the orthogonal complement of its signed diagonal direction is one third of the sum of the three signed differences, by centering and polarization. The two centers give four orthogonal coefficient directions, regardless of whether the two gap characters coincide. Thus
\[
 \lambda_5+\lambda_6+\lambda_7+\lambda_8\le\mathcal D_*/3 .
\]
The condition \(\mathcal D_*<\mathcal H/108\) is a sufficient test for the spectral threshold \(1/324\). Absorbing the explicit signed-diagonal height inequality itself would require a smaller coefficient, for example \(\mathcal D_*\le(1-\epsilon)\mathcal H/1215\). On that branch (4) gives an absolute bound on \(Z\). In the complementary branch the current inputs give a lower budget for \(\mathcal D_*\) proportional to \(\mathcal H\), with no absolute upper bound on \(Z\).

The sign minimum is itself read from the Gram entries. In one triple it is \(2\sum_i\hat h(P_i)-2\max_\epsilon\sum_{i<j}\epsilon_i\epsilon_j\langle P_i,P_j\rangle\). If none of the entries is zero, the maximum is the sum of their absolute values when their sign product is positive. For negative sign product it is that sum minus twice the smallest absolute value. A zero entry removes that constraint. Thus the individual cheaper secants can be chosen together only when their signs are consistent with one triple of point signs.

There is also a lower bound from the actual cubic twist class. Every nonidentity signed sum or difference in gap \(D\) comes from an affine point on \(Y^2=X^3-432D^2\) over \(\mathbb Q\). After untwisting its cubed abscissa has class \([D]\), since it equals \(X_{\rm raw}^3/D^2\). The cubefree positive representative \(d_0\) of a rational cube class satisfies \(\log d_0\le 3h(X^3)\) by clearing its denominator. Consequently each such signed height is at least \(\log d_0/18-O(1)\). Summing on the two triples gives \(\mathcal D_*\ge(\log d_{01}+\log d_{02})/6-O(1)\), with \(d_{01},d_{02}\) the two positive cubefree gap representatives. This lower bound can rule out the proposed small-residual test when the twist heights are large. It supplies no cutoff for those grids. [Cubefree class height comparison](WholeSquareUniformFamily.md#fields-of-the-actual-elliptic-marks)

Equations (1)–(3) exhibit the missing quantity explicitly. Perfect local cancellation determines which of the two secants pays a given prime. Its depth and sign depend on the perpendicular gap, the common diagonal sum and the split-prime endpoint phases. Their absolute signed sum must be compared to the archimedean secant ratio to force small quadratic residuals. The parallelogram law, shared gap equations and known signed difference reconstruction give (4) and the spectral test. They do not give the needed uniform upper bound for the signed cancellations or a cutoff on the complementary branch. [Spectral test and centering](../lean/WholeSquarePairSecantGram.lean) · [Earlier relative-height scope](WholeSquareLineDifference.md#what-the-relative-theorems-supply)

Lean checks the common-gap secants, divided numerator cancellation, sign residues and step identities, the signed pole implications, the degree-three ramification budget and the mixed-weight arithmetic. The canonical height comparison, valuation application, and geometry of the signed fibres are given in the written argument. [Lean](../lean/WholeSquarePairSecantGram.lean) · [Pins, SHA and kernel transcript](../evidence/WholeSquarePairSecantGram.kernel.log)
