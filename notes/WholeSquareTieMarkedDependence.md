# Dependence of the two marks on either tie

Let \(K\ne0\) be the surviving parity coefficient and \(c=4T(T-1)\) the aligned axial coefficient. Write \(P_r,P_s\) for the repeated and singleton marks on \(E_K:Y^2=X^3+K^2\). Both have infinite order. Translating either by a rational flex leaves their rank modulo torsion unchanged. If \(c\) has any nonzero cube digit at a prime greater than three, marked rank one on \(E_K\) forces **global rational halving of \(P_s\)**. In that case the denominator problem reduces to a single multiple of the primitive generator. The aligned six-mark height theorem acts on \(E_c\), and the two ranks separate in the nonexceptional twist classes. [Parity torsion](WholeSquareParityMordell.md#rank-consequence-and-scope) · [Harmonic reduction of both marks](WholeSquareParityDenominatorSupport.md#a-second-mark-on-either-tie)

## The primitive generator and the half

Let \(\ell>3\) have a nonzero cube digit in \(c\). On the minimal model for the parity twist, \(E_K\) is good at \(\ell\) and its normalized \(K\) is a local cube. If the two marks generate a rank-one subgroup modulo torsion, choose its primitive generator \(R\):
\[
P_r=aR+\tau_r,\qquad P_s=bR+\tau_s,\qquad \gcd(a,b)=1 .
\]
The two integers are nonzero. Rational torsion on the noncubic parity twist is killed by three. Write \(D=\overline{[3]R}\). Harmonic reduction gives \([a]D=\overline{[3]P_r}\) of exact order two and \([b]D=\overline{[3]P_s}=O\). Bézout expresses \(D\) as an integer multiple of \([a]D\). It follows that \(D=[a]D\), \(a\) is odd and \(b\) is even. In particular
\[
 P_s=[2]\bigl([b/2]R+[2]\tau_s\bigr).
\]
The same conclusion holds for either tie and for any choice of rational flex translations of the marked pair.

The common 3-isogeny class adds a conditional congruence. On a tie \([\Pi_H/\Pi_V]_3=1\), so the two classes agree. If this common class is nonzero modulo the torsion class, choose an additive functional to \(\mathbb Z/3\mathbb Z\) which kills the torsion class but detects the two equal values. Its value on \(R\) is nonzero, and hence \(a\equiv b\bmod3\). This allows, for example, the coprime indices \(1,4\). It is compatible with the parity condition. [Isogeny classes and the tie](WholeSquareParityJointDescent.md#a-shared-descent-class)

For a rational singleton \((X_s,Y_s)\), absence of a rational root of the quartic
\[
 Z^4-4X_s Z^3-8K^2 Z-4K^2X_s=0
\]
is an exact obstruction to halving it. Indeed the abscissa of a double is \(Z(Z^3-8K^2)/(4(Z^3+K^2))\). Since \(K\) is noncubic, a rational \(Z\) never has \(Z^3+K^2=0\). Also \(Y_s\ne0\). At a quartic root, set \(V=Z^3+K^2\) and
\[
 W=\frac{V^2+18K^2V-27K^4}{8VY_s}.
\]
The duplication identity gives \(W^2=V\) and \([2]\,(Z,W)=(X_s,Y_s)\). Thus a good reduction of \(P_s\) outside the image of doubling at any one place would certify independence whenever some harmonic prime exists. The harmonic primes themselves put \(P_s\) in the image of doubling in the reduction group.

Failure of rational halving is detectable at good primes, with density \(3/8\). The four halves over the algebraic closure have distinct abscissae, since two opposite points could double to the same target only if \(Y_s=0\). Their abscissae are exactly the roots of the quartic. Galois acts on these halves by a subgroup of the affine group \(\operatorname{AGL}_2(\mathbb F_2)=S_4\). Its linear projection is the full \(S_3\) because the noncubic \(K\) gives the irreducible 2-torsion cubic with nonsquare discriminant \(-27K^4\). The translation kernel is either trivial or all of \(\mathbb F_2^2\), since the projected \(S_3\) is transitive on its nonzero elements. With trivial kernel the image has order six and fixes a point: its normal subgroup of order three fixes a unique point on four letters, which the full image preserves. Therefore absence of a rational half forces image \(S_4\). Its derangements are the six 4-cycles and the three double transpositions. Chebotarev gives singleton reductions with no half at density \(9/24\) outside the finite bad set. The double transpositions already do so at density \(1/8\) while splitting the full 2-torsion. A rational half would reduce at every good prime.

## Exact denominators in the dependent case

Let \(B(Q)\) be the reduced square-root denominator of the abscissa on the cube-free model of the twist. The equalities \([6]P_r=[6a]R\) and \([3]P_s=[3b]R\) remove the torsion. Since \(b\) is even and \(\gcd(a,b)=1\), strong divisibility gives at every prime greater than three
\[
 v_\ell\gcd\bigl(B([6]P_r),B([3]P_s)\bigr)=v_\ell B([6]R).
\]
In fact at a harmonic prime \([6]R\) is formal, and the two individual depths are its depth plus \(v_\ell(a)\) and \(v_\ell(b/2)\), respectively. This follows by the formal logarithm and the two displayed multiples. Their common depth can therefore grow while the two coefficients remain units. The rank-one assumption supplies a varying generator and an exact index, which is the form in which the number-field divisibility theorem applies. [Strong divisibility and moving-generator scope](WholeSquareParityDenominatorSupport.md#what-gcd-results-yield-here)

There is a useful height comparison with no error depending on \(K\). Put \(y_0=Y([3]R)/K\), the ordinate transported to \(Y^2=X^3+1\). This is a rational number. At all harmonic primes it reduces to zero, since \(\overline{[3]R}\) has order two and the parity twist is a local unit. Thus the product of primes greater than three with nonzero \(c\)-digits divides the reduced numerator of \(y_0\). Writing \(c_0\) for the positive cube-free integer representative, and using the ordinate divisor \(3(O)\) on the one fixed split curve, gives
\[
 \log c_0\ \le\ 2h(y_0)+O(1)
 \ =\ 54\hat h(R)+O(1)
 \ =\ \frac{54}{b^2}\hat h(P_s)+O(1).
\]
The constants are absolute. Here \(c_0\) has local exponents one or two, and the omitted primes contribute at most \(2\log6\). A uniform height bound for this primitive generator on dependent tied lifts would suffice for finiteness of that locus. The comparison allows the generator height to grow. [Ordinate heights and the fixed split model](WholeSquareParityTwistGlobal.md#a-sufficient-height-inequality-and-the-full-grid-gap)

## Compatibility of dependence with the real chart and one full local lift

The harmonic condition and the real order alone allow genuinely dependent rational marks on one fixed noncubic twist, even when both sets of marks are realized by full lifts over their respective fields. This uses the existing \(24\)-twist point rather than a search. On \(E_{24}\), take
\[
 R_0=(12,48),\qquad R=-[2]R_0=(-15/4,-183/8),\qquad S=(0,24).
\]
Here \(R\) has infinite order, and at \(61\) it reduces to a nonzero 2-torsion point. Its ordinate has valuation one. In the 2-torsion disk the ordinate is an étale parameter at its lifted centre, so \([2]R\) and \([6]R\) have formal depth one. Multiples of \([6]R\) are dense in the first formal kernel over \(\mathbb Q_{61}\) by the formal logarithm. Hence for \(a\equiv1\bmod6,\ b\equiv4\bmod6\), the points
\[
 aR+S,\qquad bR+S
\]
are dense in their respective residue disks over \(\mathbb Q_{61}\). For the coordinate \(f=(1+Y/24)/2\), these disk centres have \(f=-1\) and \(f=1\) after reduction. The marks share their 3-descent class since the indices agree modulo three. [Exact point](../lean/WholeSquareParityTieHarmonic.lean#L162) · [Formal group and local parameters](https://doi.org/10.1007/978-1-4757-3849-0)

A local open of complete tied lifts maps to a nonempty open in these two disks. Use the already given local chart \(T=1+h,\ L=2h^2,\ x=h\) at \(v_{61}(h)=1\). Its nine cube roots persist for nearby \(T,L\) with \(x=h\) fixed. The surviving twist is locally a cube by the harmonic condition. The \(24\)-twist is likewise a cube at \(61\) by its nonzero 2-torsion reduction, so one can transport continuously and choose the common cubic phase to match the first disk. For openness, the change to parameters \(T,z=(T-1)/(1-TL)\) is invertible there, and then \(z=(T+f)/(f-1)\) is invertible for fixed \(T\). The second ordinate \(g\) is a nonconstant rational function of \(T\) for each fixed ordinary \(f\) near \(-1\), by the companion equation. Its derivative is nonzero away from finitely many \(T\)'s. At an ordinary point of this open the two elliptic ordinates are also étale. The \(61\)-adic inverse function theorem applies. [Companion equation and local chart](WholeSquareParityDenominatorSupport.md#a-second-mark-on-either-tie)

The positive real tie charts for both axis alignments likewise have nonempty open images in \(E_{24}(\mathbb R)^2\), using the real cube scaling of their coefficients and an ordinary point of the same coordinate map. After selecting finite congruences on \(a,b\) to enter the \(61\)-adic open, each of the two integer progressions is still dense on the connected real elliptic curve. The pair can simultaneously enter either prescribed physical real open. These are rational dependent marks with independent **local** reconstructions of the score chart. A single rational \(T,L\) with the global score and nine cell cubes remains an additional requirement. [Both real alignments](WholeSquareParityFrameFiniteness.md#fixed-global-surviving-class-on-normalized-score-values)

## Comparison with the six aligned marks

If \([c]\) lies on the cubic line generated by \([K]\), every nonzero digit of \(c\) is at 2 or 3. Otherwise a harmonic prime outside these two primes would have a nonzero digit for \(c\) and zero digit for \(K\), which is incompatible with \([c]=[K]^j\). There are thus finitely many aligned classes in this exceptional case, and the existing fixed aligned twist theorem gives finitely many primitive tied grids.

Outside that case let \(r_K\) be the rank of the pair on \(E_K\) and \(r_c\) the rank of the actual six marks of `WholeSquareTieAnomalous` on \(E_c\). The two classes are independent. In a common splitting field over \(\mathbb Q(\zeta_3)\), choose an automorphism rotating one twist by \(\zeta_3\) and fixing the other. Any relation modulo torsion between the normalized blocks separates, by subtracting this conjugate and using the isogeny \(\zeta_3-1\). Thus the rank of all eight normalized marks is \(r_K+r_c\). Each rank is positive. For the aligned block the anchor on \(E_c\) is \((c,c(2T-1))\), of infinite order for noncubic \(c\). Consequently joint rank at most two forces \(r_c=1\), and the old index-five theorem gives absolute height and finiteness in this joint layer, also covering the finitely many exceptional aligned classes above. [Aligned height theorem](WholeSquareTieAnomalous.md#finite-families-of-the-remaining-graphs) · [Finite class theorem](WholeSquareTieDemjanenko.md#descent-on-the-full-profile)

Marked dependence on \(E_K\) alone puts no upper bound on \(r_c\). Adding the two parity marks to the six aligned marks keeps the three moving vertical coordinates in a translate of \(E^3\) through every physical point, since the parity marks depend only on the profile. At joint rank \(r_K+r_c\ge3\), this vertical curve is anomalous at the index \(8-(r_K+r_c)\). This includes \(r_K=1,\ r_c=2\). At \(r_c=2\) the aligned index-four analysis nevertheless reduces the possible infinite residue to a finite list of fixed low-genus full-lift graph curves. [Vertical criterion](../lean/WholeSquareTieAnomalous.lean) · [Fixed graph curves](WholeSquareTieRankTwoCurves.md)

### The dependent part of the fixed rank-two residue

On each such full-lift curve adjoin the cube root of the surviving coefficient \(K\), using the normalization in which the repeated root score is one. The resulting components and their images \(I\) under the two normalized parity marks in the fixed \(E^2\), for \(E:Y^2=X^3+1\), are fixed. Every physical pair uses the real cube root, so its image has bounded degree, at most three over a fixed field of definition. A fixed ordinate pair \((f,g)\) has finite profile fibre. The companion equation is a cubic in \(T\) with constant term \(-f^2\ne0\), after which \(z=(T+f)/(f-1)\) and \(L=(1-(T-1)/z)/T\). The full primitive fibre of each profile is finite. Thus a constant image contributes finitely many grids. [Companion equation](WholeSquareParityDenominatorSupport.md#a-second-mark-on-either-tie) · [Full profile fibres](WholeSquareTieDemjanenko.md#descent-on-the-full-profile)

For a nonconstant image \(I\), rank one places each point in an algebraic subgroup of dimension one in \(E^2\), by clearing torsion in a primitive relation. At index one the only possible positive-dimensional anomaly of \(I\) is its containment in an elliptic coset. If \(I\) is not such a coset, Habegger on the fixed \(E^2\) and Northcott give finitely many dependent pairs, hence finitely many dependent grids on that curve. [Height theorem](WholeSquareTieAnomalous.md#height-theorem-and-common-descent)

If \(I\) is an elliptic coset with infinitely many physical pairs, conjugation preserves it since those pairs are real and dense on \(I\). Its direction is therefore given by coprime integer indices \(a_0,b_0\), via \(R\mapsto([a_0]R,[b_0]R)\): conjugation fixes the slope in \(\mathbb Q(\zeta_3)\). The quotient \(D=[b_0]P_r-[a_0]P_s\), evaluated on the split curve, is constant on \(I\). For any dependent pair of primitive indices \(a,b\), one has \(\hat h(D)=(b_0a-a_0b)^2\hat h(R)\). If \(D\) has infinite order, this bounds \(\hat h(R)\) by the one fixed height \(\hat h(D)\). The earlier numerator estimate gives a finite aligned class menu and finiteness of this residue.

If \(D\) is torsion, the two primitive index pairs agree up to simultaneous sign. A possible infinite residue then has \(a_0\) odd, \(b_0\) even and nonzero, after omitting the finite set of grids with no harmonic prime. In particular its two ordinates must have degree ratio
\[
 \frac{\deg g}{\deg f}=\left(\frac{b_0}{a_0}\right)^2 .
\]
Their degrees on the splitting curve are each the degree of its map to \(I\) times the degree of the corresponding elliptic multiplication and times the common ordinate degree three. Pullback from the full-lift curve multiplies both by the same degree. The same test applies to sign changes or flex translations. At the permitted fixed profile nodes the index ratio also controls the leading coefficients of the two marks. The resulting contact cubic and the degree bounds on the abelian profile plane exclude all low-genus components in this dependent case. Thus the dependent layer at aligned rank at most two is finite on both ties. [Fixed-curve exclusion](WholeSquareTieCosetContact.md)

## Exact remaining inputs

Outside the finite aligned-class case, any possible dependence is confined to the lifts with a rational root of the singleton halving quartic. Beyond aligned rank two, dependence inside that subset still requires a finiteness argument. A finite aligned cube-class menu on the tied lifts with a rational singleton half would suffice. The numerator bound for \([3]R\) specifies another sufficient target on that layer. On the independent layer one still needs support control for the nonneutral primes of \(c\) inside the common denominator, or directly a finite aligned class menu. For any independent points \(P,Q\) and any finite set of good primes, one can take an integer \(n\) divisible by the orders of both reductions at all those primes. The pair \([n]P,[n]Q\) remains independent and both denominators contain the entire set. A bound for the marked grids must use their lift constraints.

For all grids the current exact menu criterion uses the finite aligned \([c]\) menu on the ties and the two parity menus on the strict chamber. A bound for the joint rank-one layers or an independence theorem for the tied pair leaves those arithmetic support conditions open. [Full-grid menu transfer](WholeSquareParityFrameFiniteness.md#the-albanese-of-the-fixed-class-tie-including-all-nine-roots) · [Limits of elliptic gcd bounds](WholeSquareParityDenominatorSupport.md#what-gcd-results-yield-here)

Lean checks the primitive-generator reduction, the halving and index identities, the 3-descent congruence, the neutral-class implication, the dimension tests, the finite companion fibres in \(T\), and the quotient coefficient on a rank-one pair. The height theorem, real and local analytic arguments, and their application to the full chart are written proofs. [Lean](../lean/WholeSquareTieMarkedDependence.lean) · [Pinned audit](../evidence/WholeSquareTieMarkedDependence.kernel.log)
