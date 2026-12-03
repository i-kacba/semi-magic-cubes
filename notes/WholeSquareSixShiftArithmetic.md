# Rational classification and the six bands of a full grid

Consider the three rational equations
\[
 r^3+2=3x^3,\quad s^3+2=3y^3,\quad (rs)^3+2=3z^3 .
\]
The three shifts give points on \(E:Y^2=X^3+9\), with \(B=(3,6)\) and \(T=(0,3)\). The characters at 2 and 3 determine the rational group modulo tripling. The six-band classification also uses the growth of the reduced abscissa denominators on this curve.

## The rational 3-isogeny descent

Away from the flex, use the character \(P\mapsto v_p(Y(P)-3)\bmod 3\). At \(T\) use \(-v_p(6)\bmod 3\), and at the identity use zero. The chord-intersection identity makes each character additive. Since \((Y-3)(Y+3)=X^3\) and the two factors differ by 6, all the characters outside 2 and 3 vanish. Equality of the two remaining digits for \(P,Q\) gives either \(P=Q\) or rational \(u,v\) with \(v^3-u^3=6\) and \(X(P-Q)=uv\). [Rational flex characters](../lean/WholeSquareSixShiftKummer.lean)

Set \(x=18/(v-u)\), \(y=27(v+u)/(v-u)\). Then \(y^2=x^3-243\) and the dual isogeny sends the abscissa to \((x^3-972)/(9x^2)=uv\). Write \(V^2+243D^6=A^3\) on this dual curve, with \(\gcd(V,D)=1\). Successive divisibility by 3 excludes \(3\mid V\), and reduction modulo 8 excludes \(2\mid V+27D^3\). Conjugate-factor extraction in the Eisenstein integers now gives an actual cube \(V+9D^3+18D^3\zeta=(a+b\zeta)^3\). Its imaginary coefficient and norm give a rational point \((s,t)\) on \(E\) with \(x=(s^3+36)/s^2\). The composition of the two abscissa maps is the tripling formula. The two possible ordinates correspond to the two signs of the preimage. Thus points with equal digits differ by a triple, and ten points cannot have distinct digits. The nine representatives distinguished by reduction modulo 7 attain this bound. [Dual local conditions and cube extraction](../lean/WholeSquareSixShiftDual.lean) · [Tripling and the bound of nine](../lean/WholeSquareSixShiftIsogeny.lean) · [Nine distinct cosets](../lean/WholeSquareSixShiftWeakThree.lean)

## The duplication constant and saturation

For coprime integers \(a,b\), \(b>0\), let \(M=\max(|a|,b)\). The doubling forms are \(F=a(a^3-72b^3)\), \(G=4b(a^3+9b^3)\). A common divisor divides 36. Away from 2 and 3, vanishing of both reduced forms contradicts the Bézout identity for \(a,b\). Modulo 8 or 27, simultaneous vanishing forces both coordinates divisible by 2 or 3, respectively. Over the ordered integers one has
\[
       2M^4\le5\max(|F|,|G|),\qquad \max(|F|,|G|)\le73M^4 .
\]
For an affine point the new reduced height \(M'\) satisfies \(M^4\le90M'\) and \(M'\le73M^4\). Thus the error in doubling the naive logarithmic height quadratically is at most \(7/2\). The sequence \(4^{-k}h_0(2^kP)\), where \(h_0=\frac12\log_2 M\), has consecutive differences bounded by \((7/8)4^{-k}\). It converges to a height \(H(P)\) with \(|H(P)-h_0(P)|\le7/6\). The abscissa of \(4B\) is \(497145/238144\). Since \(2^{18}<497145<2^{19}\), one gets \(1/3<H(B)<2/3\). [Duplication](../lean/WholeSquareSixShiftDuplication.lean) · [Point group and height](../lean/WholeSquareSixShiftArithmetic.lean)

Quadratic scaling of this limit follows from a bound on the pair of abscissae of \(P+Q,P-Q\). Write the two input abscissae as \(a/b,c/d\) and put \(S=ac,T=ad+bc,U=bd\). The homogeneous product, sum and common denominator of the two output abscissae are
\[
  S'=S^2-36TU,\qquad T'=2TS+36U^2,\qquad U'=T^2-4SU.
\]
The product of the primitive integer linear factors for the two output roots has content one. The displayed coefficient vector is therefore an integer multiple of the primitive quadratic's coefficient vector. For any two reduced rational roots, the product of their heights is at most twice the maximum absolute coefficient of their primitive quadratic. For distinct input abscissae the resulting bound is \(M(X(P+Q))M(X(P-Q))\le146(M(X(P))M(X(Q)))^2\). Equal abscissae use the doubling bound. This proves \(h_0(P+Q)+h_0(P-Q)\le2h_0(P)+2h_0(Q)+4\). The doubling limit removes the constant. Applying the inequality to \(P+Q,P-Q\) gives the reverse inequality. The exact parallelogram law and integer quadratic scaling follow. [Symmetric height bound](../lean/WholeSquareSixShiftSymmetricHeight.lean) · [Construction of the height](../lean/WholeSquareSixShiftCanonical.lean)

If \(B=mG+jT\) and \(|m|\ge2\), then \(H(G)<1/6\) and \(M(X(G))\le6\). The curve equation gives \(X=a/D^2, Y=c/D^3\), so \(D\le2, |a|\le6, |c|\le29\). In lowest terms only \(D=1\) and \(a=-2,0,3,6\) occur. The points above those abscissae are accounted for by \(\pm(B+T),\pm T,\pm B,\pm(B-T)\). Their heights are either zero or \(H(B)\), ruling out \(|m|\ge2\). [Saturation](../lean/WholeSquareSixShiftSaturation.lean)

There is also a descent starting from the weaker quotient-cardinality input. Over \(\mathbb F_7\) every group element is killed by 3. The nine points \(iB+jT\) for \(0\le i,j<3\) have distinct reductions, hence represent nine distinct rational classes modulo tripling. The computed upper bound now gives \(Q=iB+jT+3R\), with \(i\in\{-1,0,1\}\) after balancing the residue. The parallelogram law and nonnegativity give
\[
       9H(R)\le 2H(Q)+2H(B) < 2H(Q)+4/3.
\]
If \(H(Q)>1/5\), this implies \(135H(R)+1\le135H(Q)\). Induction on an integer upper bound for \(135H(Q)\) terminates. In the base case \(H(Q)\le1/5\), the height comparison and \(7^5>2^{14}\) give \(M\le6\), with all the points already in \(\langle B,T\rangle\). This proves generation by the named points from the bound on the tripling quotient. [Descent from nine quotient classes](../lean/WholeSquareSixShiftWeakThree.lean)

## Which coset contains a shift

Attach \(P=(3rx,3(r^3+1))\) to a rational shift. At 7 and 13 the form \(a^3-3b^3\) has only the trivial zero. A primitive common denominator in \(r=a/c, x=b/c\) must therefore be a unit at either prime. The abscissa and ordinate of \(P\) reduce directly, and the good reduction homomorphism takes \(nB+jT\) to the same combination over the finite field.

| Prime | Period used for \(B\) | Possible ordinates of a shift | Restriction on its indices |
|---|---:|---|---|
| 7 | 3 | 6 | \(n\equiv1\pmod3\) |
| 13 | 21 | 1, 3, 6 | If \(n\equiv1\pmod3\), then \(j\equiv0\pmod3\) |

The two finite tests prove the required forward parametrization without an additional chart-image assumption. The homogeneous recurrence computes \((Y(nB)-3)/3\) for every nonzero signed index. For \(k\ge2\), the next chord has nonzero horizontal difference because both points of abscissa 3 have height \(H(B)\), while \(H(kB)=k^2H(B)\). A zero reading would put \(nB=T\), again excluded by its height. [Finite-field checks](../lean/WholeSquareSixShiftResidues.lean) · [Reading on the actual group](../lean/WholeSquareSixShiftClassification.lean)

## Multiplication at infinity

Write \(D(P)=\sqrt{\operatorname{den}X(P)}\). For any prime \(p\), including 2 and 3, \(O\) together with the points satisfying \(p\mid D(P)\) forms a subgroup. For an affine point in this subgroup use \(t=-X/Y,\ w=-1/Y\). Then \(w=t^3+9w^3\), \(v_p(w)>0\) and \(v_p(t)=v_p(D(P))\). Set \(t(O)=0\).

For points with parameters \((t,w),(u,v)\), put
\[
 L=\frac{t^2+tu+u^2}{1-9(w^2+wv+v^2)},\qquad N=w-Lt .
\]
The denominator is a unit at \(p\). For a nonvertical chord or tangent the three affine abscissae and their elementary symmetric functions give
\[
 t(P+Q)-t(P)-t(Q)=\frac{27L^2 N}{1+9L^3}.
\]
Identity points and vertical chords give zero correction. If \(t,u\in s\mathbb Z_{(p)}\) with \(v_p(s)>0\), then \(L\in s^2\mathbb Z_{(p)}\), so the correction belongs to \(s^3\mathbb Z_{(p)}\). Induction gives \(t(kQ)=ks+s^3h\) with \(s=t(Q)\) and \(h\) integral at \(p\). For prime \(k=\ell\) the leading term has strictly smaller valuation than any nonzero error term, since \(v_p(\ell)\le1<2v_p(s)\). If \(\ell Q\ne O\), this proves \(v_p(D(\ell Q))=v_p(D(Q))+v_p(\ell)\). If \(\ell Q=O\), its denominator is 1. [Local parameter and chord identity](../lean/WholeSquareSixShiftParameter.lean) · [Prime multiplier](../lean/WholeSquareSixShiftGrowth.lean)

## From a prime power to all six bands

Choose \(j=0\) if \(|X(nB)|\le10\), otherwise take \(j=1\) using \(X(P-T)=6(Y+3)/X^2\). The verified height comparison gives
\[
 \log_2 D(nB-jT)\ge n^2H(B)-19/6,\qquad
 \log_2 D(mB-iT)\le m^2H(B)+7/6.
\]
For each prime \(\ell\mid n\), the admissibility condition implies \(\ell^2\equiv1\pmod3\), so \(j\ell\) is a valid child translate. For each prime power dividing the chosen denominator, the order of the class of \(3B\) modulo the subgroup at infinity determines the alternative. If its order is \(|n|\), reduction detects the reading at \(n\) and excludes every shorter admissible index. Otherwise one removes a prime factor \(\ell\) and uses the denominator of the translated child at \(n/\ell\). The values \(D(2B)=4\) and \(D(3B)=21\) handle the two bad primes in the isolation case. [Subgroup at infinity](../lean/WholeSquareSixShiftInfinity.lean) · [Residues of the reading](../lean/WholeSquareSixShiftReduction.lean) · [Prime-power alternative](../lean/WholeSquareSixShiftLocal.lean) These concrete denominators instantiate the earlier isolating-prime theorem. The exact bounded enumeration then gives \(r=1\) or \(s=1\). The two small ratios of a real positive distinct grid are strictly below 1. Applying the same argument to the transpose treats all three column bands as well as all three row bands. The question whether the ninth exact cube bounds the union of prime supports on at least one band stays open. [Denominators](../lean/WholeSquareSixShiftDenominators.lean) · [Six-band implication](../lean/WholeSquareSixShiftClassification.lean)

## The nine shared classes on a full grid

For a sorted positive distinct integer root grid satisfying the additive cube equations, take the three pairs of rows and three pairs of columns. For each of their nine rectangles let \(d_{ij}\) be the positive cubefree representative of \(q_{ij}^3+2\), where \(q_{ij}\) is its ordered cross ratio. Each \(d_{ij}\) occurs on both a row band and a column band. On a given band the three prime supports cannot all coincide. Each representative is cubefree and differs from 1. A prime distinguishing two supports, followed by any prime in the support it misses, witnesses a nonzero two-by-two determinant of valuation digits modulo 3. Thus two classes are linearly independent on every band. The proof uses the product relation on each row band and on the transpose. Positive common scaling preserves the ratios, which extends the primitive result to every sorted integer grid. [Full-grid theorem](../lean/WholeSquareSixShiftClassification.lean)

For a row band \(i\), let \(R_i\) be the cubefree part of the product of the radicals of its three \(d_{ij}\). Define \(C_j\) on the column bands by the same rule. At a prime outside 2 and 3, \(p\mid R_i\) is equivalent to membership in the union of the three supports on row band \(i\). Applying this on both axes gives
\[
             d_{ij}\mid \bigl(6\gcd(R_i,C_j)\bigr)^2 .
\]
Consequently a uniform bound \(L\) on the three crossing gcds along some band of every candidate gives a bound \((6L)^2\) on its three cubefree classes. Conversely a bound \(K\) on the three classes gives a bound \(K^3\) on the three gcds. The existence of such a uniform bound from all nine grid entries remains open. [Canonical classes, divisibility and cutoff equivalence](../lean/WholeSquareSixShiftShared.lean)

## Kernel replay

verification machine checked the classification with Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The checkout pins are formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The transcript records all 193 named theorem and lemma declarations in the 20 modules below. Across their `#print axioms` reports the only axioms are `propext`, `Classical.choice` and `Quot.sound`. The eight-cell construction in the earlier Bands module takes an arm-growth hypothesis. The six-band classification and crossing divisibility apply directly to every candidate grid. [Kernel transcript](../evidence/WholeSquareSixShiftArithmetic.kernel.log)

| Module | Declarations | Source SHA-256 |
|---|---:|---|
| [WholeSquareFourCubeEisenstein](../lean/WholeSquareFourCubeEisenstein.lean) | 2 | `85021be2b4e1a911a557b82e0e10cd96ea97241be67baabffc7cac1e5c5c02d8` |
| [WholeSquareSixShiftBands](../lean/WholeSquareSixShiftBands.lean) | 44 | `0ebb66e81392304a42dd77aafbd71a5e004d1c1994fe3297b12ccceb05aaf4fe` |
| [WholeSquareSixShiftDuplication](../lean/WholeSquareSixShiftDuplication.lean) | 7 | `c289ea08fdca033ee923f04d8056dafea39e3dd8ffaf234e6a56c5d5e2d30a21` |
| [WholeSquareSixShiftArithmetic](../lean/WholeSquareSixShiftArithmetic.lean) | 14 | `f88142dfc2fdab7144ab2daf35b28f8d7e7fa9b03744de9a7cf64c334aca282a` |
| [WholeSquareSixShiftSaturation](../lean/WholeSquareSixShiftSaturation.lean) | 10 | `bbdd4690940045dbfc62cd3674fd93c41963a4748e2756e967d32a5c8ed869b4` |
| [WholeSquareSixShiftDenominators](../lean/WholeSquareSixShiftDenominators.lean) | 7 | `3119fb1027c4fe4ffeab3f68e69191b956b34f9424de514b32a11552d3584c10` |
| [WholeSquareSixShiftResidues](../lean/WholeSquareSixShiftResidues.lean) | 8 | `10f2250a5b88e9ea8355f80731e6bb8dbcb61b4a590aa61d149fbad7619ee7d6` |
| [WholeSquareSixShiftSymmetricHeight](../lean/WholeSquareSixShiftSymmetricHeight.lean) | 7 | `ba7a229ae1b02f0471401d818ce15c83178aee9835de139ad104169e913f3484` |
| [WholeSquareSixShiftCanonical](../lean/WholeSquareSixShiftCanonical.lean) | 12 | `15968d2f64d025fd0a856f8b2ec86701a2b9f790cd86ccbc87a41c23ab7791d5` |
| [WholeSquareSixShiftWeakThree](../lean/WholeSquareSixShiftWeakThree.lean) | 13 | `bf0f3ac377cac00807ec5eb4c1163ca62e28d8fc48c7d578f4597938dea32a83` |
| [WholeSquareSixShiftKummer](../lean/WholeSquareSixShiftKummer.lean) | 15 | `66ca5ee95ddd9e1938f093e9dcb7b3d99382aa819f1795d01a1ebcd7c544923d` |
| [WholeSquareSixShiftDual](../lean/WholeSquareSixShiftDual.lean) | 4 | `a2bb2bccf713e88b4713360cca9185f0062cb6328d56f773829c9bb6faf7a6e0` |
| [WholeSquareSixShiftIsogeny](../lean/WholeSquareSixShiftIsogeny.lean) | 5 | `d1d8587128a73e06c53ae9d77cced90d5d020275fbd153b7bcd89ffde67a0580` |
| [WholeSquareSixShiftReduction](../lean/WholeSquareSixShiftReduction.lean) | 5 | `c038deae98f6a614019c9a2f763afff12fbdc1995b5dcdf60ce09a3502b3211a` |
| [WholeSquareSixShiftInfinity](../lean/WholeSquareSixShiftInfinity.lean) | 4 | `4a8ce192f6ffece7e9697bb74f555f91a8c3ed42824471942412fd111903c1e8` |
| [WholeSquareSixShiftLocal](../lean/WholeSquareSixShiftLocal.lean) | 4 | `b8b81157f8854a2cc9138704e5f25834ef537b0afb90f612a5841865ef2b47bd` |
| [WholeSquareSixShiftParameter](../lean/WholeSquareSixShiftParameter.lean) | 4 | `3d1d6119a626b888d1da14171bef92710fa7ccaf6882727a3e420436a7830e60` |
| [WholeSquareSixShiftGrowth](../lean/WholeSquareSixShiftGrowth.lean) | 3 | `295c8d455f18e2d7914ec74f24e176067224adc0f929e3d6fd0cb2dc6fdeb48a` |
| [WholeSquareSixShiftShared](../lean/WholeSquareSixShiftShared.lean) | 12 | `cbcc811be2e57d8c929086f971cc60d8daacfe53106f243cb2edd5d42d1c5d64` |
| [WholeSquareSixShiftClassification](../lean/WholeSquareSixShiftClassification.lean) | 13 | `d4950b8d1a82d7f7204eba4033da6de69c972fdce90ab7d538f4a6c5a0650b87` |

From the shared compute directory in the original environment, run `nice -n 10 bin/slot bin/build-module WholeSquareSixShiftClassification`. The transcript SHA-256 is `e7c5dc07a771e64526322f0755f323f038f63542949f35a5986eb644064c0821`.
