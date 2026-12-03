# Audit of independence from a shared sextic denominator prime

For three roots \(x,y,z\) of a shifted row, fix signed gaps \(h=y^3-x^3\) and \(k=z^3-x^3\) with \(hk(k-h)\ne0\). The three choices of denominator use this formula after permuting the root columns. Let \(u=xy/z\), \(v=2x^3+h-u^3\), \(s=1/u\), and \(B=v s^3\). Our hypothesis at the chosen prime \(p\) is \(h,k\in\mathbb Z_p\). It holds after division by the content of a marked integral line, where the normalized marked line has integral roots. A prime of the root denominator of a shifted row then gives \(v_p(x)=v_p(y)=v_p(z)=-a\) for some \(a>0\). Indeed two cubes differing by a \(p\)-integral number have equal valuations if one is nonintegral. In particular \(v_p(s)=a\).

## The infinity branch and its logarithm at every prime

On the sextic \(v^2=u^6+(4k-2h)u^3+h^2\), the actual row satisfies
\[
 B-1=s^3\left[h+2(k-h)(x/z)^3\right].
\]
It lies on the plus branch at infinity, including for negative signed gaps. At odd primes the two square roots of \(1+(4k-2h)s^3+h^2s^6\) have distinct unit residues. At \(2\) the displayed bound is \(v_2(B-1)\ge3a\), so the residue modulo \(4\) distinguishes the two signs. Thus the infinity base point stays the same for all denominator poles, including the reflected choice. Two shifted rows on this branch with the same \(s\) have the same \(v\), and then the same start \(x^3\), so their \(s\)'s differ for distinct shifts. [Pole equation](../lean/WholeSquareSexticDenominatorAudit.lean) · [Three signed sextics](../lean/WholeSquareSexticDenominators.lean)

The chart variable \(T_0=x^3s^3\) simplifies the coefficient proof. With \(w=s^3\), it satisfies
\[
 T_0^2+(hw-1)T_0-kw=0,\qquad T_0=\frac{x^3+k}{x^3+h}.
\]
Thus the actual branch has \(T_0\equiv1\bmod p\), including at 2. At \(w=0,T_0=1\) the derivative in \(T_0\) is 1, so recursion gives \(T_0\in1+w\mathbb Z_p[[w]]\), with no division by a nonunit. The other root reduces to 0. Consequently \(B_+=2T_0+hw-1\) and its inverse are integral series. This proves integrality even at 2 of all \(c_n\) in \(1/B_+=\sum_{n\ge0}c_n s^{3n}\), where \(c_0=1\) and \(c_1=h-2k\). The algebraic chart is already checked in the author's module. [Integral infinity chart and valuation estimate](../lean/WholeSquareShiftDisk.lean)

Let \(I_0=\int_0^s ds/B_+(s)\) and \(I_1=\int_0^s s\,ds/B_+(s)\), with integrals defined by termwise integration. Put
\[
 A(s)=I_0(s)/s,\qquad D(s)=2I_1(s)/s^2 ,
\]
using their series at zero. Both are 1-Lipschitz on \(p\mathbb Z_p\) and \(\equiv1\bmod p\). For \(s,t\in p\mathbb Z_p\) the divided difference of \(s^{3n}-t^{3n}\) has depth at least \(3n-1\). The losses from integration are \(v_p(3n+j)\le 2n\le3n-1\) for \(n\ge1\) and \(j=1,2\). At \(3\) there is no loss. The divided-difference series converge since the denominator losses are logarithmic in \(n\). The unit claim follows from nonexpansion and the value 1 at zero.

In particular division by \(A\) is harmless. The function \(2I_1/I_0=s D(s)/A(s)\), extended at zero, is an isometry of this disk. After putting two instances over the common denominator \(A(s)A(t)\), their divided difference has residue 1. This establishes noncollinearity of the two log vectors for nonzero distinct \(s,t\). At \(p=2\) the isometry is for the doubled ratio, and cancellation of 2 takes place in the field. [Divided difference and exponent bounds](../lean/WholeSquareSexticDenominatorAudit.lean)

Writing \(R=2I_1/I_0\), the determinant of the two log vectors is \(stA(s)A(t)(R(t)-R(s))/2\). Its exact valuation is
\[
 v_p\bigl(I_0(s)I_1(t)-I_0(t)I_1(s)\bigr)
 =v_p(s)+v_p(t)+v_p(t-s)-v_p(2).
\]

## Identifying the group logarithm without good reduction

Consider a root \(\tau^3=h\) in a finite extension of \(\mathbb Q_p\). It is integral there. In the elliptic map of the sextic, write \(\kappa=4(k-h)/h\) and transform coordinates on \(Y^2=X^3+(3X-\kappa)^2\) by
\[
 x_E=\tau^2 X/4,\qquad y_E=\tau^3(Y-3X+\kappa)/8.
\]
The transformed curve is \(y_E^2+3\tau x_Ey_E-(k-h)y_E=x_E^3\), an integral Weierstrass equation even at bad places and at \(2,3\). If \(d=k-h\), the marked plus infinity maps to \(T=(0,d)\). Let \(Q=\phi_\tau(P)-T\) on this integral model. The chord through \(\phi_\tau(P)\) and \(-T=(0,0)\) has slope \(\lambda=y_E/x_E\), and putting \(L=\lambda s\) gives
\[
 L=\frac{1+B_+(s)+h s^3}{2(1+\tau s)}=\frac{T_0+h s^3}{1+\tau s},\quad
 x_Qs^2=L^2+3\tau Ls-x_Es^2,\quad
 -y_Qs^3=(L+3\tau s)x_Qs^2-ds^3 .
\]
On \(p\mathcal O\), where \(\mathcal O\) is the extension valuation ring, each scaled expression is an analytic unit with constant term 1. The expression using \(T_0\) gives the unit directly at \(2\). Hence the formal parameter \(-x_Q/y_Q\) is \(s\) times a quotient of analytic units, and belongs to the identity formal group for the whole disk. The formal logarithm on this group is a homomorphism, and its power series converges on this disk. Good reduction or injectivity of this logarithm on the full formal group is unnecessary.

The invariant differential of the transformed equation pulls back to \((1-\tau s)ds/B_+(s)\), using the known pullback on the unscaled model. Translation does not change it. Since the elliptic formal logarithm is given by one convergent series on this entire disk and vanishes at zero, its value on \(Q\) is
\[
 \log Q=I_0(s)-\tau I_1(s).
\]
This formal group step makes the derivative-to-log implication valid at bad places also. Using only equality of derivatives of locally analytic functions on \(\mathbb Q_p\)-points would leave a locally constant ambiguity. [Scaled model and chord algebra](../lean/WholeSquareSexticDenominatorAudit.lean) · [Pullback and trace isogeny](WholeSquareShiftCurve.md#trace-zero-genus-two-jacobian-and-the-extreme-choice) · [Elliptic formal groups, Silverman, Chapter IV](https://doi.org/10.1007/978-0-387-09494-6)

A torsion integer combination of the two Abel images maps to torsion under both conjugate elliptic maps. Its logarithms therefore vanish for both \(\tau\) and a different conjugate \(\sigma\), even if the two \(p\)-adic roots have the same residue. Subtraction gives a relation on the \(I_1\)'s and substitution a relation on the \(I_0\)'s, forcing both integer coefficients to be zero by the isometry. When \(h\) is a noncube, the map to the trace-zero factor preserves this independence. For a positive marked cube triple the noncube hypothesis follows by Fermat's theorem at exponent three for the two roots defining \(h\). An integral relation in its image inside \(E(\mathbb Q(\tau))\) would extend to the same relation at all conjugates. Equivalently, the finite kernel of the trace-zero isogeny preserves independence modulo torsion. The group trace itself kills these translated points. The sum of the conjugate abscissae is a rational function. This proves independence in all three sextic Jacobians and their trace-zero factors if the two shifted rows share a denominator prime after the integral gap normalization. The argument also proves nontorsion of an individual marked image with a denominator prime, by comparing its two conjugate logs. [Linear algebra of the two embeddings](../lean/WholeSquareSexticDenominatorAudit.lean)

The rank is at least two on each of the three sextic Jacobians, so the usual genus-two Chabauty rank inequality fails in this range. For a fixed simple Jacobian with \(\operatorname{End}_{\mathbb Q}J=\mathbb Z\), independence also makes the cyclic subgroup generated by the pair in \(J^2\) Zariski dense. A mixed proper rational subgroup would give a scalar relation modulo torsion, and a coordinate subgroup would force one mark to be torsion. This supplies the density premise of the fixed-model conditional gcd argument. Its height constants still depend on the sextic. [Fixed-model hypothesis and scope](WholeSquareSexticCrossOverlap.md#a-conditional-fixed-model-gcd-theorem)

## Verifiable replacements for a common denominator prime

One extra range is available by changing the common scale. Fix a prime \(p\) and \(r=\lfloor\min(v_p(h),v_p(k))/3\rfloor\). If both starts have root valuations less than \(r\), rescaling all roots by \(p^{-r}\) keeps the gaps integral at \(p\) and puts both rows into the common pole disk. The two sextic equations before and after scaling are rationally isomorphic by \(u\mapsto p^{-r}u,\ v\mapsto p^{-3r}v\). This allows a common log test even when the displayed widths have disjoint support.

In integral grid coordinates, let \(m_i\) be the root content of row \(i\). When the common gaps are divided by \(m_i^3\), the root denominator of row \(j\) is \(m_i/\gcd(m_i,m_j)\), by taking the maximum of the three denominator valuations. Thus a common denominator prime for the other two rows occurs exactly when \(v_p(m_i)\) is strictly largest among the three contents. The rescaling test more generally applies to any pair \(j,k\) with \(\max(v_p(m_j),v_p(m_k))<r\) in the original integral coordinates. Both tests are independent of the order of the three columns, since the ideals generated by the two signed gaps agree under all permutations.

For truly disjoint widths, use two reduction places whose residue characteristics may differ. Let \(P,Q\) be the two images after subtracting \(T\). At the first place suppose \(\overline P=0\), and at the second \(\overline Q=0\). For a single auxiliary prime \(\ell\), check that the first \(\overline Q\) and the second \(\overline P\) both have order divisible by \(\ell\). Then a primitive relation \(aP+bQ\) that is torsion of order prime to \(\ell\) would imply \(\ell\mid b\) at the first place and \(\ell\mid a\) at the second. This contradicts coprimality. Dividing the coefficients of any relation by their gcd preserves torsion of the resulting sum. One can choose \(\ell\ge5\) and apply the existing no-\(\ell\)-torsion argument to the trace-zero subgroup of \(E(\mathbb Q(\tau))\) for the non-Galois cubic field. The source group of the reduction test can be this subgroup, since both translated images have trace zero. More generally use an explicit prime-to-\(\ell\) torsion bound. The reductions are finite certificates. For example, the discriminant of the integral model above is \(27k(h-k)^3\), so \(p\nmid3k(k-h)\) gives a good place for this test. Each pole at a good place reduces to zero after subtracting \(T\).

The two order conditions at the common auxiliary prime remain to be checked on a full grid with disjoint widths. An unconditional independence statement for that range remains open. [Two-place obstruction](../lean/WholeSquareSexticDenominatorAudit.lean) · [Torsion over the cubic field](WholeSquareShiftCurve.md#an-all-shape-rank-lower-bound-from-torsion)

For each selected place, first transport the marks from the rational model \(E\) to \(E'\), then reduce. If the smooth reduced curve has \(M\) points, the order of the surviving mark \(R\) is divisible by \(\ell\) exactly when \([M/\ell^{v_\ell(M)}]R\ne0\). The residue fields are those of the selected primes of \(\mathbb Q(\tau)\), and may be extension fields. This test needs a point count and one multiplication at each place.

## Verification

Lean checks the pole and chord identities, the integral scaling, the isometry's residue algebra, the dyadic exponent bound, the two-conjugate linear system and the group argument for the two-place test. The check used Lean 4.33.1 in the original environment through the shared slot, with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The source SHA-256 is `22aab7a709c44fb49656f069649490a8c8ab6b2f6e221d214ab2589e836b6e43`. All ten `#print axioms` outputs use only `propext`, `Classical.choice` and `Quot.sound`.

The integral inverse series, convergence of both primitives, the unit estimates and the isometry now have Lean proofs. The identification with the formal logarithm on the integral model, the trace-zero isogeny, good reduction and the source torsion bound for the finite test are written arguments using the cited elliptic geometry. [Series and rank bridge](WholeSquareSexticLogSeries.md) · [Audit kernel output](../evidence/WholeSquareSexticDenominatorAudit.kernel.log)
