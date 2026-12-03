# Depth-two Chabauty for the shifted sextic Jacobians

At a fixed shifted genus-two sextic of Mordell–Weil rank two, a depth-two Artin–Tate quotient gives a nonzero weight-two Chabauty–Kim function for each reduction type. The argument works at every prime of good reduction and gives an explicit point-count bound in terms of reduction data. The rank input is the ordinary Mordell–Weil rank, and the bound uses good reduction at the Chabauty prime with arbitrary splitting type. Obtaining the rank cap on an axis of every full grid and an estimate that rules out three cubical starts remain open.

## The representation and the Néron–Severi ranks

Use one of the three quotient models for either axis. In its signed coordinates let

\[
C:\quad v^2=u^6+(4k-2h)u^3+h^2,
\qquad
E:\quad Y^2=X^3+(3X-4(k-h)/h)^2.
\]

Here `h,k,h−k` are nonzero and `h` is a noncube, as holds on a positive cube triple by exponent-three Fermat. The smooth completion has a rational point at infinity. Write \(F=\mathbb Q(\sqrt[3]{h})\), \(K_0=\mathbb Q(\zeta_3)\), \(L=FK_0\) and \(G=\operatorname{Gal}(L/\mathbb Q)=S_3\). The earlier pullback calculation gives the rational isogeny from \(J=J(C)\) to the connected kernel of the trace from \(\operatorname{Res}_{F/\mathbb Q} E\) to \(E\). If \(V\) is the standard two-dimensional summand of the three-letter permutation representation, this isogeny identifies \(V_pJ\) with \(V_pE\otimes V\). This applies to the signed middle model and to both extreme models. [Isogeny and its hypotheses](WholeSquareShiftCurve.md)

Over an algebraic closure, endomorphisms up to isogeny are two-by-two matrices over the endomorphism algebra of \(E\). For a rational polarization use the restriction of the product polarization from the restriction of scalars. On \(V\) the basis \((1,-1,0),(1,1,-2)\) has Gram matrix proportional to \(D=\operatorname{diag}(1,3)\). A three-cycle acts by \(R=\frac12\left(\begin{smallmatrix}-1&-3\\1&-1\end{smallmatrix}\right)\), and the reflection fixing the third letter by \(S=\operatorname{diag}(-1,1)\). Rational Néron–Severi is the rational Rosati-fixed endomorphism subspace. Geometric invariant classes give the same rank over the point field, by tracing a divisor over a finite field of definition and dividing its class by the extension degree. [Rosati and Néron–Severi](https://www.jmilne.org/math/CourseNotes/AV.pdf) · [Matrix calculations](../lean/WholeSquareSexticQuadraticChabauty.lean)

For non-CM \(E\), the real self-adjoint matrices are \(\left(\begin{smallmatrix}a&3c\\c&d\end{smallmatrix}\right)\). Commutation with \(R\) gives scalars, and commutation with \(S\) gives diagonals. If \(E\) has CM by \(K_0\), write \(\eta=\sqrt{-3}\) and use Hermitian adjoint. The imaginary part of a self-adjoint matrix is a multiple of \(\eta N\), where \(N=\left(\begin{smallmatrix}0&-3\\1&0\end{smallmatrix}\right)\). It commutes with \(R\), and the sign on \(\eta\) cancels the sign from reflection on \(N\). If the CM field is a different quadratic field, an element fixing \(L\) conjugates the CM field and removes this imaginary part at every listed field. The geometric rank in that case is four over the compositum. The ranks are

| Endomorphism algebra of \(E_{\overline{\mathbb Q}}\) | \(\rho_{\mathbb Q}\) | \(\rho_F\) | \(\rho_{K_0}\) | \(\rho_L\) |
| --- | ---: | ---: | ---: | ---: |
| \(\mathbb Q\) | 1 | 2 | 1 | 3 |
| \(K_0\) | 2 | 3 | 2 | 4 |
| Other imaginary quadratic field | 1 | 2 | 1 | 3 |

In the exceptional CM case the full rational endomorphism algebra is \(\mathbb Q[\eta N]\cong\mathbb Q\times\mathbb Q\) since \((\eta N)^2=9I\) and \(\eta N\) is nonscalar. The complementary projectors \((I\pm\eta N/3)/2\) give an elliptic product up to rational isogeny. For positive grids, the existing singular-modulus check gives only \(h/k=8/9\), \(j=-12288000\) (CM discriminant \(-27\)), on an extreme model. This corresponds to original gap ratio \(1/9\) or \(8/9\). The middle ratio \(h/k=2\), \(j=54000\), is excluded by the positive three-cube arithmetic progression theorem. Even at an exceptional extreme, the rational automorphism calculation leaves only the hyperelliptic involution, so there is no rational degree-two elliptic quotient. [CM menu](WholeSquareGenusTenDemjanenko.md#which-factors-can-repeat) · [Rational automorphisms](WholeSquareShiftCurve.md#automorphisms-and-the-fiber-square) · [Explicit degree-two bielliptic algorithm](https://arxiv.org/html/2212.11635)

## A depth-two quotient already over the rationals

Put \(H=V_pE\), so \(\wedge^2 H=\mathbb Q_p(1)\). The degree-two graded piece of the geometric unipotent fundamental group of the proper curve is \(\wedge^2(H\otimes V)/\mathbb Q_p(1)\), with the relation given by the curve polarization. The tensor identity gives

\[
\wedge^2(H\otimes V)
= (\wedge^2 H\otimes\operatorname{Sym}^2 V)
\oplus (\operatorname{Sym}^2 H\otimes\wedge^2 V).
\]

The first summand is \(\mathbb Q_p(1)\otimes(1\oplus V)\). In the matrix realization the trace-free part of the symmetric summand is \(V\), via

\[
(x,y)\longmapsto
\begin{pmatrix}3y&3x\\x&-3y\end{pmatrix}.
\]

The displayed map intertwines \(R\) and \(S\) with conjugation. Projection onto \(W=V(1)\) kills the polarization relation, since \(\operatorname{Hom}_{G_{\mathbb Q}}(\mathbb Q_p(1),V(1))=0\). Quotient the depth-two group by the kernel of this central projection. Its abelianization is still \(V_pJ\). This provides a Galois-equivariant quotient of the unipotent fundamental group, as required in the effective theorem. [Construction of the depth-two graded piece](https://arxiv.org/html/1601.00388) · [Kernel-checked equivariance](../lean/WholeSquareSexticQuadraticChabauty.lean)

Globally, restriction to \(L\) and finite group invariants reduce the ordinary Bloch–Kato conditions on \(W\) to those for \(\mathbb Q_p(1)\) over \(L\). Restriction detects the unramified conditions because the inertia quotient after restriction is finite. At the Chabauty prime we take good reduction, so the Artin part is unramified. Indeed \(W\) is a subquotient of \(\wedge^2 V_pJ\), hence crystalline, and the crystalline finite-image representation \(W(-1)\) is unramified. Crystalline conditions then descend across the unramified local extension. Kummer theory identifies the global group with

\[
H_f^1(\mathbb Q,W)
= \left((\mathcal O_L^\times\otimes\mathbb Q_p)\otimes V\right)^G.
\]

The three infinite places of the totally imaginary field \(L\) are indexed by the cosets of complex conjugation, a transposition. The equivariant Dirichlet logarithm identifies the unit representation with the augmentation subspace of this permutation representation. Thus it is one copy of \(V\), and the global central dimension is one. Equivalently, use Shapiro and the norm-zero summand of \(\operatorname{Ind}_F^{\mathbb Q}\mathbb Q_p(1)\): the pure cubic field has unit rank one and \(\mathbb Q\) has unit rank zero. [Kummer description of the weight-two group and local filtrations](https://arxiv.org/html/2106.01218)

At a good \(p\), the finite unramified twist \(V(1)\) has \(F^0D_{\mathrm{dR}}=0\), no invariants and de Rham dimension two. The Bloch–Kato local dimension formula gives \(\dim H_f^1(\mathbb Q_p,W)=2\), even when Frobenius acts nontrivially on \(V\). The abelian local group has dimension two. In particular this works at 5 when the integral sextic is squarefree modulo 5. There is no good-reduction case at 3 for this noncube family: the faithful Artin part would force \(L\) to be unramified there, although \(K_0\subset L\) is ramified. At the other primes the local conditions are those of the refined Selmer scheme. [Refined Selmer scheme and local dimension](https://arxiv.org/html/2106.01218#S6)

Using the permutation-model description of \(V\), the local centre is the trace-zero subspace of \(F\otimes_{\mathbb Q}\mathbb Q_p\) under the local Kummer logarithms. A nontorsion fundamental unit of \(F\) has logarithm in this subspace because its norm is a sign, and that logarithm is nonzero. Its span is the global unit direction. Thus the quotient of the local central space by the global image is exactly one-dimensional. This identifies the available central height direction in terms of local field logarithms even at a nonsplit good prime.

At every prime different from \(p\) the local image of the proper curve under the unipotent Kummer map is finite. Fix one point of that image at each bad prime and the unramified class at the good primes away from \(p\). In a fixed abelian fiber, differences of compatible global lifts lie in the global finite group above. Betts Lemmas 3.2.6 and 6.1.1 give the filtered bound for each of these types. Use the Mordell–Weil span as the abelian projection by Betts §6.3, which permits the rank of \(J(\mathbb Q)\) in place of its \(p^\infty\)-Selmer rank. The local de Rham Albanese image is Zariski dense for this quotient by Kim's density theorem, as applied in Betts (6.0.1). Consequently \(r+1<2+2\) gives finiteness of the refined depth-two locus. [Locally geometric conditions](https://arxiv.org/html/1909.05734#S1.SS2) · [Filtered bounds and Mordell–Weil restriction](https://arxiv.org/html/2106.01218#S6.SS3)

For \(r=2\), the global cumulative Hilbert coefficient through weight two is at most \(1+2+(3+1)=7\), against the local \(1+2+(3+2)=8\). Thus Betts Theorem 6.2.1 gives a weight-two Coleman function for each reduction type and the bound

\[
\#C(\mathbb Q)\ \le\ 108\,\kappa_p\,\#C(\mathbb F_p)\,\prod_\ell n_\ell,
\]

where \(n_\ell\) counts the irreducible components in the chosen regular normal-crossings model at \(\ell\) as in that theorem and \(\kappa_p\) is its explicit prime factor. The constant 108 is \((4g-2)^2(c_1^{\mathrm{loc}}+1)=6^2\cdot3\). This count applies to a supplied fiber with a certified rank cap. Explicit construction of the functions and computation of their zeros would be additional steps for a particular model. The required prime and local reduction data vary. Even with \(p=5\), six residue points, and the product replaced by one, the upper bound exceeds the ten points supplied by three starts and their partners. A grid exclusion or a bound on the height of its gaps requires further information. [Effective bound and determinant criterion](https://arxiv.org/html/2106.01218#S6.SS2)

In the exceptional CM case there is one more rational Tate quotient independent of \(W\). Use the two rational Rosati-symmetric endomorphisms with respect to the curve polarization to obtain two independent equivariant alternating pairings on \(V_pJ\). The polarization relation is one-dimensional, so a nonzero linear combination kills it. Together with the projection onto \(W\), this surjects onto \(W\oplus\mathbb Q_p(1)\), since \(V\) has no trivial constituents. The extra Tate line has global finite dimension zero and local finite dimension one. This gives a finite refined depth-two locus for \(r\le3\) in the CM case. At \(r=3\) weight two gives global and local counts of 11 and 9. The cumulative coefficients of \((1-T)^{-3}(1-T^2)^{-1}\) and \((1-T)^{-2}(1-T^2)^{-3}\) at weight nine are 420 and 434, respectively. This is a fixed-model statement, including in the exceptional gap ratios. [Refined effective criterion](https://arxiv.org/html/2106.01218#S6.SS2)

## Rank after base change and available heights

Write \(E(L)\otimes\mathbb Q\cong1^a\oplus\operatorname{sgn}^b\oplus V^r\) as a Galois representation with \(a=\operatorname{rk}E(\mathbb Q)\) and \(r=\operatorname{rk}J(\mathbb Q)\). Taking invariants and using the trace isogeny gives

\[
\begin{aligned}
\operatorname{rk}E(F)&=a+r, &\operatorname{rk}E(K_0)&=a+b,
&\operatorname{rk}E(L)&=a+b+2r,\\
\operatorname{rk}J(F)&=a+b+2r, &\operatorname{rk}J(K_0)&=2r,
&\operatorname{rk}J(L)&=2(a+b+2r).
\end{aligned}
\]

For the cubic field formula, \(F\otimes_{\mathbb Q}F=F\times L\). Over \(F\) the two elliptic factors of \(J\) are isogenous to \(E_F\) and its quadratic twist by \(-3\), with ranks \(a+r\) and \(b+r\). At \(r=2\) the three base-changed Jacobian ranks are at least \(4,4,8\). In the usual rational inequality \(r<g+\rho-1\), generic \(\rho_{\mathbb Q}=1\) gives \(r<2\). The analogous theorem for an imaginary quadratic field with split Chabauty prime has \(\rho_{K_0}=1\) in the generic case, while the rank there is four. Field restriction over \(F\) or \(L\) involves separate rank and independence conditions. [Rational and imaginary quadratic inequalities](https://arxiv.org/html/1601.00388) · [Number-field subfield obstructions](https://arxiv.org/html/1903.05032v4)

For ordinary elliptic Chabauty over \(F\), \(a=0,r=2\) would give the numerical inequality \(2<[F:\mathbb Q]\). The relevant points are the translates of an image inside the trace-zero surface \(A\), where the trace equation already vanishes identically along the rational analytic curve. If two rational Mordell–Weil logarithms span the local tangent space of \(A\), the closure of the rational group is open there. A residue neighborhood of a rational point then maps into this closure, so the resulting intersection contains an analytic arc. The rank-two local regulator is a separate hypothesis at the chosen prime. [Trace-zero obstruction](elliptic-chabauty.md) · [Sufficient shared-pole regulator test](WholeSquareSexticDenominatorAudit.md)

The scalar \(p\)-adic idele class characters of \(L\) form, over \(\mathbb Q_p\), the dual of the permutation regular module modulo the image of the unit logarithms. A local unit has zero logarithm exactly when it is a root of unity. The logarithm of the global units is therefore nonzero and is injective on their irreducible \(V\). This proves the needed Leopoldt dimension in this field. The character representation is \(1\oplus\operatorname{sgn}\oplus V\), of dimension four. By restriction and norm, the character spaces for \(F\) and \(K_0\) are the corresponding invariants and each has dimension two. For Galois-equivariant scalar height constructions on rational data, average the character–correspondence pairing over \(G\). The trace-free correspondence space over \(L\) is \(V\) in the generic case and \(V\oplus1\) in the exceptional CM case. This gives respectively one and two invariant pairings, since a \(G\)-invariant pairing on \(V\) is a multiple of the Gram pairing. The resulting dimensions count available equivariant constructions. Verifying independence of the evaluated height functions requires a separate argument. The rational Tate contribution disappears in the generic case and the surviving pairing uses the nontrivial Artin part. [Idele characters and heights](https://arxiv.org/html/1910.04653v2) · [Invariant pairing](../lean/WholeSquareSexticQuadraticChabauty.lean)

For the explicit number-field bielliptic algorithm, the nominal comparison \(\operatorname{rk}J(M)+\operatorname{rk}\mathcal O_M^\times\le2[M:\mathbb Q]\) at \(r=2\) amounts to \(a+b\le1\) at both \(M=F,L\). This is only an expected equation count. The elliptic logarithms must separate the two Mordell–Weil groups, and the functions on the restriction of scalars must have isolated common solutions. There is also a model hypothesis in the explicit theorem. Substituting \(v_0=u/\sqrt[3]{h}\) and \(x=(v_0-1)/(v_0+1)\) gives the even sextic with coefficients \(2+q,30-3q,30+3q,2-q\) in increasing even degree, where \(q=(4k-2h)/h\). The leading coefficient need not be a square in \(F\), so applying the monic model formula requires a separate coordinate or descent check. Obtaining rank and regulator bounds for all grids remains open. [Number-field model and the rank conditions, Theorem 1.5, Condition 4.1 and Assumption 5.1](https://arxiv.org/html/1910.04653v2)

## The crossing point and the remaining uniform step

For a crossing field with ninth root \(z\) and rational normalizing roots \(d_h,d_v\), the ninth value has coordinates \(t_h=(z/d_h)^3,\ t_v=(z/d_v)^3\). Any additive local character on the multiplicative group satisfies

\[
\chi(t_h)-\chi(t_v)=3\chi(d_v/d_h).
\]

This relates the multiplicative log terms. The two Abel–Jacobi classes and their local height functions depend on the full respective gap pairs. In the universal comparison with independent horizontal and vertical gap ratios there is no geometric isogeny between the respective elliptic factors. The \(j\)-functions have different potential multiplicative places, which is invariant under isogeny. The same pole-set test distinguishes the three same-axis generic models using \(h/k=\lambda,1-\lambda,1/\lambda\). If the two Artin splitting fields are distinct, the Artin parts of the two centres have distinct kernels as Galois representations. Their Bloch–Kato spaces are a direct sum for the product quotient. Possible special-fiber correspondences on the complete-grid locus remain open. A forced relation there between the height terms would require a further ninth-field identity. [Crossing arithmetic](WholeSquareNinthFieldPair.md) · [Character identity](../lean/WholeSquareSexticQuadraticChabauty.lean)

The Chabauty–Kim condition now covers rank two on a supplied generic model and rank three at the indicated CM fibers. A uniform application to the grid still needs a guarantee of such a rank on at least one of the six models, and either a bound that excludes ten points or a method to remove the possible third cubical start from each model's finite locus. Denominator overlap remains possible under the rank-two bound because the overlapping marks may span the full rank-two group. The module checks the matrix normal forms, the CM involution, trace-free equivariance, dimension arithmetic and crossing character formula. The isogeny, cohomology and Chabauty–Kim comparisons are the written part.
