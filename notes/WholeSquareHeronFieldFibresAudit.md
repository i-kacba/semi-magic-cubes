# Audit of the deterministic Heron field fibres

The raw roster and both-sign quadratic first moment give the stated grid bounds at the stated caps. There is a stronger joint cap and a separate stronger height-free raw bound:
\[
\begin{aligned}
N_{Z\le B,\ |d|\le X,\ |\delta|\le Y,\ u\le U}
  &\ll_\varepsilon B^\varepsilon U\sqrt{X\min(X,Y)},\\
N_{|D|\le X,\ |\delta|\le Y}
  &\ll_\varepsilon X^{1/2+\varepsilon}\min(X,Y)^{4/3}.
\end{aligned}
\]
Here \(D=\delta s^2=du^6,\ d=\delta m^2,\ s=mu^3\), with signed squarefree \(\delta\) and positive cubefree \(m\). All counts are of labelled primitive positive distinct grids. [Field-fibre inputs](WholeSquareHeronFieldFibres.md)

## Split, reducible and cubic-field fibres

Put \(\alpha=(t+s\sqrt\delta)/2\) in the quadratic algebra, using \(\mathbb Q\times\mathbb Q\) for the split case. It is integral by its monic norm polynomial. At a nonsplit place it has conjugation-invariant ideal valuation, which is divisible by three from \(\alpha\bar\alpha=P^3\). At a split place with nonzero mod-three valuation the two orders differ and the smaller is the order of \(\alpha-\bar\alpha=s\sqrt\delta\). This formula uses the exact difference, also at two. Such a place has \(v_p(D)\equiv2\) or \(4\bmod6\), and its prime divides \(m\). One coordinate per split prime is enough since the two valuations sum to a multiple of three. The kernel consists of virtual units, with at most \(3|\mathrm{Cl}(K)[3]|\) classes including the unit contribution. In the split algebra the second component is the inverse first class and the rational unit contribution is trivial. [Valuations and virtual units](WholeSquareHeronClassGroup.md#charged-split-primes-and-the-actual-gcds)

A rational root \(a\) of \(X^3-3PX-t\) gives \(D=(a^2-4P)(a^2-P)^2\). Since \(D\ne0\), the cube-root expression \((a+\sqrt D/(a^2-P))/2\) is defined and cubes to \(\alpha\). Conversely, a cube root \(\beta\) in the quadratic algebra has norm \(P\), so its trace gives the rational root. This treats reducible cubics in the split case as well. In the neutral case \(\beta\) is integral; \(\beta-\bar\beta=b\sqrt\delta\) with \(b\in\mathbb Z\), either by the integral quadratic basis or by taking the difference of the two integer components. The nonzero \(b\) divides \(s\) and \(4s=b(3a^2+\delta b^2)\) fixes \(a^2\). The trace and norm of \(\beta\) determine the mark. Thus the \(4\tau(s)\) bound has no extra term for unbounded unit powers.

For nonneutral \(\alpha\), Cardano gives the cyclic cubic part over \(B_0=\mathbb Q(\sqrt D,\mu_3)\). In the split case this directly includes pure cubic fields since \(B_0=\mathbb Q(\mu_3)\) and the first component is rational. A cyclic cubic over \(\mathbb Q\) is recovered from the unique order-three field factor over \(\mathbb Q\), and an \(S_3\) cubic is recovered over the quadratic resolvent, up to the conjugate cubic subfields of its splitting field. In the latter case the extension from the quadratic resolvent to \(B_0\) has degree at most two, and the compositum over the resolvent has a unique degree-three subextension. In both cases one Kummer line gives at most one cubic field up to isomorphism. [Cardano field dictionary](<../reviewed/vectors/forms/REPORT.md>)

Within a fixed cubic field, a maximal-order basis can start with \(1\), since \(\mathbb Z\cdot1\) is saturated. The coefficient \(a\) of \(1\) in the root \(\theta=a+b\omega_1+c\omega_2\) is fixed by the trace-zero condition. Subtracting the scalar term in the basis determinant \([1,\theta,\theta^2]\) leaves a homogeneous binary cubic in \(b,c\). Its rational projective zeros would give a nonrational element of degree at most two in a cubic field, so it is irreducible. If this index form has content \(c_F>1\), first divide out \(c_F\). For \(g=\gcd(|b|,|c|)\), the primitive equation then has right-hand side \(\pm i/(c_F g^3)\) whenever \(c_Fg^3\mid i\). Thus the number of prime divisors never exceeds \(\omega(i)\), and there are at most \(\tau(i)\) choices of \(g\). The Bombieri–Schmidt uniform primitive count applies in degree three for either sign of the discriminant and either nonzero sign of the right-hand side. Reversing the form handles a negative right-hand side. Since \(i^2\mid27|\delta|s^2\) and \(|\delta|\) is squarefree, \(i\mid9s\). The resulting \(O_\eta(s^\eta)\) is uniform in the field and the chosen integral basis. The equation counts all generators at once, including any archimedean units that preserve the index and trace. [Bombieri–Schmidt, *On Thue’s equation*](https://doi.org/10.1007/BF01405092)

## First moment and caps

For nontrivial fields, \(\delta\mapsto\operatorname{disc}\mathbb Q(\sqrt\delta)\) is injective and changes absolute size by a factor at most four. The Davenport–Heilbronn first moments \(2\) and \(4/3\) are in fundamental-discriminant order and give \(\sum_{|\delta|\le T}A_\delta\ll T\) after adding the split term. Only this upper bound is needed. A field fraction based on the excess moment does not measure a fraction of labelled grids. [Davenport–Heilbronn as reproved in Bhargava–Varma, Theorem 1](https://arxiv.org/html/1401.5875)

For \(|D|\le X\) the choice of \(s\) gives at most \(\sqrt{X/|\delta|}\) scales above each field. With \(Z\le B\), the raw cap \(|D|\le3B^{12}\) and mark cap \(P\le B^4\) make the support, square-scale and corner-divisor factors \(O_\varepsilon(B^\varepsilon)\) together, by taking smaller exponents in each slack estimate. This proves the claimed \(B^\varepsilon\sqrt{X\min(X,Y)}\) bound in the raw parameter. In the reduced parameter, the same uniform mark and corner bounds apply on every fixed \((u,m)\) slice, and the allowable fields satisfy \(|\delta|\le\min(Y,X/m^2)\). The unique decomposition follows from the integer valuation rule \(v_p(D)=v_p(\delta)+2v_p(m)+6v_p(u)\). It allows a prime to divide both \(\delta\) and \(m\), and the convolution never removes such pairs.

Set \(Y'=\min(X,Y)>0\) and \(M=\lceil\sqrt{X/Y'}\rceil\). For each \(u\),
\[
 \sum_{m\le M}Y'+\sum_{m>M}\frac{X}{m^2}
 \le M Y'+\frac X M\le 3\sqrt{XY'}.
\]
The tail telescopes using \(1/m^2\le 1/(m-1)-1/m\). The upper bound \(m\le s\ll B^6\) again absorbs \(m^\eta3^{\omega(m)}\), allowing the unweighted convolution. There are at most \(U\) choices for \(u\). Removing just this cap and dyadically grouping \(|d|\) gives the bound \(B^{2+\varepsilon}X^{1/3}\sqrt{\min(X,Y)}\), using \(u\ll B^2|d|^{-1/6}\) in each interval. Its exponent still cannot beat the all-box count when \(X,Y\ge1\).

At \(X=B^{3/2},\ Y=B^{1/2},\ U=B^{1/6}\), the joint bound is \(B^{7/6+\varepsilon}\). The original reduced-scale bound gives \(B^{5/3+\varepsilon}\), applying the raw bound to \(|D|\le XU^6\) gives \(B^{3/2+\varepsilon}\), and the general height bound gives \(B^{4/3+\varepsilon}\). No density of occupied parameters in this sector is assumed. The near-maximum raw discriminant range and unrestricted global height remain open. [General deterministic height count](WholeSquareRarityCount.md)

## Height-free raw count

Heath-Brown–Pierce prove \(M_4(T)\ll_\varepsilon T^{11/6+\varepsilon}\) for imaginary fields in Theorem 1.2 and for real fields in Corollary 1.3. Apply this to the four-ordinate grid injection at fixed raw \(D\), using the raw model at scale one irrespective of the grid's reduced scale. At fixed \(s\) the fourth moment is truncated at \(\min(Y,X/s^2)\). With \(Y'=\min(X,Y)\), splitting at \(\sqrt{X/Y'}\) gives
\[
  \sum_{s\le\sqrt X} s^\eta
   \min(Y',X/s^2)^{11/6+\eta}\ll_\varepsilon
    X^{1/2+\varepsilon}(Y')^{4/3}
\]
for sufficiently small \(\eta>0\). In particular \(N_{|D|\le X}\ll_\varepsilon X^{11/6+\varepsilon}\) without a root-height cap. This supplies a cardinality bound as a function of the raw cap. The unrestricted reduced-class argument instead uses a possibly higher moment from the uniform rank-dependent packet estimate. Neither count gives a uniform non-occupation statement. [Primary fourth-moment statements](https://arxiv.org/html/1409.3177) · [Four-mark block injection](../lean/WholeSquareHeronTwoPackets.lean)

Pinned Lean checks the finite telescoping estimate and the deterministic transfer from slice counts to the joint capped sum. The quadratic, cubic and asymptotic inputs remain written mathematics. [Lean](../lean/WholeSquareHeronFieldFibresAudit.lean) · [Pinned audit](../evidence/WholeSquareHeronFieldFibresAudit.kernel.log)
