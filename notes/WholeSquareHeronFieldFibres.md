# Quadratic-field fibres and Heron discriminant counts

Let \(Z\) be the largest root of a labelled primitive positive distinct integer square, and write its nonzero Heron invariant as
\[
  D=\delta s^2=d u^6,\qquad s=m u^3,\qquad d=\delta m^2 .
\]
Here \(\delta\) is signed squarefree, \(m\ge1\) is cubefree, and \(d\) is signed sixth-power-free. This is a unique decomposition, including when a prime divides both \(\delta\) and \(m\). Let \(K=\mathbb Q(\sqrt{\delta})\) when nonsplit and \(A_\delta=|\operatorname{Cl}(K)[3]|\). For the split case \(\delta=1\), put \(A_1=1\). These statements count physical grids, with no sampling or ninth-cell enumeration. [Class and scale convention](WholeSquareHeronSexticMenu.md) · [One-read height criterion](WholeSquareHeronSingleQuotient.md)

## A first raw mark has a divisor-bounded grid fibre

Use the mark \(P=g_{00}g_{10}g_{01}g_{11}\) in the original order and its signed trace \(t\), with \(t^2-D=4P^3\). A fixed \((D,t)\) determines \(P>0\). There are at most \(\tau(P)^3\) choices for three labelled corner roots, since each divides \(P\), and the fourth is then determined. For one assignment the trace gives the product of the two remaining cube values in the first two rows:
\[
              g_{02}^3 g_{12}^3=(g_{00}g_{10})^3+(g_{01}g_{11})^3-t .
\]
Equality of the first two row sums gives their difference. A positive pair with specified product and difference is unique: for two such pairs \(x,y\) and \(x',y'\), the two equations give \((x-x')(y+x')=0\). The first row then gives the common sum, and each column gives its bottom value. Thus for \(Z\le B\) the fibre is \(O_\varepsilon(B^\varepsilon)\), since \(P\le B^4\). The Lean transfer is an injection for any supplied finite raw-mark roster and applies after any further grid predicate. [Raw roster and completeness in Lean](../lean/WholeSquareHeronFieldFibres.lean)

## A linear class-group bound for the raw-mark roster

At fixed \(D\) consider all eligible raw integer pairs \((P,t)\) with \(P>0\) and \(t^2-D=4P^3\). Let \(T_*(D)\) be the split rational primes in the quadratic algebra of \(\sqrt D\) with \(v_p(D)\bmod6\in\{2,4\}\). For a nonsplit field use
\[
       \alpha=(t+s\sqrt{\delta})/2\in\mathcal O_K,\qquad
       \alpha\bar\alpha=P^3 .
\]
At a nonsplit prime its ideal order is a multiple of three. At a split prime where a mod-three valuation is nonzero, the smaller conjugate order is \(v_p(\sqrt D)\), so \(p\in T_*(D)\). Every such prime divides \(m\). Each contributes one valuation coordinate. The kernel consists of virtual units and has dimension at most \(r_3(\operatorname{Cl}(K))+1\) by the unit and ideal-class exact sequence. This bounds the number of possible \([\alpha]\) by \(3 A_\delta\,3^{|T_*(D)|}\). For the split algebra use one rational component and the norm determines the other class. Its unit term is zero and the same bound holds. [Maximal-order exact sequence and valuation test](WholeSquareHeronClassGroup.md#charged-split-primes-and-the-actual-gcds)

For an allowed support set \(T\), replace \(T_*(D)\) by \(T_*(D)\cap T\). Under \(G_i=\gcd(|D|,4P_i^3)\le L\) at all marks, the valuation vectors for the selected mark have the finer upper count
\[
 \sum_{\substack{J\subseteq T_*(D)\\\prod_{p\in J}p^{v_p(D)}\le L}} 2^{|J|}.
\]
Indeed a nonzero coordinate pays the full depth at that mark. The previous all-nine bound additionally charges the full depth of every prime in the union of supports at least four times. Wild primes are included in these raw split valuation tests. [Actual gcd budget](WholeSquareHeronClassGroup.md#charged-split-primes-and-the-actual-gcds)

For the neutral class, a cube root \(\beta\) of \(\alpha\) is integral. Write \(a=\beta+\bar\beta\in\mathbb Z\), \(\beta-\bar\beta=b\sqrt{\delta}\) with \(b\in\mathbb Z\), so \(N(\beta)=P\). Then \(s=b(a^2-P)\) and \(4P=a^2-\delta b^2\). For each signed divisor \(b\mid s\), the equation \(4s=b(3a^2+\delta b^2)\) determines \(a^2\). Thus there are at most \(4\tau(s)\) neutral marks. The same proof in the split algebra uses the two integral cube roots of the two components. [Quadratic gap integrality](WholeSquareHeronClassGroup.md#a-lower-bound-in-the-maximal-quadratic-order)

For a nonneutral class take the Cardano cubic
\[
                     f(X)=X^3-3PX-t,\qquad \operatorname{disc} f=-27D .
\]
It is irreducible. A rational root \(a\) would give \(D=(a^2-4P)(a^2-P)^2\) and the cube root \((a+\sqrt D/(a^2-P))/2\) in the quadratic algebra. Over \(B_0=\mathbb Q(\sqrt D,\mu_3)\) the splitting field is \(B_0(\sqrt[3]{\alpha})\). Thus one nonzero Kummer line supplies at most one cubic field up to isomorphism. For the nonsquare cubic discriminant its quadratic resolvent is contained in \(B_0\), and the cyclic cubic extension over that resolvent is recovered as the unique cubic subextension of the compositum over the resolvent. For square cubic discriminant the cubic field is cyclic over \(\mathbb Q\) and is recovered by the same uniqueness over \(\mathbb Q\). This field dictionary is already in the independent Forms report. [Forms, §6](../reviewed/vectors/forms/REPORT.md)

**A fixed cubic field supplies \(O_\eta(s^\eta)\) marks on this raw discriminant, uniformly in the field.** In its maximal order choose a basis \(1,\omega_1,\omega_2\). For an integral root \(\theta=a+b\omega_1+c\omega_2\) of \(f\), trace zero fixes \(a\) from \(b,c\), and the index of \(\mathbb Z[\theta]\) is the absolute value of the binary cubic index form \(F(b,c)\). This determinant form is irreducible over \(\mathbb Q\), since a nontrivial rational zero would give an element of degree at most two in a cubic field. The index \(i\) is fixed by the field discriminant and \(-27D\). It satisfies \(i^2\mid 27|\delta|s^2\), hence \(i\mid9s\). For \(F(b,c)=\pm i\), divide out \(\gcd(b,c)\), whose cube divides \(i\). Bombieri–Schmidt bounds the number of primitive solutions per remaining right-hand side by an absolute constant times \(3^{\omega(i)}\). Thus the number of generators is \(O(\tau(i)3^{\omega(i)})=O_\eta(s^\eta)\). Every generator determines its polynomial, and hence its mark. [Bombieri–Schmidt, *On Thue’s equation*, Theorem 1](https://doi.org/10.1007/BF01405092)

Combining the neutral and nonneutral cases gives the uniform bound
\[
                   M(D,T)\ll_\eta A_\delta\,3^{|T_*(D)\cap T|}\,s^\eta . \tag{1}
\]
Taking \(T=T_*(D)\) covers all raw marks. The refinement using \(G_i\le L\) replaces the exponential by the displayed restricted valuation-vector count. This is a bound for one raw coefficient. The index bound still grows with the square scale when \(d\) is fixed.

## Where the first moment gives grid counts

For \(B,X,Y,U\ge1\), let \(N\) count labelled primitive grids satisfying the conditions in its subscript. Davenport–Heilbronn gives \(\sum_{|\delta|\le Y} A_\delta\ll Y\). This uses \(|D_K|\le4|\delta|\) and the separate fundamental-discriminant averages \(2\) and \(4/3\), rather than transporting a percentage between different height orderings. With the divisor fibre and (1), the following are unconditional deterministic counts for every \(\varepsilon>0\):
\[
\begin{aligned}
 N_{Z\le B,\ |D|\le X,\ |\delta|\le Y}
   &\ll_\varepsilon B^\varepsilon\sqrt{X\min(X,Y)},\\
 N_{Z\le B,\ |d|\le X,\ u\le U}
   &\ll_\varepsilon B^\varepsilon X U,\\
 N_{Z\le B,\ |d|\le X}
   &\ll_\varepsilon B^{2+\varepsilon}X^{5/6}.
\end{aligned}                                                       \tag{2}
\]
The first bound in particular gives \(O_\varepsilon(B^\varepsilon X)\) with no field restriction. To see the sharper first line, \(s\le\sqrt{X/|\delta|}\) choices lie above each \(\delta\). The raw cap \(|D|\le3B^{12}\) gives \(s=O(B^6)\). Absorb \(s^\eta3^{\omega(m)}\) and the root divisor factor in \(B^\varepsilon\) with smaller exponents. Partial summation of the first moment gives \(\sum_{|\delta|\le Y'} A_\delta/\sqrt{|\delta|}\ll\sqrt{Y'}\) for \(Y'=\min(X,Y)\).

For fixed \(u\le3^{1/6}B^2\), substitute \(s=m u^3\) in (1). Absorb the \(u\)-factor in \(B^\varepsilon\). Sum \(m\) against the first moment on \(|\delta|\le X/m^2\). The remaining weights \(m^\eta3^{\omega(m)}/m^2\) form a convergent series for sufficiently small \(\eta>0\). This gives \(O_\varepsilon(B^\varepsilon X)\) per positive \(u\). On a dyadic class interval \(Y_0/2<|d|\le Y_0\), use \(u\ll B^2Y_0^{-1/6}\), then sum the geometric majorant \(B^{2+\varepsilon}Y_0^{5/6}\). All estimates continue to hold under any support restriction. [Davenport–Heilbronn, stated and reproved by Bhargava–Varma, Theorem 1](https://arxiv.org/html/1401.5875) · [Raw height cap and conventions](WholeSquareHeronClassGroup.md)

The existing all-box bound is \(O_\varepsilon(B^{4/3+\varepsilon})\) up to the fixed labelling factor. The first line improves its exponent when \(X\min(X,Y)\le B^{8/3-\eta}\), and the second improves it when \(XU\le B^{4/3-\eta}\), for fixed \(\eta>0\). The scale-unrestricted third line is a separate discriminant count and gives no improvement to that all-box exponent. None of these estimates makes the near-maximum raw discriminant shell empty. [Matched existing grid count](WholeSquareRarityCount.md)

When \(T=\varnothing\) and the lattice-gap thresholds of the class-group note apply, the necessary ranks are at least three for imaginary \(K\) and at least two for real \(K\). The excess first moments of \(A_\delta-1\) are \(1\) and \(1/3\). The corresponding field upper fractions are \(1/(27-1)=1/26\) and \((1/3)/(9-1)=1/24\), with fundamental-discriminant ordering. Equation (2) uses the linear **weighted mass** of marks, including class-group multiplicity. These field fractions leave the relative fraction of grids undetermined. [Rank threshold and zero defects](WholeSquareHeronClassGroup.md#charged-split-primes-and-the-actual-gcds)

## Counting without a root-height cap

The four-ordinate injection at each raw \(D\) with integral scale one gives the uniform bound \(M(D,T)^4\) when the four marks have support in \(T\), independent of root height. Taking the full candidate support and writing \(M_j(Y)=\sum_{|\delta|\le Y} A_\delta^j\) gives a deterministic raw-discriminant count
\[
                 N_{|D|\le X}\ll_\eta
                     \sum_{s\le\sqrt X} s^\eta M_4(X/s^2).          \tag{3}
\]
For example Minkowski and the quadratic ideal divisor bound give \(A_\delta\ll_\eta|\delta|^{1/2+\eta}\). Each ideal class has an integral representative of norm \(O(\sqrt{|D_K|})\), and the number of ideals of norm \(n\) is at most \(\tau(n)\). Therefore the first moment gives \(M_4(Y)\ll_\eta Y^{5/2+\eta}\), and (3) gives \(N_{|D|\le X}\ll_\eta X^{5/2+\eta}\). This use of four raw marks is only for the untruncated count. [Four-ordinate injection](../lean/WholeSquareHeronTwoPackets.lean) · [Minkowski bound](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

For the full class-height range allow all \(u\) and use the written uniform packet bound \(C^{1+r(E_d)}\) on the number of grids per \(d\). There is a per-twist ambient-rank bound
\[
              r(E_d)\le r_3(\operatorname{Cl}(K))+
                r_3(\operatorname{Cl}(K'))+2\omega(m)+6 ,\qquad
              K'=\mathbb Q(\sqrt{-3\delta}) .                       \tag{4}
\]
Assign rank zero to the class group of the split algebra in this formula. Indeed apply the two standard 3-isogeny Kummer maps on the reduced curves \(y^2=x^3+16d\) and \(y^2=x^3-432d\). For an arbitrary rational point with nonzero abscissa, the conjugate Kummer valuations add to a multiple of three, and if unequal their minimum is the valuation of the fixed conjugate difference. This calculation holds also at poles. At \(p\ge5\) a nonzero valuation can therefore occur only at split \(p\mid m\), since the coefficient has an even digit \(2\) or \(4\). For the rational zero-abscissa torsion points the usual extended Kummer value is represented by a power of twice the coefficient square root and has the same support bound. Include both wild primes on each side. The ideal-class and unit sequence gives at most \(r_3+\omega(m)+3\) dimensions on each side. The product of the two isogeny indices bounds \([E_d(\mathbb Q):3E_d(\mathbb Q)]\), giving (4). Scholz reflection gives \(r_3(K')\le r_3(K)+1\). The split and mirror-split exceptions satisfy this estimate directly, since the nontrivial quadratic field there is \(\mathbb Q(\sqrt{-3})\). [Isogeny descent convention](WholeSquareUnitaryMordellLedger.md) · [Scholz reflection reference in Forms](https://arxiv.org/abs/2111.09784) · [Written uniform Mordell–Lang input](WholeSquareHeronFixedTwist.md#mordelllang-and-uniformity)

Consequently there are absolute \(C_0,\gamma,b\), with \(\gamma\) chosen greater than one, such that the all-scale count satisfies
\[
              N_{|d|\le X}\le
                    C_0\sum_{m\le\sqrt X} b^{\omega(m)} M_\gamma(X/m^2).       \tag{5}
\]
With \(r_3(K)\le R\) fixed, this gives \(O_R(X)\), including every square/sixth scale and all local defects, by the convergent sum of \(b^{\omega(m)}/m^2\). For one fixed field it gives \(O_{K,\varepsilon}((X/|\delta|)^{1/2+\varepsilon})\) for \(X\ge|\delta|\), using \(b^{\omega(m)}\ll_\eta m^\eta\) for every \(\eta>0\). Formula (5) with no class-rank cap calls for a higher weighted moment, or a stronger uniform grid-fibre theorem on the actual fields. The first moment is enough for (2) because one raw mark costs only a divisor fibre at bounded root height. Summing that raw bound over unrestricted \(u\) would introduce an unbounded scale sum. Even a linear all-scale count would allow infinitely many occupied classes. A finite class list, an absolute one-read bound, or a subunit bound on all sufficiently large dyadic shells remains open. [Fixed-twist scope](WholeSquareHeronFixedTwist.md#recovery-of-primitive-grids-and-the-missing-global-input)

Lean checks the raw mark identity, the positive product/difference inversion and full roster injection, the cleared Cardano and neutral equations, the index divisibility, the signed rational valuation arithmetic, and the finite weighted-slice and excess-moment inequalities. Quadratic/cubic field descent, the index-form interpretation, the cited Thue and class-number theorems, and the asymptotic summations are written inputs. [Lean](../lean/WholeSquareHeronFieldFibres.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronFieldFibres.kernel.log)
