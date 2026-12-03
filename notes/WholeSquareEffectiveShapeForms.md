# Effective bounds on a fixed primitive cube shape

Let \(s\) be the four positive adjacent cube gaps after division by their common gcd. Its nine offsets \(d_i\) are the row and column tails added together, from \(0\) at the largest root to \(M\) at the smallest. For a sorted primitive grid with roots \(x_i>0\), largest root \(Z\), smallest root \(m\), and common cube-gap gcd \(G\),
\[
 x_i^3=P-Gd_i,\qquad P=Z^3,\qquad Z^3-m^3=GM,\qquad \gcd(P,G)=1 .
\]
The reduced translation is \(t=P/G>M\). These coordinates and their inverse cube test are the ones in `WholeSquareRectangleDefectReconstruct`. The results below allow all nine rectangle ratios to be distinct. [Normalization and cube test](../lean/WholeSquareRectangleDefectReconstruct.lean)

## What fixed coefficients control

`common_form_divisor` gives the full divisor implication
\[
 D\mid P-Gd_i,\quad D\mid P-Gd_j\quad\Longrightarrow\quad D\mid d_j-d_i .
\]
In particular a common divisor \(c\) of the physical roots satisfies \(c^3\mid d_j-d_i\). A prime of \(G\) divides none of the nine forms. For any three offsets \(0<d<e\), the corresponding roots satisfy the smooth diagonal cubic
\[
 (e-d)x^3-e y^3+d z^3=0 .
\]
It has genus one. Further cubical conditions are additional equations on a cover, so the single equation is at the boundary \((3,3,3)\) of the hyperbolic condition in Darmon–Granville's theorem. For four distinct offsets the projective cube-root-ratio cover has degree \(27\), four order-three branch values and genus ten. For all nine it is the existing generalized Fermat curve of type \((3,8)\), of genus \(13123\). Faltings gives finitely many translations for each shape and hence finitely many primitive grids using the unique reduced normalization. It gives no stopping bound for enumeration. [Darmon–Granville](https://doi.org/10.1112/blms/27.6.513) · [Full branch model](WholeSquareTranslationModuli.md)

Taking \(G=cw^3\) with \(c\) cube-free fixes only the exponents of its prime factors modulo three. In the corresponding rational-root model, \(x_i/w\) has denominator \(w\) since any prime of \(w\) divides \(G\) and none of the roots. Thus even a supplied \(c=1\) leaves a moving denominator. The local obstruction holds for all nine equations. For \(G=b^3\), \(P=1+G A\) with \(A>M\), and any prime \(p\mid b\), all the forms are unit cubes over \(\mathbb Z_p\). Apply `local_all_forms` with \(a=1/b\) and offset \(d_i-A\). The same \(b\) can be divisible to arbitrarily high depth at any finite list of primes. At split primes multiplication by a local cube root of unity supplies independent phases in each cell. The rational lift remains an extra requirement. [Cube-free scale identity](../lean/PrimitiveShapeScale.lean) · [Local cube lifting](../lean/LocalCubeBases.lean) · [Fixed-row comparison](WholeSquareFixedRowMordell.md)

## The role of the prime set

With the primes of \(G\) in a supplied finite set \(S\), divide two roots by their content \(c\). The coprime pair satisfies \(X^3-Y^3=G(d_j-d_i)/c^3\), with \(c^3\mid d_j-d_i\). The right hand side is supported on \(S\) and the primes of a fixed offset difference. The binary form splits into three distinct linear factors over \(\mathbb Q(\zeta_3)\). This gives an effective Thue–Mahler problem for a decomposable form. Equivalently, the three linear factors give a two-term \(S\)-unit equation over the splitting field after adjoining the primes over 3. With unrestricted \(G\), the right hand side varies and its support is unknown.

The rational superelliptic projection from three roots is
\[
 t(t-d)(t-e)=Y^3,\qquad Y=xyz/G .
\]
Both denominators divide \(G\). For \(0<d<e\le M\) the monic cubic is separable, with coefficient magnitudes bounded by \(M^2\). Write \(s_S=|S|+1\), including the real place, and \(Q_S=\prod_{p\in S}p\). Bérczes–Evertse–Győry, Theorem 2.1, equation (2.4), with \(K=\mathbb Q\), \(n=m=3\), \(b=1\), and \(\widehat h\le2\log M\), bounds \(h(t)\) by \((18s_S)^{10206s_S}Q_S^{243}M^{3888}\). The Lean premise `BEGThreeFormsInput` is exactly the resulting bound on the reduced numerator, with base 3 in place of \(e\). `height_of_full_support` applies it to \(P=Z^3\). Homogeneity gives no such integrality condition at the moving denominator primes. [Bérczes–Evertse–Győry, Theorem 2.1](https://arxiv.org/html/1301.7168v1#S2) · [Effective Thue–Mahler methods](https://arxiv.org/abs/1605.06079)

## Two moving split primes can be omitted

Choose any three roots \(m_0<x<z\) and write their cubical differences from \(m_0\) as \(Ge\) and \(GL\), where \(0<e<L\le M\). In lowest terms put
\[
 \frac{x-m_0}{z-m_0}=\frac rV,\qquad
 (x-m_0,z-x,z-m_0)=D(r,V-r,V).
\]
Consider a prime outside the divisors of \(3Le(L-e)\). If it divides any of \(r,V-r,V\), the corresponding ordinary step divides its cube difference, so the prime divides \(G\). At a prime of \(G\), all three root cubes are equal units.

When all three residues differ, none of the ordinary steps is divisible by \(p\). When they all agree, the quadratic factors \(Q(v,u)=v^2+vu+u^2\) are units, because \(p\ne3\). Cancelling \(D\) in the two identities
\[
 LrQ(x,m_0)=eVQ(z,m_0),\qquad
 L(V-r)Q(z,x)=(L-e)VQ(z,m_0)
\]
and using \(\gcd(r,V)=1\) excludes \(p\) from all three reduced integers. Only a partition of the three positions into a coincident pair and a singleton can introduce a new prime. An inert prime always gives the constant pattern, because cubing is injective on its units. `triple_ratio_supported` checks the support implication without any restrictions on exponents.

At two prescribed primes of \(G\), each of the nine cells has a label in \(\mathbb F_3^2\), using at most three cube-root phases at each prime. If the set of occupied labels has at least five elements, it contains three distinct labels that sum to zero. This finite cap-set bound is checked in Lean. If it has at most four elements, at least three indices have the same label. The resulting three indices in either case have all equal or all distinct phases at both primes. At three primes the nine labels \((a,b,a^2+b^2)\), \(a,b\in\mathbb F_3\), admit no such triple. `three_primes_phase_obstruction` checks this limit of the phase argument, and the independent local phases above permit the labels locally.

Let \(S\) contain all primes up to \(\max(3,M)\). Suppose that among primes outside \(S\), at most two split primes divide \(G\). Their values and depths can depend on the grid, and the inert support and depths are unrestricted. Select the triple above. Then \(u=r/V\) and \(1-u\) are \(S\)-units. An explicit denominator bound used in Lean is
\[
 V\le K_S=3^{(12s_S)^{3024s_S}Q_S^{1260}} .
\]
To see this directly from Theorem 2.1, write \(u(1-u)=cY^3\) using exponents of \(u(1-u)\) modulo three and \(c=\prod_{p\in S}p^{k_p}\), \(0\le k_p\le2\). Then \(Y\in\mathbb Z[S^{-1}]\) and \(u(u-1)=-cY^3\). The polynomial is monic of degree two with simple roots, \(m=3\), and \(\widehat h\le2\log Q_S\). In (2.4) the factor is \(Q_S^{108}\), the height coefficient is \(576\), and \(108+2\cdot576=1260\). The resulting denominator statement is the named premise `BEGUnitInput`. [Bérczes–Evertse–Győry, equation (2.4)](https://arxiv.org/html/1301.7168v1#S2)

For the height transfer, divide \(m_0,D\) by their gcd \(c_0\) and call the reduced pair \(a,b\). Then \(c_0^3\mid L\) by the unit property at \(G\). The cleared cubic-difference relation reads
\[
 3(Lr-eV)a^2+3(Lr^2-eV^2)ab=(eV^3-Lr^3)b^2 .
\]
The leading coefficient \(Lr-eV\) and the right-hand coefficient \(eV^3-Lr^3\) are strictly positive. Coprimality gives \(b\mid3(Lr-eV)\) and \(a\mid eV^3-Lr^3\). Thus \(z^3\le64L^4 V^9\). If \(d\) is the offset of \(z\), then \(P=z^3+Gd\), \(GL\le z^3\), and \(L+d\le M\). It follows that \(PL\le Mz^3\). The grid bound is
\[
 \boxed{Z^3\le64M^4 K_S^9.}
\]
`grid_height_from_width` takes \(S=\{p\text{ prime}:p\le\max(3,M)\}\), giving a single computable cutoff for every shape of width \(M\). More generally `height_of_phase_support` needs only one triple whose coincident-pair/singleton primes are in the supplied \(S\), even if other split primes occur. The width-dependent support premise is a testable inequality on a prime-factor finset. [Lean height and support transfer](../lean/WholeSquareEffectiveShapeForms.lean)

## A bound with unrestricted support

Let \(W=Z-m\). In the \(9\times9\) evaluation determinant, replace the ordinary monomial of degree \(j\) by \(X^{j\bmod3}(X^3-P)^{\lfloor j/3\rfloor}\). The change of basis is monic triangular. Each column has a factor \(G^{\lfloor j/3\rfloor}\), and their product is \(G^9\). The determinant is nonzero and its absolute value is at most \(W^{36}\), so \(G\le W^4\). This argument applies at every prime and uses no coprimality assumption. The earlier omission sieve established the split-prime exponent using the three possible residues. [Earlier Vandermonde sieve](WholeSquareOmissionSieve.md)

Factoring the end difference gives \(WZ^2<GM\). Combining the last two estimates yields
\[
 Z^8<M^4G^3 .
\]
If \(G\le Z^2\), the bound gives \(Z<M^2\). More generally, if \((G^3)^n\le C Z^{8n-1}\) for an integer \(n\ge1\), then \(Z<C(M^4)^n\). This treats any fixed subcritical power \(G\le C_0 Z^{8/3-\delta}\) with \(\delta>0\) by choosing \(3n\delta\ge1\). If \(M\) grows with \(Z\), bounds \(M=O(Z^\alpha)\) and \(G=O(Z^\beta)\) give an absolute cutoff when \(4\alpha+3\beta<8\). The span identity permits \(G\) up to \(Z^3/M\), and the determinant inequality supplies a lower bound for \(G\). [Lean determinant and cutoffs](../lean/WholeSquareEffectiveShapeForms.lean)

For a supplied cutoff \(B\) for the largest cube, `boundedTranslations` enumerates reduced values from \(1\le P,G\le B\) and applies the exact nine positive cube tests. Positivity gives \(G<P\) for every passing translation of width at least one. Its membership theorem proves that the enumeration returns exactly the passing translations with reduced numerator at most \(B\). Applying the existing `rootGrid` and `primitive_grid_of_cubes` gives the corresponding primitive arrays. For widths at most \(M_0\) the fixed set of primes up to \(\max(3,M_0)\) works simultaneously, with at most two split primes above that threshold. Use the same height bound \(64M_0^4 K_S^9\) across the finite set of shapes. As the width cap increases, the height cutoff grows.

For a fixed shape and unrestricted \(G\), these results leave large \(G\) with at least three fresh split primes and without a single triple of controlled support. Neither the divisor identities nor the projective Fermat curve supplies a computable height cutoff there. A uniform support condition, a subcritical scale ceiling, or a certified rational-point bound for the fixed-shape curves would close the indicated gap.

## Kernel check

verification machine checked the module through the shared `bin/slot` with Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source SHA-256 is `3dae0cc01b725cabc5601f3142b8cf4de1952ca8b8a59fbb736d094da215347b`. The 28 `#print axioms` calls report only `propext`, `Classical.choice` and `Quot.sound`. The two explicit BEG specializations are theorem premises. Faltings and the branch-model geometry enter the written qualitative comparison. [Pinned kernel transcript](../evidence/WholeSquareEffectiveShapeForms.kernel.log)
