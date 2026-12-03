# Arithmetic of the four cube conditions on a quotient fibre

A positive rational lift forces common factors in the branch forms. The cube-free part of the numerator of the marked parameter divides both reduced quotient-complement numerators on that row. The same holds in the column orientation. This gives a finite twist menu on each fibre and a quantitative height comparison with its coefficients. The menu and the comparison both depend on the shape.

## Reconstruction and reciprocal coordinates

Normalize the pivot root to one. Write \(a_i=1-x_{i0}^{-3}\) and \(b_j=1-x_{0j}^{-3}\) for the two ordered axes. For \(r_{ij}=x_{00}x_{ij}/(x_{i0}x_{0j})\) put \(L_{ij}=1-r_{ij}^3\). Use \(L=L_{11}\), \(M=L_{12}\), \(N=L_{21}\), \(P=L_{22}\), \(k=N/L\). On the ordered chart \(LP=MN\), and every point with \(a_1=t\) has
\[
 a_2=kt,\qquad b_1=L/t,\qquad b_2=M/t.
\]
The real interval is \(M<t<1/k\). The four inverse axis cubes are exactly
\[
 1-t,\quad 1-kt,\quad 1-L/t,\quad 1-M/t .
\tag{1}
\]
Given four rational cube roots in (1), invert them for the normalized axial roots and put \(x_{ij}=r_{ij}x_{i0}x_{0j}\). This recovers all nine roots and all four additive equations and quotient equalities. They are positive and strictly increasing along each axis on the real interval. An equality between incomparable cells would give a nonconstant positive rational three-cube progression on the associated rectangle, so the nine entries are distinct. [Exact reconstruction](../lean/WholeSquareFibreArithmetic.lean) · [Rational cube progression theorem](../lean/CubeProgressions.lean#L338) · [Quotient chart](WholeSquareRectangleTorus.md#fibres-and-exceptions)

For \(s=1/t\), the same four conditions are \((s-1)/s,(s-k)/s,1-Ls,1-Ms\). Transposing and using \(s'=L/t=b_1\) instead gives the axis data \((s',(M/L)s',L/s',N/s')\) in the transposed order. Both changes keep all four conditions, using the same products on the complement matrix. Neither transformation supplies an additional cube condition.

## Exact cancellation and the common cube-free part

Write \(t=m/n\), \(k=K/D\), \(L=E/F\), and \(M=G/H\) in lowest terms, with positive coefficients. All the quantities below are positive on the ordered interval. The denominators \(F,H\) are integer cubes, since each \(1-r^3\) for \(r\in(0,1)\cap\mathbb Q\) has reduced denominator \(\operatorname{den}(r)^3\). Clearing (1) gives
\[
 \frac{n-m}{n},\qquad \frac{Dn-Km}{Dn},\qquad
 \frac{Fm-En}{Fm},\qquad \frac{Hm-Gn}{Hm}.
\tag{2}
\]
The first numerator and denominator are coprime. Hence write \(n=a^3\), \(n-m=b^3\). For any positive integer \(z\), let \(\operatorname{cf}_3(z)=\prod_p p^{v_p(z)\bmod3}\). Put \(\eta=\operatorname{cf}_3(m)\). Then \(\eta>1\) by Fermat's Last Theorem for exponent three.

The exact gcds in the last three fractions are \(g_2=\gcd(Dn,Km)\), \(g_3=\gcd(Fm,En)\), \(g_4=\gcd(Hm,Gn)\). Both the numerator and denominator of each fraction must be an integer cube times its own gcd. In particular \(\operatorname{cf}_3(g_3)=\operatorname{cf}_3(g_4)=\eta\). At every prime of \(\eta\) the integer \(n\) is a unit, so \(\eta\mid E\) and \(\eta\mid G\). This yields the common restriction
\[
 1<\eta\mid\gcd(E,G).
\tag{3}
\]
In particular even one coprime column fraction is impossible. The three branch forms \(m,Fm-En,Hm-Gn\) share the divisor \(\eta>1\). The same conclusion applies to each of the four axial complements upon choosing that entry as the marked parameter and exchanging the orientations when necessary. [Gcd, prime exponents and FLT3 in Lean](../lean/WholeSquareFibreArithmetic.lean)

In the inverse coordinate \(s=n/m\) the denominator \(m\) is necessarily a noncube. The expression \(1-Ls\) still has the raw denominator \(Fm\), so inversion leaves its cancellation unchanged. Choosing a different ordered axial complement as marker retains the same obstruction to coprimality in its opposite orientation.

For example, the single rectangle with roots \(1,10;9,12\) gives \(t=728/729\), \(L=3367/3375\), \(\eta=91\), and \(g_3=2457=91\cdot3^3\). The factor \(91\) is required before extracting the column cube.

There is an exact finite list of systems for a fixed shape. Write \(\delta=\operatorname{cf}_3(D)\), write \(m=\eta c^3\), and let \(u,v,w\) account for the cube parts of the three remaining *numerators* of (2). The entire lift is equivalent to one of the systems
\[
 a^3-b^3=\eta c^3,\quad
 D a^3-K\eta c^3=\delta u^3,\quad
 F c^3-(E/\eta)a^3=v^3,\quad
 H c^3-(G/\eta)a^3=w^3,
\tag{4}
\]
with positive integers, \(\gcd(a,\eta c)=1\), \(\operatorname{cf}_3(\eta)=\eta\), (3), and \(M<\eta c^3/a^3<1/k\). Forward, \(\operatorname{cf}_3(Dn-Km)=\delta\) and \(\operatorname{cf}_3(Fm-En)=\operatorname{cf}_3(Hm-Gn)=\eta\) because the corresponding denominators of (2) have those cube classes. Conversely \(\delta/D\) is a rational cube, \(F,H\) are cubes, and (4) makes each ratio in (2) a rational cube. Rational roots of the four \(r_{ij}\) are already fixed by the shape. Also \(E/\eta\) and \(G/\eta\) must be noncubes by FLT3 applied to the last two equations, since \(F,H\) are cubes. Thus one may discard \(\eta=E\) or \(\eta=G\) already in the twist menu. In particular every reduced quotient-complement numerator on a full grid is composite, since it is a product of the two integers \(\eta>1\) and \(E/\eta>1\) in the appropriate orientation.

The reciprocal change to the transposed parameter \(b_1=L/t\) replaces \(\eta\) by \(\operatorname{cf}_3(E/\eta)\). Indeed \(b_1=(E/\eta)(a/(f c))^3\) for \(F=f^3\), and its reduced denominator is a cube. The rational cube class is exchanged by the same \(E\) on returning to \(t=L/b_1\). If \(\eta_i\) and \(\theta_j\) are the cube-free parts of the reduced numerators of \(a_i\) and \(b_j\), the reduced numerator of \(L_{ij}\) is \(\eta_i\theta_j e_{ij}^3\) for a positive integer \(e_{ij}\), even when the two factors share primes. In particular \(\operatorname{den}(r_{ij})^3>\eta_i\theta_j\).

On the other row condition \(\operatorname{cf}_3(g_2)=\delta\). Since \(g_2\mid Km\) and \(\gcd(D,K)=1\), one has \(\delta\mid m\). Exchanging the two row markers similarly puts \(\operatorname{cf}_3(K)\) in the reduced numerator of \(a_2\). These constraints retain the cube parts of both numerators as variables.

For two integral linear forms \(A m+B n\) and \(C m+D' n\), their gcd divides \(AD'-BC\), since a Bézout identity for \(m,n\) cancels the parameter. Here the six forms \(m,n,n-m,Dn-Km,Fm-En,Hm-Gn\) have distinct branch points and pairwise nonzero determinants on the ordered chart. This bounds their common divisors on a fixed fibre, including \(g_2\mid DK,\ g_3\mid EF,\ g_4\mid GH\). It does not bound the individual cube parts or fix their denominator-prime support. To see the local limit even at fixed coefficients, take a prime \(p\equiv2\bmod3\) away from \(3DEFGHK\), and use \(t=p^{-3h}\) in \(\mathbb Q_p\). The first two terms of (1) have valuation \(-3h\) and unit parts, and the last two are units. Every unit is a cube here by Hensel and bijectivity of cubing on \(\mathbb F_p^\times\). Arbitrary denominator depths at a new prime are therefore compatible with all four local equations. This is a local statement, independent of the real inequality. [Determinant divisibility in Lean](../lean/WholeSquareFibreArithmetic.lean) · [Related effective bound and its denominator-support hypothesis](WholeSquareTwoShiftEffectivity.md)

## Quantitative height and a fixed-parameter control

Use multiplicative rational height \(\mathcal H\), put \(R=\max_{ij}\mathcal H(r_{ij})\), \(T=\mathcal H(t)\), and let \(B\) be the maximum of the four normalized axial root heights. Reduction of the positive fractions gives
\[
 \mathcal H(a_i)=\mathcal H(x_{i0})^3,\qquad
 \mathcal H(b_j)=\mathcal H(x_{0j})^3,\qquad
 \mathcal H(L_{ij})=\mathcal H(r_{ij})^3.
\]
Indeed \(1-(d/e)^3=(e^3-d^3)/e^3\) for coprime \(0<d<e\), and the fraction is reduced. Thus \(\mathcal H(r_{ij})\le\mathcal H(x_{i0})\mathcal H(x_{0j})\). Using \(\mathcal H(x^{-1})=\mathcal H(x)\) and \(\mathcal H(xy)\le\mathcal H(x)\mathcal H(y)\), one obtains, in logarithmic heights,
\[
\begin{aligned}
 |h(a_2)-h(t)|&\le h(N)+h(L)\le6\log R,\\
 |h(b_1)-h(t)|&\le h(L)\le3\log R,\\
 |h(b_2)-h(t)|&\le h(M)\le3\log R.
\end{aligned}
\]
Thus \(R\le B^2,\ T\le B^3,\ B^3\le R^6T\). The axis heights are comparable on each fixed fibre with explicit error depending on its shape. Inversion itself preserves height exactly. On the varying family these formulas have no upper bound for \(R\) in terms of \(T\) alone.

If the marked complement is chosen to have the largest height \(T_{\max}\) among the four axes, then \(R\le T_{\max}^{2/3}\). A bound \(T_{\max}\le C R^\beta\) with \(\beta<3/2\) would yield the absolute cutoff \(R^{1-2\beta/3}\le C^{2/3}\). Across choices of the marker, the two heights on opposite axes differ in logarithmic height by at most \(3\log R\), and the two on the same axis by at most \(6\log R\). In particular reciprocal changes only give \(T_{\max}\le R^6 T_{\min}\) when starting from the smallest axial height. These comparisons alone produce no such subcritical inequality.

The distinction can be tested while all four lift equations hold. Start with the edge \(u=728/729\), \(v=999/1000\) supplied by the preceding rectangle. Fix \(U>u\) that is a neighbor of \(v\). Then take \(V>v\) among the neighbors of \(u\) outside the finite intersection of the neighbor sets of \(u,U\). The established density and finiteness of common neighbors give infinitely many such \(V\). Choose \(U\) avoiding the finitely many coincidences in the two fixed columns. Next exclude the finitely many \(V\) that cause a collision involving the third column. The four axis complements \(u,U,v,V\) all have cube reciprocal axes. The quotient complements \(uv,Uv,uV\) are from rational roots and \(UV\) is the missing cube condition. Both \(t=u\) and the transposed parameter \(L/t=v\) are fixed, as are \(L=uv\) and \(k=U/u\). Nevertheless \(\mathcal H(uV)\ge\mathcal H(V)/\mathcal H(u)\) is unbounded, hence so is the height of the rational quotient \(r_{12}\). These are eight rational roots with a positive ninth real root. [Dense neighbors, fixed common-neighbor finiteness and seed rectangle](multiplicative_normalization.md)

The prime factors required by (3) can also move in this control. For any prime \(p\ne3\), start at \(u=1-(1+p)^{-3}\). Its reduced numerator has \(p\)-valuation one. Choose \(v,U,V\) by the same neighbor argument. Since the two quotients in the first marked row are rational, (3) forces \(p\) into both of their complement numerators. This limitation of the algebraic reduction survives the four rational axis conditions and three of the four quotient cubes. The full rationality of the fourth quotient remains an additional arithmetic condition.

Conversely a bounded \(\eta\) alone leaves \(T\) unbounded even at the first split. Choose positive rational points on \(X^3-Y^3=7\) and write their primitive triples as \(a^3-b^3=7c^3\). A prime dividing \(a,b\) would also divide \(c\), including at 7 because \(v_7(7c^3)\ge3\) would force \(v_7(c)\ge1\). Hence \(t=7c^3/a^3=1-(b/a)^3\) is reduced and has \(\eta=7\). The infinitely many positive rational pairs yield distinct \(t\), and the same three-edge construction extends each to four rational axes. [Infinitely many positive pairs in the gap-seven class](single_gap_limits.md)

## The exact remaining bounds

For a fixed marked complement \(t\), bounding the shapes non-effectively is equivalent to finiteness of the set of \(U>t\) for which \(t,U\) have at least two distinct common neighbors in the cube-complement graph. Each such pair of neighbors gives a full ordered lift, using the reconstruction above, and \(U\) is recovered from the shape by \(U=Nt/L\). For each fixed \(U\), the common-neighbor set is finite by the earlier Faltings argument. The unresolved comparison in terms of \(t\) therefore ranges over the second row complement \(U\), even before asking for effectivity in \(t\). [Common-neighbor reduction](multiplicative_normalization.md#two-distinct-vertices-have-only-finitely-many-common-neighbors)

A uniform bound on the heights of the shapes that **actually lift over** \(\mathbb Q\) would give finiteness through Northcott and Faltings on each fixed fibre. The converse follows by taking the maximum over a finite set of primitive grids. For an explicit cutoff one can use \(R\le R_0\) and an effective bound on \(T\) for these finitely many possible shapes. More precisely, if \(B_i\) are the four individual axial root heights, the lcm of their denominators is the primitive pivot. This follows from \(\texttt{clear\_axes}\) in one direction and the fact that their denominators divide the pivot in the other. Each primitive axial root is at most \(\prod_i B_i\), using its numerator and the product of the other denominators. Additivity gives \(Z^3<2(\prod_i B_i)^3\) for the largest primitive root \(Z\). The four comparisons give
\[
 Z^3<2R^{12}T^4,\qquad R\le Z^2,\qquad T\le Z^3.
\]
The last two inequalities follow directly from the product ratios and the marked axial denominator. Thus simultaneous absolute bounds for the shape and the marked parameter are equivalent to an absolute bound on the original projective height, including with effective constants. [Primitive divisibility from four axial roots](../lean/WholeSquareCanonicalAxialCutoff.lean)

For a fixed height range of shapes, Faltings gives a finite maximum of \(T\) over all lifts. Equation (4) makes the finite, coefficient-dependent twist menu explicit. It gives no effective maximum over the resulting primitive homogeneous systems with unrestricted cube parts. Even an effective bound in the coefficients would still require an absolute restriction on which shape heights occur. The fixed-parameter control isolates why a comparison in the reverse direction must use the fourth rational quotient. [Faltings](https://doi.org/10.1007/BF01388432)

Eight declarations passed in the original environment with Lean 4.33.1 at the pinned Formal Conjectures and mathlib revisions. Lean checks reconstruction in both directions, sortedness and distinctness, reciprocal cube equivalence, the exact gcd of the cleared branch fractions, prime residue divisibility, FLT3 exclusion and determinant divisibility. The height calculations, twist systems, and moving-parameter controls use the written proofs and cited external arithmetic. The axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. [Source SHA-256 and kernel output](../evidence/WholeSquareFibreArithmetic.kernel.log)
