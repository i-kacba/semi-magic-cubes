# Primitive height and the joint denominator budget of the four-cube lift

For a sorted primitive integral grid with largest root \(Z\), let \(R\) be the largest multiplicative height of the four anchored product ratios and \(T\) the multiplicative height of the first row-axis complement. Then
\[
 Z^3<2R^{12}T^4,\qquad R\le Z^2,\qquad T\le Z^3 .
\tag{1}
\]
The two opposite matchings give an exact common cofactor for the product of the four complement denominators. The lcm of the four root denominators is a separate cancellation and is the primitive pivot. Full rationality gives exact cube constraints on the cofactors, with no subcritical height estimate obtained from these identities.

## Exact height normalization and the formal bridge

Write \(p=x_{00}\) and \(u_i=x_{i0}/p,\ v_j=x_{0j}/p\) for \(i,j=1,2\). Put \(z_{ij}=x_{ij}/p\), \(r_{ij}=z_{ij}/(u_i v_j)\), \(a_i=1-u_i^{-3}\), \(b_j=1-v_j^{-3}\), and \(L_{ij}=1-r_{ij}^3=a_i b_j\). Write \(t=a_1\) and \(T=\mathcal H(t)\). Here \(\mathcal H(q)=\max(|\operatorname{num}q|,\operatorname{den}q)\) is the standard multiplicative height on \(\mathbb Q\). The projective height of \([z_{ij}]\) is exactly \(Z\), since the given nine roots form a primitive representative and every entry is positive and at most \(x_{22}\). The Lean declaration uses Mathlib's standard projective tuple height and its primitive representative formula. [Lean normalization and bridge](../lean/WholeSquareFibreHeight.lean)

The least common denominator
\[
D=\operatorname{lcm}(\operatorname{den}u_1,\operatorname{den}u_2,
                     \operatorname{den}v_1,\operatorname{den}v_2)
\]
equals \(p\). Each of the four denominators divides \(p\), and multiplying the normalized axes by \(D\) makes their cubes integral. Cubical additivity then makes every \((D z_{ij})^3\) integral, which makes the rational number \(D z_{ij}\) integral. Primitive divisibility gives \(p\mid D\). This also shows that the least common denominator of all nine normalized roots is \(D\). Each primitive axial root is at most \(\prod_s \mathcal H(s)\), where \(s\) runs through \(u_1,u_2,v_1,v_2\). Use its own reduced numerator and bound \(D/\operatorname{den}s\) by the product of the other denominators. Thus \(Z^3<2(\prod_s\mathcal H(s))^3\).

For a positive rational \(q<1\), \(\mathcal H(1-q^3)=\mathcal H(q)^3\), because the reduced denominator is unchanged by subtraction from one. The same calculation gives \(\mathcal H(a_i)=\mathcal H(u_i)^3\), and similarly for \(b_j,v_j\). In the fibre chart,
\[
 a_2=(L_{21}/L_{11})t,\qquad b_j=L_{1j}/t .
\]
Thus the four cubed axial heights are bounded respectively by \(T,R^6T,R^3T,R^3T\), proving the first inequality of (1). For the reverse bounds the unreduced positive numerator and denominator of \(r_{ij}\) are both at most \(Z^2\), and those of \(u_1\) at most \(Z\). This proves \(R\le Z^2\) and \(T=\mathcal H(u_1)^3\le Z^3\). For any full rational lift, clear all nine denominators, divide the integral tuple by its positive gcd, and then use (1) on this representative. The scaling preserves positivity, order, the cube equations, and the affine ratios \(u_i,v_j,r_{ij}\). [Four-cube reconstruction](../lean/WholeSquareFibreArithmetic.lean)

## Two different exact cancellations

Let \(d_i=\operatorname{den}a_i\), \(e_j=\operatorname{den}b_j\), \(F_{ij}=\operatorname{den}L_{ij}\), and \(P=d_1d_2e_1e_2=(\prod_s\mathcal H(s))^3\). The last equality uses positivity and the strict inequalities on the chart. Set
\[
 G_{ij}=\gcd\!\big(|\operatorname{num}(a_i)\operatorname{num}(b_j)|,d_i e_j\big).
\]
The exact denominator formula gives \(d_i e_j=F_{ij}G_{ij}\). When the two axial roots and the corresponding quotient root are rational, all of \(d_i,e_j,F_{ij}\) are cubes, and \(G_{ij}\) is an integer cube. The fourth rational quotient therefore supplies the fourth such cube cancellation. In particular
\[
 P=\operatorname{lcm}(F_{11}F_{22},F_{12}F_{21})\,
     \gcd(G_{11}G_{22},G_{12}G_{21}).
\tag{2}
\]
At each prime this identity is the maximum of the two retained exponents plus the minimum of the two complementary exponents in the same \(v_p(P)\). Both factors in (2) are cubes, since the entries of each lcm and gcd are cubes. Thus taking cube roots gives an exact lcm of products of reduced denominators of the \(r_{ij}\), times a common integral cofactor. This identity is invariant under choosing \(t\), its inverse, or the transposed marker \(L_{11}/t\). It leaves the size of the common cofactor unbounded by the identity alone. [Exact matching and cube cancellation](../lean/WholeSquareFibreJointBudget.lean)

The fourth coordinate does give a pointwise choice of height budget. For \(F_{ij}=\mathcal H(L_{ij})=\operatorname{den}L_{ij}\), one has
\[
 P\le T^4 F_{11} F_{12} \min(F_{11}F_{21},F_{12}F_{22}).
\]
Indeed \(a_2/a_1=L_{21}/L_{11}=L_{22}/L_{12}\); use the cheaper expression to bound \(\mathcal H(a_2)\). With the transposed marker \(b_1\) the bound uses \(\mathcal H(b_1)^4 F_{11}F_{21}\min(F_{11}F_{12},F_{21}F_{22})\). Replacing each \(F_{ij}\) by the common \(R^3\) loses this choice. [Two paths to the unmarked axial height](../lean/WholeSquareFibreJointBudget.lean)

For the primitive root scale the relevant denominators are those of \(u_i,v_j\), not those of \(a_i,b_j\). Put
\[
 \Omega=\frac{\prod_s\operatorname{den}s}{D}\in\mathbb Z_{>0},\qquad
 J=\big(D\max(u_2,v_2)\big)^3 .
\]
Then \(\Omega\) is the exact common factor by which the product overcounts the primitive scale. Since each positive \(s>1\), \(\max(u_2,v_2)\le\prod_s s\). Consequently
\[
 J\le Z^3<2J,\qquad Z^3\Omega^3<2P .
\tag{3}
\]
The first inequality uses the two largest axial roots. This exact budget already includes all their denominator overlap. Its order is the order of the true cubic height. A related necessary constraint illustrates the direction of the arithmetic: \(\gcd(\operatorname{den}u_i,\operatorname{den}v_j)\) divides the reduced numerator of \(r_{ij}\). Indeed \(D_{ij}'=\operatorname{lcm}(\operatorname{den}u_i,\operatorname{den}v_j)\) clears \(z_{ij}\) by the cube equation. If the gcd is \(g_{ij}'\), the formula for \(r_{ij}\) is
\[
  r_{ij}=\frac{(D'_{ij}z_{ij})g'_{ij}}{\operatorname{num}u_i\,\operatorname{num}v_j}.
\]
The denominator is coprime to \(g'_{ij}\). This bounds each cross-axis gcd from above by a quotient numerator. A saving via \(\Omega\) would require a lower bound. [Exact lcm budget and bound with overlap](../lean/WholeSquareFibreJointBudget.lean)

Each axial root denominator divides \(D\), so \(\Omega\le D^3\le Z^3\). Even with the largest possible overlap, the coarse budget \(R^{12}T^4/\Omega^3\) is at least of order \(Z^{27}\) on any regime with \(R\asymp Z^2\) and \(T\asymp Z^3\). In that regime one would need a stronger replacement for the coarse product or an exclusion of the regime itself.

## The generic product and local tests

Writing \(L=L_{11}, M=L_{12}\), and \(k=L_{21}/L_{11}\), the product of the four inverse axis cubes is
\[
 (u_1u_2v_1v_2)^{-3}=\frac{(1-t)(1-kt)(t-L)(t-M)}{t^2}.
\tag{4}
\]
The four finite zeros are distinct and nonzero on the strict ordered chart. The paired interior products are \(z_{11}z_{22}=r_{11}r_{22}u_1u_2v_1v_2\) and \(z_{12}z_{21}=r_{12}r_{21}u_1u_2v_1v_2\). They differ in a constant of the fibre and have the same poles. In fact \((r_{12}r_{21})^3-(r_{11}r_{22})^3=(a_2-a_1)(b_2-b_1)>0\) by the complement products, so their unweighted difference has the same poles as well. Using the established ramification index three, each product has a simple pole at every point over the four finite zeros and a double zero at every point over \(0,\infty\). The fourth rational ratio leaves this divisor unchanged, as do the reciprocal parameter changes after identifying the branch points. The lcm and gcd in (2)–(3) concern cancellation upon arithmetic evaluation. [Product identity](../lean/WholeSquareFibreJointBudget.lean) · [Ramification](WholeSquareRectangleTorus.md#fibres-and-exceptions)

Even with all four \(r_{ij}\) rational, a local lift need not have root denominator overlap. At \(p\equiv2\bmod3\) outside the finitely many primes at which the four distinct finite zeros \(1,1/k,L,M\) collide with each other or with zero or infinity, take \(t=1-p^{3h}\) in \(\mathbb Q_p\). Exactly one inverse axis cube has valuation \(3h\) and the other three are units. Every unit is a cube by Hensel at such \(p\). The exponent of \(p\) in the product of the root denominators therefore equals the exponent in their lcm, and both are \(h\). Also, at \(t=p^{-3h}\) with \(k,L,M\) units, the first two complement denominators have depth \(3h\) each and the opposite complements have valuation \(3h\). All \(F_{ij}\) have depth zero. This permits \(G_{11}G_{22}\) and \(G_{12}G_{21}\) to share the full depth \(6h\) in (2). Both tests give local lifts of a fixed rational ordered shape. [Existence of rational ordered shapes](WholeSquareRectangleTorus.md#height-cones-and-the-remaining-rational-lift)

There is also a test with moving shape and every axial complement denominator large at the same prime. Take four \(p\)-adic axial roots of valuation \(h>0\) at a prime \(p\equiv2\bmod3\). All four interior cube values \(u_i^3+v_j^3-1\) are units, and their cube roots exist locally. The axial complements have depth \(3h\) and each \(r_{ij}=z_{ij}/(u_i v_j)\) has denominator depth \(2h\). Thus the local exponent \(2/3\) relating the two denominator depths is attained with the fourth quotient condition included. Here every \(G_{ij}\) is a \(p\)-adic unit, both matchings retain the full denominator depth, and the root overlap also has depth zero. This excludes a prime-by-prime saving of positive proportion in either budget from the local cube conditions.

On the fixed rational shape, all the displayed valuation and cube conditions hold on open \(p\)-adic neighborhoods of the chosen parameters. Weak approximation lets one impose them at any finite list of good primes and choose the same rational parameter inside the positive real interval, avoiding the finitely many real collisions. This gives simultaneous lifts over those completions. A rational lift still requires the four cubes over \(\mathbb Q\).

## The branch with all heights growing

Use the known ellipse family with raw root order \((A,B,C,D,U,U_2,S,S_2)\), witness layout \((A,D,U;C,B,U_2;S,S_2,*)\), and raw ninth cube \(W=U^3+S^3-A^3\). For \(n\equiv-1\bmod31\) and large \(n\) the ninth root has degree three, and the other eight are rational. Each raw quadratic grows as \(n^2\) and \(W\) grows as \(n^6\). The eight quadratics reduce modulo 13 to eight distinct irreducible monic quadratics up to leading coefficient, and \(W\) has nonzero remainder modulo each, with leading coefficient nonzero. Thus the original polynomials are pairwise coprime over \(\mathbb Q\). Bézout over \(\mathbb Q[n]\), followed by clearing a constant denominator, bounds the gcd of their integer values uniformly. [Polynomial residue certificate](../lean/WholeSquareFibreHeightControl.lean) · [Earlier family and exact ninth equation](WholeSquareMovingUnits.md#what-the-moving-primes-do-to-the-nine-cell-height)

Each of the four affine axis heights and its reduced denominator is therefore of order \(n^2\). Both the numerator and denominator polynomials of \(r_{ij}^3\) have degree twelve, and they have no common polynomial factor. This is true also in the fourth cell, using \(A^3 W\) for its numerator. Hence every quotient height is of order \(n^4\), using the absolute height power identity in the fourth cell. Each of the four possible marked parameters has height of order \(n^6\). The lcm of the four axial denominators is of order \(n^2\) because it divides \(A\) and is at least any one denominator. The projective algebraic root height is also of order \(n^2\), by the primitive rational cube values and the height power identity. Thus, on this full-incidence algebraic control,
\[
 R\asymp n^4,\qquad T\asymp n^6,\qquad
 \Omega\asymp n^6,\qquad
 \frac{P}{\Omega^3}\asymp J\asymp n^6,\qquad R^{12}T^4\asymp n^{72}.
\]
Both opposite retained products in (2) have order \(n^{24}\), while \(P\asymp n^{24}\), so their common cofactor is bounded here. The exact lcm shortcut is large and still leaves a budget of cubic order. On this family \(R\asymp Z^2\) and every \(T\asymp Z^3\), attaining both reverse exponents and giving the raw budget of order \(Z^{36}\). The missing arithmetic is rationality of the fourth quotient, equivalently of the ninth root, on all of these points.

## Explicit subcritical target

For positive integers \(a,b\) with \(a\le3b\), an estimate
\[
 (R^{12}T^4)^b\le C Z^{3b-a}
\]
on all primitive lifts gives \(Z^a<2^bC\) by (1). The same implication holds with \(J\), or with \(P/\Omega^3\), in place of \(R^{12}T^4\) by (3). In particular, if \(Z\) were unbounded, any limit \((\rho,\tau)\) of the normalized logarithms \((\log R/\log Z,\log T/\log Z)\) would lie in \([0,2]\times[0,3]\) and satisfy \(12\rho+4\tau\ge3\). The algebraic control reaches \((2,3)\), so the upper bounds by themselves leave the entire large-height regime open over \(\mathbb Q\). Since \(J\asymp Z^3\), a uniform subcritical upper estimate for \(J\) is already equivalent to bounding the primitive root height. The exact denominator identities identify the cancellation to be bounded. [Cutoff implication](../lean/WholeSquareFibreJointBudget.lean)

The three Lean modules passed in the shared verification machine slot with Lean 4.33.1 and the pinned Formal Conjectures and mathlib revisions. The 23 audited declarations use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. Lean checks the normalization and height inequalities, the two matching formulas and cube cofactors, the factorization in the common parameter, the conditional cutoff, and the residue certificate. The divisor comparison, Hensel and weak approximation arguments, and height asymptotics use the written proofs. [Source SHA-256 and kernel output](../evidence/WholeSquareFibreHeight.kernel.log)
