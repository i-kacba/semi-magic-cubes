# Fixed prime support of a projective transversal and a ratio menu

For a sorted primitive positive integral root grid let \(T_\sigma\) be the transversal product and let \(K_\sigma=T_\sigma/\gcd_\tau T_\tau\). Choose any inversion of a nonidentity \(\sigma\), retaining the two rows and columns in increasing order. Write \(r\) for the uncrossed product divided by the crossed product on that rectangle. For every fixed finite rational prime set \(S\) and fixed finite menu \(T\subset\mathbb Q\), there are only finitely many grids for which some such choice has \(K_\sigma\) supported on \(S\) and \(r\in T\). All five nonidentity permutations are included. The exponents in \(K_\sigma\) may be arbitrarily large. [Lean theorem](../lean/WholeSquareProjectiveSupportFiniteness.lean)

## From the transversal to a fixed ring

Use the reordered chart
\[
 \begin{pmatrix}
 sa&sb&U\\
 sc&sd&V\\
 X&Y&e
 \end{pmatrix},
 \qquad r=\frac{ad}{bc},\quad
 \Delta_b=b^3-a^3,\quad\Delta_c=c^3-a^3.
\]
The crossed product is \(s^2bce\) and the uncrossed one is \(s^2ade\). Taking the quotient after removing the common transversal gcd expresses \(r=K_{\rm uncrossed}/K_\sigma\). Thus \(\operatorname{den}(r)\mid K_\sigma\) in lowest terms, even if \(\operatorname{num}(r)\) has moving prime factors. The corner identity gives \(0<r<1\). Given \(r\), the two normalized roots \(b/a,c/a\) belong to the genus-four rectangle fibre
\[
 (c/a)^3\big((r b/a)^3-1\big)=(b/a)^3-1,
 \qquad d/a=r(b/a)(c/a).
\]
The independent geometric premise \(\texttt{FibreFinite}\) makes the union of corner-ratio triples finite for a finite \(r\)-menu. [Rectangle fibres](WholeSquareCanonicalPrimitive.md#one-cyclic-transversal-suffices) · [Denominator support and finite shape union](../lean/WholeSquareProjectiveSupportFiniteness.lean)

For each nonempty fixed-ratio triple slice, choose one actual chart with integral corner entries \(a,b,c,d\) as representative. For any other member, multiply all nine roots by \(a\), and take its original first corner root as \(s\). The corner entries of the scaled grid are then precisely \(sa,sb,sc,sd\). Set \(L=abcd\). The six transversal products have all acquired the common factor \(a^3\). Use \(D=a^3\gcd_\tau T_\tau\) as their common divisor, so the exact crossed product remains \(K_\sigma D\). This choice avoids needing a primitive representative in the scaled chart. The final unscaling map uses the original primitive grid, whose representative is unique. [Rescaling and chart injection](../lean/WholeSquareProjectiveSupportFiniteness.lean)

The known divisibility gives
\[
 Nbc\mid K_\sigma Lx u,\qquad x^3\mid\Delta_b,\qquad u^3\mid\Delta_c.
\]
Consequently every prime of \(N\) lies in \(S'=S\cup\{p:p\mid L\Delta_b\Delta_c\}\), which is fixed for the chosen shape. This uses the exact selected transversal coordinate. It places no bound on \(N\). On any integral representatives \((X',Y',H),(U',V',J)\) from the section construction, its value is
\[
 F=X'^3J^3+U'^3H^3-a^3H^3J^3=N^3.
\]
If one replaces these representatives by their reduced homogeneous triples, the old section is the new section times the cube of the product of the two discarded integer scales. Thus the reduced nonzero section is still supported on \(S'\). This is the exact arithmetic interface to the fixed-ring theorem. [Section prime support](../lean/WholeSquareProjectiveSectionSupport.lean) · [Reduction of representatives and chart entry](../lean/WholeSquareProjectiveSupportFiniteness.lean)

## The geometric inputs on the two elliptic curves

The exterior affine pairs are \(x=X/s,y=Y/s,u=U/s,v=V/s\), with
\[
 y^3-x^3=\Delta_b,\qquad v^3-u^3=\Delta_c .
\]
An integral difference of cubes gives \(\operatorname{den}(x)=\operatorname{den}(y)\), since adding an integer preserves the denominator and cubing cubes it. This holds for the second pair as well. If the reduced denominators are \(H_0,J_0\), the corresponding primitive projective triples are
\[
 [\operatorname{num}x:\operatorname{num}y:H_0],\qquad
 [\operatorname{num}u:\operatorname{num}v:J_0].
\]
The first numerator and its denominator are coprime in each triple. Thus each triple extends over \(\mathbb Z\) and remains nonzero in every residue projective plane. No \(S\)-support restriction on \(H_0\) or \(J_0\) is used. [Reduced denominators for an integral gap](../lean/OneGapSiegel.lean)

The two projective Fermat curves are smooth genus-one curves with rational points at infinity. On their product, \(F\) is a nonzero section of \(\mathcal O(3,3)\), an ample line bundle. With the primitive representatives above, the section value is exactly \(\texttt{reducedSection}\). A prime outside \(S'\) cannot meet its zero divisor when this value is a unit. One may adjoin the finitely many bad primes of the two curves and the chosen model, still with a single ring for the fixed shape. Faltings's integral-points theorem on the complement of an effective ample divisor in an abelian variety gives \(\texttt{FixedPrimeAbelianFiniteness}\) for the rational pairs encoded by \(\texttt{supportedPairs}\). Each pair recovers the four exterior roots in corner scale and the additive cube equation recovers the last positive root. The primitive grid follows from the normalized rational grid. This input is distinct from the projective curve finiteness \(\texttt{FibreFinite}\). [Ample divisor and fixed-ring formulation](WholeSquareCanonicalAbelianIntegral.md) · [Faltings, Theorem 2](https://doi.org/10.2307/2944319)

## Two ways to obtain the ratio menu

**Square classes.** Let \(C\) be a finite set of positive integral representatives of square classes in \(\mathbb Q^*/\mathbb Q^{*2}\). A fixed bound on the positive square-free representative is one way to supply \(C\). If the class of \(1-r^3\) lies in \(C\), write \(1-r^3=c z^2\) for \(c\in C\) and put \(y=cz\), so \(y^2=c(1-r^3)\). The change of coordinates
\[
 X=-c r,\qquad Y=c y,\qquad Y^2=X^3+c^3
\]
is invertible on \(c\ne0\). Since \(\operatorname{den}(r)\mid K_\sigma\), \(X\) is \(S\)-integral. The equation makes \(Y\) \(S\)-integral as well: outside \(S\), the right hand side is integral, so a pole in \(Y\) is impossible. Lean expresses this through the reduced denominators, whose second and third powers agree. The fixed elliptic curve is nonsingular because \(c>0\). Siegel gives finitely many \(S\)-integral \((X,Y)\), hence finitely many \(r=-X/c\), for each \(c\). An effective solution of the same Mordell equations is available from the bounds for hyperelliptic equations over number fields. This makes the ratio stage effective with \(S,C\) supplied. [Mordell transform and finite square-class menu](../lean/WholeSquareProjectiveSupportRatioMenu.lean) · [Bérczes–Evertse–Győry, Theorem 2.2](https://arxiv.org/html/1301.7168v1#S2)

**Eisenstein norm.** Write \(r=m/n\) in lowest terms, \(n>0\), and assume \(m^2+mn+n^2\) is supported on \(S\), allowing enlargement of \(S\) in advance. In \(K=\mathbb Q(\zeta_3)\), \(r-\zeta_3\) and \(r-\zeta_3^2\) are integral outside the primes over \(S\). Their product equals \(r^2+r+1=(m^2+mn+n^2)/n^2\), a unit there since \(n\) is supported on \(S\). Each factor is therefore a unit there. After adjoining the primes over three, the two expressions
\[
 \frac{r-\zeta_3}{\zeta_3^2-\zeta_3},
 \qquad
 -\frac{r-\zeta_3^2}{\zeta_3^2-\zeta_3}
\]
are units whose sum is one. The effective two-variable unit equation theorem gives a finite list, and either entry recovers \(r\). The support restriction on the denominator is used as well as that on the norm. [Norm and unit-equation identities and final reduction](../lean/WholeSquareProjectiveSupportRatioMenu.lean) · [Bugeaud–Győry, Bounds for the solutions of unit equations](https://doi.org/10.4064/aa-74-1-67-80)

These statements give three finiteness criteria with a single fixed prime set on \(K_\sigma\). The ratio hypothesis may be a finite menu, a fixed finite collection of square classes, or fixed support of its reduced Eisenstein norm. The shape and abelian stages still use the two separate geometric finiteness inputs and give no effective height bound in this form. In particular a bound on the exponents in the transversal is unnecessary for finiteness, and the earlier fixed-section effective search needs additional information when those exponents grow. [Fixed-section effectivity and its hypotheses](WholeSquareFixedSectionEffective.md)

The Lean modules check the arithmetic interfaces, the finite permutation and chart unions, the Mordell transformation and the injection into the finite unit-equation set. The geometric theorems, the local-ring interpretation, and the effective bounds are external inputs as described above. All 15 audited declarations passed in the original environment with the pinned Lean 4.33.1, Formal Conjectures and mathlib. They use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. [SHA-256 and kernel output](../evidence/WholeSquareProjectiveSupportFiniteness.kernel.log)
