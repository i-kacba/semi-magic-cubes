# Effective index bound for the three elliptic surfaces

Every strict class-3 triple on the three fixed surfaces has signed indices
\[
  \max(|n|,|m|,|\ell|)\le42\,000\,000
\]
in the orbit of \(B=(3,6)\) on \(E\colon Y^2=X^3+9\). The bound applies to each of the four cases of `plane_third_mark`, including the product case with the two arms interchanged. It gives a terminating exact enumeration of the marked triples. The enumeration and a bound for the remaining grid-fibre parameter are separate open steps here. [The three surfaces and the original finiteness proof](WholeSquareTieEllipticPair.md)

## Degree and projective height

Use the cubic embedding with coordinates \([X:Y:Z]\) and its Segre product in \(\mathbb P^{26}\). Put \(D_i=6Z_i-Y_i,\ L_i=3Z_i,\ f_i=L_i/D_i\). For \(e=0,1\) use the equation
\[
 (L_1D_2+L_2D_1-eD_1D_2)D_3-L_3D_1D_2=0.
\]
For the product use
\[
 L_1D_2(L_3D_2-L_2D_3)-L_2(L_2-D_2)D_1D_3=0.
\]
Their multidegrees are \((1,1,1)\) and \((1,2,1)\). Write \(W\) for any geometric irreducible component meeting the strict chamber. It has dimension two since the equation defines a nonzero divisor on the irreducible \(E^3\). On \(E^3\) the pullbacks \(H_i\) of the factor hyperplane classes satisfy \(H_i^2=0\) and \(H_1H_2H_3=27\). Intersecting the divisor of the equation with \((H_1+H_2+H_3)^2\) bounds \(\deg W\) by 162 for a sum and 216 for the product.

The projective height \(h\) below is the spherical Chow height in the arithmetic Bézout theorem, with natural logarithms. A uniform budget \(h(W)\le160000\) follows as follows. Multiply the sum form by \(Z_1Z_2Z_3\) and the product form by \(Z_1Z_3\). The forms are now quadratic in Segre coordinates, by assigning one pair of Segre factors to each expanded monomial. The sum of absolute coefficients is at most \(3(3\cdot7^2)+7^3=784\) for the sums and at most \(2(3\cdot7)^2+3(3+7)7^2=2352\) for the product. Call the resulting hypersurface \(D\). The primitive integral polynomial gives its Chow form by substitution of the signed maximal minors of the 26 hyperplane rows. These minors have absolute value at most one on unit rows by Hadamard. The integral of the logarithm of the absolute value of this Chow form over the unit spheres is at most \(\log2352<10\), and the spherical correction for a degree-two hypersurface is \(26\sum_{j=1}^{26}1/j\le676\). This estimate applies to the hypersurface cycle, with multiplicity if the form factors. Use additivity and nonnegativity of the normalized heights to bound each component. Thus \(h(D)\le700\).

For \(E\) in the displayed model the Weierstrass height is \((\log 9)/3<1\). Bounds (8)–(11) of Checcoli–Veneziano–Viada for \(N=3\) give \(c_2<5,\ c_3<30\), hence \(3\widehat h(P)\le h_2(P)+15\) and \(h_2(P)\le3\widehat h(P)+30\). Here \(\widehat h\) is the sum of the half-abscissa Néron–Tate heights on the factors. Torsion is dense in \(E^3\), so Zhang's inequality gives \(h(E^3)\le4\cdot162\cdot30\). The arithmetic Bézout constant in \(\mathbb P^{26}\) is \((27/2)\log2<14\). The strict component is a component of \(E^3\cap D\), since every \(Z_i\) and \(D_i\) is nonzero at its strict point. Its height is at most
\[
 162\cdot700+2(4\cdot162\cdot30)+14\cdot162\cdot2=156816.
\]
[Bézout, Zhang, height conventions and point comparisons, CVV §2](https://arxiv.org/abs/1605.04801) · [Spherical Chow height, Bost–Gillet–Soulé §3.1](https://doi.org/10.1090/S0894-0347-1994-1260106-X)

## Direct height argument in \(E^3\)

Write \(P=([n]B,[m]B,[\ell]B)\) and \(a=(n,m,\ell)\ne0\). Let \(a_k\) have largest absolute value. For an integer \(Q\ge2\), divide the unit square into \(Q^2\) half-open boxes of side \(1/Q\). Apply the pigeonhole principle to the fractional parts of the two ratios \(j a_i/a_k\), over \(0\le j\le Q^2\), where \(i\ne k\). The difference of two indices in the same box gives \(1\le q\le Q^2\) and integers \(v_i\) with \(|q a_i/a_k-v_i|<1/Q\). Put \(v_k=q\). Each \(|v_i|\le q\) since the ratios have absolute value at most one. Let \(L\) be the image of \(R\mapsto([v_1]R,[v_2]R,[v_3]R)\). Pulling back the three cubic sections shows
\[
 \deg L\le 3\|v\|^2\le9q^2\le9Q^4.
\]
The first inequality accounts for the isogeny degree if \(v\) is imprimitive. The degree is unchanged by translation.

The orthogonal residual \(a_\perp=a-((a\cdot v)/\|v\|^2)v\) has squared norm at most \(2a_k^2/(q^2Q^2)\), by testing projection against the scalar \(a_k/q\). Choose \(R_0\) over an algebraic extension with \([\|v\|^2]R_0=[a\cdot v]B\). The point \(P_\perp=P-([v_i]R_0)_i\) belongs to \(L+P\). Multiplying it by \(\|v\|^2\) and using the quadratic height law gives \(\widehat h(P_\perp)=\|a_\perp\|^2\widehat h(B)\). Torsion translates of \(P_\perp\) by points in \(L_{\rm tors}\) are Zariski dense in \(L+P\) and have that same canonical height. Consequently
\[
\begin{aligned}
 \deg L\cdot\widehat h(P_\perp)&\le18\,\widehat h(P)/Q^2,\\
 h(L+P)&\le6\deg L\cdot\widehat h(P_\perp)+60\deg L.
\end{aligned}
\]
The second line is Zhang's inequality and the point-height upper bound.

The auxiliary line has integer direction and is defined over \(\mathbb Q\). The rational pole argument in the original proof applies through \(P\), including constant coordinates, so \(L+P\) is never contained in \(W\). Thus \(P\) is an isolated component of \(W\cap(L+P)\). With \(d=\deg W\), arithmetic Bézout gives
\[
 h_2(P)\le d\,108\,\widehat h(P)/Q^2+9Q^4\bigl(h(W)+74d\bigr).
\]
For \(Q=128\), \(108d/Q^2\le2\). The lower point-height bound now gives
\[
 \widehat h(P)\le 9\cdot128^4(160000+74\cdot216)+15
    \le 42\,000\,000^2/4.
\]
The checked base-height estimate is \(97/192\) in base 2. Conversion to natural logarithms and \(\log 2>1/2\) give \(\widehat h(B)>1/4\). Since \(\widehat h(P)=(n^2+m^2+\ell^2)\widehat h(B)\), this proves the index bound. [Rational pole exclusion and base height](WholeSquareTieEllipticPair.md) · [Bézout and Zhang](https://arxiv.org/abs/1605.04801)

## Scope of the effective intersection theorems

- The unanchored \(W\subset E^3\) has codimension one and dimension two. Its isolated intersection with an elliptic torsion coset is of expected dimension zero, so it fails the strict anomalous-dimension inequality in CVV Theorem 1.1. Habegger's bounded-height theorem applies away from the geometric anomalous locus, with the codimension threshold \(s=2\) and no explicit constant. Viada's bounded-height non-density result uses the stricter subgroup codimension threshold \(\dim W+1=3\). The effective Mordell results of CVV and Veneziano–Viada cited below concern curves, with explicit CM constants in the latter. The bounded-height result for pencils of finitely generated subgroups of Amoroso–Masser–Zannier concerns tori. [CVV Theorem 1.1](https://arxiv.org/abs/1605.04801) · [Habegger](https://doi.org/10.1007/s00222-008-0170-6) · [Viada](https://arxiv.org/abs/0711.3533) · [CVV for curves](https://arxiv.org/abs/1602.04097) · [Veneziano–Viada Theorem 1.2](https://arxiv.org/abs/2006.02538) · [Amoroso–Masser–Zannier §2.3](https://arxiv.org/abs/1509.04963)
- A second proof of effectivity uses \(W\times\{B\}\subset E^4\). The extended point \((P,B)\) lies on the subgroup of direction \((n,m,\ell,1)\), and is isolated by its last coordinate. The ambient codimension inequality is \(4<2+3\), and the relative codimension in its minimal torsion coset is one. A positive-dimensional larger anomalous component of dimension \(r\) through it would lie in a torsion coset of dimension at most \(r+1\). That coset projects onto the last factor, because the projection contains the nontorsion \(B\). Its fibre at \(B\) has dimension at most \(r\) and is a finite union of connected cosets. A component of dimension \(r\) must be a whole fibre component and contains a geometric elliptic line through the point. The geometric pole argument below excludes such a line on \(W\). Thus the point is maximal torsion anomalous of relative codimension one. CVV Theorem 1.1 is effective for CM, with its displayed constants restricted to non-CM. Its point bound is independent of the field of definition of the variety. The same fibre argument for \(r=2\) gives weak transversality for the anchored component, since a proper torsion coset containing it would have dimension at most three. Checcoli–Viada Theorem 1.4 then also applies, with field-relative terms and constants depending on the ambient abelian variety and the chosen auxiliary \(\eta>0\). The codimension-two CM result of CVV14 and the Hubschmid–Viada addendum for non-CM concern maximal torsion anomalous subvarieties and effective heights in that codimension. The anchored argument deals with cosets over \(\overline{\mathbb Q}\), including those whose directions require extension of the base field. [CVV Theorem 1.1 and Proposition 3.2](https://arxiv.org/abs/1605.04801) · [Checcoli–Viada Theorem 1.4](https://doi.org/10.2140/pjm.2014.271.321) · [CVV14](https://doi.org/10.4171/rlm/666) · [Hubschmid–Viada addendum](https://www.numdam.org/articles/10.4171/RSMUP/23/)

### Geometric elliptic lines through strict orbit points

Over \(\overline{\mathbb Q}\), an elliptic line through \(P\) can be parametrized by \(R\mapsto([\alpha_i]R+[a_i]B)_i\) with \(\alpha_i\in\mathbb Z[\zeta]\), not all zero. In fact its subgroup admits an isogeny from \(E\), by a nonzero coordinate projection and its dual. A zero multiplier means that the entire coordinate has its finite value at \(P\). For a nonzero multiplier let \(K_i=\ker\alpha_i\). Each of the three pole phases \([\alpha_i]R=(\zeta^b-a_i)B\) has support a translate of \(K_i\) and every pole is simple. A given phase for \(i\) can meet at most one phase for \(j\). Applying the other multiplier to both equations would otherwise force \(\alpha_i(\zeta^b-\zeta^{b'})B=0\) for distinct \(b,b'\). This is impossible since a nonzero Eisenstein endomorphism is an isogeny and \(B\) is nontorsion. Each nonempty intersection of phases is a coset of \(K_i\cap K_j\). For maximal \(|K_i|\) and \(K_j\ne K_i\), the index of the intersection in \(K_i\) is at least three. An index-two quotient would have order two, on which the automorphism \(\zeta\) would act as the identity, contrary to \(1+\zeta+\zeta^2=0\).

On a sum surface, each phase needs another polar term at each point. Two unequal kernels of smaller or equal cardinality cover at most \(2/3\) of any maximal phase, so at least one other kernel equals the maximal one. If exactly two kernels are equal, all three phases of one must match phases of the other to cover its poles. Modulo the common kernel, the two maps then differ by an affine permutation of the triangle \(\{B,\zeta B,\zeta^2B\}\) with multiplier a unit. The permutation forces zero translation and multiplier \(\zeta^b\), by comparing the triangles' centres in the torsion-free Eisenstein lattice generated by \(B\). This preserves \(Y\) and gives identical functions. The two positive terms cannot cancel at their poles, because the third term has either a different kernel or is constant. A pair with opposite signs would leave the remaining term equal to \(e\le1\), contrary to strictness.

If all three kernels agree, the three supports in the common quotient are translates of the Eisenstein triangle with one of two orientations, after absorbing cube roots of unity into the phase labels. Two of them have the same orientation. Distinct translates in that orientation meet in at most one vertex since the six ordered nonzero vertex differences are distinct. Their symmetric difference then contains at least four points, which the three-point third support cannot cover. If the two supports coincide, the third must coincide as well, since it cannot have a private pole. Opposite orientations cannot coincide after translation, by comparing the triangle centres and then the vertices. Identical supports therefore give identical functions, and the signs \(+,+,-\) leave a pole. This argument also treats fewer than three moving coordinates.

For the product, if \(f_2\) moves, each of its poles has order two on the right, and therefore is a pole of \(f_1\) on the left. A phase of 2 lies in one phase of 1, so \(K_2\subseteq K_1\). The quotient induces \(\alpha_1=\beta\alpha_2\) where \(\beta\) is an Eisenstein endomorphism. The affine map with multiplier \(\beta\) sends the three poles on the second factor into the pole triangle on the first. Its three values are distinct by nontorsion and hence permute the triangle. On the lattice they have zero translation, and \(\beta=\zeta^b\), giving \(f_1=f_2\). The equation then forces \(f_3=2f_2-1\). Repeating the inclusion argument gives \(f_3=f_2\), a contradiction. When \(f_2\) is constant, \(f_2(f_2-1)\) is a nonzero constant. If just one of the other functions were moving, the product could not be constant. If both move, each simple pole of \(f_3-f_2\) would require a simple zero of \(f_1\), whose zeros have order three. This rules out the geometric lines required in the anchored argument, independently of how the torsion coset is defined.

## Finite congruence tests and lifting

Put \(U=(Y_1-3)/3,\ V=(Y_2-3)/3,\ W'=(Y_3-3)/3\). In the strict chamber all three belong to \((0,1)\) and the exact polynomial forms of the surface equations are
\[
\begin{aligned}
 (1-W')[2-U-V-e(1-U)(1-V)]&=(1-U)(1-V),\\
 (1-W')(1-UV)&=(1-V)^2.
\end{aligned}
\]
Each equation contains the whole boundary \((U,1,1)\). At any finite set of good reduction places or finite reduction depths, there is a positive common period \(M\), divisible by 3, for the reductions of \(B\). The congruence class \(m,\ell\equiv1\bmod M\) hits the boundary at all those places and contains arbitrarily large distinct indices in the required class modulo 3.

The boundary can also be approached by local solutions of the cleared equations where all three reciprocals are defined. At a good prime \(p\), increase \(M\) so \([M]B\) lies in a sufficiently small formal logarithm neighbourhood of the origin. Its logarithm is nonzero since the logarithm is injective there and \(B\) is nontorsion. The \(\mathbb Z_p\)-multiples of that logarithm give an open subgroup, and adding \(B\) gives a disc in the local closure of the index progression \(1\bmod M\). The ordinate is a local coordinate at \(B\) since \(dY/\omega=3X^2=27\) there. Thus the local \(U\)-values contain a disc about 1. Fix \(U\ne1\) in the disc, and choose \(V\ne1\) sufficiently close to 1. Each equation solves for \(W'\) near 1 with nonzero coefficient at \(V=1\), equal to \(1-U\). Its right side is nonzero for the chosen \(U,V\), so \(W'\ne1\). If the local cube conditions are included, \(U\) and \((U+2)/3\), and the corresponding values for the other coordinates, are cubes in a sufficiently small neighbourhood of 1 because the local cube subgroup of units is open. The local indices can be matched to any fixed precision simultaneously by the Chinese remainder theorem on the parameters \((n-1)/M,(m-1)/M,(\ell-1)/M\). Over \(\mathbb R\), \(E(\mathbb R)\) is connected and every nonzero integer multiple of \(B\) generates a dense subgroup. After imposing congruences, the three indices can be chosen independently to put the real readings into prescribed open subsets of the strict chamber. This concerns finite-precision tests of the fixed surfaces, with unrestricted indices. Grid-specific tests can impose additional conditions. [Formal groups and reduction, Silverman VII](https://doi.org/10.1007/978-0-387-09494-6)

For exact enumeration one can compute the rational coordinates of all multiples in the index box, retain the strict ones in class \(1\bmod3\), and index the resulting ordinates. Each ordered pair gives at most one required third ordinate per surface from the respective equation. The product denominator \(1-UV\) is positive, as is \(2-U-V-e(1-U)(1-V)\) when \(e\in\{0,1\}\): put \(a=1-U,\ b=1-V\in(0,1)\) and use \(a+b-eab>0\). Point comparisons and rational cube recognition are exact. No such exhaustive enumeration was run.

A retained ordered pair and the tie branch determine the four short rectangle ratios by the charts in the original proof. In the first branch \(s^3=F_0(p^3,q^3)\) and \((r,b,c,t)=(p/s,s,s,q/s)\). In the second \(s^3=F_1(p^3,q^3)\) and \((r,b,c,t)=(s,p/s,q/s,s)\). Rational positive cube extraction is decidable. Products of adjacent ratios then determine the long rectangle ratios. The four short ratios are distinct data from the four normalized axial gaps. The profile of the northwest rectangles is recovered, but the fibre still contains the rational parameter \(z=a_1\), with conditions
\[
 1-z,\qquad 1-(N/L)z,\qquad 1-L/z,\qquad 1-M/z
\]
all rational cubes, in the notation of `WholeSquareFibreArithmetic`. These equations fix the products of the axial complements. Scaling the row complements by one parameter and the column complements by its reciprocal leaves the products fixed. At each admissible rational value the four positive cube roots determine the normalized grid, and clearing the denominators gives the unique primitive integer lift. The two linear translation formulas on a supplied four-gap shape apply after this parameter is known. The qualitative `finite_two_distinct` transfer uses smooth-sextic finiteness. An effective bound on this remaining parameter for the enumerated profiles, or elimination of all profiles before lifting, would finish the effective branch. The existing conditional height theorem for fixed profiles assumes dependence of three marks on the varying \(E_T\), which is a separate hypothesis from membership in the fixed \(E^3\) surfaces. [Exact fibre](WholeSquareFibreArithmetic.md) · [Fixed-gap translation](WholeSquareTieTranslation.md) · [Conditional fibre height](WholeSquareTieDemjanenko.md)

Lean checks the denominator clearing, the passage from grid marks to the indexed surfaces, the finite menu and conditional finite-grid transfer, the common finite-period boundary, and the numerical height absorption and index bound under the stated height inequalities. The projective, geometric and external height inputs above remain written. [Lean](../lean/WholeSquareTieEllipticPairEffective.lean) · [Pinned audit](../evidence/WholeSquareTieEllipticPairEffective.kernel.log)
