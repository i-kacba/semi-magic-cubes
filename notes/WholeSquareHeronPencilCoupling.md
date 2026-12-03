# Coupling the rectangle and pencil systems on the common Mordell curve

The two marked systems have an exact signed correspondence. On their common curve, the Cayley coordinate of each rectangle ordinate is the ratio of the two opposite line coordinates at the same additive cell. Five rectangle ordinates recover all six line ordinates and the primitive grid. This gives uniform reciprocal height bounds with no twist term after passage to \(y^2=x^3+1\). The bounds have no contraction. They leave the common marked height unbounded.

## The exact interaction of the reduced twists

Write \(A=16D=a u^6\) and \(AS^2=b v^6\), with \(a,b\) signed sixth-power-free integers and \(u,v>0\). Write \(S=s r^3\) with \(s>0\) cube-free. At each prime put \(e=\nu_p(a)\in\{0,\ldots,5\}\), \(f=\nu_p(s)\in\{0,1,2\}\). Then
\[
 b_p=(e+2f)\bmod 6,\qquad
 v=u r k,\qquad k=\prod_{e+2f\ge6}p,\qquad
 b k^6=a s^2. \tag{1}
\]
The product defining \(k\) is squarefree and supported on \(s\). In particular \([a]=[b]\) in the signed square-class group and \(s\) is determined by the pair \((a,b)\), by reading \(f\) from \(2f\equiv b_p-e\bmod6\). The common cube scale \(r\) of the sum is invisible to the pair. A finite menu of \((a,b)\) therefore determines a finite menu of \(s\), and (1) leaves \(S=s r^3\) unbounded at the level of compatible twist data. For actual grids, a finite menu of \(a\)'s already suffices for qualitative finiteness by the fixed-Heron packet result. [Fixed-Heron fibre theorem, including its effectivity limitation](WholeSquareHeronFixedTwist.md)

Over \(K=\mathbb Q(\alpha)\), \(\alpha^3=s\), carry the normalized line model \(E_b\) to \(E_a\) by
\[
                (x,y)\longmapsto ((k/\alpha)^2x,\ (k/\alpha)^3y).
\]
Its ordinate factor \(k^3/s\) is rational. The normalized lines and original rectangle marks thus have **rational ordinates on the common curve** even when the line abscissae lie in the cubic extension. If \(Y_i,T_j\) are the transported line ordinates, their differences are
\[
                    Y_i-T_j=\frac{8S}{u^3}g_{ij}^3. \tag{2}
\]
This follows either from (1) or directly by transporting the raw line marks by \(\sqrt[3]{S}\) and reducing by \(u\). In a primitive grid their joint denominator is exactly \(u^3/\gcd(u^3,8S)\), and \(\sum Y_i-\sum T_j=8S^2/u^3\). The common denominator of these differences can differ from both earlier normalized model denominators. [Lean transport](../lean/WholeSquareHeronPencilCoupling.lean) · [Raw six-mark dictionary](WholeSquareHeronPencil.md) · [Denominator control on the line model](WholeSquarePencilOrdinateHeight.md)

## The common cross formula, including the trace sign

The original rectangle omitting an original row and column lies in the four arms of an additive cross about their omitted cell. Indeed, in the coordinates \((i+j,i-j)\bmod3\), moving simultaneously by equal nonzero row and column offsets fixes the second coordinate, and opposite offsets fix the first. Let \(R_i=\prod_j g_{ij}\), \(C_j=\prod_i g_{ij}\) in the additive order. The rectangular product for this cross is
\[
                         P_{ij}=\frac{R_i C_j}{g_{ij}^2}.
\]
On \(E_a\) its abscissa is \(X_{ij}=4P_{ij}/u^2\). The transported line abscissae are \(L_i=4S^{1/3}R_i/u^2,\ M_j=4S^{1/3}C_j/u^2\). Combining their product with (2) gives
\[
   \left(\frac{L_i M_j}{X_{ij}}\right)^3=(Y_i-T_j)^2,\qquad
   X_{ij}^3=\frac{(Y_i^2-a)(T_j^2-a)}{(Y_i-T_j)^2}.
   \tag{3}
\]

To fix the sign of the rectangle ordinate \(W_{ij}\), use the raw integers \(p=P_i,\ q=Q_j,\ z=p-q\) for the crossing. In this calculation \(P_i,Q_j\) are the pencil nodes. The four cube values on the arms sum to \(S+z\). The two opposite products of arm values in original order are \(h(p)/z\) and \(h(q)/z\), with \(h(t)=St^2-E_2t+E_3\). Hence the old positive-trace convention uses \(t_{\rm trace}=Sz-(h(p)+h(q))/z\). For \(v_p=2Sp-E_2,\ v_q=2Sq-E_2\), the completed square gives
\[
      t_{\rm trace}=\frac{D-v_pv_q}{v_p-v_q}.
\]
Multiplying by 4 and reducing by \(u^3\) gives the signed relation on the common curve,
\[
                     W_{ij}=\frac{a-Y_i T_j}{Y_i-T_j}.
                     \tag{4}
\]
The sign matches the old \(+4t_{\rm trace}\) rectangle marks. It works for both signs of \(a\). Equations (3) and (4) are an exact correspondence, with a cube-root extraction in (3) for general pairs. [Original trace convention](WholeSquareHeronFixedTwist.md) · [Lean signed bridge](../lean/WholeSquareHeronPencilCoupling.lean)

## Cayley ratios recover the common ordinate shift

Fix \(c^2=a\) over an algebraic extension and put \(\Phi(y)=(y+c)/(y-c)\). None of the physical marked abscissae vanishes, so both factors are nonzero. Put
\[
         U_i=\Phi(Y_i),\quad V_j=\Phi(T_j),\quad
         W^*_{ij}=\Phi(W_{ij}).
\]
Factoring the numerator and denominator of (4) gives
\[
                              W^*_{ij}=U_i/V_j. \tag{5}
\]
This is an exact rank-one system in the multiplicative group. The line polynomial identity gives equality of the two products \(\prod_i(Y_i\pm c)=\prod_j(T_j\pm c)\) on substituting \(t=\mp c\). Therefore
\[
                 \prod_i U_i=\prod_j V_j,\qquad
                 \prod_i(U_i-1)=\prod_j(V_j-1). \tag{6}
\]
The second equality uses \(U_i-1=2c/(Y_i-c)\), and likewise on the other side. [Pencil polynomial identity](WholeSquarePencilOrdinateHeight.md) · [Lean Cayley factors](../lean/WholeSquareHeronPencilCoupling.lean)

Choose the five rectangle readings along an additive cross of indices, for example \(i=0\) or \(j=0\), and set
\[
  u_i=W^*_{i0},\quad v_0=1,\quad v_j=W^*_{00}/W^*_{0j}\ (j=1,2),
  \qquad U_i=t u_i,\quad V_j=t v_j .
\]
Then \(\prod u_i=\prod v_j\). Write \(A_e=e_e(u)-e_e(v)\) for \(e=1,2\). Expanding the second equation of (6) gives \(tA_1-t^2A_2=0\), so
\[
                              t=A_1/A_2.
\]
If \(A_2=0\), then also \(A_1=0\), so the two monic cubics with roots \(u_i\) and \(v_j\) would agree. No \(u_i=v_j\) is possible on the strictly separated physical grids. Thus the scalar is recovered without an exceptional physical locus. The six Cayley coordinates, the six ordinates on the common curve, and the primitive roots are determined by these five rectangle ordinates and the coefficient \(a\). Only the six Cayley coordinates are needed to recover the projective root cubes, since the common factor \(c\) cancels from their ordinate differences. [Lean coefficient separation and scalar recovery](../lean/WholeSquareHeronPencilCoupling.lean)

## Absolute height estimates with neither twist bounded

Use logarithmic absolute projective heights \(h\) and write \(H=e^h\). Put \(\boldsymbol u=(u_0,u_1,u_2,v_0,v_1,v_2)\) in projective coordinates. The five Cayley inputs give a multihomogeneous monomial presentation of this vector with degree one in each input. For example, writing the five inputs as \(p_{ij}/q_{ij}\), one can clear all six coordinates by \(q_{00}q_{10}q_{20}p_{01}p_{02}\). Thus
\[
                  h(\boldsymbol u)\le\sum_{\rm five} h(W^*_{ij}).
\]
The recovered \(U_i=A_1 u_i/A_2,\ V_j=A_1v_j/A_2\) are presented by pairs of quadratic forms. This gives \(\max(h(U_i),h(V_j))\le2h(\boldsymbol u)+\log 6\). In the other direction, (5) gives \(h(W^*_{ij})\le h(U_i)+h(V_j)\). All estimates use absolute heights over the quadratic field or the split rational case.

The actual root height is recovered more sharply without passing through individual ordinate heights. Put \(F_i=A_1u_i-A_2,\ G_j=A_1v_j-A_2\). All six are nonzero since the physical Cayley coordinates are never one. The two monic cubics with roots \(u_i\) and \(v_j\) have equal constant coefficient, and their difference is \(t(A_1t-A_2)\) when the \(v\)-cubic comes first. Evaluating at the two lists gives
\[
\prod_{\ell}(u_i-v_\ell)=u_iF_i,\qquad
\prod_k(u_k-v_j)=v_jG_j .
\]
The normalized ordinate difference divided by \(c\) is \(2A_1A_2(v_j-u_i)/(F_iG_j)\) because \(\Phi^{-1}(z)/c=(z+1)/(z-1)\). Clear the nine crossing factors using the two product identities. Up to the same scalar at every cell,
\[
 [g_{ij}^3]_{ij}=
 \left[u_i v_j\prod_{k\ne i,\ \ell\ne j}(u_k-v_\ell)\right]_{ij}. \tag{7}
\]
The nine expressions are homogeneous of degree six, with integer coefficients of archimedean sum at most \(16\). The primitive projective root-cube vector has height \(3\log Z\). Thus
\[
        3\log Z\le 6h(\boldsymbol u)+\log 16,
        \qquad Z<3 H(\boldsymbol u)^2. \tag{8}
\]
In particular a uniform estimate \(H(\boldsymbol u)\le C Z^{1/2-\eta}\), for \(\eta>0\), would give the explicit global cutoff \(Z^{2\eta}<3C^2\). This upper estimate on a single projective vector would work as both twists vary. It would bound \(S\le3Z^3\) and both reduction scales \(u=O(Z^2),v=O(Z^3)\), since \(|D|=O(Z^{12})\). The known identities give (8) in the lower-bound direction. [Lean crossing-product reduction](../lean/WholeSquareHeronPencilCoupling.lean)

There is also a twist-independent formulation in canonical heights. Over a field of degree at most \(18\), adjoining \(\alpha\) and a sixth root of \(a\) puts both systems on the fixed curve \(E_1:y^2=x^3+1\). The Cayley map becomes \(y'\mapsto(y'+1)/(y'-1)\). On this one curve \(h(y')=3\widehat h+O(1)\), and the two linear forms of the Cayley transformation change the height by \(O(1)\). Consequently
\[
 \widehat h(R_{ij})\le\widehat h(L_i)+\widehat h(M_j)+O(1),\qquad
 \max_{\rm lines}\widehat h\le2\sum_{\rm five}\widehat h(R_{ij})+O(1),
 \qquad \log Z\le 6\sum_{\rm five}\widehat h(R_{ij})+O(1).
\]
All constants are absolute. Independently, the projective height of the differences of the six ordinates on \(E_1\) is \(3\log Z\), since their common scaling does not change it. Thus \(\log Z\le\sum_{\rm six}\widehat h+O(1)\). On the raw rectangle model both \(4t_{\rm trace}\) and \(c_{\rm raw}=\sqrt{16D}\) are \(O(Z^6)\) algebraic integers. The transported raw line ordinates \(4(2St-E_2)\) have the same size, so all Cayley coordinates have \(h\le 6\log Z+O(1)\) and all the marked canonical heights are at most \(2\log Z+O(1)\). These inequalities compare sizes without any coefficient capable of producing height decay. A bound on the degrees of the marked points on \(E_1\) supplies the degree condition in Northcott's theorem, with the height condition still missing. [Height background](https://doi.org/10.1007/978-0-387-09494-6) · [Earlier low-degree constructions and scope](WholeSquareLowDegreePoints.md) · [Raw corner-product threshold](WholeSquareRarityCornerProduct.md)

## Why the twist fibre bounds do not supply a cutoff

If \(s\ne1\), over the normal Kummer extension obtained by adjoining \(\alpha,\zeta_3\), a generator sending \(\alpha\mapsto\zeta_3\alpha\) fixes each rectangle mark on the common model and sends each transported line mark to its order-three CM image \((x,y)\mapsto(\zeta_3 x,y)\). Hence the two subgroups are orthogonal for the Néron–Tate bilinear pairing. Indeed Galois invariance gives \(\langle R,L\rangle=\langle R,[\zeta_3]L\rangle=\langle R,[\zeta_3^2]L\rangle\), and the sum of the three line points is zero. This uses the group law on the Mordell curve, in contrast to the exact multiplicative relation (5) on its ordinate coordinate.

In the universal cube-value chart there is no nontrivial fixed linear relation among the fifteen marks. The nine cubed-cell forms have independent cube classes by their distinct simple zero divisors. This independence persists after adjoining a cube root of \(S\) and a sixth root of \(16D\). Each of \(S,D\) is a unit at the generic point of every cell hyperplane. For \(D\), at the hyperplane \(P_i=Q_j=t_0\) the difference of the monic cubics factors as \((t-t_0)(S t+C)\), with \(S t_0+C\) the nonzero generic difference of the two remaining pair products. Hence \(D=(S t_0+C)^2\) is nonzero generically there. The deck group on the nine independent cell roots acts via pairwise distinct characters on the six line-product marks and the nine four-arm marks. Their abscissae are nonconstant, by the included cell divisors, so none is torsion as a section of the fixed \(E_1\). Distinct character projections after tensoring with the CM field separate every putative universal linear relation. This is compatible with specialized relations, and with the established relations for the separate transversal isogeny marks. [Earlier nine-character argument](WholeSquareUnitaryMordellLedger.md) · [Different transversal isogeny system](WholeSquareHeronTransversalIsogeny.md)

The normalizations (1) preserve the signed square class of \(a\), allow it to vary, and forget the cube scale \(r\). Even the pairs \(a=b=\pm16p\) for odd primes \(p\) satisfy the class relation with \(s=1\). This concerns compatible twist data only. For a fixed compatible pair the corresponding set of grids lies in each individual fibre, so where both bounds apply its cardinality is bounded by the minimum of the two bounds. Summation over the compatible pairs remains uncontrolled. A global bound needs a finite menu of attained \(a\)'s, or a physical height inequality such as the strict saving in (8).

There are both-sign controls in the algebraic-root relaxation. For \(n\ge3\), the separated values \(P=(1,2,3)\), \(Q=(0,-n,-2n)\) give distinct positive cells with \(S=6+3n\) and \(D=(11-2n^2)^2-24(6+3n)>0\) for large \(n\). The values \(P=(n,n+1,n+2)\), \(Q=(0,-3,-6)\) give nine consecutive positive cells with \(S=3n+12\) and \(D=(3n^2+6n-16)^2-4(3n+12)n(n+1)(n+2)<0\) for large \(n\). The real cube roots are algebraic. Each system of points on \(E_1\) is defined over a field of bounded degree by adjoining a fixed number of cube roots and one square root, and the cross formulas hold. Both \(S\) and the real height grow. In both examples \(D\) is a quartic and is nonzero at the root of \(S\). Its nonconstant factors have infinitely many prime divisors among integer values by the elementary Schur argument. Outside the finite discriminant and resultant primes, lift a simple root of one factor modulo \(p\) to a residue modulo \(p^2\) of valuation exactly one for that factor. Its multiplicity in \(D\) is at most four, and \(p\nmid 2S\). It therefore contributes a nonzero valuation to both reduced sextic coefficients at unbounded \(n\) of the indicated sign. These controls show that strict positivity, the shared equations, and bounded degree allow unbounded height in the relaxation. Rational integral roots still supply an essential arithmetic condition.

Lean checks eleven declarations for the signed trace bridge, cross abscissa relation, shared twisting and normalization, Cayley factors, scalar recovery, and degree-six reading. The canonical-height estimates, character calculations and finite-fibre scope are written arguments. [Pinned Lean 4.33.1, SHA-256 and axiom output](../evidence/WholeSquareHeronPencilCoupling.kernel.log)
