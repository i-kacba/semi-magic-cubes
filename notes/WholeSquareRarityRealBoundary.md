# Real density at zero faces and collision walls

Use the sorted additive coordinates \((a,p,q,r,s)\) and cells
\[
 V_{ij}=a+(0,p,p+q)_i+(0,r,r+s)_j,\qquad z=V_{22}.
\]
All five coordinates are positive. Use Lebesgue measure in these coordinates and the inverse cube Jacobian \(3^{-9}\prod_{ij} V_{ij}^{-2/3}\). The shell of integer root height \(H\) is \(H^3\le z<8H^3\). Exact cell equalities lie on finitely many null hyperplanes. The previous sector analysis identifies precisely two logarithmic faces and bounds their combined contribution up to constants. The calculations below evaluate the coefficient and estimate shrinking neighborhoods of the faces and collision walls. [Sector analysis](WholeSquareRarityArchimedean.md) · [Lean](../lean/WholeSquareRarityRealBoundary.lean)

Put \(\beta=\mathrm B(1/3,1/3)=\Gamma(1/3)^2/\Gamma(2/3)\), with natural logarithms. With the integer-motivated condition \(a\ge1\), the real mass of the shell is
\[
 \frac{7\beta^3}{8\cdot3^9}\frac{\log H}{H^3}+O(H^{-3}).
 \tag{1}
\]
If one also imposes \(|V_c^{1/3}-V_d^{1/3}|\ge1\) for every distinct pair of cells, the mass becomes
\[
 \frac{7\beta^3}{24\cdot3^9}\frac{\log H}{H^3}+O(H^{-3}).
 \tag{2}
\]
Both conditions hold on every distinct positive integer-root grid, with arbitrary content. The real model has the same measure for the primitive question. Primitivity enters the discrete count.

## Normalization and logarithmic coefficient

Divide the values by \(H^3\), bringing \(z\) into \([1,8)\). The Jacobian-weighted measure scales by \(H^{-3}\). In these normalized values write \(y=(a,p,q,r,s)/z\) with \(\sum y_k=1\), and use \(dy\) in any four coordinates obtained by eliminating the fifth. The raw-value measure is \(z^4\,dz\,dy\) and the weight is \(z^{-6}W(y)\), where \(W=\prod V_{ij}(y)^{-2/3}\). Below \(I(\epsilon)\) denotes the normalized integral with minimum value at least \(\epsilon\), before the factor \(3^{-9}\). Thus the shape cutoff at a fixed \(z\) is \(y_a\ge\epsilon/z\).

Take the two disjoint neighborhoods \(y_q>3/4\) and \(y_s>3/4\). In the first put \(\lambda=1/4\), \(0<\rho=1-y_q<\lambda\), and
\[
 (y_a,y_p,y_r,y_s)=\rho(\theta_a,\theta_p,\theta_r,\theta_s),\qquad \sum \theta_k=1 .
\]
The six values in the first two rows are \(\rho L_{ij}(\theta)\), where \(L\) is the corresponding two-row chart with coordinates \((\theta_a,\theta_p,\theta_r,\theta_s)\). The last row has values \(1-\rho(\theta_r+\theta_s),1-\rho\theta_s,1\). The other neighborhood is the transpose with the same coordinate measure. The substituted shape measure is \(\rho^3\,d\rho\,d\theta\). One obtains
\[
 W\,dy = F(\theta)G(\rho,\theta)\,\frac{d\rho}{\rho}\,d\theta,\qquad
 F=\prod_{i<2,j<3} L_{ij}^{-2/3},\quad
 G=\bigl((1-\rho(\theta_r+\theta_s))(1-\rho\theta_s)\bigr)^{-2/3}.
 \tag{3}
\]
Here \(G=1+O(\rho)\) uniformly by the derivative bound on \([3/4,1]\). The two Jacobians follow by replacing \(q\) by the total \(z\), then replacing \(\theta\)'s fourth unnormalized coordinate by \(\rho\). These replacements have unit absolute determinant. Scaling the four independent coordinates in the first transformation and the three in the second gives the powers \(z^4,\rho^3\). [Cell formulas and transpose in Lean](../lean/WholeSquareRarityRealBoundary.lean)

The total angular coefficient \(A=\int F\,d\theta\) has an explicit evaluation. Put \(p_*=\theta_p\), \(x=\theta_a\), \(y_*=\theta_a+\theta_r\). In these unit-determinant coordinates, the six values are
\[
 x,\ y_*,\ 1-p_*,\ x+p_*,\ y_*+p_*,\ 1,\qquad 0<x<y_*<1-p_* .
\]
Use \(u=x/p_*,v=y_*/p_*,t=(1-p_*)/p_*\). Since \(p_*=(1+t)^{-1}\), the absolute Jacobian is \(p_*^4\). The six factors scale by \(p_*^{-4}\), leaving the product of \([b(1+b)]^{-2/3}\) for \(b=u,v,t\) on \(0<u<v<t\). Permuting the three coordinates divides the integral on the positive octant by six. The one-variable substitution \(b=h/(1-h)\) gives the beta integral with both parameters \(1/3\). Consequently
\[
 A=\frac{\beta^3}{6}.
 \tag{4}
\]
[Scaling cancellation in Lean](../lean/WholeSquareRarityRealBoundary.lean) · [Euler beta identity](https://dlmf.nist.gov/5.12)

## All zero faces and the minimum cutoff

At a point of the closed nonnegative coordinate cone a value vanishes exactly when every member of its support vanishes. The zero cells, when present, form an initial rectangle. The maximum numbers enclosed by sets of \(1,2,3\) vanishing coordinates are \(1,2,4\). For four coordinates the count is six when the omitted coordinate is \(q\) or \(s\), and at most three otherwise. The origin is outside the normalized shell. To handle arbitrary hierarchies of small coordinates, take the increasing-order sectors and integrate their successive ratios as in the previous sector proof. For the \(12/11\) power of the weight the first three ratio deficits are at least \(3/11,6/11,1/11\). The fourth deficit is at least \(20/11\) when the enclosed count is at most three. In a critical sector restricted to the complement of the two neighborhoods, the largest coordinate is \(q\) or \(s\), is at most \(3/4\), and the fourth largest is at least \(1/16\). The last ratio is bounded below. This proves \(W\in L^{12/11}\) on the complement, and \(F\in L^{12/11}\) on the angular simplex by applying the first three ratios to the four small coordinates. The simplex estimates can be obtained on the window \(1\le\sum x_k\le2\) by homogeneity. The same ratio argument at the original power allows the additional factor \(\theta_k^{-1/4}\) for any angular coordinate \(k\), since each deficit decreases by at most \(1/4\). On the complement it allows the factor \(y_a^{-1/4}\). [Support and ratio calculation](WholeSquareRarityArchimedean.md#all-ordered-sectors) · [New deficits and completeness in Lean](../lean/WholeSquareRarityRealBoundary.lean)

In particular \(\int F|\log\theta_a|<\infty\), and the bulk mass removed by \(y_a<u\) is \(O(u^{1/4})\). In (3) with \(y_a\ge u\), the contribution of \(G=1\) is
\[
 \int F(\theta)\log_+(\lambda\theta_a/u)\,d\theta
   =A\log(1/u)+\int F\log(\lambda\theta_a)\,d\theta+O(u^{1/4}),
\]
where \(\log_+(t)=\max(0,\log t)\). For the error, integrate \(\log(u/(\lambda\theta_a))\) on \(\theta_a<u/\lambda\) and use \(\log v\ll v^{1/4}\) for \(v\ge1\). The \(G-1\) term converges to its full integral with error \(O(\int F\min(\lambda,u/\theta_a))=O(u^{1/4})\). Thus the finite part \(C\) in
\[
 I(\epsilon)=\tfrac74 A\log(1/\epsilon)+C+O(\epsilon^{1/4})
 \tag{5}
\]
exists. It is the bulk and two finite cusp contributions just displayed, integrated against \(z^{-2}dz\), with the cusp terms \(2A\log z\) included. The factor \(7/4=2\int_1^8z^{-2}dz\) gives (1) at \(\epsilon=H^{-3}\). This also shows that the untruncated integral with only exact equalities deleted diverges. [Radial integral in Lean](../lean/WholeSquareRarityRealBoundary.lean)

## Uniform neighborhoods of zero values and coincidences

Fix \(0<\epsilon\le1/8\) and take any nonempty finite list of tests in the normalized shell. Each test bounds a single cell or the absolute difference of two distinct cells by \(t_e\in(0,1/8]\), either in value units or in root units. In either cusp call the six small cells low and the remaining three high. A zero-cell test is compatible only for a low cell. A difference test is compatible only within one group. Incompatible tests miss that cusp, since high values are at least \(3z/4\) and cross-group gaps at least \(z/2\). The cube-difference factorization gives a cross-group root gap at least \(1/6\) in normalized root units.

For a compatible test set \(\gamma_e=1\) in value units. In root units put \(\gamma_e=1/3\) for tests on a low cell or a pair of low cells and \(\gamma_e=1\) for a pair of high cells. Define \(R=\min_e t_e^{1/\gamma_e}\) in each compatible cusp. Up to constants independent of all thresholds, the following bounds hold, with \(\kappa=1/12\).

- On the complement of the cusps the mass of the intersection is \(O(\min_e t_e^\kappa)\), uniformly in the minimum cutoff. A root-distance test implies a value-distance test by the cube-difference factorization on roots at most \(2\). The corresponding affine slabs have Lebesgue measure \(O(t_e)\), and Hölder with the preceding \(L^{12/11}\) norm gives the estimate.
- In one compatible cusp the mass of the intersection, integrated over \(1\le z<8\), is \(\frac78 A\log_+(R/\epsilon)+O(1)\). If \(R\le\epsilon\) it is \(O((R/\epsilon)^{1/36})\). Tests expressed entirely in value units allow \(1/12\) in the latter bound.
- Angular excision of width \(\delta\) about any fixed finite family of nonzero linear forms costs \(O(\delta^{1/12}(1+\log(1/\epsilon)))\) in the two cusps combined. This includes the coefficient forms in the cell tests and the differences among the four angular coordinates. On the bulk the corresponding affine slab bound is \(O(\delta^{1/12})\) for any fixed finite family of nontrivial walls.

For the cusp estimates, every compatible test is automatic for \(\rho\le cR\), for example with \(c=1/64\). The power \(\rho^{\gamma_e}\) bounds the magnitudes uniformly. For fixed \(\rho>0\), passing test \(e\) restricts \(\theta\) to a slab of width \(O(t_e/\rho^{\gamma_e})\). For low cube roots this follows by cubing the angular roots bounded by one, and for high cube roots it follows from the factorization on \([(3/4)^{1/3},1]\). A low zero-root test gives the stronger width \(O(t_e^3/\rho)\), which also implies the stated angular mass bound after clipping at one. Each angular form is nonzero. Even if its restriction is constant on the simplex, the constant is then nonzero and the same slab bound applies. For a test attaining \(R\), Hölder bounds the mass at radius \(\rho\) by \(O(\min(1,(R/\rho)^{\kappa\gamma_e}))\). Its integral against \(d\rho/\rho\) above \(cR\) is bounded. Above the lower restriction \(\rho\ge\epsilon/z\) it has the claimed power bound when \(R\le\epsilon\). Below \(cR\), replacing \(\log_+(cRz\theta_a/\epsilon)\) by \(\log_+(R/\epsilon)\) costs at most a constant and \(|\log\theta_a|\), both integrable. The \(G-1\) term is uniformly bounded. This proves the intersection estimates. Finite unions in one cusp use the largest effective radius among compatible events, since their automatic radial pieces are nested and the summed errors are bounded. The linear forms and the cross-group separation are checked for every cell pair by the coefficient tables and transposition. [Collision directions, cube bounds, clipped log, and radial power tail in Lean](../lean/WholeSquareRarityRealBoundary.lean)

For the event of **some** root collision at tolerance \(t\), the effective radius is \(t\) in each cusp, attained by two high cells. Collisions within the six low cells alone have radius \(t^3\) in that cusp. With \(\epsilon=H^{-3}\), \(t=H^{-1}\), both cusps together therefore remove \(\frac74 A\,2\log H+O(1)\) from (5), which proves (2). Equalities with gaps exactly \(t>0\) have measure zero by radial homogeneity. At a fixed shape each such level selects at most one \(z\). A unit spacing imposed in raw **value** units has \(t=H^{-3}\), and removes only \(O(1)\) from the normalized integral. When root spacing is imposed at tolerance \(t\), removing the minimum cutoff entirely changes the remaining mass by \(O((\epsilon/t)^{1/4}+\epsilon^{1/4})\) for \(0<\epsilon\le t\). On each cusp the spacing forces \(\rho\gg t\) through the high row. The additional deleted set has \(\theta_a<\epsilon/(z\rho)\), and its angular mass is \(O((\epsilon/\rho)^{1/4})\) by the angular moment. These estimates include intersections of zero faces, ties of ratios, and simultaneous coincidence conditions. [Exact log factors in Lean](../lean/WholeSquareRarityRealBoundary.lean)

## What is needed on the discrete shell

Let \(\Omega_H\) be the shell in raw value units with minimum value and pairwise root spacing at least one. Its primitive integer-root count is
\[
 N_H^{\mathrm{prim}}
   =\sum_{n\in\Omega_H\cap\mathbb Z^5}
       \mathbf 1_{\nexists d\ge2:\ d^3\mid n_k\ \forall k}
       \prod_{i,j}\mathbf 1_{\{V_{ij}(n)\text{ is a positive integer cube}\}} .
\]
The five chart coordinates are integer linear readings of cell values, and all cell values are integer linear combinations of them. Thus the cubic divisibility filter is exactly root primitivity on each jointly cubical point. Comparison with the absolutely continuous Jacobian measure on this same shell is open. An explicit sufficient bound for eventual exclusion is
\[
 N_H^{\mathrm{prim}}\le K_H \,3^{-9}\!\int_{\Omega_H}\prod_{ij}V_{ij}^{-2/3}\,dV_{\rm chart}
            +E_H,\qquad K_H=o(H^3/\log H),\quad E_H=o(1).
 \tag{6}
\]
A proof by regions needs such a bound after summing all errors over the cusp and bulk pieces, including neighborhoods whose parameters move with \(H\). The root spacing and the zero-face bounds establish the continuum term, with no bound on \(K_H\) or \(E_H\). The residual-cube packing counts a different measure and requires a joint arithmetic filter within each label fibre. The Euler cohort also uses a fixed matched discrete population and yields a ratio there. [Four-residual tube and rounding threshold](WholeSquareRarityTubes.md#the-remaining-discrete-estimate) · [Primitive shell and cohort distinction](WholeSquareRarityEulerCohort.md#disjoint-exceptional-strata-and-the-absolute-threshold)

Lean checks the coordinate and collision identities, completeness of the critical-axis cases, the sector deficits, cube inequalities, scaling cancellation, radial estimates and coefficient arithmetic. The multivariable changes of variables, beta evaluation, Hölder estimates and the assembly of the asymptotics are the written proof above. [Lean](../lean/WholeSquareRarityRealBoundary.lean) · [Pinned audit](../evidence/WholeSquareRarityRealBoundary.kernel.log)
