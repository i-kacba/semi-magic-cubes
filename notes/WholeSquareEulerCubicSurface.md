# The Euler cyclic surface is of general type

The two-parameter Euler completion gives a surface of Kodaira dimension \(2\). Its triple cover on the resolved Euler plane is smooth and has \(K^2=63\). A second smooth model from a double and triple cover of \(\mathbf P^1\times\mathbf P^1\) gives \(K^2=54\). These are squares on the indicated models. The surface meets the positive distinct chamber at the archived \(\mu=3/4,\ t_{\rm archive}=1\) completion. [Identification of the surface and its physical point](WholeSquareLowDegreePoints.md#cubic-records-and-a-surface-carrying-different-cubic-fields)

## The branch equation

Use \(p,q\) on Euler's affine plane, and let \(a,b,c,d\) be the four corner roots with \(a^3+b^3=c^3+d^3\). Set
\[
 m=p^2+3q^2=\frac{a+b}{c+d},\qquad t=m^3,\qquad
 z=\frac{a-b}{a+b}=\frac{1-pm}{3qm},\qquad
 y=\frac{c-d}{c+d}=\frac{p-m^2}{3q}.
\]
The rectangle gives \(3y^2=D(t,z):=3tz^2+t-1\). Conversely, on the dense open with \(m(y+z)\ne0\),
\[
 q=\frac{1-m^3}{3m(y+z)},\qquad p=\frac{y+m^3z}{m(y+z)}.
\]
Substitution yields \(p^2+3q^2=m\) by the double-cover equation. Thus the original parameter field is the double extension of \(\mathbf Q(m,z)\) defined by \(y^2=D(m^3,z)/3\).

Normalize \(c+d=1\). Multiplying each of the two new secant roots by \(t-1\) gives \((3tz-(t+2)y)/2\) and \((3tz+(t+2)y)/2\). The distinguished corner root is \(m(1+z)/2\). After adding the two cubes and subtracting the distinguished cube, eliminate \(y^2\). With the raw scaling \(c+d=6q\), the missing value is
\[
 N=\frac{(3qm)^3 F(t,z)}{(t-1)^3},\qquad
 F(t,z)=A(t)z^3+B(t)z^2+C(t)z+E(t),
\]
\[
\begin{aligned}
 A(t)&=17t^3+129t^2+69t+1,& B(t)&=-3(t-1)^3,\\
 C(t)&=3t^3+27t^2-9t-21,& E(t)&=-(t-1)^3 .
\end{aligned}
\]
The cube class of \(N\) is therefore that of \(F\) on the double base. Lean checks the raw secant identity and the elimination. [Lean branch calculation](../lean/WholeSquareEulerCubicSurface.lean)

## Both rulings of the product base

Write \(F^h\) for the bidegree \((3,3)\) homogenization before substituting \(t=m^3\). On \(Q=\mathbf P^1_m\times\mathbf P^1_z\), the triple branch curve \(B_3\) of bidegree \((9,3)\) is \(F^h(m_0^3,m_1^3;z_0,z_1)=0\), with generic weight \(2/3\). The double branch is \(B_2+L\), each of weight \(1/2\), where \(B_2\) is \(3m_0^3z_0^2+(m_0^3-m_1^3)z_1^2=0\) of bidegree \((3,2)\) and \(L=(m_1=0)\) is the infinity fibre. The pole orders of \(F\) are \(9\) at \(m=\infty\) and \(3\) at \(z=\infty\). The pole orders of \(D\) there are \(3\) and \(2\), respectively. Thus the only additional branch at infinity is \(L\). The cubic has no fibre component in the \(m\)-ruling, since its constant coefficient is nonzero except at \(t=1\), where the \(z^3\) coefficient is \(216\). There is no fibre component in the other ruling either. The two boundary cubics \(F(0,z)\) and \(F(\infty,z)\) sum to \(18z(z^2-1)\) and are nonzero at \(z=0,1,-1\). Its nonzero discriminant proves reducedness.

Over the \(t\)-line, the discriminant of the binary \(z\)-cubic is
\[
 -1728(t-1)^3(2t+1)^2G(t),\qquad
 G(t)=t^7+17t^6+147t^5+865t^4+2876t^3+3390t^2+1429t+23.
\]
The roots of \(G\) are simple and distinct from \(0,1,-1/2\). A simple discriminant zero gives a smooth point over the base parameter, by the local quadratic factor of the binary cubic. At \(t=-1/2\) the fibre is \(-27(z-1)^3/8\) and \(F_t=-108\) at \(z=1\). At \(t=1,z=0\) the leading term is \(54(t-1)z\), giving a node. The fibre cubics at \(t=0,\infty\) have discriminants \(39744,-6912\), so the change \(t=m^3\), ramified at just these two fibres, creates no singularities of \(B_3\).

Over the \(z\)-line the \(t\)-cubic has discriminant
\[
 629856z^3(3z+1)(3z^2+1)^2J(z),\qquad
 J(z)=3z^4-2z^3+6z^2+1 .
\]
The roots of \(J\) are simple and disjoint from the other factors. In particular its reduction modulo \(3z^2+1\) is \(2(z-1)/3\). At \(3z^2+1=0\) the \(t\)-fibre is \(-8z(t+2)^3/3\). At \(t=-2\), \(F(-2,z)=27(3z+1)(3z^2+1)\), so \(F_z\ne0\) there. These are smooth contacts of order three with that ruling. For \(z=\infty\) the fibre is \(A(t)=0\), whose discriminant is \(51018336\). The point at the intersection of the two infinity fibres is off \(B_3\). Lean checks both discriminants, the boundary cubics, and modular Bézout certificates at \(5\) for \(G,J\) and the intersection polynomial below. [Lean ruling certificates](../lean/WholeSquareEulerCubicSurface.lean)

The \(z\)-resultant of \(F\) with \(D\) is
\[
 (t-1)^3H(t),\qquad
 H(t)=64t^6+624t^5+1644t^4+403t^3+195t^2-15t+1 .
\]
The six simple zeros of \(H\) are nonzero and distinct from \(1\), giving eighteen transverse intersections after \(t=m^3\). At each of the three nodes \((m^3,z)=(1,0)\), \(B_2\) is smooth and tangent to one branch of \(B_3\) with contact order two. In the first blowup chart \(t-1=zv\), the three strict tangent directions at the meeting of the exceptional curve and the two tangent branches are \(z=0\), \(v+4z=0\), and \(v+3z=0\). The other branch of the node meets the first exceptional elsewhere. The only singularity of \(B_2\) is the cusp at \(m=0,z=\infty\), with local equation \(3m^3+(m^3-1)(1/z)^2=0\). It is off \(B_3\) since \(A(0)=1\). The infinity line \(L\) meets \(B_2\) transversely at \(3z^2+1=0\) and meets \(B_3\) transversely at the three roots of \(17z^3-3z^2+3z-1\). These sets are disjoint, as the latter polynomial reduces to \(-8z/3\) modulo \(3z^2+1\). This accounts for all singularities and intersections of the reduced branch on \(Q\). [Lean resultant and tangent-chart checks](../lean/WholeSquareEulerCubicSurface.lean)

## The degree-27 branch on the Euler plane

Return to \([p:q:r]\in\mathbf P^2\) with \(M=p^2+3q^2\). The cyclic triple cover is given by the homogeneous branch form
\[
 \mathcal B(p,q,r)=F^h(M^3,r^6;\ r^3-pM,3qM).
\]
Its degree is \(27\). On \(r=1\), it is exactly \(N(t-1)^3\), so there are no missing divisor factors from the raw secant expressions. At infinity it restricts to
\[
 M^{12}F^h(1,0;-p,3q).
\]
The line \(r=0\) is therefore unbranched as a component. The bases of \(m=[M:r^2]\) and \(z=[r^3-pM:3qM]\) consist altogether of the two isotropic points \([\alpha:1:0]\) with \(\alpha^2=-3\), and the three finite points \([p_0:0:1]\) with \(p_0^3=1\). The \(m\)-ruling has the two isotropic base points only. Lean checks the base equations and the homogenization identities. [Lean plane form and bases](../lean/WholeSquareEulerCubicSurface.lean)

Away from these base points the branch is smooth. On the chart \(r=1,\ qm(t-1)\ne0\), the given inverse identifies it with the pullback of \(B_3\) to the double base. The transverse intersections with \(B_2\) preserve smoothness under that pullback. On \(m=0,r\ne0\) the branch polynomial is nonzero. On \(t=1,r\ne0\) it vanishes only at the finite base points. At \(q=0,r\ne0\) away from the finite bases, the remaining zeros are the simple zeros of \(A(p^6)\); the coordinate \(1/z\) is regular there. On \(r=0,M\ne0\) the three zeros are simple along the line by the infinity cubic. These checks also show that the homogenized branch is reduced, as every component either meets the smooth chart or would have to be one of the tested boundary components.

At a finite base point let \(m_0=p_0^2\). The local coordinates \(1-pm,\ 3qm\) are independent. The leading cubic of \(\mathcal B\) is a nonzero multiple of \((1-pm)^3\) in these coordinates. After the first blowup the strict branch meets the exceptional only at \(z=0\), since \(F(1,z)=216z^3\). In the \(q,z\) chart,
\[
 p-p_0=-qz-q^2/p_0+O(3),\qquad
 t-1=3p_0q^2-6m_0qz+O(3).
\]
The second tangent cone is \(54z(4z^2-6m_0qz+3p_0q^2)\), three distinct lines because the quadratic discriminant is \(-12p_0\ne0\) and its constant coefficient in \(z\) is nonzero. The second blowup separates the branches. Each of the three finite clusters has multiplicities \((3,3)\).

At either isotropic base choose \(q=1\), local parameters \(r,M\) and \(\alpha=p|_{M=0}\). Write \(z_*=-\alpha/3\). The first tangent cone is a nonzero multiple of \(M^{12}\), since \(F^h(1,0;-\alpha,3)\ne0\). In the chart \(M=ru\) the strict equation is \(F^h(u^3,r^3;r^2-pu,3u)=0\). The exceptional has only the point \(u=r=0\) on the strict branch. Its tangent cone is a nonzero multiple of \(u^3(u^3+2r^3)^3\), of degree twelve. This uses \(F(t,z_*)=-8z_*(t+2)^3/3\). In the second chart \(u=rm\) the strict equation is \(F^h(m^3,1;r-pm,3m)=0\). On the new exceptional:
- At \(m^3=-2\) there are three smooth points, each of tangency order three to the unbranched exceptional. Indeed \(z=-p/3+r/(3m)\), \(p-\alpha\) has order at least two in \(r\), and \(F_z(-2,z_*)\ne0\).
- At \(m=0\) there is an ordinary triple point, with tangent cone \(F^h(0,1;r-\alpha m,3m)\). Its three lines are distinct by the \(t=0\) discriminant. This is the last base point of the \(z\)-ruling over this isotropic point. The third blowup separates the branches and resolves the remaining denominator pair.
- The complementary chart at \(m=\infty\) has no branch point, since \(F^h(1,0;-\alpha,3)\ne0\).

Thus each of the two infinity clusters has multiplicities \((12,12,3)\). In particular the order-three tangencies to an unbranched exceptional do not create surface singularities of the cyclic cover. The ruling charts exhaust the infinitely near base points. [Lean scaling identities for the two infinity charts](../lean/WholeSquareEulerCubicSurface.lean)

## Canonical corrections on smooth models

Blow up the twelve centres just listed on the Euler plane, and use \(H_0\) for the pullback of a line and \(E_i^*\) for total exceptional transforms. The strict degree-27 branch is smooth, and every blowup multiplicity \(b_i\) is divisible by three. Hence the exceptional curves are unbranched, and the smooth cyclic cover is defined by the bundle \(9H_0-\sum (b_i/3)E_i^*\) and the strict branch. Its canonical divisor is the pullback of
\[
 T=15H_0+\sum_i(1-2b_i/3)E_i^* .
\]
This follows from the ramification formula for the local equation \(s^3=f\). Using \(H_0^2=1,\ (E_i^*)^2=-1\) and the orthogonal total-transform basis, the square is
\[
 T^2=15^2-2(7^2+7^2+1^2)-3(1^2+1^2)=21,
 \qquad K^2=3T^2=63 .
\]
Here \(T\cdot H_0=15>0\). For large \(n\), \(h^2(nT)=0\) by Serre duality and the negative intersection of \(K_{\rm base}-nT\) with the nef \(H_0\). Riemann–Roch then gives quadratic growth of \(h^0(nT)\). This proves bigness of the canonical divisor and \(\kappa=2\). [Cyclic and abelian cover formulas, Pardini](https://doi.org/10.1515/crll.1991.417.191) · [Lean correction arithmetic](../lean/WholeSquareEulerCubicSurface.lean)

There is an independent calculation on the degree-six product model. Start with \(K_Q+\tfrac23 B_3+\tfrac12(B_2+L)\sim(6,1)\). At each node of \(B_3\) on \(B_2\), the first exceptional has valuation pair \((2,1)\) modulo \((3,2)\), hence inertia six and weight \(5/6\). Its correction is \(1+5/6-2(2/3)-1/2=0\). Blow up the remaining triple point of that exceptional and the two tangent branches. The second exceptional has valuation pair \((0,0)\), and its correction is \(1-5/6-2/3-1/2=-1\). Thus the adjusted class is the pullback of \((6,1)\) minus the three second exceptional curves. Its square is \(12-3=9\).

The remaining normalized cover singularities are crepant. At the meeting of the first exceptional with the other cubic branch, the local equations are \(a^3=x^2b,\ c^2=x\) in base coordinates \(x,b\). Dividing \(a\) by \(c\) gives the \(A_2\) equation \(a'^3=cb\). The double cusp contributes another \(A_2\), and the transverse double-branch intersections with \(L\) give \(A_1\) points. Transverse intersections with independent double and triple inertia are smooth after normalization. Resolving the rational double points gives the smooth model with \(K^2=6\cdot9=54\) and the same bigness test. [Lean correction arithmetic](../lean/WholeSquareEulerCubicSurface.lean)

## Scope of the test

The dense degree-three points on this surface are compatible with general type. The transferable test is to remove cube factors before compactifying, compute branch multiplicities in both rulings and at the base points, and check bigness of the corrected log-canonical divisor on the base. On a plane model with smooth strict branch of degree \(3k\) and all successive multiplicities divisible by three, the square to test is \((2k-3)^2-\sum_i(1-2b_i/3)^2\), together with positive intersection against the pulled-back line. Mixed inertia requires the extra corrections visible on the product model. These conditions concern the particular modeled surface. They give no classification of all surfaces in the physical chamber.

Lean checks the secant scaling, both discriminants, the intersection resultant, the local branch identities, the base equations, the modular squarefreeness certificates and the correction sums. Smoothness from the local discriminants, the resolution identifications and canonical bigness are the written geometric arguments. [Lean](../lean/WholeSquareEulerCubicSurface.lean) · [Pinned audit](../evidence/WholeSquareEulerCubicSurface.kernel.log)
