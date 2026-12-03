# Low-genus tests on the Euler surface

Both physical rulings and all real \((1,1)\) graphs with both Kummer layers active have no lifts of geometric genus zero or one in the positive distinct chamber. For general curves dominating both rulings there is an exact ramification test and a necessary lower bound on excess contacts. On the smooth plane cover the canonical divisor is nef, and logarithmic BMY gives explicit bounds on the ruling degrees of smooth rational and elliptic curves. These results leave the general low-genus classification open. [Branch and resolution](WholeSquareEulerCubicSurface.md)

## The physical chart and the two rulings

Use \(t=m^3\), \(z=(a-b)/(a+b)\), and \(y=(c-d)/(c+d)\). The degree-six product model has equations \(y^2=D(t,z)/3\) and \(w^3=F(t,z)\), with \(D=3tz^2+t-1\). The chamber has \(m>0,\ -1<z<1,\ z\ne0,\ y\ne0\) and \(m\ne1\). At \(m=1\) the two corner pairs would have the same sum and the same sum of cubes, hence the same unordered members. Also \(y+z\ne0\) in the chamber, since its vanishing would give \((t-1)(3z^2+1)=0\). Thus the inverse to the Euler chart is regular there. Both \(D\) and \(F\) are nonzero there, since \(c\ne d\) and the ninth root is nonzero. A curve contracted to a point of the product base cannot meet this open, where the covering map is finite.

For fixed physical \(m\), the two quadratic branch points and the three cubic branch points on the \(z\)-line are simple and disjoint. The discriminant of \(F\) has exceptional \(t\)-factors \(t-1\), \(2t+1\) and \(G(t)\). Here \(G(t)>0\) for \(t>0\) by its coefficients. The intersection resultant has factor \((t-1)^3H(t)\). For \(t>0\) the last three terms of \(H\) are
\[
 195t^2-15t+1=195(t-1/26)^2+37/52>0,
\]
and its other terms are positive. All five points contribute and the genus is \(4\) by Riemann–Hurwitz. This verifies every real physical \(m\)-fibre, including irrational \(m\). [Lean positivity and fibre test](../lean/WholeSquareEulerExceptionalCurves.lean)

For fixed physical \(z\), the double cover is branched at the three roots of \((3z^2+1)m^3=1\) and at infinity. The discriminant of the binary \(t\)-cubic only vanishes in \((-1,1)\setminus\{0\}\) at \(z=-1/3\), since \(J(z)=3z^4+2z^2(3-z)+1>0\). At that value,
\[
 F(t,-1/3)=-8(t+2)^2(10t-7)/27.
\]
At every other value the binary cubic has three distinct roots. At most one is \(0\) or \(\infty\), because \(F(0,z)\) and \(F(\infty,z)\) are coprime. Thus in either case at least two finite nonzero \(t\)-roots give six or more cubic branch points on the \(m\)-line. The two sets are disjoint, since the finite double branch requires \(t>0\), where \(H(t)>0\), and cubing the coordinate \(m\) makes the cubic order at infinity divisible by three. The genus is \(1+2b_3\ge13\), where \(b_3\) is the number of cubic branch points. [Discriminants and boundary cubics](WholeSquareEulerCubicSurface.md#both-rulings-of-the-product-base)

The surface does have low-genus boundary curves. For example \(z=0\) gives \(F=-(t-1)^3\), so over the algebraic closure its lift consists generically of three copies of the elliptic double cover \(3y^2=m^3-1\). Here \(a=b\).

## Exact contact conditions for curves moving in both rulings

Let \(B\) denote the normalization of a curve in the product base that dominates both rulings. Write \(d_m,d_z\) for their degrees on \(B\). For the two branch divisors \(B_2+L\) and \(B_3\), let \(I_2=4d_m+2d_z\) and \(I_3=9d_m+3d_z\) be the total contact orders. At a place of \(B\) before summing, use the order of the entire corresponding branch divisor, including both components of \(B_2+L\) when they meet. These orders give the Kummer residues modulo two and three because the other poles have the appropriate divisible orders. Let \(b_j\) be the number of places with nonzero residue modulo \(j\), and \(o\) the number nonzero in both. Let \(E_j\) be the total order of contact in excess of one, summed over places of positive contact with that divisor.

Over algebraically closed constants the active characters give degree \(e\in\{1,2,3,6\}\) of a connected component of the lift. The geometric genus is given exactly by
\[
 2g_{\rm lift}-2=e\left(2g(B)-2+\frac{b_2}{2}+\frac{2b_3}{3}-\frac{o}{3}\right).
\]
In particular a genus-one base needs \(b_2=b_3=0\), and bases of larger genus are excluded. On a rational base an active double character has at least two branch places and even branch count. An active triple character has at least two branch places, since the residue sum is zero modulo three and there is no nontrivial unramified cover of a projective line. With just one active character, \(b_2\le4\) or \(b_3\le3\), respectively. With both active, the only possibilities for genus at most one are inertia lists \((6,6)\) in genus zero and \((2,3,6)\) in genus one. Indeed if \(n_2,n_3,n_6\) count the three inertia indices, then \(n_2+n_6,n_3+n_6\ge2\) and \(3n_2+4n_3+5n_6\le12\). [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Lean signature check](../lean/WholeSquareEulerExceptionalCurves.lean)

Each positive order \(r\) on the \(j\)-divisor satisfies \(r-1\ge(j-1)(r-\mathbf1_{r\not\equiv0})/j\). Summing and using the lists above gives
\[
 E_2+E_3\ \ge\ 8d_m+3d_z-2.
\]
The right side comes from \(I_2/2+2I_3/3\) and rounding down the maximal residual credit \(7/3\). Consequently an upper bound \(E_2+E_3\le8d_m+3d_z-3\) on every candidate base curve would close the global exclusion for the Euler chart. For another two-character chart the same argument gives the criterion in terms of its two branch intersection degrees. The individual ruling ramification budgets cannot substitute directly for contact bounds. Near a smooth branch curve with both coordinate derivatives nonzero, a local graph of the form \(z=f(m)+s^N,\ m=m_0+s\) has unramified coordinate maps and an arbitrarily high contact \(N\). This exhibits the missing global estimate for moving curves. [Lean contact budget](../lean/WholeSquareEulerExceptionalCurves.lean)

For a real base curve and both active characters, \(b_3=2\), so the two nonzero cubic residues are \(1\) and \(2\). Each place is fixed by conjugation. The common branch places must therefore lie over real intersections of \(B_3\) with \(B_2+L\). There are exactly two such points, the node \((m,z)=(1,0)\) and the infinity point \((\infty,s_\infty)\) where \(17s_\infty^3-3s_\infty^2+3s_\infty-1=0\). The finite positivity of \(H\) excludes other real intersections with \(B_2\), and the infinity cubic is strictly increasing. For a singular base image two normalization places could map to the same centre. [Real intersection and cubic bounds](../lean/WholeSquareEulerExceptionalCurves.lean)

## Both active characters on real Möbius graphs

A real base curve of degree one in both rulings is \(z=M(m)\) for a real Möbius transformation. The double character is active on a graph with a physical point. At a regular negative real value of \(m\), \(D<0\), whereas it is positive at the physical point. A geometrically split square class with a positive real value would give nonnegative values at every real regular point. Assume the triple character is active as well.

For a rational lift both common branch places are required, so the graph goes through both real centres. For an elliptic lift exactly one common place is required. First consider any graph through the finite centre, which is an odd double place. The other odd place must be infinity because the numerator is a quintic with positive leading coefficient. If \(M(\infty)=\infty\), the graph is \(z=s(m-1)\) and the residual quartic after removing \(m-1\) is \(h m^4-hm^3+m^2+m+1\) with \(h=3s^2>0\). It cannot be a square, by its quadratic, linear, and constant coefficients. Otherwise write \(z=s(m-1)/(m+k)\) with \(s\ne0\), \(k\ne-1\). The double numerator factors by \(m-1\), with residual quartic
\[
 (1+h)m^4+(2k+1-h)m^3+(k+1)^2m^2+(k^2+2k)m+k^2,\qquad h=3s^2 .
\]
This quartic must be a square. Comparing its coefficients gives the alternatives
\[
 k=0,\ h^2-6h-3=0,\qquad\text{or}\qquad
 11k^2=8k+16,\quad h=3k(2-k)/8 .
\]
For \(s=s_\infty\), the strict interval \(7/25<s_\infty<1/3\) contradicts both alternatives. This rules out the rational mixed case. [Lean quartic test](../lean/WholeSquareEulerExceptionalCurves.lean)

In the elliptic case with the finite centre common, the same parameter alternatives remain. Reduce them at \(37\) after substituting \(h=3s^2\). For \(k=0\), all four roots reduce to \(s=14,18,19,23\). In the second case the residue pairs \((k,s)\) are \((13,12),(13,25),(18,1),(18,36)\). The leading coefficients are units at \(37\), so exact algebraic parameters are integral there and these residues exhaust the alternatives. In each residue class the polynomial
\[
 P(m)=F^h(m^3,1;\ s(m-1),m+k)
\]
is \((m-1)^2Q(m)\), with \(Q\) of degree ten, squarefree and nonzero at \(1\). The factor \((m-1)^2\) also holds before reduction by the node equation. The Bézout certificates prove good reduction of the residual polynomial, hence there are ten simple finite cubic branch contacts away from the node in characteristic zero. This contradicts \(b_3=2\). Lean checks the residue roster and all polynomial certificates by interpolation at \(13\) and \(19\) residues for identities of degrees at most \(12\) and \(18\). [Lean residue certificate at \(37\)](../lean/WholeSquareEulerExceptionalCurves.lean)

Finally take an elliptic mixed graph whose common place is infinity. Write \(z=s_\infty(m+b)/(m+k)\), \(b\ne k\), \(h=3s_\infty^2\). For \(k=0\) the double numerator after cancelling \(m^2\) is \((1+h)m^3+2hb m^2+hb^2m-1\). The derivative discriminant is \(4hb^2(h-3)<0\), so the cubic is squarefree over the algebraic closure. This would give four double branch places. For \(k\ne0\) the unique odd finite root \(u\) is positive, since the double numerator is strictly negative for \(m\le0\). Put \(x=m/u,\ w=k/u,\ \beta=b/u,\ \lambda=u^3\). The double numerator, divided by \(u^2\), must be
\[
 \lambda x^3[(x+w)^2+h(x+\beta)^2]-(x+w)^2=(x-1)(a x^2+b' x+w)^2 .
\]
The constant term permits the displayed sign choice for \(w\). The coefficients of \(x,x^2\) give \(b'=(2+w)/2,\ a=(4+3w)/8\). The remaining coefficients give \(\lambda=a^2/(1+h)\), \(\beta=(a(2b'-a)/(2\lambda)-w)/h\), and the quartic equation
\[
 4h[(1+h)(b'^2+2aw-2ab')-a^2w^2]=[(1+h)(2b'-a)-2aw]^2.
\]
The residue verifier at \(31\) takes all three reductions of \(s_\infty\) and every irreducible factor of this quartic. In each finite quotient field it verifies that the denominator factors in \(\lambda,\beta\) are units and
\[
 F^h(\lambda x^3,1;\ s_\infty(x+\beta),x+w)
\]
has degree eleven and is squarefree. The quartic keeps its degree in every residue class, so all exact algebraic solutions are integral there. The leading coefficient of \(x^{12}\) is identically zero at the infinity centre, and the good reduction gives eleven simple finite cubic branch contacts before reduction. Again this exceeds the allowed two. The identities reducing to the quartic are checked in Lean, and the finite extension remainders at \(31\) are checked by the separate exact verifier. [Lean contact equations](../lean/WholeSquareEulerExceptionalCurves.lean) · [Residue verifier at \(31\)](../evidence/WholeSquareEulerExceptionalInfinity.py)

Thus the mixed graph cases are exhausted. The graph case where the cubic character splits and the higher-bidegree cases still require global control of the contacts.

## Canonical degree bounds on the smooth plane cover

On the blown-up Euler plane write \(M_0,Z_0\) for the ruling fibre classes. Keep total exceptional transform coordinates. With \(A\) the sum of the first and second exceptional transforms at both isotropic points, \(I\) the sum of the two third transforms, and \(E_1,E_2\) the sums of the first and second exceptional transforms at the three finite centres, these classes are
\[
 M_0=2H-A,\qquad Z_0=3H-A-I-E_1 .
\]
The strict curve \(C_0=(z=0)\) has class \(Z_0-E_2\). Its plane equation \(r^3=p(p^2+3q^2)\) is a smooth cubic by the three first derivatives. All twelve centres lie on its strict transforms with multiplicity one, so \(C_0^2=-3\) and \(M_0C_0=2\). The canonical base class in the plane model is
\[
 T=6M_0+C_0,\qquad TC_0=9.
\]
Since \(M_0\) is nef and \(C_0\) is irreducible, \(T\) is nef by intersection with every irreducible curve. Its pullback \(K_S\) is nef and the smooth plane cover is minimal.

The strict branch has arithmetic genus \(37\), from \(325\) less the multiplicity losses \(2(66+66+3)+3(3+3)\). Its Euler characteristic is \(-72\). The base has Euler characteristic \(15\), so \(c_2(S)=3\cdot15-2(-72)=189\). Together with \(K_S^2=63\) this gives \(K_S^2-c_2(S)=-126\). The positive Segre-number criterion for bounding rational and elliptic curves on minimal surfaces of general type does not apply to this cover. [Langer, §9](https://arxiv.org/html/math/0012180) · [Lean invariant arithmetic](../lean/WholeSquareEulerExceptionalCurves.lean)

For a curve on the cover let \(d_m,d_z\) now denote its own ruling degrees, including its projection degree to the product image. If \(k=K_SC\) and \(e_2^{\rm exc}\) is the intersection with the pullback of \(E_2\), then
\[
 k+e_2^{\rm exc}=6d_m+d_z,\qquad
 e_2^{\rm exc}\le d_z,\qquad 2e_2^{\rm exc}\le3d_m.
\]
The first bound uses \(Z_0=C_0+E_2\) with \(C_0\) disjoint from the physical open. The second uses that each of the three exceptional components has multiplicity two in its own \(m\)-fibre, by the quadratic initial term for \(t-1\) at the second centre. Hence \(6d_m\le k\) and \(9d_m+2d_z\le2k\).

For a smooth curve of genus \(g\le1\), apply Langer's logarithmic BMY to the effective log-canonical pair \((S,C)\). The orbifold Euler number is \(c_2(S)-2+2g\). Adjunction gives \((K_S+C)^2=K_S^2+k+2g-2\). Therefore \(k\le500+4g\), giving
\[
 \begin{array}{c|cc}
     & d_m & 9d_m+2d_z\\\hline
 g=0 & \le83 & \le1000\\
 g=1 & \le84 & \le1008 .
 \end{array}
\]
For a nodal curve with \(\delta\) nodes, the orbifold Euler number is \(c_2(S)-2+2g+\delta\). Adjunction adds \(2\delta\), leaving the bound \(k\le500+4g+\delta\). Thus even nodal curves still need a singularity budget. For other moving charts this method applies whenever a resolved model supplies an inequality between canonical and ruling degrees, and the log singularities of the curves can be controlled. [Langer, Theorem 0.1 and the local node formula](https://arxiv.org/html/math/0012180) · [Lean degree budgets](../lean/WholeSquareEulerExceptionalCurves.lean)

The ruled fibres and mixed Möbius graphs are excluded in the stated scope. Neither the contact budget nor the smooth-curve degree cutoff decides all curves of genus zero or one on the surface. The outstanding global step is control of the simultaneous double and triple contacts for the remaining bidegrees, or of the singularity terms in a canonical degree bound. Lean checks the numerical and polynomial claims indicated above. The curve normalizations, the Riemann–Hurwitz transition, the resolution intersections, Langer's inequality and specialization of the two residue calculations are written inputs. [Pinned audit](../evidence/WholeSquareEulerExceptionalCurves.kernel.log)
