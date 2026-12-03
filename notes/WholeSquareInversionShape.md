# The shape of a fixed inversion rectangle

Fix \(0<r<1\). At the chosen inversion of a full grid, normalize the first retained corner to \(1\) and use the root chart
\[
 \begin{pmatrix}
  1&u&w\\ v&ruv&z\\ x&y&e
 \end{pmatrix}.
\]
The crossed transversal product is \(uve\), and the uncrossed ratio is \(r\). If its primitive projective coordinate \(K_\sigma\) has support in \(S\), each of the other five products divided by the crossed one is \(S\)-integral. There are four explicit degree-six maps from the fixed shape curve to elliptic curves. Any one with an effective list of abscissae for the eligible shapes gives an effective corner menu. The local integrality constraints permit arbitrary approaches to every pole of these abscissae. [Fixed-support hypothesis](WholeSquareProjectiveSupportFiniteness.md) · [Lean product formulas](../lean/WholeSquareInversionShape.lean)

## The four remaining transversals

In the order \((02),(01)(02),(02)(01),(12)\) in the reordered chart, the four ratios are
\[
 A=\frac{rxw}{e},\qquad B=\frac{yw}{ue},\qquad
 C=\frac{xz}{ve},\qquad D=\frac{yz}{uve}.
\tag{1}
\]
The identity and crossed ratios are \(r,1\), respectively. Thus \(AD=rBC\). Cube additivity gives
\[
 A^3+D^3+1=B^3+C^3+r^3 .
\tag{2}
\]
For example, write \(R=r^3,\ U=u^3,\ V=v^3,\ P=x^3,\ Q=w^3\). The corner relation is \(RUV=U+V-1\), and the three exterior formulas are \(y^3=P+U-1,\ z^3=Q+V-1,\ e^3=P+Q-1\). After multiplying (2) by \(UV(P+Q-1)\), its difference is \((P-1)(Q-1)(RUV-U-V+1)\). This verifies (2) with the actual inversion and all four remaining transversals.

At the repeated-corner section \(x=w=e=1,\ y=u,\ z=v\), the four ratios are \((r,1,1,1)\) independent of the shape. This also obstructs descending a regular expression in the relative products to a nonconstant rational function on the shape curve. Over the function field of the shape, choose \(s=x^3-1,t=w^3-1\). The five radicands \(1+s,u^3+s,1+t,v^3+t,1+s+t\) have private linear factors, giving a connected Kummer extension of the two-variable field. These factors are distinct because \(u,v\) are nonconstant and neither cube is identically one. Its open torus includes the section \(s=t=0\) with the indicated choices of roots. Any rational-function identity on this component between a shape function and an expression in the relative products which is regular at \((r,1,1,1)\) can be restricted to the section. The shape function would then be constant. An expression with a denominator vanishing there requires separate control of its prime divisors. [Exact identities and repeated section](../lean/WholeSquareInversionShape.lean) · [All relative denominators divide the selected coordinate](../lean/WholeSquareInversionShapeMenu.lean)

The other two corner relations sharing a retained direction are visible in the same four ratios. Put \(\rho_x=D/C=rB/A\) and \(\rho_w=D/B=rC/A\). Then
\[
 x^3\big((\rho_xu)^3-1\big)=u^3-1,\qquad
 w^3\big((\rho_wv)^3-1\big)=v^3-1 .
\]
For a physical distinct grid these labels and their displayed cubic factors are nonzero, and \(\rho_x,\rho_w\ne1\) since otherwise \(x^3=1\) or \(w^3=1\). The denominators of these two additional labels require information about numerators of the original relative products. [Adjacent-rectangle relations](../lean/WholeSquareInversionShape.lean)

Even after fixing the four ratios, the remaining cube-product equation supplies no second equation in \(U,V\) alone. Put \(X=\rho_x^3\), \(Y=\rho_w^3\). The adjacent relations solve \(P=(U-1)/(XU-1)\) and \(Q=(V-1)/(YV-1)\). Using \((U-1)(V-1)=(1-R)UV\) gives
\[
 \frac{P+Q-1}{PQ}=1-\frac{(1-X)(1-Y)}{1-R}=\frac{R}{A^3}.
\]
For the second equality, multiply by \((1-R)B^3C^3\) and use (2) and \(A^3D^3=R B^3C^3\). On the open set where the expressions are defined and nonzero, choosing cube roots \(x,w\) of \(P,Q\) then defining \(y=\rho_xux\), \(z=\rho_wvw\), \(e=rxw/A\) realizes the fixed tuple over algebraically closed constants. Over \(\mathbb Q\) the cubes \(P,Q\) must have rational roots, which gives extra arithmetic conditions with coefficients \(X,Y\). [Cancellation in Lean](../lean/WholeSquareInversionShape.lean)

## Local integrality at the poles

For a fixed \(p\notin S\), take any shape \((u,v)\) in \(\mathbb Q_p\) with nonzero pairwise distinct corner cubes and \(r\ne0\), \(|r|_p\le1\). Choose sufficiently small \(s,t\in\mathbb Q_p\). Hensel at \(1\) gives unit cube roots of
\[
 1+s,\quad 1+s/u^3,\quad 1+t,\quad 1+t/v^3,\quad 1+s+t .
\]
Use these for \(x,y/u,w,z/v,e\), respectively. The exact sufficient conditions are \(|s|_p,|t|_p,|s/u^3|_p,|t/v^3|_p<|3|_p^2\). The ultrametric inequality gives the same bound on \(s+t\). This includes \(p=3\). Equation (1) now has \(|B|_p=|C|_p=|D|_p=1\) and \(|A|_p=|r|_p\). This is exactly the local condition of zero valuation on the selected primitive projective transversal. Each equality of two proposed cube values is a proper affine line in \((s,t)\), or is already excluded by distinctness of the corners. The open ball therefore contains choices with all nine cubes distinct. The finite-place argument does not use a relaxation of the cube equations. The positive real ordering imposes independent conditions at infinity. For a positive ordered corner, real offsets can be chosen in the prescribed intervals between, before or after the retained indices, keeping all entries positive and avoiding the finitely many crossing equalities. [Hensel lift and exact norm bounds in Lean](../lean/WholeSquareInversionShapeLocal.lean)

Let \(t_0=u^3\) and \(R=r^3\). The shape curve \(\mathscr C_r\) is the degree-nine abelian cover of the \(t_0\)-line defined by
\[
 u^3=t_0,\qquad v^3=\frac{t_0-1}{R t_0-1}.
\tag{3}
\]
It has four branch values \(0,1,R^{-1},\infty\), each of index three. This gives genus four by Riemann–Hurwitz. In the product of the two projective coordinate lines it is the smooth curve of bidegree \((3,3)\). Over algebraically closed constants it is also a free quotient of degree three of the generalized Fermat cover of type \((3,3)\). Adjoin individually the roots of \(t_0,t_0-1,Rt_0-1\). The deck group of that degree-27 cover is \((\mathbb Z/3)^3\). The kernel fixing \(u\) and the ratio of the other two radicals is generated by \((0,1,1)\). It meets none of the four inertia lines, generated by the three coordinate vectors and their sum. The uniqueness and automorphism theorem for the generalized Fermat cover is geometric. The covers here do not themselves give an effective enumeration of rational shape points. [Hidalgo–Kontogeorgis–Leyton-Álvarez–Paramantzoglou, definition and Theorem 3](https://arxiv.org/html/1409.3063)

There are twelve geometric boundary points of the chart \(uv\ne0,\infty\). Each of the four branch values has three points above it. At \(u=0\) the other coordinate has \(v^3=1\). At \(u=\infty\) it has \(v^3=r^{-3}\). Both boundary types occur in arbitrarily deep \(p\)-adic approaches. For \(u\to0\), the right hand side of (3) tends to one and has a cube root near one by Hensel. For \(u\to\infty\), use
\[
 (rv)^3=1+\frac{1-r^3}{r^3u^3-1}
\]
and take a root near one. The other two cases exchange \(u,v\). At a split good prime, the other phases are obtained by multiplying by the cubic roots of unity. The full local lift above preserves these poles with all four other ratios integral. More generally, for any nonconstant rational function on the smooth shape curve, choose a pole and take a good prime outside the prescribed finite set that splits its residue field. There are infinitely many such primes by Chebotarev, by taking a normal closure. In the resulting smooth \(p\)-adic chart, points arbitrarily close to the pole have arbitrarily large value of the function. Avoid the finitely many coincidences of the corner cubes and then use the same local lift. This rules out forcing a fixed support for a nonconstant shape function by these local tests alone. The tests do not assert the existence of rational full-grid lifts.

A separate pole test applies to the two adjacent labels. Choose a nondegenerate algebraic corner at the fixed \(r\) and a rational \(w\) avoiding the finitely many values making \(w\), \(w^3-1\), or \(w^3+v^3-1\) zero or causing persistent collisions. At arbitrarily large primes split in a field containing the corner and the relevant cube roots, \(u,v,r,w\) and those nonzero radicands are units. Take \(x=p^j\) and \(j\) sufficiently large. Hensel at the corresponding unit roots gives \(y^3=u^3-1+x^3\), \(z^3=w^3+v^3-1\) and \(e^3=w^3-1+x^3\), with all three roots units. Hence the valuations of \((A,B,C,D)\) are \((j,0,j,0)\). In particular \(D/C\) has an arbitrarily deep pole although all four original ratios are integral. The transpose exchanges the two adjacent labels. The extra cubic relations alone therefore leave the support of their coefficients unrestricted by the same local tests.

## A finite list of covering curves

The generalized Fermat cover also has a rational arithmetic form. Write \(r=m/n\) and \(u=a/b\) in lowest terms with positive entries. Put \(F=a^3-b^3\), \(G=m^3a^3-n^3b^3\). In the physical chamber both are positive and
\[
 F/G=(v/n)^3.
\]
Write \(v/n=c/d\) in lowest terms. Then \(F=kc^3\) and \(G=kd^3\) with \(k=\gcd(F,G)\). Because \(\gcd(F,b)=1\), the identity \(m^3F-G=(n^3-m^3)b^3\) gives \(k\mid n^3-m^3\). Hence every shape lifts to a rational point on one of the explicit curves
\[
 a^3-b^3=kc^3,\qquad m^3a^3-n^3b^3=kd^3,
 \qquad k\mid n^3-m^3,\quad k>0.
\]
Conversely the rational points with \(b,d\ne0\) map by \((u,v)=(a/b,nc/d)\), with the physical conditions checked afterwards. Each projective model is a generalized Fermat curve over algebraically closed constants of genus ten. Thus the rational lifting ambiguity is an effective divisor list for fixed \(r\). The projective coordinates on these covering curves have no fixed denominator support from this argument. Computing their rational points still requires an appropriate point-enumeration or rank input. [Genus-ten character factors and rank hypotheses](WholeSquareGenusTenDemjanenko.md)

## Elliptic maps and exact recovery

For \(W_+=ruv\) and \(W_-=u/v\), the two intermediate degree-three maps give the genus-two double covers
\[
 Y^2=W^6+cW^3+1,\qquad
 c_+=2-4/r^3,\quad c_-=2-4r^3 .
\]
For \(W_+\) take \(Y=2u^3-1-W_+^3\). For \(W_-\) take \(Y=2r^3u^3-1-W_-^3\). These are the discriminants of the two quadratic equations for \(T=u^3\):
\[
 T^2-(1+W_+^3)T+(W_+/r)^3=0,\qquad
 r^3T^2-(1+W_-^3)T+W_-^3=0.
\tag{4}
\]
The two intermediate fields are the positive-genus degree-three subcovers of the parameter line in (3). Their invariant differentials are disjoint and their dimensions add to four, so their two Jacobians give an isogeny decomposition of the genus-four Jacobian. Each reciprocal sextic has involutions \(W\mapsto 1/W,\ Y\mapsto \pm Y/W^3\). Put \(s=W+1/W\). The two invariant ordinates \(Y(W+1)/W^2\) and \(Y(W-1)/W^2\) give the elliptic quartics
\[
 Z_\pm^2=(s\pm2)(s^3-3s+c).
\tag{5}
\]
Here \(c_+\in(-\infty,-2)\), \(c_-\in(-2,2)\). The cubic has a repeated root only at \(c=\pm2\), from its critical points \(s=\pm1\), and a root \(s=\mp2\) also occurs only at \(c=\pm2\). Thus all four quartics are square-free for the physical interval. The formulas give four maps, allowing special isomorphisms or isogenies of their targets. The degree of each map from \(\mathscr C_r\) is six: a degree-three Kummer quotient, then a degree-two involution quotient. [Sextic and quartic identities](../lean/WholeSquareInversionShape.lean)

The pole counts can be seen directly. \(W_+\) and \(W_-\) each have six simple poles and six simple zeros on the toric boundary. For \(W_+\), poles are at \(u=\infty\) or \(v=\infty\), zeros at \(u=0\) or \(v=0\). For \(W_-\), poles are at \(u=\infty\) or \(v=0\), zeros at \(u=0\) or \(v=\infty\). Hence \(s\) has twelve simple poles in either case, in eight rational Galois orbits: one singleton and one conjugate pair above each of the four branch values. The large pole count would enter a Runge test after establishing integrality of \(s\) and checking the place count. On the elliptic quartic the two poles of \(s\) are both rational, since the quartic is monic. In the physical chamber \(u,v>1/r\), so \(W_+>1\), and \(W_-\) is positive and differs from \(1\) by distinctness of the two opposite corner roots. Thus \(s>2\) and the ordinate formulas have no exceptional physical denominator. The excluded levels \(r=0,1\) do not meet the positive distinct inversion locus. Even \(W=\pm1\) would be handled by the quadratic reconstruction rather than a division by \(W\pm1\). [Runge place count, Levin Theorem 2](https://arxiv.org/abs/0805.1345)

Any effective list of \(s\) for just one of these four targets suffices. For each \(s\), solve \(W^2-sW+1=0\), then solve the appropriate equation (4), test whether \(T\) is a positive rational cube, and recover \(v=W_+/(ru)\) or \(v=u/W_-\). Finally check the rectangle equations and distinctness. These are at most two quadratic choices at each of the first two steps. The list is effective, for instance, if any chosen quotient has certified rank zero, using its rational torsion. It is also effective if a computable fixed prime set is known to support the denominator of either \(s\) on every eligible shape. In that case the ordinate of (5) is \(S\)-integral after adjoining coefficient primes, and the degree-four square-free polynomial admits the effective hyperelliptic bound. A fixed support for \(W\) would likewise suffice using the square-free sextic. Local integrality of (1) supplies neither support restriction. [Finite reconstruction in Lean](../lean/WholeSquareInversionShapeMenu.lean) · [Effective \(S\)-integral hyperelliptic bound, Bérczes–Evertse–Győry Theorem 2.2](https://arxiv.org/html/1301.7168v1#S2)

For the two quartics at the same \(W\), simultaneous rationality of the ordinates requires their ratio squared to equal \((s+2)/(s-2)=((W+1)/(W-1))^2\). The ordinates here are nonzero: the sextic ordinate is \(U-V\) on the plus mark and \((U+V-2)/V\) on the minus mark. On \(s>2\), the square condition is exactly rational solvability of \(W^2-sW+1=0\). Between the two choices of mark, \((W_+/r)W_-=u^2\) and \((W_+/r)/W_-=v^2\). These exact compatibility conditions already come from the shape curve. They supply no new integrality information from the four transversal ratios.

## The parameter in the elliptic descent notes

The ratio in \(\texttt{RatioRationalParameter}\) and its ratio-24 exclusion is a ratio of perpendicular **cube gaps**, not the product ratio \(r\) fixed here. In this chart that parameter is
\[
 \lambda=\frac{v^3-1}{u^3-1}
       =\frac{(1-R)t_0}{(R t_0-1)(t_0-1)} .
\]
It varies on every fixed physical \(r\)-curve. Its degree over the \(t_0\)-line is two, since the two denominating roots are distinct and neither is zero. Its degree on \(\mathscr C_r\) is eighteen, with poles of order three at the six points above those two roots. A supplied finite list of \(\lambda\) would give another effective reconstruction by
\[
 R\lambda\,t_0^2-\big((R+1)\lambda+1-R\big)t_0+\lambda=0 .
\]
The descent results exclude particular \(\lambda\) and families under their stated prime conditions. They do not provide such a list for a fixed \(r\). [Rational parameters](RatioRationalParameter.md) · [Ratio 24](RatioRationalParameterTwentyFour.md) · [Quadratic relation](../lean/WholeSquareInversionShape.lean)

Fixing \(S\) while allowing the height of \(r\) to grow does not keep the same curve or the same coefficient primes. For a prime \(p\in S\), \(r_n=p^{-n}\) is \(S\)-integral and has unbounded height, while \(1-r_n^3\) has numerator \(p^{3n}-1\). The primes of these numerators cannot lie in a fixed finite set: choose a prime index \(n\) larger than the candidate primes and their multiplicative orders for \(p^3\). Any such prime dividing \(p^{3n}-1\) must then divide \(p^3-1\), to unchanged depth since \(1+p^3+\cdots+p^{3(n-1)}\equiv n\) at that prime. This contradicts growth if there are no new primes. These are parameter controls. The branch values \(1,R^{-1}\) collide in the displayed model at primes where \(1-R\) vanishes. At the real endpoints the marked sets degenerate as \(r\to0\) or \(r\to1\). An effective finite \(r\)-menu from the previous criteria avoids needing uniformity across these changes. [Effective ratio-menu criteria](WholeSquareProjectiveSupportFiniteness.md#two-ways-to-obtain-the-ratio-menu)

For arbitrary supplied \(r,S\), the missing effective input remains an abscissa menu, a computable support restriction sufficient for (5), or another global height or rational-point theorem for shapes of full supported lifts. The local lifts explain why restricting the selected transversal's support, even with its other four products treated exactly, does not directly give a Runge or Siegel argument on the shape curve. Faltings gives finiteness for the fixed projective curve, without the required enumeration. The later problem of effective enumeration of the abelian-surface integral points for a fixed shape is a separate input. [Fixed-shape integral points](WholeSquareProjectiveSupportFiniteness.md#the-geometric-inputs-on-the-two-elliptic-curves)

Lean checks the product and cube identities, the simultaneous local valuation test, finite reconstruction from an abscissa list, and the entry of every physical shape into the finite list of covers. The geometric pole and Kummer arguments and the effective hyperelliptic and rank inputs are used in the written analysis. All 16 printed declarations passed in the original environment via the shared `bin/slot` with Lean 4.33.1 and use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. [Pinned revisions, source hashes and kernel output](../evidence/WholeSquareInversionShape.kernel.log)
