# Rational torsion and isogenies of the mixed diagonal cubics

For $d\in\mathbb Q^\times$ use the flex $[1:0:1]$ as origin on $E_d\colon X^3+dY^3=W^3$. The projective linear change
$$
 [X:Y:W]\longmapsto[12dY:36d(W+X):W-X]=[x:y:z]
$$
maps it to $y^2z=x^3-432d^2z^3$. Its inverse is $[x:y:z]\mapsto[y-36dz:6x:y+36dz]$. The flex goes to $[0:1:0]$, so this is a pointed isomorphism. Lean verifies the homogeneous identities and the nonzero Weierstrass discriminant. [Coordinate change](../lean/WholeSquareMixedCubicTorsion.lean)

## Exact rational torsion

In Mathlib's Weierstrass group, an affine point $(x,y)$ is killed by 2 exactly when $y=0$. Thus $x^3=432d^2$, which gives $d=2(6d/x)^3$. Conversely, if $d=2t^3$ then $(12t^2,0)$ is a nonidentity 2-torsion point. The rational cube map is injective, so this is the only one. Including the origin, the cardinality of $E_d(\mathbb Q)[2]$ is two in the class of 2 and one in every other class.

For a nonidentity point killed by 3, $2P=-P$ and $y\ne0$. Equality of the abscissae in Mathlib's tangent formula gives $(3x^2/(2y))^2=3x$. Substituting $y^2=x^3-432d^2$ yields $x(x^3-1728d^2)=0$. Over $\mathbb Q$ the choice $x=0$ would make $y^2<0$. The other choice gives $d=(12d/x)^3$. Thus $E_d(\mathbb Q)[3]=0$ for every noncubic $d$.

The injective base-change homomorphism sends $E_d(\mathbb Q)$ to a concrete additive subgroup of $E_d(\overline{\mathbb Q})$. Lean transfers the rational 3-torsion result and exact rational 2-torsion cardinality to this subgroup and uses them in `no_cubic_divisor_identity`. The standard geometric multiplication data, namely surjectivity of $[m]$ and $\#E_d[m]=m^2$ for $m>0$, remain explicit. [Torsion and divisor specialization](../lean/WholeSquareMixedCubicTorsion.lean)

## Rational isogeny classes within this family

For $d,e\ne0$, the curves are $\mathbb Q$-isogenous exactly when $e/d$ is a rational cube. In that case the pointed isomorphism of diagonal cubics rescales $Y$. Lean checks the equivalent criterion for Mathlib Weierstrass changes of variable in `variable_change_iff`.

For necessity, let $K=\mathbb Q(\zeta_3)$, choose $\alpha^3=e/d$ and use the pointed isomorphism $\iota\colon E_d\to E_e$ given by $(x,y)\mapsto(\alpha^2x,\alpha^3y)$ on the short Weierstrass models. Every geometric endomorphism of $E_d$ is defined over $K$. Indeed, in characteristic zero its endomorphism algebra is at most quadratic over $\mathbb Q$ by complex uniformization. It contains $K$ via the automorphism $(x,y)\mapsto(\zeta_3x,y)$ already defined over $K$. Galois over $K$ fixes this generator and therefore acts trivially on the entire endomorphism algebra and its integral endomorphisms.

If a $\mathbb Q$-isogeny $f\colon E_d\to E_e$ exists, the nonzero endomorphism $\iota^{-1}f$ is fixed by Galois over $K$. Thus $\sigma(\iota)(\iota^{-1}f)=\iota(\iota^{-1}f)$ for every $\sigma$ fixing $K$. The nonzero endomorphism is surjective, so $\sigma(\iota)=\iota$. Its first coordinate gives $\sigma(\alpha)^2=\alpha^2$, which together with $\sigma(\alpha)^3=\alpha^3$ gives $\sigma(\alpha)=\alpha$. Hence $\alpha\in K$. The norm satisfies $N_{K/\mathbb Q}(\alpha)^3=(e/d)^2$, so $e/d=((e/d)/N_{K/\mathbb Q}(\alpha))^3$. Lean checks this last quadratic descent in `cube_descends_quadratic`. The complex uniformization and the Galois argument for arbitrary isogenies are written.

Complex conjugation fixes precisely $\mathbb Q$ in the geometric endomorphism algebra. The rational endomorphisms are thus integers, since their action on the complex period lattice is integral. This supplies the single-class integer directions used in the written coset argument. [Coset direction](WholeSquareMixedCubicBlock.md) · [Elliptic curve endomorphisms](https://www.jmilne.org/math/Books/ectext6.pdf)

## Grid consequences

`finite_five_from_divisors`, `finite_four_from_divisors`, and `finite_stars_from_divisors` now use `CubicDivisorIdentity` on this specific Weierstrass group. Their chart extraction hypotheses supply the residual signed divisor identity, with the geometric multiplication data on a noncubic class. The rational torsion conditions are discharged in Lean for all three applications. The star theorem keeps the original off-ties or three-classes hypothesis. The chart extraction from Mordell–Lang, the divisor profiles on the cubic, and the two rational point finiteness inputs remain explicit. [Grid implications](../lean/WholeSquareMixedCubicDivisorGrid.lean) · [Kernel output](../evidence/WholeSquareMixedCubicDivisors.kernel.log)

