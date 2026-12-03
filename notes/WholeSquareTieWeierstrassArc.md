# Formal arcs on the fixed Weierstrass curve

Work in \(L=\mathbb C((t))\), with the short Weierstrass group of Mathlib for \(Y^2=X^3+9\). The origin arc is the actual point
\[
 J(t)=\bigl(t^{-2},-t^{-3}\sqrt{1+9t^6}\bigr).
\]
The square root is the formal binomial series with constant term one, after substituting \(9t^6\). The minus sign makes \(dX/(2Y)\) have leading coefficient one relative to \(dt\). Neither convergence nor an analytic uniformization of the curve is needed for these local statements.

## Multiplication and the origin chart

The affine coordinates of \([n]J(t)\) have leading terms \(n^{-2}t^{-2}\) and \(-n^{-3}t^{-3}\) for each signed \(n\ne0\). The doubling computation uses the actual tangent slope in Mathlib. For \(n\ge2\), the secant from \([n]J\) to \(J\) exists because the two leading abscissa coefficients differ. The coefficient of \(t^{-1}\) in its slope is
\[
 \frac{1-n^{-3}}{n^{-2}-1}=-\frac{n^2+n+1}{n(n+1)}.
\]
The short Weierstrass addition formulas then give the claimed coefficients at \(n+1\). Negation leaves the abscissa fixed and negates the ordinate, covering the negative multipliers.

For any complex points \(X,R\), let \(i\) denote constant-field inclusion and set \(J_X=i(X)+J\). In the actual Laurent-field group,
\[
 [n]J_X+i(R)=i([n]X+R)+[n]J.
\]
If \([n]X+R=O\), put \(u=x/y,\ v=1/y\) for the coordinates \(x,y\) of \([n]J\). Then \(u\) has order one and coefficient \(-n\), \(v\) has positive order and \(v(1-9v^2)=u^3\). The affine ordinate of the translated pullback is \(1/v\). This supplies the data of `atInfinity` on the actual group arc.

## Finite translation

Let \((a,b)\) be the affine target and \((x,y)=[n]J(t)\). Set \(d=a-x,\ r=b-y,\ s=r/d\) and \(z=s^2-a-x\). The two Weierstrass equations give the exact numerator identity
\[
 (z-a)d^2=3a^2x-2by+18-a^3.
\]
Thus \(z\) is regular with constant term \(a\), and its coefficient of \(t\) is \(2bn\). The ordinate \(s(a-z)-b\) is regular with constant term \(b\). At the pole points \(b=6\) the abscissa coefficient is \(12n\), as required by the pole calculation. Factoring \(X^3-27\) identifies the three possible abscissae as \(3,3\zeta,3\zeta^2\). At any finite point away from those poles the regular ordinate has constant term different from six. This calculation uses the actual translation law and covers \(b=0\). The existing flex calculation also uses the affine group law for finite translations, on the coefficient-one model. [Flex calculations](../lean/WholeSquareTieTorusFlexPoints.lean)

## Scope

`WholeSquareTieWeierstrassEvaluation` uses these group arcs to construct the field maps from \(\mathbb C(E)\) and all fields of `WeierstrassLineExpansions`. The agreement of the global ordinate with the local formulas follows from naturality of Mathlib's group homomorphisms. [Function-field evaluation](WholeSquareTieWeierstrassEvaluation.md)

[Lean](../lean/WholeSquareTieWeierstrassArc.lean) · [Local-expansion interface](../lean/WholeSquareTieCosetGeometry.lean) · [Pinned audit](../evidence/WholeSquareTieWeierstrassArc.kernel.log)
