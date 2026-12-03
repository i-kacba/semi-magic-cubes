# Actual quadratic height on the rational cube-gap group

Let (E_b\colon Y^2=X^3+b), with (b\in\mathbb Q^\times), and use the actual Mathlib group of nonsingular points. Write (h_X(P)) for the logarithmic height of `P.xRep`, equal to ([X(P):1]) on the affine chart and ([1:0]) at the origin. On a gap curve (b=-432D^2\) with (D\ne0), `logH` is the projective height of the actual ratio ([Y-36D:Y+36D]), with the origin represented by ([1:1]). The primitive integral representative computes that height exactly. [Actual ratio and orbit](../lean/WholeSquareAxialHeightBridge.lean) · [Projective comparison](../lean/WholeSquareAxialPolarization.lean)

## The symmetric vector is the one from group addition

For projective abscissae ([a:b_0]) and ([c:d]) the symmetric vector is ([ac:ad+b_0c:b_0d]). In its coordinates (s,t,u), the Mathlib addition-and-subtraction map for (E_b) evaluates to
\[
 [s^2-4btu:\ 2st+4bu^2:\ t^2-4su].
\]
For different affine abscissae (x,z), with ordinates (y,w), the two group slopes ((y-w)/(x-z)) and ((y+w)/(x-z)) give the combination abscissae (J,K). Writing (A=xz(x+z)+2b), one has ((x-z)^2J=A-2yw) and ((x-z)^2K=A+2yw). Their sum and product identify the evaluated vector with ((x-z)^2[JK:J+K:1]). The sign of either ordinate only interchanges the two output factors. [Actual chord proof](../lean/WholeSquareMordellAddSubHeight.lean)

For equal abscissae the points agree up to negation. At ((x,y)) the evaluated vector is ([x^4-8bx:4y^2:0]). If (y\ne0), the tangent gives (4y^2X(2P)=x^4-8bx), so the output is (4y^2[X(2P):1:0]). If (y=0), both group combinations are the origin and the output is (9x^4[1:0:0]), which is nonzero since (x^3=-b\ne0). With one input at the origin the vector ([x:1:0]) goes to ([x^2:2x:1]), the symmetric square of the other abscissa. Two origins are fixed. These cases prove the homogeneous identity for every actual pair with a nonzero proportionality scalar. [All cases and height transfer](../lean/WholeSquareMordellAddSubHeight.lean)

The pinned Mathlib bounds the discrepancy between the height of a symmetric vector and the sum of its two projective heights by a constant (B). It also bounds the discrepancy between the height of the evaluated quadratic map and twice its input height by a constant (K_b), since the discriminant of (E_b) is nonzero. The homogeneous identity and scale invariance therefore give
\[
 |h_X(P+Q)+h_X(P-Q)-2(h_X(P)+h_X(Q))|\le K_b+3B.
\]
The proof takes both polynomial estimates directly from Mathlib. [Mathlib height estimate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/EllipticCurve.html) · [Actual bound](../lean/WholeSquareMordellAddSubHeight.lean)

## Comparison and polarization on the gap twist

Put (c=36D). The forward pair of linear forms sends ([Y:1]) to ([Y-c:Y+c]). The inverse pair ([c(S+T):T-S]) applied to those coordinates returns (2c[Y:1]). Their homogeneous degree-one bounds show that the heights differ by a fixed constant in both directions. The inequalities for the height of a sum or difference, applied to (Y^2=X^3+b) and (X^3=Y^2-b), bound (|2h(Y)-3h(X)|). At the origin both projective coordinate heights are zero. Thus on the fixed rational twist
\[
 |\log H(P)-\tfrac32 h_X(P)|\le C_D.
\]
Consequently the absolute parallelogram defect of `logH` is bounded by (	frac32(K_b+3B)+6C_D). Applying the existing doubling-limit transfer gives the exact law on (E_b(\mathbb Q)). The bounded comparison also identifies the limit of (\tfrac12\,4^{-n}h_X([2^n]P)) with `ratioCanonical` divided by three. [Bounded comparison and ordinary abscissa normalization](../lean/WholeSquareAxialPolarization.lean)

The pairing (langle P,Q\rangle=(q(P+Q)-q(P-Q))/4), for (q=\texttt{ratioCanonical}), is symmetric and additive in each variable. Applying the parallelogram to (P\pm R,Q) gives the midpoint identity in the first variable. Interchanging (P\) and (R\) and using oddness of the pairing turns it into additivity. The diagonal is (q), so the pairing bundles as an integral bilinear map and (q) as a quadratic map. On the marked cube-free twists (d\ge3), the earlier lower bound gives positive definiteness on all nonzero rational points. [Bundled quadratic map](../lean/WholeSquareAxialPolarization.lean) · [Positive height floor](../lean/WholeSquareAxialRelationBudget.lean)

For any two points (R,S), the actual height of (u_1R+u_2S) is exactly the Gram form with entries (q(R),q(S),\langle R,S\rangle). `actual_det_bound` feeds this form into the pre-existing rank-two determinant estimate. Its reduced-basis inequalities remain explicit inputs. The choice of an integral Gauss-reduced basis of the generated rank-two subgroup is the usual lattice argument in the relation budget. [Actual Gram form and determinant bound](../lean/WholeSquareAxialPolarization.lean) · [Primitive relation budget](WholeSquareAxialRelationBudget.md)

Lean 4.33.1 (`819816b`), Formal Conjectures `9097e2f`, and mathlib `0df444a` checked both modules through the shared verification machine slot. The group and abscissa checks preceded the exact ratio-height polarization checks. The 20 `#print axioms` declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. [Group and abscissa audit](../evidence/WholeSquareMordellAddSubHeight.kernel.log) · [Ratio height and rank transfer audit](../evidence/WholeSquareAxialPolarization.kernel.log)
