# The physical frame of the ordered six-score configuration

Write \((a,b,c,x,y,z)\) for the **cubed** transversal products. The even
triple is \((a,b,c)\), and the odd triple is \((x,y,z)\). Their traces and
products agree. Their second symmetric sums differ by the positive product
of the six axial cube gaps. The two possible ties are \(b=c\) and \(x=y\).
In both cases the labels \(a<x<z\) are strict and \(a,z\) are the extremes.
[Physical equations](../lean/WholeSquareSpectralOneDirection.lean)

## Uniqueness over the reals

Every nonsingular real projective transformation between two physical
labelled profiles is a positive scaling. For a finite pole write the
transformation as \(f(u)=q+t/(p-u)\). The three anchor differences satisfy
\[
(f(v)-f(u))(p-u)(p-v)=t(v-u).
\]
Multiply the identities for \((a,x),(x,z),(a,z)\). The product of the
denominator factors is a nonzero square, and both ordered Vandermondes
are positive. Hence \(t>0\). The extreme pair then forces
\((p-a)(p-z)>0\).

Let \(S\) and \(S'\) be the traces before and after the transformation.
The trace and product comparisons give
\[
p\sum_{u\in(a,b,c)}\frac1{p-u}=1,\qquad
t=q(S-3p),\qquad pS'=qS .
\]
The sum here counts labels with multiplicity. For the first equation,
write \(C_A=\prod_{u\in A}(p-u)\), \(L_A=C_A'\) and use the analogous
expressions for \(B\). The difference of the second symmetric sums,
\(J\ne0\), gives \(C_A-C_B=pJ\) and \(L_A-L_B=J\).
Equality of the transformed traces gives \(L_A C_B=L_B C_A\), so
\(C_A=pL_A\) and \(p\ne0\). In the product comparison the remaining
factor is \(t^2(1/C_A-1/C_B)\{q(3p-S)+t\}\). Its first two factors
are nonzero.

If \(p<0\), positivity of both traces gives \(q<0\), hence \(t<0\).
If \(0<p<a\), the reciprocals are negative. If \(z<p\), each
\(p/(p-u)\) exceeds one since \(u>0\). This exhausts the possible
poles. An affine frame \(q+hu\) preserves the product equality only
if \(q h^2J=0\). Thus \(q=0\), and the anchors give \(h>0\).
The argument uses no strict comparison between the two potentially
coincident scores in either pair. [Real Lean theorem](../lean/WholeSquareScoreFramePositive.lean)

## Two height comparisons

For \(u=b,c,y\) use the positive cross-ratio coordinates
\[
r_u=\frac{(u-a)(z-x)}{(z-u)(x-a)} .
\]
They are the three remaining coordinates after sending the anchors
\(a,x,z\) to \(0,1,\infty\). Use \(H(r)=\max(|\operatorname{num}r|,
\operatorname{den}r)\), \(R=\max(H(r_b),H(r_c),H(r_y))\), and \(P\) for
the least sup norm of an integral representative of the positive
projective cubed profile. On an integer grid \(P=N^3\), where \(N\) is
the largest root product divided by the common gcd of all six root
products. The explicit estimates are
\[
 R\le P^2,\qquad P\le512 R^{30},\qquad
 \max\!\left(H\!\left(\frac{c-a}{b-a}\right),
             H\!\left(\frac{z-y}{z-x}\right)\right)\le P .
\]
The first and third inequalities use the positive integral representative
directly. A difference of two entries has absolute value at most \(P\).
Cross-ratio numerators and denominators are products of two such
differences. The chosen denominators for both parity directions stay
positive even at a tie. [Height statements in Lean](../lean/WholeSquareScoreFrameHeight.lean)

For the inverse put \(\kappa=(z-x)/(x-a)>0\).
The normalized displacement is \(d_u=(u-a)/(z-a)=r_u/(\kappa+r_u)\),
with \(d_a=0\), \(d_x=1/(\kappa+1)\), and \(d_z=1\).
Writing \(B=r_b,\ C=r_c,\ Y=r_y\), the equal traces give the monic quartic
\[
\kappa^4+2(1+Y)\kappa^3+
\{3Y+(B+C)(1+Y)-BC\}\kappa^2+
2Y(B+C)\kappa+BCY=0 .
\]
After clearing the three cross-ratio denominators, the leading coefficient
is their product and the constant coefficient is the product of their
numerators. Both are positive. The rational-root divisibilities give
\[
H(\kappa)\le H(B)H(C)H(Y)\le R^3 .
\]
Thus the four displacements have positive denominators \(d_B,d_C,d_X,d_Y\)
bounded respectively by \(2R^4,2R^4,2R^3,2R^4\). Take their product \(T\),
so \(T\le16R^{15}\), and write \(V_u=T d_u\). All six \(V_u\) are
integers in \([0,T]\).

The normalized difference of second symmetric sums is
\(J_d=d_b d_c-d_xd_y-d_x-d_y>0\). The equal products give
\((a/(z-a))J_d=d_xd_y\). Both \(E=T J_d\) and \(W=T d_xd_y\) are
integers because each term uses a product of distinct denominators.
The displacement interval gives \(0<E\le T\) and \(0\le W\le T\).
The six integers \(WT+EV_u\) represent the physical cubed profile and
are bounded by \(2T^2\). This proves the claimed inverse bound.
[Exact recovery and rational-root test](../lean/WholeSquareScoreFrameHeight.lean)

The estimates are uniform over all candidates and both single ties.
They compare the heights of the configuration and the transversal
profile. An absolute bound on \(R\) for rational nine-root lifts
remains open, as does a numerical bound on the height of the lift
parameter at fixed profile. [Four-radical fibre](WholeSquareFibreArithmetic.md)

Lean 4.33.1 in the original environment checked the real comparison, the rational-root
test, the integral recovery and both height transfers to actual candidates.
The 13 axiom reports contain only `propext`, `Classical.choice` and
`Quot.sound`. [Real-frame audit](../evidence/WholeSquareScoreFramePositive.kernel.log)
· [Height audit](../evidence/WholeSquareScoreFrameHeight.kernel.log)
