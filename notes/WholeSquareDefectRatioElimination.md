# Several rectangle defect ratios

Write \(d_e=1-q_e^3\), \(N=Z^3\), \(G\) for the gcd of the four adjacent
cube gaps, and \(M=(Z^3-m^3)/G\). The long gaps are sums of adjacent gaps,
so the six-gap gcd in [WholeSquareRectangleDefectShape](../lean/WholeSquareRectangleDefectShape.lean)
is the same \(G\). The ratios considered here are \(d_e/d_f\).

## Eliminate the translation

A supplied ratio \(a/b\) gives one row \((A,B,C)\) with
\[
A=br-as,\qquad B=as(u+v)-br(w+x),\qquad C=brwx-asuv,
\quad AN^2+BNG+CG^2=0.
\]
Here \(r,s\) are the normalized mixed gaps, and \(u,v,w,x\) are the four
offsets of the opposite-diagonal cells, as in the existing shape module.
Every comparison on the same grid uses the same \(N,G,M\).

For two rows let \(D=A_1B_2-A_2B_1\), \(E=A_1C_2-A_2C_1\), and
\(F=B_1C_2-B_2C_1\). At \(t=N/G\) the elimination identities are
\[
Dt=-E,\qquad Dt^2=F,\qquad E^2=DF.
\]
Since \(\gcd(N,G)=1\), the minors are exactly
\((D,E,F)=k(G^2,-NG,N^2)\) for one integral \(k\). When \(D\ne0\)
there is a unique translation and the resultant is the minor identity. When \(D=0\) all the minors vanish. Any three rows have
zero determinant. This test is pointwise on the affine gap shape.

For comparisons of height at most \(L\), positivity gives
\(|A|\le LM^2\), \(|B|\le2LM^3\), \(|C|\le LM^4\). Thus a nonzero
minor gives \(G^2\le4L^2M^5\) and \(N^2\le4L^2M^7\). Both bounds grow
with \(M\).

## The three parameters of the defect ratios

Index the row and column pairs as \(12,02,01\), in that order. Put
\(S=d_{22}\), \(U=d_{12}/S\), and \(V=d_{21}/S\). In the ordered chamber
\(U,V>1\) and \(0<S<1/(UV)\). The nine relative defects \(F_e=d_e/S\)
form the matrix
\[
\begin{pmatrix}
(U-1)(V-1)/((1-SU)(1-SV)) & V(U-1)/(1-SV) & (U-1)/(1-S)\\
U(V-1)/(1-SU)& UV & U\\
(V-1)/(1-S)&V&1
\end{pmatrix}.
\]
The four anchored defects have rank one. Telescope the rectangle ratios in
each direction and expand \(1-(xy)^3=(1-x^3)+(1-y^3)-(1-x^3)(1-y^3)\)
to recover the five other positions.

Number the matrix entries from 0 to 8 in row order and set
\(R_{ab}=F_a/F_b\) for \(a<b\). Among pairs of distinct comparisons the
six dependencies, up to interchanging the comparisons, are
\[
R_{01}=R_{34},\quad R_{03}=R_{14},\quad
R_{12}(1-R_{67})=1,\quad R_{36}(1-R_{25})=1,\quad
R_{45}=R_{78},\quad R_{47}=R_{58}.
\]
All other pairs give two generically independent equations on the three
parameters. For each of the seven factors
\(U,V,U-1,V-1,1-S,1-US,1-VS\), the logarithmic gradient is its gradient
divided by the factor. The product and quotient rules give the gradients
of the \(F_e\) as the exponent-weighted sums, and subtracting two rows
gives the gradient of \(R_{ab}\) divided by \(R_{ab}\).
Lean checks the integer gradient table at \((2,3,1/10)\) scaled by 504,
all pairs of minors there, and the six functional identities. The
identification with logarithmic derivatives uses the written product and
quotient rules. Independence holds on the locus where a minor survives.

The exceptional levels of a generically independent menu can still be
positive-dimensional. For example \(R_{13},R_{26},R_{57}\) all equal 1
on \(U=V\), though their three scaled logarithmic gradients at the sample
point have determinant \(-19051200\). To realize distinct positive
rational values on that level, set \(U=V=2\) and \(a_1=1/3\) in the
chart below. As \(0<S<1/100\) varies, the vertical offsets are
\(0,1/2,2\) and the horizontal offsets are between 0 and \(1/15\).
All nine additive values are distinct. These are rational values before
cube extraction.

For a general three- or four-comparison menu, the Jacobian of the specified level equations
gives a pointwise sufficient criterion for isolation on this chart. Rank
three suffices. After clearing the nonzero
denominators, each equation has degree at most six. For each triple with
nonzero Jacobian minor at a point in the fibre, that point is isolated
among its three equations. Bézout bounds the number of such points by
\(6^3\) for that triple. Equivalently, one can retain the rank-three part
by adjoining an inverse to the chosen minor and compute its
zero-dimensional ideal. This standard geometric criterion does not
assert finiteness of any rank-deficient component.

## Menus that recover the scale

Among the four adjacent rectangles take
\(a=d_{22}\), \(u=d_{20}/a\), \(v=d_{02}/a\), and \(w=d_{00}/a\).
Rank one and both telescoping relations give
\[
w(1-ua)(1-va)=uv.
\]
The left side is strictly decreasing where both factors are positive, so
the three comparisons determine \(a\) and then all nine absolute defects.
For inputs \(u=u_n/u_d,v=v_n/v_d,w=w_n/w_d\), the denominator of \(a\)
divides \(w_nu_nv_n\), hence is at most \(L^3\) at input height \(L\).
A finite menu gives finitely many absolute defects effectively. Another
menu fixes \(U,V,F_{02}\) directly and recovers
\(S=1-(U-1)/F_{02}\).

Write the normalized root in the least cell as 1. On a fixed chart, the
four axial complements have the form
\[
a_1=t,\quad a_2=Ut,\quad b_1=S/t,\quad b_2=SV/t .
\]
The four axial roots exist in \(\mathbb Q\) precisely when all four
\(1-a_i,1-b_j\) are rational cubes. When the four anchored \(q_{ij}\)
are rational, all four interior roots are \(\widehat q_{ij}x_{i0}x_{0j}\),
where \(\widehat q_{ij}\) denotes the anchor in rows \(0,i\) and columns
\(0,j\). This includes \(x_{22}\), whose anchor has absolute defect \(SUV\). Without rationality of its anchor
there is one more cube test. These are the complement identities of
[WholeSquareRectangleTorus](../lean/WholeSquareRectangleTorus.lean).

The two diagonal absolute anchors for the full grid then lie in a finite
menu. The Lean theorem `finite_adjacent` uses the existing
`WholeSquareCanonicalFibres.FibreFinite` assumption for fixed genus-four
curves. With that input, the primitive grids are finite and so are their
values of \(M\). This use of Faltings supplies no numerical bound for
\(M\) as a function of the input height.

## Why the affine gap height is still open

All nine ratios only depend on the cross-ratios of the six marks
\(A_{ij}=P_i-Q_j\). Replacing each mark by \(z/(1+sz)\) multiplies the
values by \(1/((1+sP_i)(1+sQ_j))\). The transformed table is still
additive and every cross-ratio is fixed. For an explicit family take
\(P=(3,7,11)\), \(Q=(2,1,0)\), and \(s=1/n\) with \(n\ge30\). All
values are positive and distinct. The transformed row steps are at least
\(4n^2/(n+11)^2>2\) and the horizontal width is at most 2. The two adjacent
vertical gaps have ratio \((n+11)/(n+3)\). After clearing denominators and dividing the common gap
gcd, their positive integer representatives \(x,y\) therefore satisfy
\((n+3)x=(n+11)y\). Consequently \(n+3\mid8y\) and the normalized whole
span obeys \(8M\ge n+3\).

More generally, for any ordered rational marks with positive and distinct
values, the same transform for small rational \(s\) preserves the
conditions on the value table and all the cross-ratios. This preserves
rationality of the \(q_e\) whenever the starting cross-ratios are rational
cubes. The ratio of any two adjacent steps in the same column is its
original value times \((1+sP_2)/(1+sP_0)\), a nonconstant function. A
bound on \(M\) would give a finite list of positive integral normalized
step pairs and hence of their ratios.

Thus even fixing the entire defect chart gives no bound on \(M\) on
additive value tables. The rational-cube tests on the remaining parameter
are essential for an effective bound on the actual grids. An effective
height bound on the simultaneous rational axial tests over the finite
anchor menu would give the required bound through the exact
reconstruction and primitive normalization.
