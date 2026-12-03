# Two opposite-axis secants on a positive distinct real grid

The adjacent pair of first columns and the adjacent pair of first rows can both satisfy the signed axial group relation on one positive, sorted, nine-distinct real additive grid. The two conditions have a nonsingular Jacobian in the two outer offsets. In particular a real bound of one secant per axis cannot be lowered to one secant in total.

## Completing the two chords

Write the upper-left rectangle of roots as
\[
\begin{pmatrix}x&y\\u&v\end{pmatrix},
\qquad x^3+v^3=y^3+u^3.
\]
Let \(c=y^3-x^3>0\), \(r=u^3-x^3>0\), \(t=(v+x)/(u+y)\), and \(K=3t^2/(1-t^3)\). The horizontal chord passes through \((-y,-x)\) and \((u,v)\). The vertical chord passes through \((-u,-x)\) and \((y,v)\). Both have slope \(t\), and their intercepts are \(b_h=ty-x\) and \(b_v=tu-x\).

A line \(Y=tX+b\) cuts an axial cubic of gap \(D\) in the roots of
\[
(tX+b)^3-X^3-D=0.
\]
For \(t^3\ne1\) their sum is \(3t^2b/(1-t^3)\). In the horizontal case the first two abscissae are \(-y,u\), and in the vertical case they are \(-u,y\). Consequently the third abscissae are
\[
w=y-u+K(ty-x),\qquad z=u-y+K(tu-x).
\]
In particular \(w-z=(2+Kt)(y-u)\). Put \(A=tw+b_h\), \(B=tz+b_v\), and \(N=\sqrt[3]{w^3+z^3-x^3}\). Both line pullbacks factor at their three stated abscissae. Thus \(A^3=w^3+c\) and \(B^3=z^3+r\), and the root table
\[
g=\begin{pmatrix}x&y&z\\u&v&B\\w&A&N\end{pmatrix}
\]
has additive cube values. On the strictly ordered positive chart the two collinear triples give exactly the two group identities
\[
(x,y)=(u,v)+(w,A)\quad\text{on }E_c,\qquad
(x,u)=(y,v)+(z,B)\quad\text{on }E_r.
\]
The affine inverse used here is \((p,q)\mapsto(-q,-p)\). [Reflected cubic factorization in Lean](../lean/WholeSquareAxialSecantTransverse.lean) · [Chord-law interface](../lean/WholeSquareAxialSecantLattice.lean)

## Exact control and open chamber

Take \(x=1,\ y=2,\ u=3/2,\ v=\sqrt[3]{83/8}\), hence \(c=7\) and \(r=19/8\). The bounds \(43/20<v<23/10\) follow by cubing, so \(9/10<t<1\). These inequalities give
\[
K>\frac{3(9/10)^2}{1-(9/10)^3}>8,\qquad
z>-\frac12+8\left(\frac32\frac9{10}-1\right)=\frac{23}{10},\qquad
w-z=1+\frac{Kt}{2}>1.
\]
In particular \(w^3>(z+1)^3>z^3+19/8\). With the three cube identities for \(A,B,N\) this gives the strict order
\[
1<3/2<2<v<z<B<w<A<N.
\]
The matrix is positive, sorted along both axes, and has nine distinct roots. The upper endpoint cubes in the first marked pairs are \(y^3\) and \(u^3\). Both are strictly below the corresponding perpendicular spans \(w^3-x^3\) and \(z^3-x^3\), as required by the transverse inequality. [Kernel-checked control](../lean/WholeSquareAxialSecantTransverse.lean)

With the first rectangle fixed, use the independent outer-root variables \((w,z)\). The two residuals are
\[
F_h(w)=(tw+b_h)^3-w^3-c,\qquad F_v(z)=(tz+b_v)^3-z^3-r.
\]
On the additive chart let \(L\) denote the ordinate given by the line, and \(E\) the ordinate prescribed by additivity on its axis. In either direction the original signed polynomial is \(S=(u+y)(L-E)\), while the residual is \(F=L^3-E^3\). Thus \(F=S(L^2+LE+E^2)/(u+y)\) with a smooth positive multiplier at the control. A nonsingular Jacobian for the residuals gives one for the original signed polynomials.

The residual Jacobian is diagonal. By strict convexity, the common chord slope \(t\) is strictly below the endpoint tangent slopes \((w/A)^2\) and \((z/B)^2\). Hence its diagonal entries \(3(tA^2-w^2)\) and \(3(tB^2-z^2)\) are both negative. The change to outer cube offsets \((w^3-x^3,z^3-x^3)\) divides the entries by \(3w^2\) and \(3z^2\), respectively. The Vieta formulas vary smoothly with \((x^3,r,c)\) in a neighborhood of the control, and the displayed strict order persists there. Equivalently, the implicit function theorem gives a smooth codimension-two locus inside the positive distinct real additive chamber. [Checked scalar derivatives and distinctness](../lean/WholeSquareAxialSecantTransverse.lean) · [Pinned audit](../evidence/WholeSquareAxialSecantTransverse.kernel.log)

## The rational lift

In the first-pair chart start with a rational upper-left cube rectangle whose Vieta completion lies in the strict chamber. Then \(t,K,w,z,A,B\) are rational. The exact remaining lift is a positive rational root of
\[
N^3=w^3+z^3-x^3.
\]
Conversely, on this chart a rational grid carrying both secants must arise this way. In each line pullback the third abscissa is forced by the sum of roots.

The same reconstruction works for any placement of the two axial pairs. Use their intersection rectangle as seed. In each triple reflect its earliest mark, so the two seed marks give two distinct rational points on the signed chord. The slope on a physical completion is strictly between zero and one because the full chord contains two distinct positive marks. The third signed point is rational by the cubic root sum. Undoing its reflection if needed gives the two cells in the strip outside the seed. Repeat on the other axis to recover eight roots. If the chosen rows are \(i,k\), the chosen columns are \(j,\ell\), and the missing row and column are \(a,b\), the last cube is \(g_{aj}^3+g_{ib}^3-g_{ij}^3\). It must have a rational cube root, with the completed grid in the positive distinct chamber. This is the remaining arithmetic condition on the two-secant stratum.
