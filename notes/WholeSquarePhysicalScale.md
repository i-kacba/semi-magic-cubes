# Physical scale from primitive rows and columns

Let \(g\) be a positive sorted additive grid of distinct integer cubes, written in roots. Assume the nine roots have gcd one. Let \(d_i,e_j\) be the full contents of row \(i\) and column \(j\), with \(a_{ij}=g_{ij}/d_i\), \(b_{ij}=g_{ij}/e_j\), \(u_{ij}=\gcd(a_{ij},b_{ij})\), \(z_i=a_{i2}\), \(w_j=b_{2j}\) and \(Z=g_{22}\). Indices start at zero.

## Exact reconstruction and cancellation

A prime common to \(d_i,e_j\) divides all nine roots by the rectangle identities. Thus \(\gcd(d_i,e_j)=1\) and

\[
g_{ij}=\operatorname{lcm}(a_{ij},b_{ij})=d_i e_j u_{ij}.
\]

In particular \(\gcd_i a_{ij}=e_j\) and \(\gcd_j b_{ij}=d_i\). For the maximum this gives three exact reconstructions.

\[
Z=\operatorname{lcm}(z_2,w_2)=z_2\gcd_j w_j=w_2\gcd_i z_i.
\]

For any positive multiples \(A_i\) of \(z_i\) and \(B_j\) of \(w_j\), the height divides each of \(\operatorname{lcm}(A_2,B_2)\), \(A_2\gcd_j B_j\) and \(B_2\gcd_i A_i\). For example \(A_2\gcd_j B_j\le C\) gives the explicit bound \(Z\le C\). The gcd of the three row heights supplies exactly the full content of the last column. This content is coprime to every row content and to the relative denominators used to reconstruct a row content.

For the last row, let \(q_i\) be the common reduced denominator of the three roots of row \(i\) divided by \(d_2\), for \(i=0,1\). The exact reconstruction `scale_eq_lcm` gives \(d_2=\operatorname{lcm}(q_0,q_1)\). Keeping the gcd in the lcm-product identity and using \(q_i<z_i\) gives

\[
Z\gcd(q_0,q_1)<z_0z_1z_2 .
\]

The same statement holds after transposition. The gcd in this bound comes from the two reduced widths.

## Crossed height and a finite menu

The additive rectangle, with \(A=g_{ij}^3\), \(B=g_{i2}^3\), \(C=g_{2j}^3\), gives \(BC-AZ^3=(B-A)(C-A)\ge0\). Cancelling full line contents gives

\[
Z u_{ij}\le z_i w_j,\qquad u_{ij}u_{22}\le u_{i2}u_{2j}.
\]

These are equalities when \(i=2\) or \(j=2\). Bounding the five \(u_{ij}\) on the last row and column would bound all nine. Equivalently one could bound \(z_iw_j/Z\) at those five cells.

A weaker sufficient input is a finite menu of the ordered triples of positive rational numbers

\[
r_j=(a_{ij}/a_{kj})^3=(u_{ij}/u_{kj})^3,\qquad j=0,1,2
\]

for some pair \(i<k\) of parallel lines per grid, with either axis allowed. Bounding the reduced numerator and denominator of each \(u_{ij}/u_{kj}\) by an absolute \(B\) supplies such a menu. Bounded \(u_{ij}\) on the two lines also suffices.

Set \(\lambda=(d_k/d_i)^3\). If the two coprime coefficients of the horizontal gap shape are \(K,L\), write the primitive gaps in row \(i\) as \((Kc_i,Lc_i)\). Their physical gaps are \((Kd_i^3c_i,Ld_i^3c_i)\), so \(\lambda=c_i/c_k\) is the same rational cube scale at both gaps. Use the physical cube shift \(H=g_{kj}^3-g_{ij}^3>0\), independent of \(j\), to obtain

\[
\lambda-r_j=\frac{H}{d_i^3a_{kj}^3},\qquad
(a_{k0}/a_{kj})^3=\frac{\lambda-r_j}{\lambda-r_0}.
\]

The first relation makes \(r_0<r_1<r_2<\lambda\). Fixing just \(r_0,r_1\) already puts the relative scale on the Kummer cover with function field

\[
\mathbb Q(t)\left(\sqrt[3]{t},\sqrt[3]{\frac{t-r_1}{t-r_0}}\right).
\]

Over \(\overline{\mathbb Q}\) the orders at \(0,r_1\) show independence modulo cubes. Each of the four branch points \(0,\infty,r_0,r_1\) has inertia order 3. Riemann–Hurwitz gives \(2g-2=9(-2+4\cdot 2/3)=6\), so the smooth projective curve has genus 4. Faltings gives finitely many relative scales \(d_k/d_i\) and projective pair ratios \(a_{k1}/a_{k0}\). Fixing \(r_2\) determines \(a_{k2}/a_{k0}\) for each scale by the same rational equation and injectivity of cubing. Any two distinct positions can replace 0 and 1.

The full cover, retaining all three marked positions, has function field

\[
\mathbb Q(t)\left(\sqrt[3]{t},\sqrt[3]{\frac{t-r_1}{t-r_0}},
\sqrt[3]{\frac{t-r_2}{t-r_0}}\right).
\]

The orders at \(0,r_1,r_2\) show degree 27 geometrically. The five branch points \(0,\infty,r_0,r_1,r_2\) all have inertia order 3. At \(r_0\) the two poles belong to a single local cubic class since every unit in \(\overline{\mathbb Q}[[t-r_0]]\) is a cube. Riemann–Hurwitz gives \(2g-2=27(-2+5\cdot 2/3)=36\), hence genus 19. The grid parameters lie away from the branch points on both covers.

Each projective row shape \((1,a_{k1}/a_{k0},a_{k2}/a_{k0})\) determines its positive primitive integer triple uniquely. For finitely many \(r\) there is therefore a common bound on the height of one primitive line. The proof of `finite_of_bounded_primitive_line` then yields finitely many complete primitive grids under `ShiftFiniteness`, supplied by a separate genus-two application of Faltings. [Faltings](https://doi.org/10.1007/BF01388432) · [Fixed-line shift argument](WholeSquareProjectiveUniform.md) · [Lean finiteness implication](../lean/WholeSquareLineDifferenceHeight.lean)

## Perimeter control and scope

In the eight-cube family with fixed corners \((1,9;10,12)\), fix the two middle-column boundary roots \(u,v\) and vary the middle-row boundary roots \(x,y\). Let \(D\) be the common reduced denominator of \(x,y\), \(D_0\) the reduced denominator of \(v\), and \(L\) the perimeter clearing factor. For \(v=V/D_0\), \(y=Y/D\) in lowest terms, the normalized endpoints of the last row and column respectively are

\[
z_2=\frac{12D_0}{\gcd(2,V)},\qquad
w_2=\frac{12D}{\gcd(3,Y)}.
\]

Indeed the corresponding contents are \((L/D_0)\gcd(10D_0,V,12D_0)\) and \((L/D)\gcd(9D,Y,12D)\). The last-row height and the ratios of the two fixed outer row shapes are constant, while \(w_2\ge4D\) and \(Z=12L\) are unbounded. The middle cell is the omitted cube. Thus the passage from one fixed primitive line to bounded physical scale uses the middle cube as part of the full-grid shift constraints. [Perimeter family and rational-point input](WholeSquareOuterSlopeDenominators.md)

Allowing both pairs to vary also tests the adaptive choice of orientation in the ratio bound. The first row and first column have respective contents \(L/D_0\) and \(L/D\). Thus the middle-coordinate ratios of the only two complete parallel pairs are \(\gcd(2,V)\,u/v\) and \(\gcd(3,Y)\,x/y\). Each gcd has finitely many possible values. The map \(u\mapsto u/v\) is injective for \(v^3-u^3=999\) and \(u,v>0\). The analogous map \(x\mapsto x/y\) is injective for the difference 728. Given \(B\), first choose \(u,v\) so the first ratio has reduced height greater than \(B\). For these fixed \(u,v\), choose \(x,y\) so the second ratio has height greater than \(B\), omitting the finitely many rational centres as in the perimeter construction. Cubing only increases the reduced heights. Hence even choosing the better of the two complete orientations does not give a bounded ratio menu on eight cubes. [Perimeter construction](WholeSquareOuterSlopeDenominators.md)

The Lean file checks the scale identities, the crossed inequalities, the width cancellation, and the rational equations for the Kummer cover. The cover calculation, Faltings, and the perimeter analysis are written arguments. The resulting finite-menu implication is ineffective. A uniform bound on the three reduced ratios for some parallel pair in every full grid remains open. [Lean](../lean/WholeSquarePhysicalScale.lean) · [Pinned check](../evidence/WholeSquarePhysicalScale.kernel.log)
