# Sharpness of the primitive polar crossing bound

For an increasing positive integral line \(x<y<z\), let
\(P=(x^2-yz,y^2-xz,z^2-xy)\). Write its primitive polar as
\((-2c+d,c-v,c)\), with \(c=V\) in the polar crossing bound.
Throughout, \(x,y,z\) in a *primitive* line have gcd \(1\).
The positive inequalities in `inverse_height` give
\(0<d<2c\) and \(v>0\). If \(2z>3c^2\), the second polar has no
remaining common scale. In fact its last entry \(c^2-(-2c+d)(c-v)\)
is a positive multiple of \(z\) and is less than \(3c^2<2z\).
The involution then gives the full primitive line as that second polar.
Write \(r=d-v\). Its exact differences are
\[
 y-x=r(3c-d-v),\quad z-y=vr,\quad z-x=r(3c-d),\quad
 3c^2-z=cd+(2c-d)v .
\]
In particular \(r>0\) and \(d<c(3-z/c^2)\) in this range. The example
\(d=2,v=1\) gives primitive roots
\((3c^2-7c+4,\,3c^2-4c+1,\,3c^2-4c+2)\) with polar last coordinate \(c\)
for every \(c\ge2\). Its limiting ratio \(z/c^2\) is \(3\).
[Polar height](../lean/WholeSquarePolarHeight.lean) · [Integral inverse and example](../lean/WholeSquarePolarSharpness.lean)

## A restriction on two nearly sharp lines in one full grid

Choose any row \(i\) and column \(j\) in a positive sorted primitive
integer grid. Suppose that both primitive lines have \(2z_s>3c_s^2\)
for \(s=h,v\), so the inverse formulas above apply on both axes.
Set \(A=v_hr_h\), \(B=v_vr_v\), \(m=\min(c_h,c_v)\) and
\(d_*=\max(d_h,d_v)\). There is an absolute constant \(C\) such that
\[
                    m\le C d_*^9.
\]
In particular two lines with bounded \(d_s,v_s\) cannot cross with
\(c_h,c_v\) both tending to infinity. This includes two lines from the
exact example \(d=2,v=1\) at any selected position. Since
\(3c_s^2-z_s\ge c_sd_s\), at least one deficit grows at least as
\(c_s m^{1/9}\) up to an absolute factor. The relative deficit can
still tend to zero when the two parameters grow. The estimate leaves
the desired upper bound on \(V_hV_v/\sqrt w\) open.
The bounded-defect subfamily is finite. A bounded \(c_s\) already puts
one primitive line in a finite menu, so the existing Faltings-based
fixed-line finiteness input is sufficient. There is also a direct
argument for this subfamily, given below. In this range the bounded-defect condition is equivalent to
bounded primitive last steps on both lines, since \(d_s=v_s+r_s\le v_s r_s+1\).
[Fixed-line reduction](../lean/WholeSquareLineDifferenceHeight.lean)

Here is the analytic argument. Let the primitive root triples be
\(h_0,h_1,h_2\) and \(k_0,k_1,k_2\). Set
\(H_b=h_b/h_j,\ K_a=k_a/k_i\), and let \(u=g_{ij}\).
The existing physical reconstruction gives
\(u=s_hs_v w\), \(h_jk_i=uw\), where \(s_h,s_v\) are the two
physical line contents and \(w=\gcd(h_j,k_i)\). The nine cube
equations give \(g_{ab}=uF(H_b,K_a)\) with
\[
                 F(H,K)=(H^3+K^3-1)^{1/3}.
\]
Write \(M=g_{12}+g_{21}-g_{11}-g_{22}\). The two integers
\[
 T=wM,\qquad D=w\,\det(g)/(s_hs_v)
\]
use the actual middle root. The determinant divisibility follows
term by term: a determinant term takes an entry from each selected
line, or uses their intersection containing their full product.
[Physical reconstruction](../lean/WholeSquarePhysicalScale.lean) · [Determinant divisibility](../lean/WholeSquarePolarSharpness.lean)

Put \(\eta=d_h/c_h+d_v/c_v\), \(X=r_h/c_h,\ Y=r_v/c_v\), and
\(I_j=1\) for \(j=0\) and \(0\) otherwise. All error constants below
are absolute when \(\eta\) is sufficiently small. The rectangular
integral of \(-F_{HK}\) gives
\[
 \frac{T}{2AB}=\text{average of }\
 K_*(H,K)=\frac{H^2K^2}{(H^3+K^3-1)^{5/3}}
\]
over \([H_1,H_2]\times[K_1,K_2]\). These intervals have lengths
\(A/h_j,B/k_i\). Their means minus \(1\) are
\(I_jX+O(\eta^2)\) and \(I_iY+O(\eta^2)\).
The first-order expansion \(K_*(1+x,1+y)=1-3(x+y)+O((|x|+|y|)^2)\)
therefore gives
\[
 T=2AB[1-3(I_jX+I_iY)+O(\eta^2)] .
\]

For the full determinant use
\(D=(h_jk_i)^2\det(F(H_b,K_a))\).
Let \(\mathcal V\) denote the Vandermonde product of the three
increasing nodes on an axis. The exact primitive differences give
\[
 h_j^2\mathcal V(H)
  =\frac{A r_h^2(3c_h-d_h-v_h)(3c_h-d_h)}{h_j}
  =3A r_h^2[1+(3I_j-1)X/3+O(\eta^2)] .
\]
Also \(\sum_b(H_b-1)=(3I_j-1)X+O(\eta^2)\), and both formulas have
vertical analogues. Factoring both Vandermondes out of the determinant
gives the divided-difference determinant. Its constant coefficient is
\(27\) and its linear coefficient in each node sum is \(-81\).
To see this, apply Newton divided differences separately to the three
rows and columns. A divided difference of order \(k\) sends the monomial
of degree \(k\) to \(1\), and that of degree \(k+1\) to the sum of its
\(k+1\) nodes. The first-order changes in the first two columns or rows
duplicate a column or row. The only other coefficients are the three
matrix determinants in `jet_determinants`, obtained from the expansion
of \(F(1+x,1+y)\) as determined by `cube_jet\). The remainder is uniform
even if the adjacent nodes are very close. The divided difference of
a monomial of degree \(\ell\ge k\) is the homogeneous complete symmetric
polynomial of degree \(\ell-k\) in the nodes, so the absolutely convergent
analytic series bounds the remaining terms by \(O(\eta^2)\).
Thus, putting \(L=ABr_h^2 r_v^2\),
\[
 D=243L[1+\tfrac83((1-3I_j)X+(1-3I_i)Y)+O(\eta^2)] .
\]
The two first-order terms combine in one integer
\[
 E=D-324 r_h^2r_v^2\,T+405 L
   =648L(X+Y)+O(L\eta^2).
\]
This eliminates the position-dependent terms on both axes.
Since \(X+Y\ge1/m\), if \(d_*^2/m\) is sufficiently small,
then \(0<E\le C_1 L\eta\le C_2 d_*^9/m\).
The integrality \(E\ge1\) gives the bound. If \(d_*^2/m\) or
\(\eta\) is bounded below by the corresponding small constant,
the weaker inequality already follows from \(d_*\ge1\).
The cube coefficients, three coefficient determinants and linear
cancellation are kernel-checked. The quantitative continuation
checks the Taylor and Newton bounds and gives \(K=3\cdot10^{12}\)
on \(\eta\le1/1000\) in the written full-grid specialization.
The resulting bound is \(m\le 2\cdot10^{13} d_*^9\).
[Coefficient checks](../lean/WholeSquarePolarSharpness.lean) ·
[Quantitative continuation](WholeSquarePolarComplement.md)

## The bounded-defect subfamily

One need not use the fixed-line theorem here. If \(d_*\) is bounded
and the grids were unbounded, the preceding estimate and a subsequence
fix one primitive line. Transpose if necessary so this is the horizontal
line. Fix also the intersection and the vertical \(d_v,v_v\); then
\(c_v\) must tend to infinity along a further subsequence. Indeed if
both primitive lines have bounded height the usual crossed-height
inequality bounds \(Z\).

Use the same tail defect and fix \(H_1,H_2\). The function
\[
 G(K)=\int_{H_1}^{H_2}K_*(H,K)\,dH
 =\frac{K^2}{2}\bigl[(H_1^3+K^3-1)^{-2/3}
                    -(H_2^3+K^3-1)^{-2/3}\bigr]
\]
is real analytic on its positive connected domain containing \(K=1\).
It is positive at \(1\) and tends to zero as \(K\to\infty\), so it is
nonconstant. On each sufficiently small one-sided neighborhood of
\(1\), \(G(K)-G(1)\) has a strict sign given by its first nonzero Taylor
coefficient. The shrinking interval \([K_1,K_2]\) stays on one side of
\(1\), since the normalizing index \(i\) is \(0,1\) or \(2\).
Consequently the integers \(T=2B h_j\operatorname{avg}_{[K_1,K_2]}G\)
converge to \(2B h_jG(1)\) and differ from it. This is impossible.
This argument uses the middle cube and the written analytic estimates,
with no fixed-fibre rational-point input.

## The four complete lines of the eight-cube perimeter

Use the existing family with corners \(1,9;10,12\). For any line
\((a,P/D,b)\) with fixed integer endpoints \(0<a<b\), a reduced middle
fraction, and \(P/D<b\), use the integral representative \((aD,P,bD)\).
Its polar content \(k\) is coprime to \(D\) because its middle polar
coordinate is \(P^2-abD^2\). Also
\[
 bP_z-aP_x=(b^3-a^3)D^2.
\]
Hence \(k\mid b^3-a^3\) and \((b^3-a^3)V>b(b-a)D^2\).
The invariant \(V\) is unchanged by clearing or removing common scale.
For both vertical lines \((1,x,10),(9,y,12)\) the middle denominators
are equal to \(D\), by their integral cube translation. Thus
\(111 V_v>4D^2\) on both lines.
[Polar content and quadratic bound](../lean/WholeSquarePolarSharpness.lean) · [Translated middle denominators](../lean/WholeSquareOuterSlopeDenominators.lean)

Fix the horizontal middle pair \(u,v\) in that family with common
denominator \(D_0\). Its two complete horizontal lines are fixed
up to scaling and have \(V_h\ge1\). Their primitive endpoints are
at most \(12D_0\), so \(w\le12D_0\) at each of the four crossings.
Then
\[
       \min_{\text{four crossings}}\frac{V_hV_v}{\sqrt w}
               > \frac{4D^2}{111\sqrt{12D_0}} .
\]
The existing density and fixed-translation Faltings arguments supply
arbitrarily large \(D\) with irrational centre. The cleared height
satisfies \(12D\le Z=12\operatorname{lcm}(D,D_0)\le12DD_0\).
The four ratios consequently grow at least quadratically in \(Z\)
with \(D_0\) fixed. Taking that real
centre makes the mixed defect irrational, and the full determinant
is irrational as well. The coefficient of the centre in the unscaled
determinant is the nonzero corner minor \(1\cdot12-9\cdot10=-78\), as checked by
`perimeter_center_cofactor`.
This control rules out the desired uniform bound using only the
four completed lines and their intersections. Imposing the ninth
rational cube eliminates this particular family of controls.
[Perimeter family and external inputs](WholeSquareOuterSlopeDenominators.md)


The module was checked in the original environment with Lean 4.33.1 and Formal
Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
[Source SHA-256 and kernel axiom output](../evidence/WholeSquarePolarSharpness.kernel.log)
