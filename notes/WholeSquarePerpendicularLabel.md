# Perpendicular difference labels

Use a positive sorted rectangle \((a,b;c,d)\) inside the grid. Put
\(H=b^3-a^3=d^3-c^3\) and \(V=c^3-a^3=d^3-b^3\).
The horizontal label is the elliptic difference from \((a,b)\) to
\((c,d)\) on \(Y^3-X^3=H\). The vertical label is the difference
from \((a,c)\) to \((b,d)\) on \(Y^3-X^3=V\).
On the grid, this pairs the horizontal label \((i,j)\) with the
vertical label \((j,i)\), by using rows \(0,i\) and columns \(0,j\).

## The two labels determine at most six rectangle shapes

On the gap cubic with origin \([1:1:0]\), inversion is
\((X,Y)\mapsto(-Y,-X)\). The chord through \((c,d)\) and \((-b,-a)\)
has equation \(LX-MY+N=0\) with
\[
 L=a+d,\qquad M=b+c,\qquad N=bd-ac .
\]
The perpendicular chord has the same \(L,M\) and intercept \(cd-ab\).
Both have a finite third intersection, because \(0<L<M\) in a
positive sorted cube rectangle and \(L^3-M^3\ne0\).
For the horizontal chord the two elimination polynomials are
\[
 (LX+N)^3-M^3X^3-HM^3,\qquad
 L^3Y^3-(MY-N)^3-HL^3 .
\]
The roots already known are \(c,-b\) and \(d,-a\), respectively.
Vieta and the chord law give the horizontal label
\[
 X_h=d-a+\frac{3M^2N}{L^3-M^3},\qquad
 Y_h=c-b+\frac{3L^2N}{L^3-M^3}.
\]
Swapping \(b,c\) gives \(X_v,Y_v\). The group law and Vieta are the
external identifications of the labels. The chord incidences,
coordinate sums and subsequent elimination are checked in Lean.

Let \(t=L/M\), \(q=(c-b)/(d-a)\), \(R=(d-a)/M\), and set
\(u=Y_h/X_h,\ v=Y_v/X_v\). For these rational affine labels both
coordinates are nonzero. A coordinate zero would make a positive
gap from two positive cubes itself a rational cube, contrary to
Fermat's theorem at exponent three. The slopes are available from
the rational ordinates of the fixed Mordell-model labels, by the
fixed fractional-linear formula \(u=(\mathcal Y_h+36)/(\mathcal Y_h-36)\)
and its transpose.

After multiplying both labels by \(2(L^3-M^3)/((d-a)M^3)\), their
coordinates have the form
\[
 (2t^3+1\mp3tq,\quad 3t^2\mp(t^3+2)q).
\]
Eliminating \(q\) gives
\[
 (u+v)(t^6+7t^3+1)-(6t^4+3t)uv-(3t^5+6t^2)=0.            \tag{1}
\]
The coefficient of \(t^5\) is always \(-3\), so the equation has
at most six candidates. At each compatible \(t\in(0,1)\),
\[
 q=\frac{u(2t^3+1)-3t^2}{3tu-t^3-2},\qquad
 R^2=\frac{1-t^3}{3(t-q^2)}.
\]
The first denominator can vanish in a compatible solution only if
\(2(t^3-1)^2=0\). The second is positive by the cube-rectangle equation
and \(0<t<1\). Positivity fixes the sign of \(R\).
The rectangle divided by \(M\) is
\[
 \left(\frac{t-R}{2},\frac{1-qR}{2};
       \frac{1+qR}{2},\frac{t+R}{2}\right).
\]
Thus two rational slopes give at most six positive projective
rectangles with no fixed gap or scale. The Lean cardinality bound
is on the compatible triples \((t,q,R)\). [Secants and sextic](../lean/WholeSquarePerpendicularLabel.lean)

## Effective joint height restriction

Write \(u=P/Q,v=R_0/S,t=m/n\) in lowest terms, with positive
denominators. If \(D=PS+QR_0\ne0\), both \(m\) and \(n\) divide \(D\).
If \(D=0\), then \(m\mid3PR_0\) and \(n\mid3QS\). The latter case
uses \(t\ne0\) and nonzero \(u,v\). Consequently
\[
 \mathrm H(t)\le 3\,\mathrm H(u)\,\mathrm H(v)
\]
for the multiplicative rational height. The reconstruction formulas
then give an effective bound on the projective rectangle from the
two slopes, by rational arithmetic or rational-root enumeration.

Use just the two anchored rectangles ending at \((1,1)\) and \((2,2)\).
After aligning their common root \(a=g_{00}\), their shapes determine
the entire first row and first column up to scale, hence the whole
grid by additivity. Thus **four rational ordinates, two per
orientation, give at most 36 primitive grids** and an effective
height bound for a bounded set of ordinates. More precisely, if
\(M_1,M_2\) are the two primitive rectangle heights, then
\(Z\le M_1M_2\). Their contents \(d_1,d_2\) are coprime. A common
prime would divide the whole first row and first column and hence
every cube and every root. Since \(d_1d_2\mid a\), one has
\(d_2\le a/d_1\le M_1\) and \(Z=d_2M_2\).
[Integral sextic and height](../lean/WholeSquarePerpendicularLabelHeight.lean)

## The fields retain the full radical data

A rational affine label \((x,y)\) on the gap cubic of \(G\) has
fixed-model Mordell coordinates
\[
 \mathcal X=\frac{12}{y-x}\sqrt[3]{G},\qquad
 \mathcal Y=\frac{36(y+x)}{y-x}.
\]
Thus its field is **exactly** \(\mathbb Q(\sqrt[3]{G})\), since the
coefficient of the radical is rational and nonzero. The compositum
of both quadruples is exactly that of the four anchored gap
radicals. This field equality uses only the explicit origin-preserving
change of model. There is no assumed isogeny between different
rational twists. [Field equality](../lean/WholeSquarePerpendicularLabelFields.lean)

There is no collapse of the four radicals over the generic full
grid. Normalize the pivot cube value to one in the additive
value space, with independent parameters \(H,K,V,W\). The root
function field is obtained by adjoining cube roots of the eight
other additive values. Each of the four gap hyperplanes is distinct
from all cell-zero hyperplanes. At its generic point all the cell
forms are units. In characteristic zero adjoining cube roots of
these units is unramified there, by the étale polynomial
\(X^3-\text{unit}\). The four extended divisorial valuations
therefore give the identity matrix on \(H,K,V,W\). The four gap
classes are independent modulo cubes in the root function field,
and adjoining them geometrically has degree \(3^4=81\), by Kummer
theory. Lean checks the valuation-matrix implication. Exact Kummer
degree and unramifiedness here are external field theory. This
generic result leaves special arithmetic dependencies on rational
grids open.

There is an arithmetic obstruction already on genuine positive
primitive cube rectangles. In the existing Pell family with fixed
horizontal step nine, the horizontal gaps \(H_N\) are unbounded and
\[
 4H_N=27(2a_N+9)^2+729 .
\]
If one cube class recurs, choose its positive cube-free integer
representative \(c\); then \(H_N=c s^3\) with \(s\) an integer,
by prime valuations. A fixed \(c\) gives
\(4c s^3-729=27(2a_N+9)^2\), with nonzero cubic discriminant.
Bérczes–Evertse–Győry Theorem 2.2 gives an effective bound for
each such class. Lean takes that integral-point bound as a named
premise and checks escape from any finite menu. Over
\(\mathbb Q(\zeta_3)\), one cubic Kummer field supplies at most
two nontrivial classes in its Kummer line. Passing from rational
classes to classes over this quadratic field is injective by
norm. Hermite finiteness consequently makes the discriminants of
the paired-label composita unbounded on this family. This control
uses all four cubical corners of each rectangle. The full
nine-cube assertion would still require an additional arithmetic
restriction coupling the rectangles.
[Pell family](../lean/WholeSquarePellRectangle.lean) · [Lean escape](../lean/WholeSquarePerpendicularLabelFields.lean) · [Effective theorem](https://arxiv.org/pdf/1301.7168#page=4)

A global height bound now follows from a uniform bound on the
four selected rational ordinates, or from a contraction after the
explicit paired reconstruction. Bounded discriminant could only
be a new arithmetic input on the full rational incidence, since
the generic correspondence preserves all four independent radicals
and the arithmetic rectangle correspondence allows unbounded
discriminant. Neither conclusion has been established on full
primitive grids.
