# The full grid degree from one moving spectral card

Let \(C\) normalize a nonconstant curve of additive cube grids. Use
\(\mathbb C\) for the geometric bounds and base change a curve over
\(\mathbb Q\) after selecting a card at an eligible rational point.
Every such point supplies two safe cards with \(-1<\rho<0\), including
points on either score tie. A card chosen there is nondegenerate
at the generic point of the curve. [Safe cards](WholeSquareSpectralDenominator.md)

Write \(d\) for the degree of the root-coordinate hyperplane bundle pulled
back to \(C\), \(g=g(C)\), \(G=\max(0,2g-2)\), and \(m=\deg\rho>0\).
The two fixed fibrations below give
\[
 d\le 878G+6336m .
\]
For genus zero the stronger inequality \(d+1742\le6336m\) holds.
The homogeneous score expressions give \(m\le18d\).
These bounds include maps with image in a proper linear subspace and
allow cancellation in the card formulas.
[Spectral surface and pole contacts](WholeSquareSpectralFunctionField.md)

## Two rectangles on the same card

Reindex so the pivot transversal is the identity. Normalize the \(00\)
root to \(1\), and put \(a_i=f_{i0}/f_{00}\), \(b_i=f_{0i}/f_{00}\),
\(w_i=f_{ii}/f_{00}\) for \(i=1,2\). The opposite transposition of each
anchored principal rectangle exchanges \(0\) and \(i\), so its
spectral abscissa is \(x_i=w_i/(a_i b_i)\). Its additive identity gives
\[
 (1-U_i^3)(1-V_i^3)=L_i,\qquad
 U_i=a_i^{-1},\quad V_i=b_i^{-1},\quad L_i=1-x_i^3.
\]
The eligibility conditions ensure \(x_i\ne0\) and \(x_i^3\ne1\) at
the generic point. If \(L_i\) moves, its degree is exactly \(3\deg x_i\).
The remaining cells satisfy
\((f_{ij}/f_{00})^3=a_i^3+b_j^3-1\), with \(a_0=b_0=1\).
At each place the largest pole order among the nine normalized roots
is therefore the largest of the four nonnegative axial pole orders.
The normalized projective tuple has a constant coordinate \(1\), so
this maximum is exactly the pole order of the tuple at each place.
\[
 d=\sum_{p\in C}\max(0,-\operatorname{ord}_p a_1,
  -\operatorname{ord}_p b_1,-\operatorname{ord}_p a_2,
  -\operatorname{ord}_p b_2)
 \le \sum_{i=1}^2(\deg U_i+\deg V_i).
\]

## A fixed family of genus-four curves

Compactify \( (1-U^3)(1-V^3)=L \) in
\(\mathbb P^1_U\times\mathbb P^1_V\). For \(L\ne0,1,\infty\)
the bidegree \((3,3)\) curve is smooth. In the affine chart both
partials can vanish only at \(U=V=0\), since neither factor is zero.
At \(U=\infty\) the finite coordinate satisfies \(V^3=1\) and its
partial is nonzero. The exchanged chart has the same argument.
The point with both coordinates infinite cannot lie on the curve.
The projection to \(U\) is the connected cyclic cubic cover
\(V^3=(1-L-U^3)/(1-U^3)\). The three simple zeros and three simple
poles are distinct. Riemann–Hurwitz gives genus four, and adjunction
gives the canonical bundle \(\mathcal O(1,1)\) on the curve.

The family over \(\mathbb P^1_L\) is nonisotrivial. The cross ratio of
the three fixed cube roots of unity and any moving cube root of \(1-L\)
is nonconstant after adjoining that root. For a fixed genus-four
curve there are finitely many automorphisms, hence finitely many
cyclic order-three quotient maps up to change of quotient coordinate.
Each quotient gives only finitely many ordered branch cross ratios.
Thus varying this cross ratio rules out isotriviality.

Take the graph of the pencil in \((\mathbb P^1)^3\), of type
\((3,3,1)\). Projection to the first two factors is an isomorphism
off the six base points. Near a base point take \(u=1/U\) and
\(v=1-V^3\), or exchange the two coordinates. The equation of the
graph on the \(L=\infty\) chart is \(\mu v'=u^3\), where
\(\mu=1/L\) and \(v'=(u^3-1)v\). This is an \(A_2\) singularity.
At finite \(L\) the graph is smooth at these points. The minimal
resolution is crepant. With \(H_U,H_V,F\) the three coordinate
classes, adjunction computes the relative canonical class as
\(H_U+H_V+F\) on the graph and its pullback on the resolution.
It is nef, so no vertical \((-1)\)-curve remains. Its square is
\(2(1+3+3)=14\), using the class of the graph in the ambient
product. Its singular fibres are contained over \(0,1,\infty\).

For a horizontal image with normalization \(\Gamma\) and base
degree \(n\), the relative canonical height is exactly
\((\deg_\Gamma U+\deg_\Gamma V+n)/n\).
Tan's Theorem A bounds this height by
\[
 7\left(\frac{2g(\Gamma)-2}{n}+9\right)-14.
\]
Multiplying the height inequality by \(en=\deg L_i\)
for \(e=\deg(C\to\Gamma)\) and using Riemann–Hurwitz gives
\[
 \deg U_i+\deg V_i\le 7(2g-2)+144\deg x_i
 \qquad\text{if }L_i\text{ moves}.
\]
If \(L_i\) is constant and its rectangle map moves, that map has
degree \(e\) to a fixed genus-four curve, so
\(\deg U_i+\deg V_i=6e\le2g-2\). If its rectangle is constant, both
degrees vanish. In all cases the bound with \(7G+144\deg x_i\)
holds. [Tan, Theorem A](https://arxiv.org/html/alg-geom/9502011v1)

## The spectral surface and the explicit constant

Use the normal double cover of \(\mathbb P^1_x\times\mathbb P^1_b\)
branched along \(x^3=1\), \(b=x^3\), and \(b=\infty\), with
\(b=1+\rho\). The reduced branch divisor has type \((6,2)\).
The affine double cover is \(Y^2=(1-x^3)(b-x^3)\).
The three fixed sections meet the graph and the infinity fibre
transversely, giving \(A_1\) singularities. The graph meets the
infinity fibre with contact three at \(x=\infty\). In reciprocal
coordinates \(u=1/x\), \(w=1/b\), the double cover is locally
\(y^2=w(w-u^3)\) up to a unit. Completing the square gives an
\(A_5\) singularity. There are no other branch intersections.
The resolution is crepant. The double cover is a hypersurface in
the total space of \(\mathcal O(3,1)\), cut out by a section of
its squared bundle. Adjunction gives relative canonical class
pulled back from \(\mathcal O(-2,0)\otimes\mathcal O(3,1)
=\mathcal O(1,1)\). It is nef and has square \(4\).
Again the model is relatively minimal
and smooth over \(b\notin\{0,1,\infty\}\). Nonisotriviality follows
from the varying cross ratio of the hyperelliptic branch points.

On a horizontal image of base degree \(n\), the relative canonical
height is \((\deg_\Gamma x+n)/n\). Tan's coefficient is \(3\) for
genus two, giving
\(\deg_\Gamma x+n\le3(2g(\Gamma)-2)+27n-4n\).
As before this transfers along \(C\to\Gamma\), so
\(\deg x_i\le3(2g-2)+22m\) for each point on the moving card.
Substituting into the pencil bounds proves the full degree inequality.
At genus zero at least
one rectangle moves because \(d>0\), and its \(L_i\) must move by the
fixed genus-four obstruction. Retaining the terms \(-14\) for that
rectangle and \(-6\) for both spectral bounds gives the stronger
rational case. [Tan, Theorem A](https://arxiv.org/html/alg-geom/9502011v1)

## Degree, contact and arithmetic scope

The coordinate degrees on every card also satisfy the explicit balance
\[
 |2\deg z_s-3\deg x_s|\le m.
\]
Indeed
\(z_s^2=(b-x_s^3)/(1-x_s^3)\) and
\(x_s^3=(b-z_s^2)/(1-z_s^2)\). The first ratio is represented
by homogeneous pairs of bidegree \((3,1)\) in \((x_s,b)\),
and the second by pairs of bidegree \((2,1)\) in \((z_s,b)\).
Degrees can drop by cancellation, giving the two inequalities
\(2\deg z_s\le3\deg x_s+m\) and its reverse with the same error.
\(z_s=0\) and moving \(x_s\) give equality in the absolute-value bound
for one spectral point.
Combined with the genus-two height bound this gives
\(2\deg z_s\le9(2g-2)+67m\).

For a moving card let \(e_s\) be the degree from \(C\) to the
normalized image of the marked point on the spectral surface.
Then \(e_s\mid m,\deg x_s,\deg z_s\), and the image has base
degree \(m/e_s\). At genus zero the image also has genus zero
by Riemann–Hurwitz. Applying Tan on that image before pulling
back gives the sharper \(\deg x_s+6e_s\le22m\).
In the moving genus-four pencil at position \(i\), with analogous
image degree \(e_i'\), the same reasoning gives
\(\deg U_i+\deg V_i+14e_i'\le144\deg x_i\).
In particular the genus-zero full bound can retain
\(14e_i'+864(e_1+e_2)\) in place of \(1742\) by choosing one
moving anchored rectangle \(i\).

For a fixed smooth \(\rho\), a nonconstant spectral point map has
degree \(e\) into the genus-two fibre. Its \(x,z\) degrees are
\(2e,3e\), with \(2e\le2g-2\). If all three spectral points are
constant, the score ratios are constant and the nonconstant grid map
must land in the smooth genus-82 score fibre. This gives
\(162e\le2g-2\) for its degree into that fibre. Thus a nonconstant
rational family has moving \(\rho\) on every generically nondegenerate
card. The fixed-card statement requires \(1+\rho\ne0,1\), as is
the case at an eligible rational point off the tie.
[Fixed-card calculation](WholeSquareSpectralFunctionField.md)
· [Complete score fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre)

In the cubic strip the order-three contact consumes the entire
difference of two degree-three forms. In degree \(d>3\) one contact
still consumes three degrees and leaves a divisor of degree \(d-3\).
The spectral equation gives the contact order \(3n+\operatorname{ord}_p\rho\)
with \(z_s=\pm1\) at a pole of \(x_s\) of order \(n\), when that
number is positive. At a pole of \(z_s\) of order \(q\) it gives
contact \(2q+\operatorname{ord}_p\rho\) with \(x_s^3=1\) when
positive. A common pole instead contributes \(3n+2q\) to \(m\).
In the first two cases Riemann–Hurwitz charges the contact order
minus one to ramification of the other coordinate, with the
negative parts of \(\operatorname{ord}_p\rho\) bounded in total by
\(m\). The two pencils bound the full root degree once \(m\) and
\(g\) are bounded. The upper bound
\(m\le18d\) permits simultaneous growth. The single spectral
surface itself allows arbitrarily large degrees at genus zero.
Taking \(x=t\) and \(z=t^N\) gives the polynomial
\(\rho=(1-t^3)(t^{2N}-1)\) of degree \(2N+3\) for \(N\ge1\).
The image has normalization \(\mathbb P^1_t\), since \(x=t\),
and \(0<t<1\) gives \(-1<\rho<0\). This family imposes one
spectral point, with the grid and the other marks still to be supplied.
To exclude every rational family by this route one still needs a bound
or incompatible contact inequality for the moving map \(\rho\), using
the fact that all three spectral points and both rectangle pencils
come from the same grid. Excluding rational families would leave the
arithmetic problem of individual rational points. To settle it by
spectral finiteness one would need a uniform arithmetic bound giving
a finite parameter menu, followed by complete determination of the
eligible lifts on that menu.

Lean checks the coordinate identity, rectangle equation, affine
partials, partials at infinity, summation of pole bounds and
degree inequalities.
The geometric interpretation of those bounds, adjunction,
Riemann–Hurwitz and the applications of Tan's theorem are written
inputs. The kernel transcript records the verification machine audit.
Their axiom reports contain only subsets of `propext`,
`Classical.choice` and `Quot.sound`.
[Lean](../lean/WholeSquareSpectralPencilDegree.lean) · [Kernel](../evidence/WholeSquareSpectralPencilDegree.kernel.log)

