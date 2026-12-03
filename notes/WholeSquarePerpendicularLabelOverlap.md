# Height across four overlapping rectangles

Let \(a=g_{00}\) be the smallest root and \(Z=g_{22}\) the largest.
Write \(R_{ij}\) for the rectangle on rows \(0,i\) and columns \(0,j\),
for \(i,j\in\{1,2\}\). Let \(d_{ij}\) be the gcd of its four roots and
\(M_{ij}=g_{ij}/d_{ij}\) its primitive projective height.

## The two opposite covers

For either opposite pair, a common prime in the two contents divides
the whole top row and left column. By cubical additivity it divides
every root. Hence in a primitive grid the two contents are coprime
and their product divides \(a\). The diagonal cover gives
\(Z\le M_{11}M_{22}\). For the crossed cover set \(x=g_{02}\) and
\(y=g_{20}\). The ninth identity gives
\[
 (xy)^3-(aZ)^3=(x^3-a^3)(y^3-a^3)>0.
\]
Since \(x\le d_{12}M_{12}\) and \(y\le d_{21}M_{21}\), this proves
\[
 Z<M_{12}M_{21},\qquad Z^2<\prod_{i,j=1}^2 M_{ij}.
\]
The crossed argument only needs cubical roots at the eight known
cells and a positive ninth value, with primitivity on the known
roots. In that case \(Z\) means the positive real cube root of the
ninth value, after scaling by the known contents. A prime dividing
the five boundary roots still divides all eight cubical roots.
[Diagonal reconstruction](../lean/WholeSquarePerpendicularLabelHeight.lean) · [Crossed cover](../lean/WholeSquarePerpendicularLabelOverlap.lean)

For the two perpendicular slopes \(u,v\) of a rectangle, put
\(S=H(u)H(v)\), where \(H\) is the multiplicative rational height.
Here is an explicit sufficient contraction coefficient. In the
paired reconstruction write \(t=m/n\), \(q=p/k\) in lowest terms,
\(n,k>0\), and let \(T=H(t), Q=H(q), A=\min(H(u),H(v))\). The
sextic gives \(T\le3S\), and the formula for \(q\), applied in the
orientation with smaller slope height, gives \(Q\le6AT^3\). If
\(r=nR/k\), then
\[
 r^2=\frac{n^3-m^3}{3(mk^2-np^2)},\qquad
 [a:b:c:d]=[m-kr:n-pr:n+pr:m+kr].
\]
Writing \(r\) in lowest terms gives \(H(r)^2\le6T\max(T,Q)^2\) and
\(M\le2\max(T,Q)H(r)\). In particular \(M\ll S^{15/2}\), with an
absolute constant. With \(h=\log H\) and either opposite cover
\(\mathcal O\), this yields
\[
 \log Z\le\frac{15}{2}\sum_{(i,j)\in\mathcal O}
        (h(u_{ij})+h(v_{ij}))+O(1).
\]
An upper bound \((2/15-\epsilon)\log Z+O(1)\) on the smaller of the
two sums would suffice. The coefficient uses these particular
reconstruction estimates. Alternatively an upper bound
\(\min(M_{11}M_{22},M_{12}M_{21})\ll Z^{1-\epsilon}\) suffices
directly. A constant upper budget on either product, even with
adaptive choice of the opposite pair, suffices as well.
[Slope reconstruction](WholeSquarePerpendicularLabel.md)

## What eight cubical roots already permit

On the explicit \(\mu=3/4\) ellipse fiber, write the known roots as
\((a,d,u;c,b,u_2;s,s_2,*)\), using the polynomials of
`WitnessTripleContact`. Use \(\tau=(n+1)/n\) and multiply all known
roots by \(2368n^2\). They are integer quadratic polynomials. At
\(\tau=1\) the eight roots are positive, ordered along their rows
and columns, and pairwise distinct. These strict inequalities hold
for all sufficiently large \(n\). Additivity puts the missing value
above all eight known cube values.

The scaled pivot and first boundary roots are
\[
 A=26048n^2+26048n-21904,\quad
 C=113220n^2+178932n+45177,\quad
 D=103452n^2+80364n-12321.
\]
The integral Bézout identities for \((A,C)\) and \((A,D)\) give
the nonzero constants \(403734528\) and \(14938177536\), respectively.
Every known rectangle, and the eight known roots together, have
bounded gcd in this integer presentation. Thus
\(M_{11},M_{12},M_{21},Z\asymp n^2\) after primitive normalization
of the known roots, and \(M_{12}M_{21}\asymp Z^2\). The matching
of the three marked rectangles on their common sides is exact.

Substituting the three fully marked anchored rectangles into the
two secant formulas gives six rational functions of \(n\), each
represented after cancellation by relatively prime integer
polynomials of degree two. The two other fully marked rectangles
have slope degrees four and six. The exact polynomial check outputs
all ten nonzero resultants. At integer \(n\) each evaluated gcd
divides its resultant. Therefore the slope heights are of order
\(Z\) on the three anchored rectangles and of orders \(Z^2,Z^3\)
on the other two. Adaptive choice among fully marked rectangles
still leaves both slopes of height at least a constant times \(Z\).
A bound on the crossed product or a sublinear upper bound on the available slopes needs
an arithmetic property beyond those three rectangles and their
shared sides. The fourth rectangle exists over a field of degree
at most three. With absolute Weil heights its addition still leaves
every opposite sum of four logarithmic slope heights at least
\(2\log Z-O(1)\), because each opposite pair contains at least one
fully marked rectangle and the other heights are nonnegative.
[Fiber identities](../lean/WitnessTripleContact.lean) · [Integral edge certificate](../lean/WholeSquarePerpendicularLabelOverlapControl.lean) · [Exact polynomial check](../evidence/WholeSquarePerpendicularLabelOverlap.calculation.log)

## The ninth equation and the fourth pair

The ninth value on the ellipse is \(f_F(\tau)/1184^3\), with
\(f_F\) the sextic in `WitnessTripleContact`. For \(n\equiv-1\pmod{31}\)
the homogeneous numerator \(n^6 f_F((n+1)/n)\) is \(12\) modulo 31,
a noncube. A rational cube of an integer value has an integer cube
root. This gives an explicit progression of eight-root examples
without a rational ninth root.

The sextic and its derivative are coprime over \(\mathbb Q\). The smooth
normalization of \(w^3=f_F(\tau)\) has six ramification points of
index three and none at infinity, since the degree is a multiple of
three. Riemann–Hurwitz gives genus four, so Faltings gives finitely
many rational parameters on this particular fiber. This argument
is ineffective as a height cutoff and has a fixed \(\mu\). The
genus and finiteness use standard ramification, Riemann–Hurwitz and
Faltings as external inputs. [Ninth value](../lean/WitnessTripleContact.lean) · [Noncube and squarefreeness certificates](../lean/WholeSquarePerpendicularLabelOverlapControl.lean)

In fact the fourth rectangle's slopes recover the rationality
condition itself. For any positive sorted rectangle with three
rational roots \((a,b;c,w)\), set \(L=a+w\), \(M=b+c\) and
\(W=w^3=b^3+c^3-a^3\). Multiply the label coordinates by
\((L^3-M^3)/3\). The resulting abscissa is linear in \(w\),
and the resulting ordinate is quadratic in \(w\) with leading
coefficient \(ab\). A rational slope gives a quadratic equation
over \(\mathbb Q\) for \(w\) with that nonzero leading coefficient.
If \(W\) is a noncube, \(X^3-W\) is irreducible. The abscissa is
nonzero in this case because its linear coefficient
\(b^2(b+c)-a^3\) is positive. Transposition gives the same conclusion
for the other slope. Thus the rational eighth-cell constraints and
the algebraic side identifications can be satisfied at unbounded
height. Rationality of either last slope is precisely the missing
cube condition on this positive chart, where a rational completion
has two finite slopes by the existing Fermat argument. The unbounded
family therefore tests bounds on algebraic incidence and on all
five fully rational rectangles.
[Cleared coordinates](../lean/WholeSquarePerpendicularLabelOverlap.lean)

The periodic Pell family gives a separate check with common gap gcd
one. In its original layout \((a,a+9,l;c,c+3,m;h,k,*)\), the crossed
rectangles contain the five boundary roots and the largest marked
root \(m\). After primitive integral clearing, their contents are
coprime and multiply to a divisor of the scaled pivot. Consequently
their primitive height product is at least the largest marked root
\(Lm\), which is unbounded. Here the rectangles are taken in the
original layout, before sorting. The ninth equation in those
coordinates is \(w^3=h^3+l^3-a^3\), with the same rational scale on
all roots. Its solubility on that family remains open in this analysis.
[Pell family and primitivity](WholeSquareEightGapContent.md) · [Ninth value](WholeSquareGapUpperProduct.md)

## Transfer of small-point results

Putting the eight labels on the fixed Mordell model makes their
rational slope heights equal to three times the respective canonical
heights up to a fixed additive constant. A uniform height bound on
both pairs of an opposite cover would pass through the reconstruction.
Applying a small-point theorem to all four rectangles at once still
requires a reason that the selected labels are below its threshold.
For example, the sufficient comparison above would follow from a
sum of canonical heights at most \((2/45-\epsilon)\log Z+O(1)\)
on one opposite cover, uniformly in the grid.

- Dimitrov–Gao–Habegger Theorem 1.6 gives a lower height comparison
  on the nondegenerate locus. Proposition 7.1 bounds the number
  of points near a mark under its height hypotheses, including an
  exceptional locus. Yuan Theorem 1.1 also bounds a count and its
  threshold depends on the moving degree-one origin. A grid supplies
  three marked points on each of the perpendicular genus-ten fibers.
  Their overlap does not multiply the number of marks on either
  fiber. Passing to the product produces one eight-label tuple per
  grid, so a count of small points leaves the needed upper bound
  unanswered. [DGH](https://arxiv.org/html/2001.10276) · [Yuan](https://arxiv.org/html/2108.05625)
- The Rémond inequalities in Gao–Ge–Kühne Appendix A compare points
  with hypotheses on directions and relative norms. Reusing an edge
  identifies root ratios, with no established angle inequality for
  the corresponding differences. On the fixed Mordell model,
  distinct gap Kummer characters actually give orthogonal blocks
  for the canonical pairing. Over \(\mathbb Q(\zeta_3)\), choose a
  Galois element on the radical compositum with different exponents
  \(i,j\) on the two characters. Galois invariance and invariance under
  the CM automorphism \(\rho(X,Y)=(\zeta_3X,Y)\) give
  \(\langle P,Q\rangle=\langle P,\rho^{j-i}Q\rangle\). Using the inverse
  Galois element and \(1+\rho+\rho^2=0\) shows the pairing is zero.
  This uses the standard fixed-curve pairing and CM identities.
  It gives no upper estimate within a block. As a quadratic-form
  test, three marks in each orthogonal block can have arbitrarily
  large pairwise differences while satisfying the formal difference
  relations. The test makes no claim of realization by cube grids.
  [Rémond's inequalities](https://arxiv.org/html/2105.15085v4) · [Centered triangle calculation](../lean/WholeSquareLineDifferenceHeight.lean)
- The exceptional loci would need their own arithmetic bounds even
  if one applied a product-variety theorem. Equal or zero ordered
  gaps collapse the translated curve and are excluded by strict
  sorting. A fixed gap ratio is geometrically isotrivial. Repeated
  cube classes across orientations remain possible and give repeated
  twists. Point coincidences or collapsed label images have to be
  checked for each chosen map. On the positive distinct gap charts
  the existing nontorsion argument applies to labels within each
  gap. General small-point lower bounds or non-density outside a
  special locus of a fixed product would still lack the upper
  direction. The comparison here uses the explicit gap-to-Mordell
  isomorphism and fixed-model height comparison. It assumes no
  isogeny between different rational twists and no uniform arithmetic
  specialization of sections. [Previous height and exceptional-locus audit](WholeSquareLineDifference.md)

The missing global input is an upper comparison on at least one
opposite cover, with a uniform constant over all full primitive
grids. It must use the rational cubical closure of the last
rectangle or another property of full rational grids. The
opposite-cover inequalities and the fixed-fiber result do not provide
that uniform estimate. [Pinned kernel audit](../evidence/WholeSquarePerpendicularLabelOverlap.kernel.log)
