# Heights from differences of three translated lines

Let \(0<H<K\) be the common cube gaps along the rows of a sorted additive
grid. Write \(P_i=(x_i,y_i,z_i)\) for its three marks on
\[
C_{H,K}:\quad y^3-x^3=H,\qquad z^3-x^3=K .
\]
Each mark realizes both gaps at once. The transpose gives the same
construction for columns. A primitive line means the integer triple
obtained by dividing the three roots of one line by their common gcd.
Its multiplicative projective height \(M\) is its largest root after
that division.

## Moduli and projective height

The projective closure is a smooth complete intersection of two cubics
for \(HK(K-H)\ne0\), hence has genus ten. Geometrically it is a
\((\mu_3)^3\)-cover of the start line with branch values
\(0,-H,-K,\infty\). After adjoining a cube root of \(H\), the common
scale is removed and the remaining moduli parameter is \(K/H\).
The family is nonisotrivial when this ratio varies. The automorphism
group of a fixed genus-ten curve is finite, so it has only finitely many
subgroups that could give this quotient, and each quotient has only
finitely many orderings of its four branch values. Their cross ratios
cannot contain a varying \(K/H\). At fixed ratio the twists are
geometrically isomorphic. Equal or zero gaps give repeated cube values
and are excluded in a sorted distinct grid. The three marked points
are additional data on the relative cube of the curve. Over the ratio
line they are points chosen in a fiber. Treating them as given
algebraic sections over that line would impose a new condition.
[Genus and gonality](three_rational_translates.md) · [Twist decomposition](three_point_twist.md)

Write \(H/K=m/n\) in lowest terms, \(0<m<n\). For a primitive line with
roots \(a,b,c\), let \(d=\gcd(b^3-a^3,c^3-a^3)\) and let \(T=a^3/d\).
Then \(T\) is reduced and
\[
 M^3=T_{\rm num}+nT_{\rm den},\qquad n\le M^3 .
\]
In particular a uniform estimate \(h(\mathrm{line})\le\eta\log n+C\)
directly closes the height budget only for \(\eta<1/3\).
A bounded primitive line in any position gives finiteness of the
primitive grids, using fixed-shape shift finiteness from Faltings.
The shift theorem enters as an external premise and the conclusion
does not by itself give an effective bound on the other lines.
[Exact height and finite reduction](../lean/WholeSquareLineDifferenceHeight.lean)

For a positive pair \(x<y\) with gap \(d=u^3\), the coordinates
\[
 X=\frac{12u}{y-x},\qquad Y=\frac{36(y+x)}{y-x}
\]
lie on the fixed Mordell curve \(Y^2=X^3-432\). The ordinate is a
fixed fractional-linear function of \(y/x\), and its pole divisor
is \(3(O)\). Consequently \(h([x:y])=3\widehat h(P)+O(1)\) on this
fixed model with \(\widehat h\sim h(X)/2\). The height constant is
independent of the gap. If \(a,b,c\) is primitive, its pair heights
\(b/\gcd(a,b)\) and \(c/\gcd(a,c)\) have product at least \(M=c\),
since the two gcds are coprime and their product divides \(a\).
This gives a direct height comparison when two *individual*
elliptic projections are bounded.
[Coordinate identity](../lean/WholeSquareLineDifference.lean) · [Pair-height product](../lean/WholeSquareLineDifferenceHeight.lean) · [Fixed-curve height comparison](https://doi.org/10.1090/S0025-5718-1990-1035944-5)

## Reconstructing from the two differences

Use \(E:Y^3-X^3=W^3\) with origin \([1:1:0]\), and write \(x=X/W\).
Project the three marks onto \(E\) twice, using the elliptic
quotients at \(H,K\) and scaling by their real cube roots. Call the
resulting points \(A_i,B_i\). Then
\[
 x(B_i)=(H/K)^{1/3} x(A_i)
\]
for all \(i\). Let \(D_i=A_i-A_0\) and \(L_i=B_i-B_0\) for \(i=1,2\).
They are four labels on the same fixed elliptic curve over a field
of degree at most nine.

The two rows of labels, and their differences within each row, are
nontorsion. On the original rational gap cubic, rational torsion
orders divide six by the good-prime argument. An order-three
abscissa \(X^3=1728d^2\) would make \(d=(12d/X)^3\), impossible by
Fermat for a positive pair. The other 3-division root \(X=0\) gives
a negative ordinate square. If a 2-torsion point \((\xi,0)\) exists,
addition of it sends the ordinate \(Y>0\) of a positive pair to
\(-3\xi^2Y/(X-\xi)^2<0\), outside the positive-pair chart.
Consequently no two distinct positive pairs differ by torsion.
This applies within each gap before the normalization to \(E\),
and nontorsion is preserved by that isomorphism and by isogenies.
[Good-prime torsion reduction](single_gap_limits.md) · [Division and addition identities](../lean/WholeSquareLineDifference.lean)

The zero and pole sets of \(x\) on \(E\) are disjoint triples of
collinear flex points in \(E[3]\). They are cosets of the same
order-three subgroup \(T\). Indeed their points sum to the origin
within each collinear triple, and two disjoint affine lines in
\(E[3]\cong\mathbb F_3^2\) are parallel. Translation by \(T\)
multiplies \(x\) by a cube root of unity, as it preserves its
divisor. On \(E'=E/T\), denote the zero and pole marks by \(a,b\).
The function \(u=x^3\) descends and has divisor \(3a-3b\).

For a label \(D\in E\) with image \(d\in E'\), the function
\(f_D(P)=x(P+D)/x(P)\) descends in \(P\). The label is retained on
\(E\), since changing its lift can change the scalar of the
function. If \(d\) is nontorsion, the divisor on \(E'\) is
\[
 [b]+[a-d]-[a]-[b-d].
\]
The two poles and the two zeros are distinct, so \(f_D\) has
degree two. Its fiber involution is \(Q\mapsto a+b-d-Q\), by the
degree-two divisor class on an elliptic curve. Two distinct images
\(d_1,d_2\) give different involutions. Thus the two functions
jointly separate points, and the image of
\(F_{\mathbf D}=(f_{D_1},f_{D_2})\) in \(\mathbb P^1\times\mathbb P^1\)
is an irreducible curve of bidegree \((2,2)\) with normalization \(E'\).
The same holds for \(F_{\mathbf L}\).
[Elliptic divisors and isogenies](https://www.jmilne.org/math/xnotes/EC.pdf) · [Separation identity](../lean/WholeSquareLineDifference.lean)

The projected anchors \(A'_0,B'_0\in E'\) have equal output pairs.
If the two image curves coincided, their normalizations would give
an automorphism \(\phi\) of \(E'\) taking \(A'_0\) to \(B'_0\) and
intertwining the two function pairs. The common zero \(b\) and common
pole \(a\) are unique, because the two label images in each pair are
distinct. Thus \(\phi\) fixes \(a,b\). It has finite order since it
fixes a point on an elliptic curve. The divisor of \(u\) is preserved,
so \(u\circ\phi=c u\) for a root of unity \(c\). At the anchors this
would give \(c=u(B'_0)/u(A'_0)=H/K\), which is strictly between zero
and one. Therefore the image curves are distinct. Their intersection
number is eight. Each intersection specifies at most one pair of
anchors on \(E'\). The anchors recover the three \(u(A'_i)=x_i^3/H\)
and \(K/H=u(A'_0)/u(B'_0)\), and these coordinates determine a
primitive grid. **For a fixed quartet of projected difference
labels on \(E\), there are at most eight positive primitive grids.**
The surface intersection and elliptic divisor arguments are external
algebraic geometry. Lean checks the fixed marks, impossible positive
root of unity, and arithmetic recovery. [Lean certificates](../lean/WholeSquareLineDifference.lean)

This also gives a height comparison in the direction needed to use
an upper bound on the differences. Over the label parameter space,
remove the finite-torsion degeneracies in the two pairs and restrict
to the open where the incidence fibers are zero-dimensional. The
projective anchor incidence is proper over that space and hence
finite there. On each component, normalize the projective closure of
its image in the function field of the incidence component. This is
a finite projective model. Pullback of ample height is ample along
this finite map, and the rational anchor-coordinate maps bound the
anchor heights by \(O(1)\) times the label height plus a constant
on the open. Equivalently, one can bound the anchors effectively
for a given label-height cap by Northcott on the fixed curve at
degree at most nine and exact finite intersections. This is an
effectivity argument, with no rational-point search performed.

For the Jacobian \(J\) of \(C_{H,K}\), the two elliptic norm maps
are adjoint to their pullbacks for the principal polarizations and
their norm-after-pullback is multiplication by three. Cauchy–Schwarz
gives
\(\widehat h_E(\pi_*\Delta)\le3\widehat h_J(\Delta)\).
Thus an absolute upper bound for
\(\widehat h_J([P_1-P_0])\) and \(\widehat h_J([P_2-P_0])\) on either
axis would give an effective height cutoff. A relative bound could
also suffice with a strict contraction coefficient after the two
height comparisons. A bound on just one difference provides only
one coordinate of the intersection.
[Abel–Jacobi and polarizations](https://www.jmilne.org/math/CourseNotes/AV.pdf)

## What the relative theorems supply

- Dimitrov–Gao–Habegger Theorem 1.6 gives **lower** Néron–Tate
  height in terms of base height on a nondegenerate open.
  Proposition 7.1 bounds the number of small differences from a
  mark at large moduli height, with a bounded exceptional set.
  Neither forces both required differences to be small when there
  are just three marks. Geometrically constant twist directions at
  fixed ratio do not give nonisotriviality in the raw gap scale.
  [Theorem 1.6 and Proposition 7.1](https://arxiv.org/html/2001.10276)
- Gao–Ge–Kühne Appendix A, Theorem A.1 and Proposition A.2 give
  the Rémond versions of Vojta and Mumford repulsion. They require
  close directions and, respectively, separated or comparable
  norms. The pair-difference fiber on the nonhyperelliptic
  genus-ten curve is isolated away from equality, by uniqueness
  of effective degree-two divisors in their class. Isolation
  provides no angular hypothesis. Three equal-height mutually
  orthogonal vectors satisfy the formal repulsion constraints
  with arbitrarily large pairwise differences. This is a
  quadratic-form test, with no claim that such vectors arise
  from cube grids. If one had centered upper bounds on all three
  inner products of the form
  \(\langle u,v\rangle\le\theta(\|u\|^2+\|v\|^2)+E\),
  then the sum \(S\) of the three side heights would satisfy
  \((1-4\theta)S\le6E\). The orthogonal model attains
  \(\theta=1/4\) after centering. Existing repulsion theorems use
  a chosen embedding and do not provide this three-center budget.
  [Appendix A](https://arxiv.org/html/2105.15085v4) · [Scalar budget in Lean](../lean/WholeSquareLineDifferenceHeight.lean)
- Yuan Theorem 1.1 is a uniform count, including for a moving
  degree-one origin \(\alpha\). Its small-point threshold has the
  additional term \(\widehat h((2g-2)\alpha-\omega_C)\), so a
  change of origin to one of the marked points introduces a
  height of that origin. Theorem 1.1 of Lin–Lu–Yap also has the
  lower-bound direction, for the canonical height of a
  generating subvariety with finite stabilizer. Neither gives
  an upper bound on two marked differences.
  [Yuan](https://arxiv.org/html/2108.05625) · [Lin–Lu–Yap](https://arxiv.org/html/2610.11905)
- Looper–Silverman–Wilms give explicit small-point counts for
  nonisotrivial curves over one-dimensional function fields.
  Their function-field points are sections after base change.
  An upper height for rational points in number-field fibers
  still requires a specialization input uniform in the chosen
  marks. [Function-field theorem](https://arxiv.org/abs/2101.11593)

At fixed ratio, twists of the curve have the same geometric moduli
and stable Faltings height. Single primitive lines already have
unbounded projective heights for each admissible fixed shape as the
twist varies. Thus the single-line comparison cannot by itself
replace a bound for the two differences. This control concerns one
mark. Fixed-ratio families with the common twist and extra marks
require the separate rational-incidence restrictions.
[Unbounded normalized bases](../lean/PrimitiveRowFibers.lean) · [Scope of fixed-ratio families](three_point_twist.md)

The remaining arithmetic input is an upper bound or a strict
contraction for the two nontorsion differences on one axis of every
primitive grid. Geometric intersection degeneracy, torsion
differences, and one fixed-ratio height comparison can all be
separated from this input. The relative theorems checked above leave
it open. An inequality of Vojta type strong enough to force the
contraction would be conjectural unless proved on this incidence
locus with its exceptional set controlled.
