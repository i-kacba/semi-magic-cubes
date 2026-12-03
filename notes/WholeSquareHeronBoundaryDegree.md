# Uniform root degree for the low-genus Heron quotients

Let \(C\) be the normalization of an exact nine-mark matching curve
in an integer-slope torsion translate of an abelian surface in
\(E^9\), where \(E:y^2=x^3+16\). Assume it carries a normalized positive
distinct rational grid. For a common nontrivial CM subgroup \(H\) of
order \(h\) preserving the curve let \(B=C/H\), and let \(L\) be the
pullback of the root hyperplane bundle under the exact reconstruction
\(B\to X\). Write \(d_0=\deg L\) and \(R=2g(C)-2\).
For \(g(B)\le1\), the root degree has the following **numerical** range.
\[
 \begin{array}{c|ccc}
 h&2&3&6\\ \hline
 d_0\text{ at most}&39003&26812&13676 .
 \end{array}
\]
The bound is independent of the twist, integer coefficient matrix,
torsion translation and height threshold. It applies to shared and
multiple zero-root divisors. The sharper \(5,5,4\) bounds still use the
simple disjoint zero hypothesis. The numerical bound also gives a finite
computable family of translated surfaces that contains every exceptional
curve under these assumptions. [Earlier degree and genus bounds](WholeSquareHeronLowGenus.md)

## Boundary support and log orders

Work over algebraically closed constants of characteristic zero.
At a zero \(q\) of the Heron section \(D\) on \(B\), put
\(k=\operatorname{ord}_q D>0\), and let \(p_i\) be the local order of
the product of the four roots in rectangle \(i\). Use a regular root
frame, so the nine root orders are nonnegative and have minimum zero.
Let \(p_{\min},p_{\max}\) be the two extremes. If there is a rectangle
of four nonzero roots then \(p_{\min}=0\).

Otherwise any two original rows share at most one nonzero cell
column. A single shared column would make the Heron value of that pair
the square of its one nonzero cube-value product. Thus no rows share a
nonzero column. Each column has at most one nonzero entry, so the common
line sum is forced nonzero by any nonzero cell. Each row and column is
then occupied, and the support is a permutation. This uses all six
line balances even when the real signs at the boundary change. On this
support reindex the unit roots onto the diagonal. The three principal
rectangle orders sum to the sum of the six positive off-diagonal root
orders, and the other six rectangle orders sum to three times that
sum. Consequently
\[
             p_{\max}\ge3,\qquad 3p_{\min}\le2p_{\max}.
\]
Both assertions apply with arbitrary shared or nonreduced root divisors.

At any branch above \(q\) with inertia \(e=6/\gcd(6,k)\), the marked
abscissa has order \(e(p_i-k/3)\). When \(p_i<k/3\), the point is at
\(O\) and its elliptic log order is \(e(k/3-p_i)/2\). When \(p_i>k/3\),
the point is at a finite flex \((0,\pm4)\) and its log order is
\(e(p_i-k/3)\), since \(dx/dz=2y\ne0\) there. Equality gives a finite
nonzero abscissa. A log order \(\ell>0\) gives ramification \(\ell-1\)
for the corresponding nonconstant morphism \(C\to E\). Each of the
nine projections is nonconstant by the rational trace exclusion and
the nontrivial CM action. [Local orders and absence of constant marks](WholeSquareHeronLowGenus.md)

## Charging contacts to maps of the normalization

Use the nine mark maps and the 54 maps \(P_i+[\rho]P_j\), one for each
unordered pair of slots in a packet and each \(\rho\in\mu_3\), choosing
an order for the pair. Reversing the pair multiplies by a CM unit
and does not change its ramification. Each nonconstant map pays total
ramification \(R\) by Riemann–Hurwitz. Discard constant maps from the
ramification ledger. Write \(r_P\) and \(r_+\) for the sums of the two
kinds of ramification at a given branch.

- If every mark is a pole, one of the nine has log order at least
  \(ek/18\). If \(p_{\min}=0\) its actual order is \(ek/6\). Otherwise the
  permutation inequality and \(k/3>p_{\max}\) give the stated weaker
  bound. There are at most three such branches over the single ambient
  tuple \(O^9\). Thus each can be charged \(18(1+r_P)\) with total baseline
  at most 54.
- If some marks are poles and others finite, there is a one-pole line.
  The two other marks give one of the 54 maps with log order at least
  three, by the one-pole expansion, including at the opposite flexes.
  The corresponding form is independent of the pole form. In particular
  it is nonzero and the map is nonconstant on \(C\), since a constant
  projection of that form would put \(C\) in an elliptic translate.
  Thus \(r_+\ge2\). If \(p_{\min}=0\), a single pole already gives log order
  \(ek/6\). On permutation support, put \(u=(k/3-p_{\min})/2>0\) and
  \(v=p_{\max}-k/3\ge0\). The two extrema give \(k\le18u+6v\) from the
  permutation inequality. The log orders are \(eu\) and \(ev\), with the
  latter contribution zero if \(v=0\). The total charge in both supports
  is \(ek\le18r_P+12r_+\), using \(r_+\ge2\) to pay the two baseline terms.
- If no mark is a pole, the support is a permutation and
  \(p_{\min}\ge k/3\). From the same inequality the largest flex log
  \(\ell=e(p_{\max}-k/3)\) satisfies \(ek\le6\ell\). If \(\ell\ge2\),
  charge \(ek\le12r_P\). If \(\ell=1\), positivity and divisibility by six
  give \(ek=6\). Then \(ep_{\max}=3\) and \(p_{\max}\ge3\) give
  \(e=1,k=6,p_{\max}=3\). The six off-diagonal root orders are all one.
  For example two opposite nonprincipal rectangles use complementary
  triples of these six orders, each of sum at most three. The three
  principal marks consequently have finite nonzero abscissa, while the
  other six are simple flexes. If any of the nine marks ramifies there,
  \(ek=6\) is already charged. Call the residual case, with no such
  ramification, a critical contact.

The counts are on the normalization. There are \(h/e\) branches above a
quotient point and the left-hand charge on each is \(ek\). If \(n\) is
the number of critical branches upstairs, summing over the zeros of
\(D\in H^0(B,L^{12})\) gives
\[
            12h d_0\le54+(18\cdot9+12\cdot54)R+6n.
\]
In particular higher orders at shared zero cells are already paid,
with only the fixed order-six permutation pattern still to count.
[One-pole log order](WholeSquareHeronRankTwoMatching.md#dimension-and-the-polar-test)

## Counting the unramified permutation branches

Fix a permutation support, with the three nonflex marks on the
diagonal, and put \(s=4\). In each row and column the two flex signs
must be opposite. Otherwise its trace forces the third entry to be
the opposite flex, contradicting nonzero abscissa. Hence up to the
choice of orientation the six flex slots are cyclic with alternating
signs. Write \(L_+,L_-\) for the two flex log forms in a line. At a
critical branch they have nonzero leading readings on its tangent
\(v\), and their ordinate expansions give
\[
 (y-s)L_+(v)^3+(y+s)L_-(v)^3=0,\qquad
 y=s\frac{L_+(v)^3-L_-(v)^3}{L_+(v)^3+L_-(v)^3}.
\]
The denominator cannot vanish by \(s\ne0\) and nonzero log readings.
The two flex forms are independent in every row and column. If they
were proportional, both their ordinate functions would be analytic
in the cube of one common log, by order-three CM at each flex. The
packet determines the diagonal ordinate by rational completion. The
result is finite at the branch and still analytic in that cube. Since
its abscissa is nonzero, \(dy/dz=3x^2\ne0\) in its elliptic log, so the
diagonal mark would ramify, contrary to criticality. This argument also
rules out a denominator identically zero, which would force the two
flex coordinates to have zero abscissae on the entire curve. With the two
flex forms independent, the cubic above is the first nonzero term of
the local packet equation as a function on the ambient surface.
Thus at most three branches of \(C\) can pass through any of these
critical tuples. [Formal logarithm at the ramified ordinates](WholeSquareHeronFixedTwist.md#a-geometric-exclusion-of-elliptic-translates)

Compare the row and column formula for each of the three diagonal
ordinates. If any comparison is a nonidentity, its homogenized
binary polynomial of degree six allows at most six projective
initial tangent directions. For each direction the three ordinates
are specified and the three abscissae have at most 27 choices.
Therefore at most 162 distinct ambient critical tuples occur for
this choice of permutation and signs.

In the other case all three comparisons are identities. Name the
plus forms \(A,B',C'\) in positions \(01,12,20\), and the minus forms
\(D',E',F'\) in positions \(02,10,21\). Comparing the ratios and
cancelling the cubes over \(\mathbb Q\) gives
\[
                    AE'=B'F'=C'D'.
\]
Unique factorization of the common quadratic gives at most two
linear directions. The independence of each pair of adjacent flex
forms makes them exactly two and forces all three plus forms onto
one direction \(U\) and all three minus forms onto the other \(V\).
Write their coefficients as \(a,b,c\) and \(d,e,f\). The numbers
\(a,b,c\) are pairwise distinct, since equal plus forms at the same
flex would give equal marks throughout the translated surface, in
slots off both axes. The physical off-axis inequality excludes that.
With \(T=ae=bf=cd\ne0\), the three row ratios of coefficients are
\(ac/T,ab/T,bc/T\), hence pairwise distinct.
[Off-axis inequality](WholeSquareHeronPacketIncidence.md)

Let \(\kappa_i\) be their cubes and \(z=(U(v)/V(v))^3\). The diagonal
ordinates and abscissae now satisfy
\[
       y_i=s\frac{\kappa_i z-1}{\kappa_i z+1},\qquad
       x_i^3=-4s^2\frac{\kappa_i z}{(\kappa_i z+1)^2}.
\]
Take any two diagonal marks. They determine \(z\) by the first
ordinate. Their two cube classes have independent private simple
zeros at \(-1/\kappa_i\), using the equivalent representatives
\(z(\kappa_i z+1)\). The compositum is degree nine and has four branch
points \(0,\infty,-1/\kappa_1,-1/\kappa_2\), each of inertia three.
Thus the pair curve is geometrically integral of normalization genus
four. Its degree for the product plane-cubic polarization on \(E^2\)
is at most 18, since the relation between the two ordinates is a
Möbius correspondence of bidegree \((1,1)\).

All coordinates of a critical tuple are torsion. Indeed two independent
flex forms give torsion readings on the torsion-translated surface,
and their determinant isogeny forces both source coordinates torsion.
The two-mark curve is defined over \(\mathbb Q\), because the slopes
are integer linear forms and the split coefficients have rational
ratios. Its count of torsion pairs is at most 1422 by the argument below.
The third diagonal ordinate is already specified by \(z\) and adds at
most three abscissae. Thus at most 4266 ambient tuples occur for each
permutation and sign in the identity case. This also covers the bound
162 in the nonidentity case. The six permutations, two signs and at
most three branches per tuple give \(n\le36\cdot4266\).

## Explicit torsion count on every pair curve

Write \(A_2=E^2\), and let \(Z_\lambda\subset A_2\) be the diagonal pair
curve with slope ratio \(\lambda=\kappa_2/\kappa_1\in\mathbb Q^\times\setminus\{1\}\).
The Möbius correspondence of the two \(y\)-coordinates is the pullback
of a graph of type \((1,1)\) on \(\mathbb P^1\times\mathbb P^1\) via the
two degree-three maps \([X:Y:W]\mapsto[Y:W]\). It has no fibre components
because both maps are finite. Its generic fibre calculation above gives
one reduced component, with normalization of genus four. Hence the
pair curve has divisor class \(M=\operatorname{pr}_1^*\mathcal O_E(1)\otimes
\operatorname{pr}_2^*\mathcal O_E(1)\), where \(M^2=2\cdot3\cdot3=18\).
This description includes all boundary points of the pair curve.

Use the rational isomorphism \(x=4X,\ y=8Y+4\) from the good model
\(E_0:Y^2+Y=X^3\), of discriminant \(-27\). In characteristic two
it has two affine points over \(\mathbb F_2\) and the origin at infinity,
so the Frobenius polynomial is \(t^2+2\). Equivalently, the tangent
formula on the reduction gives \([2](X,Y)=(X^4,Y^4+1)\) and
\([-2](X,Y)=(X^4,Y^4)\). In particular Frobenius squared is \([-2]\), and
all (2\)-primary torsion reduces to the origin. Odd torsion injects
under reduction and is fixed by inertia. [Reduction, formal group and Frobenius, Silverman III–V](https://doi.org/10.1007/978-0-387-09494-6)

Here the full inertia action on \(E_0[2^j]\) also has a short proof.
Take the unramified quadratic extension of \(\mathbb Q_2\), which contains
\(\zeta_3\) and hence the automorphism \((X,Y)\mapsto(\zeta_3X,Y)\).
It cyclically permutes the three nonzero points of \(E_0[2]\), since
a fixed affine point has \(X=0\) while a 2-torsion affine point has
\(Y=-1/2\). Thus a point of exact order \(2^j\) and its \(\zeta_3\)-image
form a basis over \(\mathbb Z/2^j\), by reduction modulo two of this
free module. The CM endomorphism satisfies \(1+\zeta_3+\zeta_3^2=0\)
as an operator, also seen from the horizontal chord. Galois commutes
with it. The module is free of rank one over
\(\mathbb Z[\zeta_3]/2^j\), so the division field has Galois group a
subgroup of its unit group of size \(3\cdot4^{j-1}\).

In the formal parameter \(t=-X/Y\) at the origin the doubling series
has linear term \(2t\), quadratic and cubic coefficients divisible by
two, degree-four coefficient a unit and higher coefficients integral.
Indeed its reduction is inversion composed with fourth-power
Frobenius, whose first term is \(t^4\). Normalize the 2-adic valuation
by \(v(2)=1\). For a nonzero 2-torsion parameter the terms of orders
\(1+v(t)\) and \(4v(t)\) must tie, giving \(v(t)=1/3\). All the other
terms have strictly higher valuation than their minimum. For exact
order \(2^j\) with \(j>1\), the valuation of the doubled parameter
is at most \(1/3\) by induction. This forces \(v(t)<1/3\), because
every term would otherwise have valuation at least \(4/3\).
Then the degree-four term is uniquely minimal, giving
\(v(t)=1/(3\cdot4^{j-1})\). This denominator forces the ramification
index of the division field to be at least \(3\cdot4^{j-1}\). Equality
with the unit-group bound gives total ramification and full inertia
image. Only this one good prime is needed.

For a torsion point \(P\in Z_\lambda\), decompose \(P=P_2+P'\) into its
2-primary and odd parts. The action at a place over two preserves
\(Z_\lambda\) since it is defined over \(\mathbb Q\).

- If \(P_2\) has order \(2^j\) with \(j\ge2\), choose the inertia unit
  \(1+2^{j-1}\). It fixes \(P'\) and sends \(P\) to \(P+T\) with
  \(0\ne T\in A_2[2]\). For each of the 15 choices, the intersection
  \(Z_\lambda\cap(Z_\lambda-T)\) has at most 18 points. The curves are
  distinct. An invariant translate by \(T\) would induce a free
  involution on the genus-four normalization, giving the impossible
  Riemann–Hurwitz equation \(6=2(2g'-2)\).
- If \(2P_2=0\), lift the fourth-power Frobenius. Its image of \(P\)
  equals \([-2]P+T\), with \(T\in A_2[2]\) the image of \(P_2\).
  For each of the 16 choices, intersect \(Z_\lambda\) and
  \([-2]^{-1}(Z_\lambda-T)\). Their intersection number is
  \(M\cdot4M=72\). Containment would give a nonconstant selfmap of
  the normalization of degree four, by pullback of the polarization.
  Riemann–Hurwitz on a curve of genus four excludes this.

Thus the full torsion count is at most \(15\cdot18+16\cdot72=1422\).
Here the intersection numbers use numerical invariance under
translation and \([m]^*M\equiv m^2 M\) on the abelian surface.
[Abelian variety polarizations and multiplication](https://www.jmilne.org/math/CourseNotes/AV.pdf)

Substituting \(n\le36\cdot4266\) into the contact budget yields
\[
        12h d_0\le54+810R+216\cdot4266.
\]
The genus limits \(R\le18,54,78\) give the three numerical bounds above.

## A finite family of surfaces from the degree bound

A finite set of degrees alone would permit a positive-dimensional
family of curves. Here a separate argument bounds the possible
integer slope relations. The pole degree of a normalized abscissa
\(4P_i/\delta^2\) on \(C\) is at most \(4h d_0\), since on every branch
above \(q\) its pole order is at most \(e k_q/3\).
The degree of the associated elliptic projection is therefore at
most \(2h d_0\). The two-dimensional lattice generated by the nine
integer projections modulo constants carries the norm whose square
is the degree of the elliptic map. This follows by integrating the
pullback of the invariant area form. The norm is positive definite
on their span since the curve spans its abelian surface, and the
shortest nonzero vector has norm at least one. Its covolume is at
least \(\pi/4\) by the disjoint disk estimate. Cramer's rule with two
independent marked projections bounds a common positive determinant
and the two integer numerator coefficients in each relation by
\(8h d_0/\pi<218816\). The last inequality uses \(h d_0\le82056\)
from the numerical table. [Cramer's rule and lattice argument](WholeSquareHeronRankTwoMatching.md#a-finite-family-of-translated-surfaces)

On the connected surface subgroup these relations are equalities of
homomorphisms. Their joint kernel in \(E^9\) has dimension two, because
the two pivot projections have finite joint kernels on it and it
contains the surface. Its identity component is the given abelian
surface. Therefore only the finitely many integer relations with
these coefficient bounds are needed to construct the possible
subgroups. A nontrivial diagonal scalar stabilizing the curve also
stabilizes its surface translate, since it preserves the subgroup
and the two cosets meet. On the quotient by that subgroup its
translation class is killed by 2, 3 or 1 for the respective scalar
orders 2, 3 or 6. Every such class lifts to a point of \(E^9[6]\)
by divisibility in the connected subgroup. This gives a finite
computable list of translated surfaces with no large-twist exponent
in the bounds.

Each surface intersects the exact matching open in dimension at
most one. Its finitely many curve components can be obtained by
algebraic elimination and decomposition and tested for the common
scalar action, quotient genus and real chamber conditions. This
route gives a finite geometric test on the actual matching locus
without relying on finiteness of a Hilbert scheme. The test is
specified here and has not been run. A surviving curve still needs
rational descent and rational points on the recovered root image.
In particular the numerical degree bound does not decide the
arithmetic on genus-one quotients.

Lean checks the sparse support implication, extremal orders and
critical charge, the flex read and crossed cubic relations, the
split ratios and Kummer private-zero identities. It also checks the
change of model, the reduction point count and doubling ordinate, formal valuation
comparisons, the two Galois action arithmetic reductions, the
intersection and degree budgets and the torsion representative.
The facts about formal groups, inertia, geometric intersections,
normalization and the Hodge norm are used in writing.
[Lean](../lean/WholeSquareHeronBoundaryDegree.lean) · [Pinned audit](../evidence/WholeSquareHeronBoundaryDegree.kernel.log)
