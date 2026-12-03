# Rank-three Heron matching curves and scalar contacts

Let \(E:y^2=x^3+16\), \(K_0=\mathbb Q(\zeta_3)\), and let \(V^\circ\)
be the exact nine-mark normalized image on the physical chart. For
fixed \(\epsilon>0\), physical marked rank three and
\(|d|\ge Z^\epsilon\) give finitely many integer-slope torsion
threefolds. The full matching components through physical points are
points and curves. Every all-origin contact of a curve with nontrivial
scalar stabilizer is on the unit-root torus, with total immersion order
at most nine. Mixed CM-fixed branches with a perfect-matching footprint
are smooth and have an exact order formula. These restrictions give a
finiteness theorem on a Zariski-open set of directions and leave a
specified low-genus locus on the other directions.
[Exact normalized orbit](WholeSquareHeronAbelOrbit.md) · [Earlier rank-two action](WholeSquareHeronDirectionMatroid.md)

## Threefolds and the exclusion of surfaces

Use the height convention and bounds of the rank-two large-twist
argument. For sufficiently large \(L=\log Z\) depending on \(\epsilon\),
the largest marked height \(B\) is at most \(3L\) and every nonzero vector
in the rational marked lattice has squared norm at least
\(\mu>\epsilon L/72\). An open ball of radius \(\sqrt\mu/2\) injects
into its real three-dimensional flat torus, so the covolume \(v\) is
at least \(\pi\mu^{3/2}/6>\mu^{3/2}/2\). Choose three independent marks.
Cramer's rule and Hadamard bound the absolute pivot determinant and all
numerators \(a\) by \(B^{3/2}/v\), in particular
\(a^2<4(216/\epsilon)^3\). The three pivot division points after common
normalization give an integer-slope image of \(E^3\) and a torsion
translation of order dividing six times the pivot determinant. One can
also saturate the integer plane and take an integral complement with
offset in \(E[6]^6\). The rank over CM equals the marked rational rank
by conjugation before normalization. The argument works for either sign.
[Voutier–Yabuta, Theorem 1.2](https://arxiv.org/html/1305.6560v4) · [Nine-mark height comparison](WholeSquareHeronRankTwoMatching.md#a-finite-family-of-translated-surfaces)

The exclusion of \((\dim Y,\dim A)=(2,3)\) in the earlier Habegger note
is geometric and holds at every physical point, including rank three.
Here is the dependency. If a packet has slope rank one or two, start
with that packet, then add a packet that increases the combined rank.
Each such increase cuts every relevant translated fibre properly by
the exclusion of elliptic cosets in a packet. Two cuts give dimension
at most one. A zero packet would force three perpendicular packets of
rank at most two and positive rank at the physical point. The sole
remaining possibility for a surface is six packets of slope rank
three. All six projections are isogenies. Each conjugate component of
an isogeny pullback of the irreducible packet divisor has the same
numerical class. A surface common to the six pullbacks would therefore
make the six positive definite sums of three rank-one slope forms
proportional. In the inverse metric, each row and column is an
orthogonal basis, with a common normalization from the shared slots.
The \(3\times3\) orthogonal-basis array is a Latin square of three
directions. In these separate variables two packet product identities
have proportional log derivatives, with a common constant ratio by
dominance on each pair of variables. Their residues give ratio
\(\pm1\), and their branch values \(\{0,1,\infty\}\) fix their
multiplicative constants. The sign \(+1\) repeats an ordinate off both
axes, and \(-1\) gives opposite packet sums, both impossible. This
recovers the earlier exclusion without a dimension assumption on the
arithmetic rank. It applies to all translates through a physical point.
[Habegger's bounded height theorem](https://doi.org/10.1007/s00222-008-0170-6) · [Divisor-class and Latin-square proof](WholeSquareHeronHabegger.md#which-exceptional-dimensions-can-occur-at-rank-two)

A geometric matching curve \(C\) is smoothened by normalization.
Its genus is at least two by the absence of rational curves on an
abelian variety and the packet exclusion of elliptic cosets. If its
geometric common scalar stabilizer \(H\) is nontrivial, it spans the
whole abelian threefold up to translation. Otherwise the offset in the
quotient by its smaller connected span would be fixed by a nontrivial
CM scalar. That offset would be torsion since a nonzero CM
endomorphism is an isogeny there, contradicting full marked rank three
at the physical point. Thus every nonzero form in the three source
logarithms gives a nonconstant local log on the curve. All marks
vary since a constant mark with \(xy\ne0\) cannot be fixed by a
nontrivial CM scalar and rational physical marks have \(y\ne0\) by
Fermat. Every packet has slope rank at least two by the elliptic
translate exclusion. The saturated complement gives geometric offsets
in \(E[2]^6\), \(\{O,(0,\pm4)\}^6\), or zero for stabilizer orders two,
three, or six. This uses geometric invariance of the coset.
[Nonconstant projections](WholeSquareHeronLowGenus.md) · [Torsion offset audit](WholeSquareHeronDirectionAudit.md)

## Inertia and possible footprints

Write \(\Phi(P)=(y(P)+4)/(y(P)-4)\), so each packet has
\(\prod\Phi(P_i)=1\). Above a point on \(C/H\) of inertia \(e\),
equivariant uniformization makes each nonzero mark log at the fixed
tuple have order congruent to the same unit modulo \(e\).
Indeed the generator acts on the parameter by a primitive \(e\)-th
root and on each mark's translated invariant log by the same primitive
\(e\)-th scalar. Equivalently, on the full root quotient write
\(k=\operatorname{ord}D\), \(p_i=\operatorname{ord}P_i\) for the four-root
products in a regular frame, and \(e=6/\gcd(6,k)\). The abscissa order
is \(e(p_i-k/3)\). At a pole the log order is half the negative of that
order, and at a flex it is that order.

A branch fixed by inversion has only poles or finite ordinates zero.
A branch fixed by the order-three scalar has only poles or finite
flexes. A pole-free flex packet would have minority log order equal
to the sum of the two majority orders, by the Cayley valuations.
All three orders are the same nonzero residue modulo three, a
contradiction. Thus each line has a pole for either scalar. Exactly two
poles in one line are impossible by the original trace identity.
Consequently the footprints for either scalar are a perfect matching,
a full cross, or all nine poles. An order-six fixed branch can only
be over \(O^9\). The pole-free flex argument has no rank hypothesis.
[No two poles and the complete masks](WholeSquareHeronRankTwoMatching.md#dimension-and-the-polar-test)

## A transverse test at every mixed fixed point

In a perfect matching the six finite slots form a cycle, successive
slots sharing a row or column. In a cross the four finite corners
form a four-cycle. Each edge represents a one-pole line, with the
two finite slots at its ends. There are two alternating colors.

For inversion, rotate the finite 2-torsion points separately by
\(\mu_3\) to make all of them the same \(T\). The ordinate and
\(\Phi\) are unchanged by these rotations. Assign opposite signs
to the log forms in the two colors, after rotating, and call the
adjusted forms \(U_i\). Put \(f_T(z)=\log(-\Phi(T+z))\), with the
argument written in invariant log. It is odd since \(T=-T\), with
linear coefficient \(-24/x(T)\ne0\) and cubic coefficient \(24\).
On an edge \(ij\), orient from the first color to the second. Its
packet equation is
\[
           f_T(U_i)-f_T(U_j)=-f_O(L_{\rm pole}),\qquad
           f_O(z)=\log\Phi(O+z)=-8z^3+O(z^9).
\]
The difference \(S_{ij}=U_i-U_j\) is nonzero and has order exactly
three times the pole log order. All these differences kill the
initial tangent.

For the order-three scalar, the two flex signs alternate by the
one-pole equation. All finite logs have the same order \(b\) by
Cayley valuation and connectivity. Negate the log at the negative
flexes and rotate the six or four logs by \(\mu_3\) to align their
leading coefficients. Such alignment follows along the cycle
because the ratio of the two finite Cayley functions tends to one.
Write \(U_i\) for the resulting forms and \(f(z)=\Phi(F+z)\) where
\(F=(0,4)\). On an oriented edge,
\[
           f(U_i)/f(U_j)=1/\Phi(O+L_{\rm pole}),\qquad
           f(z)=\tfrac18 z^{-3}(1+4z^3+O(z^6)).
\]
Writing \(U_j=U_i-S_{ij}\), the pole term of the ratio minus one
has exact order \(\operatorname{ord}S_{ij}-b\), since the regular
part is higher. Hence \(\operatorname{ord}S_{ij}=b+3\operatorname{ord}
L_{\rm pole}\). These differences also kill the initial tangent.
The span \(J\) of the nonzero \(S_{ij}\) has rank one or two in either
case. The rotations and signs keep the forms in \(K_0\).
[Local Cayley series and divided differences](WholeSquareHeronDirectionMatroid.md)

In a perfect matching the two forms at **each pole are independent**.
Take the row and column through one pole. Their edges have the same
right side in the packet equation. If the two \(S\)'s were proportional,
the leading terms would make them equal as forms. In inversion this
uses the common linear coefficient of \(f_T\), and for flexes it
uses the common leading reading of \(U_i\) in the two ratios.
For inversion, the difference between the two remaining expressions
\(f_T(u)-f_T(u-S)\) and \(f_T(v)-f_T(v-S)\) is
\(S(u-v)(u+v-S)\) times a unit by oddness and its cubic coefficient.
Equality identifies the actual unordered pairs of ordinates, including
the sign choice on the second color. For flexes the difference of the
log ratios has pole-part order
\(\operatorname{ord}S+\operatorname{ord}(u-v)-2b\) if \(u\ne v\);
the regular part is divisible by \(S(u-v)\) and has larger order.
Equality again identifies the pairs. Independent rotations preserve
ordinates, so this conclusion holds with the original finite marks.
It contradicts unique perpendicular intersection in the physical
chamber. Thus each pair spans the rank-two space \(J\).

The rank-two case has a unique smooth branch at an inversion tuple.
Two edges with independent differences give two independent linear
initial equations in the three-dimensional log space. With flexes,
if \(J\) has rank two then \(b\) is the immersion order: the common
finite log of order \(b\) and two independent forms of orders higher
than \(b\) exhaust the three-dimensional space. In the tangent
blowup the limiting equations of two edge ratios are the equality of
the cubes of the finite readings. They have two independent
gradients in tangent coordinates at the chosen phases, since all
these readings are nonzero and the gradients are nonzero multiples
of the respective \(S\)'s. The two equations give a unique smooth
branch transverse to the exceptional divisor. Thus \(b=1\). The
finite forms span three, so take three independent ones as linear
coordinates and divide by the first. Each of the other two has
three possible relative phases. There are at most nine branches per
order-three ambient fixed tuple at rank two of \(J\). The assertion
about independent linear or blowup gradients applies to full matches
embedded in the intersections, including when other packets add
further equations. A curve germ through the point must coincide
with the smooth one-dimensional germ determined by those two
equations.

At a perfect matching, reindex the poles on the diagonal and let
\(\ell_i\) be their log orders. For inversion the finite product
orders are \(q=k/3\) and the diagonal deficits from \(q\) are
\(\ell_i\). For flexes the finite product orders are \(q+b/3\) and
the diagonal deficits from that value are \((2\ell_i+b)/3\).
For a matrix with common baseline \(a\) and diagonal deficits
\(s_i>0\), inverse rectangle summing gives diagonal root order
\((a-\sum_i s_i)/4\), and off-diagonal root orders larger by
\((s_i+s_j)/2\). Primitivity sets the diagonal order to zero.
Both transverse forms at the same pole have equal order and span
the whole \(J\), so their order is its minimum. This forces the
same pole order \(p\) at all three poles. If \(p>1\), the pole forms
would lie in \(J\), whose minimum order is \(3p\) or \(1+3p\), a
contradiction. Thus \(p=1\), giving permutation support with all
six zero roots simple and \(k=9\) for inertia two, \(k=8\) for
inertia three.

On a full cross of poles, suppose \(J\) has rank two. Its equations
make the tangent \(K_0\)-rational and its span is the entire tangent
annihilator. If all five poles were weak in this tangent, their two
three-pole lines would each have equal orders because they use at
most two independent forms. The common centre would then give one
pole order \(p\) on the cross, and all four edge differences would
have orders greater than \(p\), impossible since they span the whole
annihilator. So a three-pole line contains strong forms. On such a
line the leading cube sum and Eisenstein Fermat require exactly two
strong forms of order \(m\) and one weak form. The filtration
argument in the next section shows that the two weak levels are
\(b'>m,c=3b'-2m\), and that a wholly weak three-pole line is
impossible. No weak form can occur as an arm: the corresponding
edge difference would have order at least \(3b'>c\). Only the
centre is weak. All four edge differences have order \(3m\) for
inversion or \(4m\) for flexes, giving the weak centre that order.
The independent gradients above give \(m=1\). A full cross with
rank-two transverse forms consequently has
\(k=9\) for inversion or \(k=8\) for order three. For example, with
\(u=m/e\) the rectangle-product orders at inversion have centre
\(q-6u\), arms \(q-2u\), and corners \(q\). In the flex case they
are \(q-8u,q-2u,q+u\), respectively. Inverting gives min-root order
\(q/4-3u/2\) or \(q/4-2u\), attained at all four corners.
The root support is the four-cell checkerboard with five simple
zeros; the line balances determine its alternating cube values.

## All order patterns on a rank-one transverse cross

If \(J\) has rank one, the four edges have a common transverse
order and the four arms a common pole order \(p\). The centre
has order \(c\ge p\) by the full three-pole equations. In fact
\(p=m\), the immersion order. If \(c>p\), the full line forces
the three distinct orders \(p,c,d=3c-2p\), leaving no lower one.
If \(c=p>m\), the pole forms span the weak plane, which is
rational because it contains two independent integer forms from
a full line. The transverse line in it is defined over \(K_0\)
and higher than \(p\). Leading readings of pole forms therefore
lie in \(K_0\) up to common scaling, contradicting the full-line
sum by Eisenstein Fermat. In the equal-order flex case \(b>m\)
would make the weak plane span one finite form and \(J\), both
defined over \(K_0\), making the strong tangent \(K_0\)-rational.
This is also impossible by the full-line sum, so \(b=m\).

Write \(s\) for the common transverse order. For \(c=p\), the
three-pole cubic restricted to the plane \(S=0\) of the
transverse form is a nonzero binary cubic over \(K_0\). An
identically vanishing restriction would violate Eisenstein Fermat
at a generic \(K_0\)-direction on that plane, since all the pole
readings are strong on the branch. Its root on the branch is
nonrational over \(K_0\) for the same reason, and so is simple.
The one-pole and three-pole equations have independent leading
gradients on the tangent blowup, giving a smooth branch and
\(p=c=1\).

For \(c>p\), the transverse form has order \(s=c\) or \(d\).
In inversion \(s=3p\). If \(s=c\), then \(c=3p\); if \(s=d\),
then \((p,c,d)=(3r,5r,9r)\) for some positive integer \(r\).
For flexes \(s=b+3p\), with \(b\in\{p,c,d\}\). If \(s=c\) the
only possibility is \(b=p,\ c=4p\). If \(s=d\) and \(b=p\),
then \(c=2p\), contradicting the equal nonzero residues of \(p,c\)
modulo three. The remaining case is \(s=d,\ b=c\) with
\((p,c,d)=(2r,5r,11r)\). If \(s=c\), the gradient of a three-pole
cubic at the initial tangent is a nonzero multiple of the
phase-adjusted strong sum of order \(d\). It is independent of
the transverse form of order \(c\). Inversion, or the flex ratio
with \(b=p\), supplies the second initial equation in the
blowup. Thus this case is smooth with \(p=1\).

The higher-order alternatives have \(r=1\).
For inversion, restricting the three-pole cubic to the linear
transverse equation kills the two phase-adjusted strong cubes
and leaves the cube of the centre form. The local complete
intersection has multiplicity three, so \(p=3r\le3\).
For flexes choose coordinates \(x,y,z\) equal to an arm-pole
log, the centre log, and the transverse form. They have
orders \(2r,5r,11r\), respectively. Use the full line through
that arm and the one-pole line through the same arm. The strong
pair in the full line has phase-adjusted sum a nonzero multiple
of \(z\). The finite logs in the one-pole line are
nonzero multiples of \(y\) to leading order, with
phase-adjusted difference a nonzero multiple of \(z\).
For weights \((2,5,11)\) the respective leading equations are
\[
       y^3+A x^2 z=0,\qquad
       y^2(Bz+C x^3 y)=0,\qquad ABC\ne0.
\]
The second is obtained by clearing the flex Cayley denominators;
their regular correction has larger weighted order. Substitute
\(x=t^2,\ y=t^5Y,\ z=t^{11}W\). After extracting the weights
15 and 21, the leading system is
\(Y^3+AW=0,\ Y^2(BW+CY)=0\), with \(Y\ne0\).
Its Jacobian determinant in \(Y,W\) is \(2ACY^2\ne0\).
The analytic implicit function theorem makes \(Y,W\) analytic
functions of \(t\). On the original normalized branch take an
analytic square root \(t\) of \(x\), of order \(r\).
The coordinate germs all factor through this \(t\), and hence
the parametrization is primitive only if \(r=1\).

For all these cross cases use baseline \(a=q\) for inversion
and \(a=q+b/3\) for flexes, with \(q=k/3\).
Write \(D_c,D_p\) for the positive product-order deficits of
the centre and each arm from \(a\). They are \(c,p\) in
inversion and \((2c+b)/3,(2p+b)/3\) for flexes.
The four corner root orders are \((a-D_c)/4\), the four arm
orders exceed that by \((D_c-D_p)/2\), and the centre exceeds
it by \(D_p\). Primitivity gives \(a=D_c\) and
\(k=6c/e\). Thus the possibilities at a full cross are
\[
\begin{array}{c|c|c}
\text{root boundary} & k\ (e=2)& k\ (e=3)\\\hline
\text{one simple zero at the centre} &3&2\\
\text{checkerboard with five simple zeros} &9&8\\
\text{checkerboard with arm orders one and centre order three} &15&10
\end{array}
\]
The last row comes from the higher-order alternatives.
These are necessary patterns; existence of a physical
component for any entry is a separate question.

## All-origin branches in rank three

The following filtration argument also applies within either
three-pole line of a mixed cross. Choose local logs on the
three-dimensional source, and let \(m\) be their smallest order.
The nonzero linear forms have at most three distinct orders:
each distinct order gives a different step of the vector-space
filtration. If a three-pole line has two strong readings of order
\(m\) and a weak reading of order \(b>m\), the two strong leading
cubes are opposite. After a phase adjustment, their difference
has exact order \(c=3b-2m>b\). This follows by factoring the odd
\(f_O\) sum: the leading coefficient of its cofactor is the
nonzero cubic divided difference, of order \(2m\). A difference
identically zero would leave the weak term alone. These three
levels exhaust the filtration. The forms of orders \(b,c\) in the
packet are independent over \(K_0\) and annihilate the tangent,
which is therefore \(K_0\)-rational. Within the weak plane, the
top-order line is defined over \(K_0\). The leading readings at
order \(b\) of rational forms in this plane thus lie in \(K_0\)
after one common rescaling.

A wholly weak three-pole line now cannot occur. Three order-\(b\)
forms violate Eisenstein Fermat on their leading readings, and
two order-\(b\) forms with one of order \(c\) would require a
still higher level. A unique smallest order precludes cancellation
and three forms of order \(c\) violate packet rank. A three-pole
line with any strong reading therefore has precisely two strong
readings by Eisenstein Fermat and a weak order-\(b\) reading, since
a weak order-\(c\) reading would require a higher level. The case
where three pole forms span only two directions and have some
different orders is impossible directly, as the same comparison
would require three levels in their two-dimensional span.

At \(O^9\), if any mark is weak, connectivity gives a line with
both strong and weak slots, hence two strong and one weak. All
six lines now contain just one weak slot, so the weak slots form
a perfect matching. The six strong slots form a cycle. Align
their leading readings by phases and signs as before, using the
leading cube sum on each edge. On every edge the difference lies
in the same highest-order line of order \(c\). At each weak slot
the row and column equations give the same weak log on the right.
The difference forms on their edges must agree by the common
leading coefficient of the cubic divided difference. With that
common \(S\), the difference of the two expressions
\(f_O(u)-f_O(u-S)\) and \(f_O(v)-f_O(v-S)\) is
\(S(u-v)(u+v-S)\) times a unit. The equality forces identical
ordinate pairs, contrary to perpendicular incidence. This
excludes the weak case. Hence all nine pole logs have one order
\(m\) and the tangent is outside \(\mathbb P^2(K_0)\), by
Eisenstein Fermat.

In particular the initial equations at \(O^9\) are
\(Q_\ell=\sum_{i\in\ell}L_i^3=0\) in \(\mathbb P^2\).
Their admissible directions have total branch immersion order at
most nine:
- If some packet has rank three, its cubic is an invertible linear
  transform of the Fermat plane cubic, hence smooth and irreducible.
  If all six cubics are proportional, each packet has rank three
  and the Hessian determinant factors into its three slope forms.
  Thus all packets have the same three directions. Rationality
  and equality up to scale of the sums of cubes force a single
  common slope factor within each packet. The shared slots force
  the scales of all packets to agree. The whole translate is
  unshifted since it contains \(O^9\). Equal slopes in off-axis
  slots then give identical marks, contrary to incidence. Hence
  two initial cubics have no common factor. Their local analytic
  equations form a curve complete intersection of multiplicity
  nine, since the initial forms are a regular sequence. For
  instance a general plane slice gives intersection multiplicity
  \(3\cdot3\) from the coprime initial forms on that slice.
  This bounds the sum of immersion orders on every matching
  component.
- Otherwise all packets have rank two, and two have distinct
  rational slope planes since the nine forms span three.
  Each packet cubic is binary in its plane and all its admissible
  factors are simple. A repeated factor would be rational,
  which would force its two slope readings to have rational
  ratio, prohibited by Fermat with all three readings nonzero.
  Admissible factors from the two planes cannot be proportional:
  the plane intersection is rational and proportional factors
  would again force a rational ratio. Thus each admissible pair
  of factors gives a transverse projective direction, with one
  smooth branch after blowup. There are at most nine pairs.

A transverse admissible tangent, in either case, has a unique
smooth branch fixed by the entire \(\mu_6\), since the scalar
preserves the packets and that tangent. For every all-origin
branch without a transversality assumption, all product orders
\(p_i\) agree since all pole orders agree. The inverse rectangle
sum and the primitive root frame give common order zero. Thus
\(k=6m/e\), on the unit-root torus. Summed on the full normalized
root quotient \(C/H\) the all-origin \(k\)'s are at most
\(\lfloor54/|H|\rfloor\), since each fibre contains \(|H|/e\)
branches. If \(H=\mu_6\) and all ramification is at all-origin
points, their total \(k\) is zero or six, by
\(\deg\operatorname{div}(D)=12\deg L\equiv0\bmod6\). This differs
from the rank-two budget of three. If the sextic root quotient is
defined over \(K_0\) and \(H=\mu_6\), no all-origin contact is
\(K_0\)-rational: the normalized curve is the unique common
sextic component above its quotient and every branch in one
fibre has the same projective tangent by the scalar action, so
a \(K_0\)-rational contact would make that tangent \(K_0\)-rational.
[Root bundle and Kummer inertia](WholeSquareHeronLowGenus.md#the-full-root-divisor-budget-on-the-quotient)

## Uniform tests on directions and the remaining arithmetic

The fixed-branch counts are uniform in the direction. At mixed
inversion points there are at most three branches. The matching
and independent transverse cases have one. For a rank-one
transverse cross the full-pole cubic has a nonzero restriction
to the transverse plane in each of the cases above, giving total
immersion multiplicity at most three in the two cut equations.
For mixed order three there are at most nine branches. This
was shown for the matching. At a cross choose a one-pole edge.
Its finite slope forms must be independent, since proportional
forms with limiting ratio one would give an identically unit
ratio. There are three possible phase forms \(S\) from this
edge. On each plane \(S=0\) a full-line cubic has nonzero
restriction for any phase that actually occurs. Each smooth
direction is a simple root of that restriction, with a unique
branch by the blowup. In the higher-order case the restriction
is the cube of the centre form, leaving only one tangent for
that phase. The weighted equations then give at most two
choices of \(Y\) and one branch for each by the implicit
function theorem. Thus each phase gives at most three
branches. There are at most \(4^3\) ambient inversion points
and \(3^3\) order-three points, by the scalar kernel sizes on
an abelian threefold. Including the all-origin budget gives
\[
 \#\operatorname{Fix}_C(-1)\le198,\qquad
 \#\operatorname{Fix}_C(\zeta_3)\le243,\qquad
 \#\operatorname{Fix}_C(\zeta_6)\le9.
\]
If \(g(C/H)\le1\), Riemann–Hurwitz gives \(g(C)\le100,244,352\)
for \(|H|=2,3,6\), respectively.

There is a nonempty Zariski-open set of integer directions on
which no nontrivial scalar fixes a branch, uniformly in the
torsion offsets. For all-origin, take the resultant of the three
row cubics in three variables. It is nonzero as a polynomial of
the slope coefficients, by specializing the three rows to
copies of three distinct coordinate forms. For a perfect matching
take the three transverse forms from its disjoint row pairs.
For each phase choice they are independent on a nonempty open
set of direction matrices. For a cross use three of the four
edge forms giving a tree on its four finite corners. Its formal
coefficient vectors on these four slots are independent because
each tree has a free end slot. Hence their evaluations on three
source forms have a nonzero determinant polynomial. This works
for every phase choice in \(\mu_3\). Taking the product over this
fixed footprint and phase list, along with the resultant, gives
the stated test. It uses no slope enumeration. On this open the
quotient has genus at least two by Riemann–Hurwitz, and Faltings
gives qualitative finiteness of the rational root points in the
finite large-twist family. The same conclusion holds on any
direction whose actual component stabilizers are free, by the
common orbit inverse irrespective of the numerical tests.

More generally the geometric root quotient is \(C/H\) for the
full stabilizer, with a single common sextic fibre. A
nonrational image curve contributes only its finite intersection
with a distinct conjugate. For a rational image curve, Faltings
handles genus at least two. The remaining locus is a rational
root-image normalization of genus zero or one, on one of the
integer-slope directions failing the open test, with nontrivial
stabilizer and ramification. Its ramification is restricted as
above to the all-origin torus, permutations, and the full cross,
with exact mixed Heron order in \(\{3,9,15\}\) at inertia two
and \(\{2,8,10\}\) at inertia three.
There is no uniform elimination of this locus here. The
common-character differential on such a quotient has at least
three independent sections by full abelian span. If \(S\) is
the sum of the fractional parts \(\{5k_q/6\}\), its degree
\(2g(C/H)-2+S\) gives \(S\ge4\) for genus zero and \(S\ge3\)
for genus one. These necessary inequalities still permit the
new contact budgets. The critical-contact Gauss argument gives a finite
absolute catalogue of these directions without deciding their rational
occupation. [Absolute degree and slope bound](WholeSquareHeronRankThreeDegree.md) Bounding all degree-at-most-six points by
Frey requires sufficiently high gonality, which is not established
by the dimension cut. The CM torsion-anomalous theorems with
relative codimension one cannot supply the claimed point
finiteness on a curve spanning its torsion threefold, where
the relative codimension is two. No surface rational-point
hypothesis is needed in this reduction.
[Frey, bounded degree and gonality](https://link.springer.com/article/10.1007/BF02758637) · [Checcoli–Veneziano–Viada, Theorem 1.1](https://arxiv.org/abs/1605.04801) · [Common-character differential](WholeSquareHeronLowGenus.md#the-common-character-differential-on-the-quotient)

Lean checks the height-coefficient arithmetic, flex residue and
order implications, the divided difference, inverse root orders,
the weighted Jacobian, and the all-origin and genus budgets. The abelian and
analytical geometry, the resultant and branch multiplicity
arguments, and the use of Faltings are written proofs.
[Lean](../lean/WholeSquareHeronRankThree.lean) · [Pinned audit](../evidence/WholeSquareHeronRankThree.kernel.log)
