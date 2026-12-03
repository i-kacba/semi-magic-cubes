# Absolute slope bounds for rank-three Heron curves of low quotient genus

Let \(C\) be the smooth normalization of a full matching curve through
a physical marked-rank-three point in an integer-slope torsion
threefold in \(E^9\), where \(E:y^2=x^3+16\). Write \(H\) for its full
diagonal CM stabilizer, \(h=|H|\), and \(B=C/H\) for the normalized root
image. If \(g(B)\le1\), the primitive integer Plücker coordinates of the
threefold direction have absolute value **less than \(42000000\)**,
independent of \(\epsilon\), the twist and the height. The root
hyperplane degree \(d_0\) on \(B\) satisfies
\[
  \begin{array}{c|rrr}
     h&2&3&6\\\hline
     d_0\text{ at most}&8466&13852&10004 .
  \end{array}
\]
This gives a finite geometric catalogue covering all actual low-genus
matching directions. Its rational chamber occupation is the
remaining issue in the large-twist finiteness argument.
[Rank-three dimension and inertia](WholeSquareHeronRankThree.md) · [Exact common-orbit inverse](WholeSquareHeronAbelOrbit.md)

## Local contributions to the global divisor

The matching locus through the physical open has dimension at most one
on each threefold. Also \(g(C)\ge2\) by the absence of elliptic cosets
in a packet. Thus \(h\) is \(2,3\) or \(6\) in the low-genus case.
Then \(C\) spans its threefold up to translation, since any smaller
span would leave a scalar-fixed torsion offset and contradict marked
rank three. Put \(R=2g(C)-2\). The rank-three fixed-branch counts for
orders \(2,3,6\) are at most \(198,243,9\), respectively.
Riemann–Hurwitz with \(g(B)\le1\) gives \(R\le198,486,702\) for
\(h=2,3,6\). The exact mixed inertia orders \(3,9,15\) and \(2,8,10\)
fit this budget. The remaining contacts to count are unramified on \(C\to B\).
[Exact mixed contacts and fixed-branch bounds](WholeSquareHeronRankThree.md#uniform-tests-on-directions-and-the-remaining-arithmetic)

Write \(\mathcal L\) for the projective root bundle on \(B\). For a zero
of the Heron section \(D\) of \(\mathcal L^{12}\), put \(k=\operatorname{ord}D\),
and let \(p_i\) be the orders of the four-root products, with extrema
\(p_{\min},p_{\max}\). The root orders are nonnegative in a regular
frame, with minimum zero. If there is a rectangle of nonzero roots,
\(p_{\min}=0\). Otherwise the \(D=0\) support is a permutation, with
\(p_{\max}\ge3\) and \(3p_{\min}\le2p_{\max}\). A branch over the zero
has inertia \(e=6/\gcd(6,k)\) and abscissa order \(e(p_i-k/3)\).
Sum weight \(ek\) on each branch. The total is \(12h d_0\).

The rank-two contact charge uses only the support and the log
comparisons when there is a pole. It applies as follows in rank three.
Use the nine mark maps and the 54 maps \(P_i+[\rho]P_j\) with \(i,j\)
in the same packet and \(\rho\in\mu_3\). A nonconstant map to \(E\)
pays total ramification \(R\). At a given branch write \(r_P,r_+\) for
the sums of their ramification there, omitting constant maps.
[Support, local orders and the earlier charge](WholeSquareHeronBoundaryDegree.md#boundary-support-and-log-orders)

- If all marks are poles, all nine orders agree in rank three, and
  the sum of their common immersion orders over \(O^9\) is at most
  nine. The total weight of these branches is at most \(54\).
- A mixed pole footprint contains a one-pole line. Its finite pair
  gives a phase-adjusted sum with log order at least three. In the
  nonflex case the finite ordinate sum is a unit times the
  phase-adjusted log sum. In the opposite-flex case its three phase
  factors give one with order at least the pole order in the ordinate
  plus the smaller finite log order. The sum map is nonconstant:
  an identically cancelling pair of ordinates and the trace equation
  would give zero abscissae along \(C\). In particular \(r_+\ge2\).
  Put \(u=(k/3-p_{\min})/2>0\), \(v=p_{\max}-k/3\ge0\). If
  \(p_{\min}=0\), then \(k=6u\). Otherwise the permutation inequality
  gives \(k\le18u+6v\). The mark ramification pays \(eu-1\) and,
  when \(v>0\), \(ev-1\) at the two extrema. Thus in either case
  \(ek\le18r_P+12r_+\).
- With no poles, the support is a permutation and
  \(ek\le6\ell\) for the maximum flex-log order
  \(\ell=e(p_{\max}-k/3)>0\). If \(\ell\ge2\), the charge is
  \(ek\le12r_P\). If \(\ell=1\), then \(ek=6\) by its positive
  divisibility by six. Now \(ep_{\max}=3\) forces \(e=1,k=6\).
  Every off-permutation root order is one. Indeed the adjacent
  nonprincipal rectangles include triples of those positive
  orders and have order at most three. Three principal marks are
  finite nonflexes and six off-diagonal marks are simple flexes
  after reindexing. A ramifying mark pays this contact. Call the
  remaining contact **critical**, so every mark map is unramified.

Consequently, if \(n\) denotes the number of critical branches on
\(C\), then
\[
                 12h d_0\le54+810R+6n.
\]
There are \(h\) branches over each critical point of \(B\), because
they are unramified in the quotient and the pattern is invariant
under the scalar action, with possible reversal of the flex signs.

## The Gauss map and the crossed packet test

The three-dimensional space of invariant differentials on the ambient
threefold restricts injectively to \(C\) by its abelian span. They all
have the same CM character. On \(B\), divide out that character and the
common zero divisor to obtain a morphism
\(\gamma:B\to\mathbb P^2\) with nondegenerate image. Set
\(d_G=\deg\gamma^*\mathcal O(1)\). The common-character line bundle
has degree
\[
                 2g(B)-2+S,\qquad
                 S=\sum_{q\in B}\{5k_q/6\},
\]
so \(d_G\le S\). Nondegeneracy follows from independence of the three
differentials, since a linear relation on the image would be a relation
on the sections. The fixed-branch bounds give \(S\le99,162,117\) for
\(h=2,3,6\). For the sextic case write \(b_e\) for the number of
points of inertia \(e\). Then \(3b_2+b_6\le198\),
\(2b_3+b_6\le243\), and \(b_6\le9\), giving
\(6S\le3b_2+4b_3+5b_6\le702\).
[Common-character line bundle](WholeSquareHeronLowGenus.md#the-common-character-differential-on-the-quotient)

Fix one of the six possible permutations of the nonflex marks and
reindex it onto the diagonal. Denote the six off-diagonal slope forms
in positions \(01,12,20,02,10,21\) by \(A,B',C',D',E',F'\),
respectively. The first three slots are one alternating color on the
six-cycle and the other three are the second color. Their flex signs
must alternate: each packet with two flexes and a nonflex has opposite
flex signs by its trace equation. Either global orientation is possible.

Near a critical point upstairs, let \(t\) be a uniformizer, and
\(z(t)=v_0t+v_1t^2/2+v_2t^3/3+O(t^4)\) the vector of the three
translated invariant logs. The tangent Gauss map is
\([z'(t)]=[v_0+v_1t+v_2t^2+O(t^3)]\). All six finite flex forms
are nonzero on \(v_0\), since their maps are unramified. Put
\(w(t)=z(t)/t\), the secant reading. In invariant log the two
Cayley functions at the flexes are
\[
  \Phi(F+u)=\tfrac18 u^{-3}(1+4u^3+O(u^6)),\qquad
  \Phi(-F+u)=-8u^3(1+4u^3+O(u^6)),\qquad F=(0,4).
\]
The second follows from \(\Phi(-P)=1/\Phi(P)\).
At a shared diagonal mark the row and column products of the two
flex Cayley factors agree. The displayed series therefore give
\[
 \begin{split}
 ((AE')^3-(B'F')^3)(w(t))&=O(t^3),\\
 ((AE')^3-(C'D')^3)(w(t))&=O(t^3).
 \end{split}
\]
The transpose products \(AE',B'F',C'D'\) are the same in either sign
orientation. At a critical point all products are
nonzero on \(v_0\). Thus in each difference of cubes the two
phase factors that do not vanish on \(v_0\) are units. In
particular, the chosen phase quadrics
\[
       AE'-\zeta B'F',\qquad AE'-\zeta' C'D'
\]
vanish on \(w(t)\) to order at least three. These comparisons
use both the row and the column through the diagonal slots.
[Cayley expansion](WholeSquareHeronDirectionMatroid.md#the-pole-free-flex-pattern)

## Three cases bound the critical contacts

If a displayed sextic is nonzero on the image of \(\gamma\), it cuts
a divisor of degree \(6d_G\) on \(B\). This counts all critical
points of this permutation at once. Otherwise both sextics vanish on
the irreducible image. In each, exactly one phase quadric vanishes
there identically, since each product of two linear forms restricts
to a nonzero section on the nondegenerate image. These
are also the phases selected by the local expansions at every
critical point.

If at least one of the two phase quadrics is a nonzero polynomial
\(Q\), the image is a smooth conic. The reason is that an
irreducible nondegenerate plane curve contained in a quadric must
have degree two and be geometrically irreducible. Let
\(\langle\cdot,\cdot\rangle_Q\) be the polarization of \(Q\).
The \(t^2\) coefficient of \(Q(z'(t))=0\) is
\[
                  Q(v_1)+2\langle v_0,v_2\rangle_Q=0.
\]
The same coefficient of \(Q(z(t)/t)=O(t^3)\) is
\[
                  Q(v_1)/4+2\langle v_0,v_2\rangle_Q/3=0.
\]
Thus \(Q(v_1)=0\). Also
\(\langle v_0,v_1\rangle_Q=0\) from the tangent equation in order
one. The tangent line at a smooth conic point meets the conic
there with multiplicity two, so \(v_1\) is radial. Therefore every
critical point in this case ramifies in the morphism from \(B\)
to the smooth conic. That morphism has degree \(d_G/2\), and
Riemann–Hurwitz bounds the number of these points by
\(2g(B)-2+d_G\le d_G\). The calculation can use \(t\) upstairs
since the quotient is unramified at a critical point.

It remains possible that both phase quadrics are polynomial
identities. The slope forms have rational coefficients, so
the phases in such identities are both one. Unique factorization
in \(AE'=B'F'=C'D'\) then gives at most two slope directions.
Adjacent flex forms are independent at a critical branch. If a
finite pair were proportional as linear forms, its log
parameters would be multiples of the same log and its Cayley
product would be a regular unit in the cube of that log.
The diagonal mark would then have ordinate variation of order
at least three. Its abscissa is nonzero, so its elliptic log
would ramify, a contradiction. Connectivity of the six-cycle
therefore puts one alternating color on direction \(U\) and
the other on direction \(V\). In particular write
\(A=aU,\ C'=cU,\ E'=e_1V,\ D'=d_1V\). The constants satisfy
\(a\ne c,\ e_1\ne d_1\): equal slopes based at the same flex
would give equal ordinates in off-axis slots along the whole
curve, forbidden at a physical point.

At the shared diagonal slot \(00\), the exact row/column
identity is \(W_A/W_{C'}=W_{E'}/W_{D'}\), with \(W_i=\Phi(P_i)\).
Both same-sign ratios have equal nonzero leading constants.
The first regular correction of order three, with coefficient
\(4\) for either sign of flex, gives
\[
       (a^3-c^3)U(v_0)^3=(e_1^3-d_1^3)V(v_0)^3.
\]
Both coefficients are nonzero. The homogeneous cubic is a union
of at most three lines, and the Gauss image is nondegenerate.
Their pullback has degree at most \(3d_G\). This bounds both
sign orientations together even in the polynomial-identity
case. The argument needs no torsion count in the ambient
threefold. [Physical off-axis injectivity](WholeSquareHeronPacketIncidence.md)

The three cases bound the number of critical points of \(B\)
by \(6d_G\) for each permutation. Therefore \(n\le36h d_G\) and
\[
              12h d_0\le54+810R+216h d_G .
\]
Substitution of the fixed-branch and Gauss bounds gives the
stated degree table and \(h d_0\le60024\).

## From root degree to actual integer directions

Each abscissa is the projective pair \([4P_i:\delta^2]\) on \(C\),
formed by sections of the fourth power of the pulled-back
root bundle. Its degree is at most \(4h d_0\), so the elliptic
mark map has degree at most \(2h d_0\le120048\). Take the saturated
integer basis of the threefold direction and its integral complement.
The nine mark projections generate the entire rank-three dual
lattice. On this lattice the degree of the map restricted to \(C\)
is the square of a Euclidean norm, from the integral of the pullback
invariant area form on \(E\). It is positive definite by the abelian
span of \(C\). Every nonzero integral projection has degree at least
two because \(g(C)\ge2\). The disjoint-ball argument gives covolume
at least \(\pi\sqrt2/3>1\).
Hadamard applied to three marked rows bounds each absolute
integer determinant by \(120048^{3/2}<42000000\). These
determinants are precisely the primitive rank-three Plücker
coordinates of the saturated direction.

An explicit finite specification takes the nonzero primitive
decomposable 84-tuples in that box, up to simultaneous sign.
The connected subgroup is the one determined by its saturated
rational plane. Its complementary offset may be taken in
\(E[6]^6\). For a stabilized component the offset is in the
kernel of the stabilizing scalar minus one. The geometric scalar
action admits nonzero order-two offsets.
Each translate yields finitely many relevant curve components by
the dimension cut. This proves an absolute bound on the actual
low-genus directions even outside the large-twist range.
[Integer splitting and geometric offsets](WholeSquareHeronDirectionAudit.md#counterexample-to-the-arithmetic-offset-deduction)

The Zariski complement of the earlier slope-only open test can
itself have positive-dimensional families of formal slope data.
Choose independent diagonal forms \(X,X+Y,X+Z\) and take the
other six forms with alternating \(X\) coefficients
\(1,-1\), and vary their \(Y,Z\) coefficients. The perfect-matching
transverse forms of phase one kill \([1:0:0]\), for all such
coefficients. The fixed diagonal basis makes these genuinely
different direction data. The degree bound applies to the actual
matching components with low-genus quotients, while that formal
failure imposes only the initial contact condition. Directions
carrying only high-genus curves or isolated points need not be
in the absolute box.

For fixed \(\epsilon>0\), the height-derived finite family handles
all isolated points and all high-genus root curves by Faltings
and Galois descent. The remaining arithmetic for that finiteness
statement is to bound the rational physical points satisfying
\(|d|\ge Z^\epsilon\) on the finitely many surviving
\(\mathbb Q\)-defined low-genus root quotients. A sufficient
geometric exclusion would rule out a smooth rational chamber
point on any rational normalization, and rule out the conjunction
of such a chamber point and positive rational Mordell–Weil rank
on any elliptic normalization. A genus bound upstairs or a
finite slope catalogue leaves both assertions open. The subpower-twist range
still also needs control of isolated and high-genus components
as the direction varies.
[Rank-three large-twist family and arithmetic scope](WholeSquareHeronRankThree.md)

Lean checks the conic secant jet and radial implication, the two
flex coefficient and split-cubic calculations, and the numerical
Gauss, divisor and Plücker bounds. The analytic jet comparisons,
algebraic geometry of the Gauss map, and curve and degree lattice
transfers are written proofs.
[Lean](../lean/WholeSquareHeronRankThreeDegree.lean) · [Pinned audit](../evidence/WholeSquareHeronRankThreeDegree.kernel.log)
