# The low-genus quotients of rank-two Heron matching curves

Let \(C\) be the smooth normalization of a curve in a translated
rank-two surface \(A+T\subset E^9\), where \(E:y^2=x^3+16\).
It satisfies all six packet equations and has the exact common-root
inverse on the affine nonzero-abscissa open. Let \(B=C/H\) for a
nontrivial diagonal CM subgroup \(H\le\mu_6\) of order \(h\) stabilizing
the curve. The results below apply to the geometric quotient and to
any such quotient used for common-twist Galois descent. Both signs of
the real chamber are allowed. [Matching locus and descent](WholeSquareHeronRankTwoMatching.md)

## Nonconstant projections and the genus bounds

Every rational physical ordinate is nonzero. Its vanishing would give
\(a^3+b^3=c^3\) for the three nonzero rational product roots of a
packet. Thus a constant finite coordinate on a curve carrying a rational
physical tuple cannot be fixed by a nonidentity CM scalar. An affine
point with \(xy\ne0\) has trivial stabilizer under \(\mu_6\).
Consequently in the residual case every projection is nonconstant.
For order three or six, this also holds geometrically on the whole
nonzero-abscissa open, because the order-three scalar fixes no finite
point with \(x\ne0\).

Independently, every individual physical rational mark is nontorsion
outside the two fixed sextic classes \([-27]\) and \([4]\). Rational
torsion is killed by six. A mark of order two has zero ordinate. For
order three its positive abscissa \(x=4ab\) and the division polynomial
force \((ab)^3=-d\). The curve equation gives \(t^2=3(ab)^3\) for its raw
reduced trace \(t=a^3+b^3-c^3\). Setting \(u=t/(3ab)\) gives
\(d=-27u^6\). For order six the curve has rational points of both orders
two and three. If the order-three point has nonzero abscissa, the two
division equations would make \(4\) a rational cube. Otherwise \(16d\)
is both a rational cube and a rational square and hence a sixth power.
This gives \(d\in[4]\). The two fixed classes are already bounded in the
large-twist regime \(|d|\ge Z^\epsilon\), in every marked rank.
[Rational torsion bound and division polynomial](WholeSquareHeronTransversalIsogeny.md)

The following fixed-point bounds count **branches on the normalization**.
Use local analytic logarithms on the translated surface. Each projection
has a nonzero integer linear logarithm \(L_i\) in the two local
coordinates. At an ambient point of a curve, let the immersion order of
a branch be the minimum order of its two logarithms. A nonzero analytic
function of multiplicity \(m_0\) vanishing on the curve bounds the sum of
these immersion orders over its branches by \(m_0\). Indeed the analytic
local ring of the surface is factorial, and the branch equations divide
the function. Multiplicities add under products. For a plane branch its
multiplicity equals the order of its intersection with a generic linear
slice, here the minimum logarithm order.

- At the **all-origin tuple** \(O^9\), clear the pole factors in one
  packet. In invariant parametric coordinates the ordinate begins
  \(-L_i^{-3}\), so the first homogeneous term of the cleared trace
  equation is \(L_1^3+L_2^3+L_3^3\). This cubic is nonzero: choose a
  rational direction off the three kernels and apply exponent-three
  Fermat. Thus the sum of the immersion orders over \(O^9\) is at most
  three. The same proof applies to a packet with three poles anywhere
  on the surface.
- At an **inversion-fixed** point, each coordinate is \(O\) or has
  ordinate zero. Every packet has a pole, since three finite zero
  ordinates violate its trace equation. Away from \(O^9\) the pole
  footprint therefore has a one-pole line. For that line, multiply by
  the cube of the log of its pole coordinate. The initial term is a
  unit times the linear term of \(y_2+y_3\) in the two finite entries.
  They have nonzero abscissa. If this linear form were zero, the
  finite germs would be exact negatives in ordinate after the
  appropriate cube-root CM phase. Indeed the log of their shifted CM
  sum would be identically zero. The trace would then force zero
  abscissae along the curve. This contradicts the open chart. Thus away
  from \(O^9\) there is at most one branch over each fixed point.
- At an **order-three-fixed** point, finite coordinates have
  \(x_i=0\) and \(y_i=\pm4\). In log \(L_i\) the ordinate has expansion
  \(y_i=y_i(0)+64L_i^3+O(L_i^6)\) by the invariant derivatives and CM
  symmetry. If a packet has one pole, the other two signs are opposite.
  Its cleared initial term is a nonzero multiple of
  \(L_2^3+L_3^3\). The other term has degree at least six. Identical
  cancellation of the cubic would give exact opposite finite germs
  after a phase and contradict nonzero abscissae, as above. If no
  packet has a pole, every line has a minority sign because the
  trace is \(-16\). Its cubic term is a nonzero multiple of the cube
  of that minority coordinate's nonzero log form. In all cases a
  packet equation of multiplicity three bounds the number of branches
  above the point by three.

Inversion, an order-three unit and a primitive order-six unit have at
most \(16,9,1\) ambient fixed points, respectively, from their scalar
kernel degrees on the abelian surface. The all-origin tuple is the
unique possible primitive order-six fixed point. Therefore
\[
 \#\operatorname{Fix}_C(-1)\le18,\qquad
 \#\operatorname{Fix}_C(\zeta_3)\le27,\qquad
 \#\operatorname{Fix}_C(\zeta_6)\le3.
\]
For inversion the bound is \(16\) if the translated surface omits the
origin. Riemann–Hurwitz now shows that if \(g(B)\le1\), then \(g(C)\le10,28,40\)
for \(h=2,3,6\), respectively. These bounds allow singular matching
curves. [Pole footprint and invariant derivatives](WholeSquareHeronRankTwoMatching.md) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

## The full root divisor budget on the quotient

The root ratios give a nonconstant morphism \(B\to X\), after extension
to the smooth proper curve. Let \(L\) be the pullback root line bundle,
\(d_0=\deg L>0\), and write the root sections as \(g_{ij}\) with no common
zero. At \(q\in B\) let \(k_q\) be the order of the Heron section \(D\) of
\(L^{12}\). Let \(p_{rc,q}\) be the order of the product \(P_{rc}\) of the
four retained corner roots, and \(p_q=\max_{rc}p_{rc,q}\). In a regular
local frame all these orders are nonnegative. Put \(e=6/\gcd(6,k_q)\) at
\(q\). This is the inertia order by \(\delta^6=D\), including for an
intermediate quotient. The normalized marks have
\[
 x_{rc}=4P_{rc}/\delta^2,\qquad
 \operatorname{ord}_{C}(x_{rc})=e(p_{rc,q}-k_q/3).
\]
When \(k_q>3p_q\), all \(h/e\) branches over \(q\) map to \(O^9\). The
smallest log order among the marks at each branch is
\(e(k_q-3p_q)/6\), since the elliptic abscissa has pole order two in
its log. The nine slope forms span the two cotangent directions, so
this minimum is the immersion order. Conversely the all-origin tuple
requires every mark to have a pole. Summing the local multiplicities
at that one ambient point proves the exact contact bound
\[
             \sum_{q\in B}(k_q-3p_q)_+\le \left\lfloor18/h\right\rfloor .
\]
In particular the total multiplicity of \(D\) on the nonzero-root torus
is at most \(9,6,3\) for \(h=2,3,6\). Since \(\sum_q k_q=12d_0\), at
least \(12d_0-\lfloor18/h\rfloor\) of its degree lies on zero-cell
contacts. A curve with \(D=0\) only in the nonzero-root torus is excluded,
regardless of \(g(B)\). In particular \(D\) cannot be reduced on such a
quotient. Any zero-cell contact with \(D=0\) has \(k_q\ge2\), since a
rectangle containing that cell has both \(P_{rc}\) and \(t_{rc}\) vanishing.

At a branch fixed by a primitive sixth root, the immersion order
\(m\le3\) is coprime to six. If \(\xi\) is its action on the tangent of
the normalized curve, then the scalar on the surface is \(\xi^m\).
The latter has order six, forcing \(m=1\). At an all-pole specialization,
\(t_{rc}^2=D+4P_{rc}^3\) gives \(2\operatorname{ord}_q(t_{rc})=3p_{rc,q}\),
so every \(p_{rc,q}\) is even. For inertia six this gives
\(k_q=3p_q+1\equiv1\pmod6\). There are at most three such geometric
contacts. This restriction on the divisor coefficient allows a rational
specialization to acquire arithmetic digit five by higher local
parameter contact.

There is an extra restriction at a **rational** full-inertia point if
the cover and quotient root curve descend to \(\mathbb Q\). The unique
branch above it is rational. Its leading slopes in the nine marks
are rational, up to common scaling, and each of the six lines has
cube sum zero. Each line has rank two by the absence of elliptic
translates, so it has a nonzero leading slope. Fermat then forces
exactly one zero in each line. Thus the rectangle orders \(p_{rc,q}\)
are maximal off a permutation and strictly smaller on it. Reindex by
omitted row and column and place the smaller entries on the diagonal.
If the maximum is \(M\) and the diagonal values are \(M-b_i\), then
inverting the rectangle sum matrix gives the root orders
\[
 a_{ii}=\frac{M-\sum b_j}{4},\qquad
 a_{ij}=\frac{M-\sum b_j}{4}+\frac{b_i+b_j}{2}\quad(i\ne j).
\]
Here the complementary summing matrix on each axis is \(J_3-I_3\),
with inverse \(J_3/2-I_3\). The minimum root order is zero, so the
nonzero support at the branch is a permutation matrix. In particular
such a rational branch cannot specialize to a signed checkerboard.
[Known rational Heron boundary](WholeSquareHeronBoundary.md#smaller-strata-and-all-rational-boundary-points)

If all root zero divisors are reduced and pairwise disjoint, the
zero-cell contacts with \(D=0\) have exactly one simple zero cell. A
rectangle containing that cell has \(\operatorname{ord}P_{rc}=1\) and
\(\operatorname{ord}t_{rc}\ge1\). The two terms in \(t_{rc}^2-4P_{rc}^3\)
have different orders, giving \(k_q=2\) or \(3\). Combine the above
nonzero-root budget with the fixed-branch counts for orders two and
three. At \(h=2,3,6\) this gives respectively
\(12d_0\le9+3\cdot18,\ 6+2\cdot27,\ 3+18+27\), hence
\(d_0\le5,5,4\). The reduced disjoint hypothesis follows for genus-one
families with cube-span dimension three and triple independence by the
existing Wronskian equality criterion. It is an additional condition
on other families. [Wronskian criterion](WholeSquareFunctionWronskian.md)

## The common-character differential on the quotient

The nine invariant elliptic differentials admit a reading on \(B\).
For the marked pair \((P,t)\), write
\[
 \omega=\frac{dx}{2y}=\frac{\delta}{6D}\,N,
 \qquad N=3t\,dP-2P\,dt.
\]
This follows by differentiating \(D=t^2-4P^3\). The derivative of the root
frame cancels because the weights of \(P,t\) are four and six. Hence
\(N\) is a global section of \(\Omega_B\otimes L^{10}\). In a branch of
inertia \(e\), the order of the pulled back differential is
\(e\operatorname{ord}_q(N)+e-1-5ek_q/6\). Holomorphy is equivalent to
\(\operatorname{ord}_q(N)\ge\lfloor5k_q/6\rfloor\). The full primitive
character line bundle for the invariant differentials on the quotient
is consequently
\[
 M_B=\Omega_B\otimes L^{10}\big(-\textstyle\sum_q\lfloor5k_q/6\rfloor q\big),
 \qquad
 \deg M_B=2g(B)-2+S,\quad S=\sum_q\{5k_q/6\}.
\]
On a rank-two matching curve the nine members span two independent
sections, from the cotangent directions of its abelian span. They
therefore give a nonconstant slope map \(B\to\mathbb P^1\) of degree at
most \(2g(B)-2+S\), after removing their common divisor. For \(g(B)=0\),
Riemann–Roch requires \(S\ge3\). For \(g(B)=1\), it requires \(S\ge2\).
For larger abelian span the same bundle must carry that many independent
sections. The calculation concerns the common CM character on the
whole quotient and applies without a bound on the height of a grid.

For \(h=2\), only the residue digit three contributes and \(S\le9\).
For \(h=3\), there are at most 27 branches on the quotient of inertia
three, each contributing at most \(2/3\), so \(S\le18\). For \(h=6\),
let \(b_2,b_3,b_6\) count quotient points with the three stated inertia
orders. Then \(3b_2+b_6\le18\), \(2b_3+b_6\le27\) and \(b_6\le3\), since
these count the respective fixed branches upstairs. Thus
\(6S\le3b_2+4b_3+5b_6\le78\) and \(S\le13\).

## Scope and controls

One packet alone has genuine low-genus quotients of rank two. For a
rational quotient take the product roots \((p,1,1)\). Its discriminant is
\(p^3(p^3-4)\), and the cover \(\delta^6=p^3(p^3-4)\) has genus four
with inertia two at zero and six at each root of four. The normalized
packet recovers \(p\) from abscissa ratios and \(\delta\) from weights two
and three. It has two variable marks because two entries coincide. Its
abelian span is two by the one-packet coset exclusion. Positive \(p\)
allows either sign. This is a one-packet family and supplies no matching
nine-mark curve.

For an elliptic quotient of a packet, fix the third mark at a nonzero
2-torsion point. Writing \(u=y_1\), the other two abscissae satisfy
\(x_1^3=u^2-16\) and \(x_2^3=-16(u^2-16)/u^2\), with \(y_2=-16/u\).
The two Kummer classes are independent, and the degree-nine cover
of the \(u\)-line is branched at \(0,\infty,4,-4\), each of inertia three.
It has genus four. Inversion fixes the abscissae, and on the quotient
\(U=1/x_1,V=1/x_2\) satisfy \(U^3+V^3=-1/16\). This is a genus-one
quotient of geometric rank two. Positive product roots satisfying
\(a^3+b^3=c^3\) realize its zero-ordinate branch over real number
fields on the negative sign. Fermat excludes this application over
\(\mathbb Q\). Neither control uses a full grid or a witness search.

A rational point on a quotient over a number field only gives recovered
ratios over that field by the common-root inverse. For a fixed
geometric image curve in \(X\), genuine rational points away from the
finitely many intersections with its distinct conjugates require the
image curve to descend to \(\mathbb Q\). A smooth rational point in the
chamber on a split rational normalization would give infinitely many
by real openness. On a genus-one normalization, a rational chamber
point and positive rational rank also give infinitely many in its
component by the density of multiples in the real identity circle.
Conversely the arithmetic of a fixed genus-one model may give rank
zero. These conclusions concern the root curve itself and retain the
common action and label data. A number-field point or a rational
point on an arbitrary quotient of a nonmatching packet supplies no
such descent.

The unresolved case is an exact matching curve within the genus and
contact budgets above, whose quotient of genus zero or one descends
to a root curve with rational physical points. All six gap ratios
must vary by the existing fixed-ratio exclusion. The budgets do not
exclude all such curves, and no full low-genus example is certified.
In higher rank the torsion exclusion and differential bundle still
apply to matching curves. The uniform branch multiplicity three uses
the plane local ring of a rank-two surface. [Fixed-ratio exclusion](constant_gap_ratios.md)

Lean checks the local jets, Fermat and torsion-class identities,
differential formula and order rounding, the contact digit and degree
budgets, the rectangular order inverse and the numerical genus cutoffs. The analytic passage to
curve branches, the genus and degree applications, and the descent
are written proofs. [Lean](../lean/WholeSquareHeronLowGenus.lean) · [Pinned audit](../evidence/WholeSquareHeronLowGenus.kernel.log)
