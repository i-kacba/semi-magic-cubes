# Effective bounds for a fixed rational row fibre

Fix two ratios \(1<b<c\) in the marked first row. Clearing the
denominators of \(1,b,c\) and taking the primitive representative
gives \(a_0<a_1<a_2\) in \(\mathbb Z_{>0}\). Write
\[
 H=a_1^3-a_0^3,\qquad K=a_2^3-a_0^3,\qquad T_0=a_0^3.
\]
A positive translated row above the mark is a rational point of
\[
 C_{H,K}:\quad Y^3-X^3=HW^3,\qquad Z_{\rm row}^3-X^3=KW^3 ,
 \qquad T=(X/W)^3>T_0 .
\]
The projective curve is the smooth complete intersection of two
cubics in \(\mathbb P^3\), of genus ten. The affine genus-two
projection used by the fixed-row finiteness proof is
\[
 u=xy/z,\qquad v=2T+H-u^3,\qquad
 v^2=u^6+(4K-2H)u^3+H^2 ,
\]
where \(x,y,z\) are the rational roots of the row. Its inverse
start formula is \(T=(v-H+u^3)/2\); lifting a sextic point still
requires the three cubes \(T,T+H,T+K\).
[Exact sextic and smoothness transfer](../lean/WholeSquareShiftFinitenessBridge.lean) · [Full curve and its quotients](WholeSquareGenusTenDemjanenko.md)

## Two translated rows give an exact product

Choose any two points on this positive part of \(C_{H,K}\) with
different starts. Every root in the two rows is then supplied,
including the ninth one. Subtraction gives the same row difference
at each of the three positions. Cells in distinct rows are also
distinct. If two rows shared a cube value, their common offsets
would give a nonconstant positive rational three-term cubic
progression. After ordering and clearing the denominators, the
two rows and the mark give a sorted primitive grid. Thus the
coupled part at fixed \(b,c\) is the square of the positive
start set above \(T_0\) with the diagonal removed, ordered by start.
There is no further equality coupling these two points. For a
mark at another physical row one sorts the same three starts
and retains the marked index. The checked quantitative statements
below use a mark in the first row.
[Progression exclusion and distinct cells](../lean/CubeProgressions.lean) · [Checked product construction](../lean/WholeSquareFixedRowMordell.lean)

Suppose a second translated row with start \(T_1>T_0\) and
root denominator \(w_1\) is supplied. Every other point with
\(T>T_0\), \(T\ne T_1\), now gives a complete primitive grid
with these two marks. If such grids have a computable height
cutoff \(M\), the common reduced root denominator \(w\) of each
candidate is at most \(\max(M,w_1)\), including the supplied
point itself. In fact \(w\) divides the primitive scale and
the scale is at most the largest physical root.
Conversely, an upper bound \(w\le B\) for the individual lifted
rows gives the full-grid bound
\[
 Z^2<K B^5.
\]
Indeed the scale is \(d=\operatorname{lcm}(w_1,w_2)\le B^2\),
and the exact last-row estimate is \(Z^2<Kd^2w_2\).
A denominator bound is also enough for **effective enumeration**
on this positive part of the one-row fibre. In a row with
common denominator \(w\), the maximum numerator \(N\) has
\(N^2<Kw^3\), by factoring the difference of the largest and
smallest numerator cubes. Hence all three numerators lie in a
finite computable box once the denominator is bounded.
This gives a quantitative equivalence after supplying one
second start. Without a supplied second start, the grid problem
can be vacuous even when the fibre still has an unresolved
individual point.
[Exact scale and height](../lean/WholeSquareSingleLineHeight.lean) · [Both directions and the numerator bound](../lean/WholeSquareFixedRowMordell.lean)

For a single genus-two quotient it is enough to bound the
denominator of its abscissa on rational points. At a prime of
the common row denominator \(w\), the three roots have the same
negative valuation, so \(xy/z\) has that valuation too. The
formal transfer uses the existing equality expressing \(w\) as
the gcd of two quotient-abscissa denominators, and requires a
bound on just one of these two denominators.
[Abscissa gcd identity](../lean/WholeSquareSexticDenominators.lean) · [Named input and height transfer](../lean/WholeSquareFixedRowMordell.lean)

Faltings over the genus-two quotient gives a finite fibre for each
\(b,c\). An effective solution of that fibre over \(\mathbb Q\)
would give a computable \(M(b,c)\), and a finite menu of the two
ratios could then be treated by taking the maximum. Controlling
the two ratios for all grids is a separate problem.

## Integral methods and the generalized Fermat comparison

For fixed \(H,K\), \(T(T+H)(T+K)=(xyz)^3\) is a separable
superelliptic equation. Baker's method as in
Bérczes–Evertse–Győry applies to \(T,xyz\) over a supplied ring of
\(S\)-integers. Clearing fractions yields instead two equations
with a **moving** cubical right factor \(W^3\). A Thue–Mahler
reduction with that factor would need a fixed prime support.
At a prime of \(W\) all three numerators are units, so coprimality
of gaps and numerator coordinates does not make the prime divide
the fixed coefficients. The exact support missing from the
difference of the two starts remains their common denominator part.
For the explicit effectivity already available, a fixed support
gives the Bérczes–Evertse–Győry cutoff. A different existing
conditional inequality gives \(Z^2<6^5a_2^{13}\) when each shifted
row has at most two split denominator primes, allowing these
primes to vary and allowing arbitrary nonsplit support.
[Integral theorem, Theorem 2.1](https://arxiv.org/abs/1301.7168) · [Fixed-support transfer and overlapping denominators](WholeSquareTwoShiftEffectivity.md) · [Moving two-split bound](../lean/WholeSquareSingleLineHeight.lean)

Darmon–Granville's hyperbolic generalized Fermat theorem gives
qualitative finiteness for primitive solutions in the range
\(\sum 1/e_i<1\). Each separate diagonal gap equation has
signature \((3,3,3)\), on the equality boundary, and is a genus-one
curve. The genus increases on imposing the second fixed gap.
Even a reformulation as a hyperbolic cover with finitely many
twists would still require an effective rational-point theorem
for those curves. A bound on the number of rational points would
certify a search only if the matching number were already found.
[Darmon–Granville, *On the equations \(z^m=F(x,y)\) and \(Ax^p+By^q=Cz^r\)*](https://doi.org/10.1112/blms/27.6.513) · [Rational translate formulation](three_rational_translates.md)

Runge applies when some Galois orbit of poles is avoided across
the relevant places. The full one-row model has nine geometric
poles above \(W=0\). In the pair, these are horizontal and
vertical boundary divisors. Avoiding one pair of poles in the
product avoids a codimension-two point, which does not provide
a pole divisor for a Runge function. The existing conditional
Runge argument at a fixed ratio of translations also needs
control of the denominator places occupying pole orbits. Neither
input follows from fixing the original two row ratios. The
existing full two-row local construction realizes unbounded
common depths even for a fixed difference of the starts.
[Runge on the product and fixed-ratio slice](WholeSquareRungeJoint.md) · [Levin, Theorems 2–4](https://arxiv.org/abs/0805.1345) · [Shared-depth construction](WholeSquareTwoShiftEffectivity.md#why-the-exact-difference-leaves-an-uncontrolled-component)

A varying elliptic family from the fixed gaps also has a specific
bad-reduction obstruction. Take the Legendre parameter
\(\lambda=(T+H)/(T+K)\). At an odd prime dividing \(w\) to
depth \(e\), the value \(T\) has valuation \(-3e\), and
\(\lambda\) is a unit with \(v_p(1-\lambda)=3e+v_p(K-H)\).
Then \(1-\lambda+\lambda^2\) is a unit, and the Legendre
\(j\)-invariant has valuation \(-6e-2v_p(K-H)\). The
pole persists after twisting and extension. Thus this natural
variable elliptic family cannot supply a Shafarevich input
at a fixed set of places without independent denominator
control. This differs from the fixed elliptic quotients of
the shift curve, which have positive rank in the two-start case.
[Legendre invariant and quotient models](WholeSquareShiftDisk.md)

## Tests of effective Mordell theorems

**Alpöge's effective family.** The curves \(x^6+4y^3=A^2\)
have an effective rational-point algorithm over odd-degree
totally real fields. Their elementary Kummer presentation, with
\(t=x^3/A\), has branch set \(\{0,1,-1,\infty\}\):
\[
 x^3=At,\qquad 4y^3=A^2(1-t^2).
\]
Its cross-ratio orbit is the harmonic orbit
\(\{-1,1/2,2\}\). A genus-four quotient of \(C_{H,K}\) obtained
by dividing out a free order-three subgroup of its deck group
retains the four branch positions of the original cube-value
map. Its cross-ratio \(H/K\) lies in \((0,1)\). The harmonic
case \(H/K=1/2\) would make the marked cubes an arithmetic
progression and is ruled out. Thus identifying these natural
Kummer presentations by a Möbius map does not provide the
required cover. The abstract étale domination result used in
Alpöge's discussion gives no guarantee that all lifted points
lie over a fixed finite set of odd-degree totally real extensions,
as needed for the unconditional algorithm. A different
nonconstant map with the required field and moduli data would
be a new input.
[Alpöge, Theorems 1.5–1.6 and the qualification on étale domination](https://arxiv.org/abs/2109.07917) · [Nonharmonic seed in Lean](../lean/WholeSquareFixedRowMordell.lean)

**Fan–von Känel's icosahedral models.** Their explicit height
bound for plane curves requires the closure under their map
\(\tau\) to avoid the five cusps. Test the natural projective
plane sextic \(v^2z^4=u^6+(4K-2H)u^3z^3+H^2z^6\).
On \(v=z=1\) take any complex root of
\(u^6+(4K-2H)u^3+H^2-1=0\). Here \(H>1\) for positive
distinct integral roots, so neither \(u=0\) nor \(u=1\) is
a root. Their four cubic coordinates (8.3) become
\[
 t_0=0,\quad t_1=u(1-u),\quad t_2=-u^2,\quad
 t_3=u(u-1).
\]
The only surviving projective coordinate is
\(\tau_0=-t_1t_2t_3\sum_j t_j=u^6(u-1)^2\), which is
nonzero. Thus this natural plane model maps a point to the
cusp \(e_0\) and fails their criterion. A different certified
nondegenerate moduli model remains a possible route.
[Fan–von Känel, Corollary 8.1 and (8.3)](https://arxiv.org/abs/2501.17155) · [Cusp evaluation in Lean](../lean/WholeSquareFixedRowMordell.lean)

**Garcia-Fritz–Pasten's automorphism height bound.** For a curve
of genus \(g\), a group of \(n\ge3\) automorphisms defined over
the point field and Mordell–Weil rank \(r\), their Theorem 1.1
requires \(\tau=\cos\theta(r,n)-1/g>0\) for \(r\ge2\),
where \(\theta\) is the extremal minimum angle of \(n\) unit vectors.
It bounds the height for points with trivial stabilizer. The
finitely many fixed points of nonidentity automorphisms can
be computed separately.

For the simple rational genus-two quotient with only its
hyperelliptic involution over \(\mathbb Q\), use the natural
12-element group over a field containing \(\zeta_3,\sqrt[3]{H}\).
It is generated by cube rotation, the hyperelliptic involution
and the reciprocal map \(u\mapsto H^{2/3}/u,\ v\mapsto H v/u^3\).
For this group a rank cap of two over that field gives the positive
gate; at rank two \(\tau=(\sqrt3-1)/2\). At rank at least three,
the twelve vectors given by the permutations of
\((\pm1,\pm1,0)/\sqrt2\) have pairwise inner products at most \(1/2\),
so \(\tau\le0\). A rank certificate over the larger field and
the effective arithmetic-model data would be needed for this
genus-two approach. The two positive starts do not supply them.
In fact put \(F=\mathbb Q(\sqrt[3]{H})\) and let \(L\) be its
Galois closure. The existing trace-zero isogeny gives
\(r_{\mathbb Q}(J)=r_F(E)-r_{\mathbb Q}(E)\) and
\(r_L(J)=2r_L(E)\), so \(r_L(J)\ge2r_{\mathbb Q}(J)\).
The rank floor of two over \(\mathbb Q\) from good reduction at
five or from a shared prime of the two row widths therefore
excludes the 12-element gate over \(L\) in those cases.
[Trace-zero isogeny](WholeSquareShiftCurve.md#trace-zero-genus-two-jacobian-and-the-extreme-choice) · [Shared-prime rank floor](WholeSquareShiftDisk.md)

For the genus-ten curve at good reduction at five, the existing
full-grid rank floors are one for each of the four elliptic
factors and two for each of the three genus-two factors. Over
\(\mathbb Q(\zeta_3)\), the rank of each elliptic factor is at
least two. A rational nontorsion point and its order-three CM
image are independent modulo torsion, by the irreducibility of
\(X^2+X+1\) over \(\mathbb Q\). Thus the rank over the
field of the deck group is at least fourteen. The 28 vectors
\(\pm e_i\) in dimension fourteen give any subset of 27 vectors
pairwise inner product at most zero. This defeats the rank gate
for the whole 27-element deck group and for its subgroups with
\(n\ge3\) on this locus. It does not test unrelated automorphism
groups. The finite vector calculation for the genus-two gate
is checked in Lean. The rank floors and Arakelov height theorem
are external inputs.
[Garcia-Fritz–Pasten, Theorem 1.1](https://arxiv.org/abs/2503.10443) · [Known ranks and Jacobian factors](WholeSquareGenusTenDemjanenko.md) · [Vector certificate](../lean/WholeSquareFixedRowMordell.lean)

Classical elliptic Chabauty can be effective on a supplied fibre
with Mordell–Weil basis, saturation and validated local data.
Ordinary Demjanenko–Manin has a rank obstruction on the
four-distinct-class locus with two known starts. Ordinary
Chabauty also fails the strict rank test for full grids on a
five-good axis. Quadratic Chabauty has a window \(10\le r\le15\)
there under the distinct-factor Néron–Severi hypotheses. A
certified upper rank and the computation of the appropriate
local heights and rational lifts are additional inputs. Splitting
the Jacobian exposes these conditions but does not impose them.
[Rank windows and data requirements](WholeSquareGenusTenDemjanenko.md#quadratic-chabauty-rank-windows) · [Balakrishnan–Dogra](https://arxiv.org/abs/1601.00388)

The remaining effectivity problem is a global denominator or
height bound on the one-row fibre with unrestricted rational
denominators. The two translated rows supply the exact reduction
back to that problem. The kernel checks the arithmetic transfers,
the nonharmonic condition, the icosahedral cusp evaluation and
the finite vector certificate. The geometric identifications,
rank arguments and published Diophantine theorems are used in
the written comparisons.
[Pinned kernel audit](../evidence/WholeSquareFixedRowMordell.kernel.log)
