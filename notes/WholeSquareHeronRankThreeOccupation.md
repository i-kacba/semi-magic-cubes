# Rational occupation of the low-genus rank-three Heron quotients

Use the finite absolute direction catalogue for full matching curves
through a physical marked-rank-three grid. Write \(B\) for the normalized
projective root image, \(h\) for the order of the full geometric scalar
stabilizer, and \(d_0\) for the projective root degree. A genus-zero
normalization with a rational chamber point gives infinitely many
labelled primitive positive distinct rational grids of **marked rank
three**, including ones with \(|d|\ge Z^\epsilon\) for every fixed
\(0<\epsilon<1/10004\). A genus-one normalization gives infinitely
many primitive physical grids of marked rank three exactly when it
has a rational chamber point and positive rational Mordell–Weil
rank. Its occupied twist classes are
then infinite. The genus-one assertion here has no positive-power
lower bound on \(|d|\) in terms of \(Z\).
[Absolute catalogue and degree table](WholeSquareHeronRankThreeDegree.md)

## Descent and the isotrivial rank

Assume \(B\) descends to \(\mathbb Q\). A root image with a distinct
arithmetic conjugate contributes only finitely many rational points in
their intersection. Singularity and component-intersection exceptions
are finite on the stated geometric catalogue. Work on the remaining
smooth chamber, with \(xy\ne0\) and nonzero Heron value. Use a rational
pivot chart for the roots and write its Heron function as \(D\).
The full common scalar orbit recovers exactly these root ratios and
identifies \(B\) geometrically with the quotient of one normalized
component. In particular its geometric function field extension
by \(\delta^6=D\) has degree \(h\).

Fix a smooth rational chamber point \(b_0\) on \(B\), and put
\(a=D(b_0)\), \(n=6/h\). Over algebraically closed constants Kummer
theory gives \(D=\varphi^n\). Every arithmetic conjugate of
\(\varphi\) is a constant \(n\)-th root of unity times \(\varphi\).
Thus \(u=\varphi/\varphi(b_0)\) lies in \(\mathbb Q(B)\), and
\[
                         D=a u^{6/h}.
\]
This choice makes the cover \(\widetilde C:w^h=u\) and the target
\(E_a:y^2=x^3+16a\) rational. The cover is geometrically connected.
After choosing a constant \(\alpha\) with \(\alpha^6=a\), it becomes the
original normalized component by \(\delta=\alpha w\) and the common
constant scaling to \(E:y^2=x^3+16\). The nine maps on \(\widetilde C\)
are
\[
                    \left(4P_i/w^2,\ 4t_i/w^3\right),
\]
where \(P_i\) is the corresponding four-root product and \(t_i\)
its unscaled signed trace. The generator acts as the same CM scalar
on all nine points. This normalization works for either real sign,
including when \(\delta\) is nonreal. The torsion offset is still
allowed to be nonzero.
[Exact orbit and inverse](WholeSquareHeronAbelOrbit.md) · [Earlier power-class descent](WholeSquareHeronTorsionCatalogue.md#descent-of-the-actual-arithmetic)

The varying twist \(y^2=x^3+16D\) over \(\mathbb Q(B)\)
is isotrivial and has trace zero after extending constants to
\(\overline{\mathbb Q}\). Indeed a homomorphism from a constant
abelian variety becomes a homomorphism into the constant \(E_a\)
on the connected cover. Such a homomorphism between constant
abelian varieties is defined over the constants, and equivariance
would put its connected image in the kernel of a nonidentity
scalar minus one. The kernel is finite. The nine marked sections
map to the nontrivial common character in
\(\operatorname{Hom}(\operatorname{Jac}(\widetilde C),E_a)\),
with constants torsion. Their span has rank exactly three.
The upper bound follows from the integer slope relations up to
torsion. The lower bound follows because the stabilized curve spans
its ambient threefold, and a nonzero combination of three
independent projections cannot become constant on it. This is a
statement about the marked sections. The whole twist may have
additional sections.
[Rank-three span and scalar offsets](WholeSquareHeronRankThree.md#threefolds-and-the-exclusion-of-surfaces)

## Rank three at all but finitely many rational specializations

Take any integer combination \(f:\widetilde C\to E_a\) of the
normalized mark maps. For a nonconstant combination,
\(x(f)^3\) is fixed by the common scalar and descends to a rational
function \(R_f:B\to\mathbb P^1\) over \(\mathbb Q\). Its degree is
\(6\deg f/h\), since \(x^3:E_a\to\mathbb P^1\) has degree six.
For \(b\in B(\mathbb Q)\) away from the finite exceptional set,
take a lift \(\widetilde b\). Canonical height is invariant under
the twist isomorphism taking the specialized combination to
\(f(\widetilde b)\). Therefore
\[
   \widehat h_{E_{D(b)}}(f_b)
     =\tfrac12 h_{\mathbb P^1}(x(f(\widetilde b)))+O(1)
     =\tfrac16 h_{\mathbb P^1}(R_f(b))+O(1).
\]
Here \(f_b\) denotes the unnormalized rational combination on the
specialized twist. The error is uniform for this fixed \(f\) and
target \(E_a\).

On \(B\simeq\mathbb P^1\), let \(H(b)\) be the ordinary logarithmic
height. Functoriality gives
\(h_{\mathbb P^1}(R_f(b))=(\deg R_f)H(b)+O(1)\).
On a genus-one \(B\) with origin \(b_0\), use the canonical height
\(H\) of the degree-one origin divisor. A rational divisor of
degree \(m\) is linearly equivalent to \((m-1)(b_0)+(Q)\) for its
Abel sum \(Q\in B(\mathbb Q)\). Its height differs from \(mH(b)\)
by \(O(\sqrt{H(b)+1})\) by translation and the canonical height
pairing. This gives
\[
   \widehat h_{E_{D(b)}}(f_b)
     =(\deg f/h)H(b)+
       \begin{cases}
           O(1)&g(B)=0,\\
           O(\sqrt{H(b)+1})&g(B)=1.
       \end{cases}
\]
Apply this to three independent combinations and their pair sums.
Polarization gives their specialized height Gram matrix as
\(H(b)/h\) times the generic degree Gram matrix, with entrywise
error of the displayed order. The degree Gram matrix is positive
definite by integrating invariant differentials on the normalized
curve. The specialized matrix is therefore positive definite
for all sufficiently large \(H(b)\). Northcott leaves finitely
many smaller rational parameters. The generic slope relations
specialize up to torsion, so the marked rank is exactly three
outside a finite set.

This gives an exact occupation criterion per supplied root model.
For genus zero, check whether \(B\) is a split conic and whether
its real points meet the strict positive distinct chamber.
The rational conic test and real polynomial sign conditions are
effective for a supplied model. Rational points are dense in the
real conic when split, and after the finite rank exceptions they
supply infinitely many grids. For genus one, a rational chamber
point and a positive rational rank are necessary and sufficient.
Once the Mordell–Weil group is known, the real test can be restricted
to the components reached by the rational subgroup. A nontorsion
point doubled into the identity component generates a dense
subgroup there, so each rational component reached has dense
rational occupation. This procedure leaves the arithmetic of
genus-one torsors and their Mordell–Weil groups as input.
[Rational versus number-field occupation](WholeSquareHeronLowGenus.md#scope-and-controls)

## Residue-field restrictions on mixed contacts

For \(h=2\), the invariant class \(a\) is a fixed cube class of the
Heron function. At a mixed inertia-two point \(q\), a finite
nonpole mark has normalized abscissa cube \(-16\).
Since \(x^3=64P_i^3/D\), reduction in the residue field gives
\[
      \overline{D/P_i^3}=-4,\qquad
      (\overline{u/P_i})^3=-4/a .
\]
The ratio is a unit at \(q\). If \(-4/a\) is not a rational cube,
its cubic polynomial is irreducible over \(\mathbb Q\), so the
residue degree of \(q\) is divisible by three. Any rational mixed
contact therefore forces the cube class of \(a\) to be \([-4]\),
equivalently \([4]\).

For \(h=3\), the invariant class \(a\) is a fixed square class.
At a mixed inertia-three point a finite flex has normalized
ordinate square 16. The unit \(t_i/u\) consequently gives
\[
                       (\overline{t_i/u})^2=a .
\]
There are no real mixed contacts if \(a<0\), and a nonsquare \(a\)
forces every mixed contact to have even residue degree. A rational
point above \(D=0\) specializes to a rational permutation or signed
checkerboard root table by exponent-three Fermat. In particular
a rational contact cannot be the single-zero case or the unit-torus
all-origin case. These restrictions apply directly on \(B\) and
allow ramification supported at nonrational closed points.
[Exact inertia patterns](WholeSquareHeronRankThree.md#all-order-patterns-on-a-rank-one-transverse-cross) · [Rational Heron boundary](WholeSquareHeronBoundary.md#smaller-strata-and-all-rational-boundary-points)

## A genus-zero chamber produces large twists

Suppose \(B\simeq\mathbb P^1_\mathbb Q\) has a rational chamber
point. Use a parameter \(s\) and a bounded real interval \(I\) whose
points are in the smooth physical chamber. The rank exception set
is finite. The root map is expressed by nine homogeneous integral
forms \(G_i\) of degree \(d_0\) without a common geometric zero.
Its Heron section is a homogeneous integral form of degree
\(12d_0\).

Since \(g(\widetilde C)\ge2\) and \(g(B)=0\), there is a ramified
zero of the Heron section. Choose the affine chart so it is finite,
and let \(F(s)\in\mathbb Z[s]\) be a primitive irreducible
polynomial defining that closed point, appearing with exponent
\(k\) in the affine Heron polynomial. Set
\(\rho=k\bmod6\in\{1,\ldots,5\}\). The cover relation gives
\(\rho=3\) for \(h=2\) and \(\rho\in\{2,4\}\) for \(h=3\).
Exclude the finitely many primes dividing the leading coefficients,
discriminant of \(F\), or resultants with the other factors.
There are infinitely many remaining primes \(p\) for which \(F\)
has a simple root \(r\) modulo \(p\). This follows from Schur's
prime-divisor argument for nonconstant integer polynomials.
If all primes dividing values belonged to a finite set, choose
\(m\) with \(F(m)\ne0\). The nonconstant integer polynomial
\(F(m+F(m)x)/F(m)\) is 1 at \(x=0\). At large multiples of the
product of the proposed primes it is 1 modulo each of them
and has absolute value greater than one, a contradiction.

Choose an integer \(M>0\) making \(M|I|>2\), where \(|I|\)
is the interval length, and take \(b=Mp+1\). The interval \(bI\)
contains two consecutive representatives \(a,a+p\) of the class
\(r\pmod p\). Since \(b\equiv1\bmod p\), each rational parameter
reduces to \(r\). They give distinct residues modulo \(p^2\)
after division by \(b\), so at least one avoids the unique
Hensel lift. For that parameter \(a/b\) one has
\(v_p(F(a/b))=1\) and all the other polynomial factors are units.
Thus the raw Heron value of the integer root vector \(G_i(a,b)\)
has valuation \(k\). Dividing by the common root content alters
the valuation by a multiple of twelve, so its signed sixth-free
twist key satisfies \(|d|\ge p^\rho\).

The height bound on the root forms is \(Z\ll p^{d_0}\).
Consequently every fixed \(\epsilon<\rho/d_0\) works at sufficiently
large primes. The degree table gives \(d_0\le10004\rho\) for all
three possible \(h\), with the sharper digit restriction for
orders two and three. In particular one may take
\(\epsilon=1/10005\), for which the integer inequality is
\(Z\le |d|^{10005}\) at large primes. A fixed rational parameter
has only finitely many primes in its twist key, so the construction
gives infinitely many grids and twists. The finite specialization
exceptions leave infinitely many of marked rank three.
[Absolute root degree table](WholeSquareHeronRankThreeDegree.md)

## Bounded twists and the remaining obstruction

On each occupied curve, every fixed finite twist menu gives
only finitely many rational grid parameters. For a fixed signed
sixth-power class \(d\), use the rational cover \(v^6=D/d\).
Every geometric component has the same genus as the
original stabilized normalization, which is at least two,
because after extending constants this is the same common
sextic cover. Specializations with that twist class lift to
rational points on this cover and Faltings applies. This agrees
with the separate fixed-twist theorem for arbitrary grids.
In particular an infinitely occupied genus-one quotient has
unbounded twist size. The prime construction on a rational
normalization gives large twists but no finiteness for its
subpower-twist specializations. Density of rational elliptic
points alone supplies no bound relating the twist size to
the primitive height.

The rational occupation problem on the finite geometric
catalogue remains. On genus zero it is the occurrence of a
split rational normalization meeting the real chamber. This
case, if present, would already obstruct the rank-three
large-twist finiteness statement at \(\epsilon=1/10005\).
On genus one it is a rational chamber point together with a
positive Mordell–Weil rank, and the large-twist part needs an
additional comparison between specialization and height.
Neither criterion uses an enumeration of slope directions
or grid data.
[Fixed-twist finiteness](WholeSquareHeronFixedTwist.md)

Lean checks the height-polarization error, the mixed residue-field
identities, separation of the two lifts modulo \(p^2\),
scale invariance of the twist digit and the numerical prime-power
threshold. Kummer and rational descent, specialization of the
degree pairing, Schur and the interval construction, and the
curve-arithmetic conclusions are written proofs.
[Lean](../lean/WholeSquareHeronRankThreeOccupation.lean) · [Pinned audit](../evidence/WholeSquareHeronRankThreeOccupation.kernel.log)
