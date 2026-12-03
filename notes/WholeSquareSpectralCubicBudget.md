# One parity direction and the cubic class of the axial product

A finite menu of distinct cubed-score directions on either parity
reduces the cubic-class condition to a cofactor of the common numerator
of the two physical spectral parameters. The other parity may vary.
In particular finite support of the common numerator suffices for
that transfer, with arbitrary denominator supports. The common
denominator itself records only primes where the axial product has
depth divisible by three.

## Normalization and exact cubic cofactor

Use the six positive primitive transversal scores, obtained by dividing
the raw scores by their common gcd \(G_T\). Denote the odd scores by
\(x,y,z\), with \(z\) largest. Let \(J\) be the difference of the
second elementary symmetric functions of the even and odd cubed
scores. Its absolute value is \(I=\Delta/G_T^6\), and signs do not
change rational cube classes. Put

\[
 d_x=z^3-x^3,\quad d_y=z^3-y^3,\quad g=\gcd(d_x,d_y),
 \qquad a=d_x/g,\quad b=d_y/g .
\]

Both \(\rho_x=-4I/d_x^2\) and \(\rho_y=-4I/d_y^2\) lie in
\((-1,0)\) and remain defined on both ties. Let \(A\) be the gcd of their
absolute reduced numerators and let \(B,L\) be the gcd and lcm of
their reduced denominators. These numbers are invariant under
root homothety. The integer \(g\) used below comes from **primitive
scores**, so its local depth is that of the comparison of primitive
scores. [Physical charts](WholeSquareSpectralDenominator.md) · [Axial identity](WholeSquareScoreDoubleBranch.md#minimum-over-all-markings-and-canonical-height)

For a prime \(p\) put \(j=v_p(I)\), \(h=v_p(g)\),
\(k=v_p(ab)\) and \(c=v_p(4)\). The two gap depths are \(h,h+k\). The
exact common depths are

\[
 v_p(A)=(j+c-2h-2k)_+,\qquad
 v_p(B)=(2h-j-c)_+,\qquad
 v_p(L)=(2h+2k-j-c)_+,
 \qquad w_+=\max(w,0).
\]

The fact that \(a,b\) are coprime gives the last denominator as the
reduced denominator of \(4I/(g^2a^2b^2)\) and its numerator as \(A\).
Thus
\[
 \frac{4I}{g^2a^2b^2}=\frac A L,\qquad [\Delta]_2=[A/L]_2 .
\]
To remove the factor 4 define
\[
 A_0=A/\gcd(A,4),\qquad Q=A_0/\gcd(A_0,g),\qquad
 C=I/\gcd(I,g^3),\qquad E=\gcd((ab)^2,C).
\]
An exact factorization on physical profiles is
\[
 \gcd(I,g^3)\text{ is a cube},\qquad C=QE,\qquad [\Delta]_3=[QE]_3 .
\]
In particular \(Q\) uses a smaller part of the common numerator, while
\(E\) is confined to primes of a private marked gap. The formula holds
at 2 as well. [Valuations in Lean](../lean/WholeSquareSpectralCubicBudget.lean)

## The collision threshold

For reference cubed scores \(A_1,A_2,A_3\) and opposite cubed scores
\(B_i=s_i^3\), the common sum and product give
\[
 \prod_{l=1}^3(B_i-A_l)=\pm J s_i^3.
\]
We can use either parity as reference. Put \(h_*\) equal to the minimum
depth of the nonzero reference differences. If \(h_*>0\) and \(j>0\),
all the reference cubes have one common residue. The characteristic
polynomials agree modulo \(p\), so all six cubes share this residue.
It is a unit by primitive score normalization. If \(j=0\), the
valuation contributes zero to the cube class. [Characteristic evaluation](WholeSquareSpectralResultant.md#the-constraint-from-the-six-actual-transversal-roots)

When \(j<3h_*\), each opposite coordinate has distance from \(A_1\)
of depth strictly below \(h_*\). Otherwise the valuation of all three
factors is at least \(h_*\), contradicting the evaluation at a unit.
Below \(h_*\) all three factors have that same depth, so \(j\) is a
multiple of three and \(v_p(B_i-A_1)=j/3\). When \(j\ge 3h_*\) the same
argument forces every opposite difference from the centre to have
depth at least \(h_*\). The divisibility and evaluation statements
hold also for \(p=2,3\). A tied pair on the reference side simply
repeats one factor. [Local calculation in Lean](../lean/WholeSquareSpectralCubicBudget.lean)

On the odd reference side \(h_*=h\), since the marked gaps and their
difference generate the same ideal. Hence \(\min(j,3h)\) is divisible
by three. Subtracting this cube part gives
\[
 v_p(C)=(j-3h)_+
   =\big((j-2h-2k)_+-h\big)_++\min((j-3h)_+,2k)
   =v_p(Q)+v_p(E).
\]
A prime in the common denominator satisfies \(j+c<2h\), hence
\(j<3h\) and \(3\mid j\). This remains true when only the gcd of the
denominators is controlled and the private parts are unrestricted.

Every prime in \(E\) divides a primitive gap on **both** sides. In
fact such a prime has \(j>3h\) and \(k>0\). Take the odd triple as
reference. Translation and division by \(p^h\) give three reduced odd
coordinates with exactly two distinct residues. The opposite
coordinates also admit this translation and division. The two
characteristic evaluations give the same residue set for the two
triples. Consequently the opposite minimum depth is also \(h\) and
one of its primitive gaps is divisible by \(p\). This confines
\(\operatorname{supp}(E)\) to the intersection of the supports of
the two primitive gap products, even without any given direction.

When the reference direction has three distinct entries, away from
the primes of its primitive gaps the three coordinates
\((A_l-A_1)/p^{h_*}\) are distinct modulo \(p\). If \(j>3h_*\), all
opposite coordinates can be translated and divided by \(p^{h_*}\) as
above. Evaluating at each reference score, then dividing by
\(p^{3h_*}\), shows that all three distinct reference residues occur
among the three scaled opposite coordinates. Thus the opposite
coordinates are also distinct and have the same minimum depth
\(h_*\) on all their differences. This also covers \(h_*=0\),
where no initial divisibility is needed. It follows that
\(v_p(Q)=j-3h_*\). If \(0<j\le3h_*\), all opposite differences have
depth at least \(j/3\), by the shallow calculation or its equality
case, and \(j\) is a multiple of three. If the opposite side is odd
this gives \(j\le3h\). If the reference side is odd that inequality
holds directly. In either case \(v_p(Q)=0\), as it is when \(j=0\).

Consequently, outside the prime support of a fixed distinct direction
on **either** side, \(E\) is a unit and the cubic digits of \(I\) and
\(Q\) agree. A finite
cube-class menu for \(Q\) is sufficient for the cubic-class input of
a one-direction finiteness theorem. A finite prime support for \(A\)
is a stronger sufficient choice. All the preceding conclusions concern
class menus and are independent of any classification of real poles.
[Scaled reduction and distinctness in Lean](../lean/WholeSquareSpectralCubicBudget.lean)

## Formal transfer to full primitive grids

The incremental module proves `finite_from_common_numerator` on
the existing set `candidates` of sorted primitive full grids. Supply a
finite menu \(\mathcal B\) of injective ordered triples and a finite
set \(S\) of primes. On each grid require an affine direction from
\(\mathcal B\) on either parity and require that the gcd of the two actual
reduced numerators be supported on \(S\).

For each supplied direction, include the primes of the numerators
and denominators of its nonzero pairwise differences. Let \(T\) be
the union of these sets with \(S\). In `physical_digit`, normalization
by the minimum depth of the six physical scores shifts the invariant
depth by a multiple of six. A nonzero cubic digit at a prime outside
the direction support forces both marked gaps into the deep
collision stratum. Both reduced numerators are then divisible by that
prime. This includes 2 and 3. Thus all cubic digits outside \(T\)
vanish. The module constructs the signed representative of the
physical invariant from the finite menu
\[
 \left\{\prod_{p\in T}p^{r_p}\;:\;r_p\in\{0,1,2\}\right\}.
\]
For the negative orientation the sign is absorbed into the cube
root. The product identity is checked from natural-number
factorization with quotient and remainder modulo three.

The conclusion follows through `finite_one_direction` with its existing
constant-coordinate cover, fixed-coordinate fibre finiteness, and
spectral, rectangle, and shift finiteness inputs. Their written
geometric proofs use Mordell–Lang and Faltings. The incremental
transfer has no separate physical hypothesis on the collision
calculation, no denominator bound, and no supplied cubic-class menu.
[Incremental Lean](../lean/WholeSquareSpectralOneDirectionSupport.lean) · [Kernel](../evidence/WholeSquareSpectralOneDirectionSupport.kernel.log) · [Geometric inputs](WholeSquareSpectralOneDirection.md)

## A sufficient direction criterion and both ties

There is a criterion that supplies the direction directly when the
odd scores are distinct. Suppose the ordinary denominators of both
physical cards have fixed finite prime support. Define the single
integer
\[
 K=\gcd(4I,Aab).
\]
Suppose \(K\) has fixed finite prime support. Since \(A\mid4I\),
this controls \(A\). At a prime dividing \(ab\) outside the
denominator support, integrality at the deeper gap gives
\(v_p(4I)\ge2(h+k)>0\). Such a prime is in \(K\).
Hence both \(a\) and \(b\) are units outside the union of the two fixed
sets. The remaining primitive odd gap is \(|a-b|\).

It suffices to add a finite **square-class** menu for \(|a-b|\) off
the odd tie. Indeed \(a/b-1=D y^2\) for a finite menu of signed
\(D\), since \(b\) is an \(S\)-unit. After enlarging \(S\) by the
fixed primes of the representatives, \(y\) is \(S\)-integral.
Over \(\mathbb Q(\sqrt{-D})\) the factors \(1\pm y\sqrt{-D}\)
are \(S\)-integers with \(S\)-unit product \(a/b\). Their sum is 2,
so the two-term unit theorem gives a finite list for \(y\), hence for
\(a/b\) and for the primitive direction. This supplies both inputs
of the one-direction reduction off the ties, with its stated
geometric inputs. Only the odd direction enters this sufficient
condition. [Two-term unit equation](https://arxiv.org/abs/math/0409604) · [One-direction reduction](../lean/WholeSquareSpectralOneDirection.lean)

The third-gap condition can be read from its spectral denominator.
For \(a\ne b\), write \(D_3=\operatorname{den}(-4I/(d_x-d_y)^2)\).
Outside the supports of \(A\) and the two marked denominators we have
\(j+c=2(h+k)\). Since \(ab\) and \(|a-b|\) are coprime, the third
denominator has depth
\[
 v_p(D_3)=\big(2v_p(a-b)-2k\big)_+=2v_p(a-b).
\]
A finite fourth-power-class menu for \(D_3\) therefore supplies the
finite square-class menu for \(|a-b|\) in the direction test.

For **either** single tie, the ordinary denominator supports together
with finite support of \(A\) already give a finite square-class menu
for \(\Delta\), by \([\Delta]_2=[A/L]_2\). The established tie
theorem gives qualitative finiteness. On the odd tie \(d_x=d_y\),
so the gcd of the denominators is itself the single denominator, and
\(E=1\) in the cubic budget. On the even tie the two ordinary
denominators can have private factors. The square-class deduction
uses the lcm. A bound on the gcd alone leaves that input open.
[Finiteness on either tie](WholeSquareTieTorus.md)

There is a second criterion on both ties with no denominator
requirement. Let \(P_{\rm cell}\) be the product of the nine physical
integer roots. Fixed finite support for
\[
 K_{\mathrm{tie}}=\gcd(4I,A g P_{\rm cell})
\]
suffices. To see this, take an odd prime with \(j>0\) away from that
support. Then \(A,g,P_{\rm cell}\) are all units. Since \(h=0\) and
\(v_p(A)=0\), precisely one marked gap is nonunit. The odd tie would
have two equal marked gaps and is excluded at this prime. On the
even tie, the reduced odd triple has two copies of \(z^3\), and the
third residue differs. The characteristic polynomials agree modulo
\(p\), so the repeated even cube \(u^3\) agrees with \(z^3\) and the
remaining even cube \(s^3\) differs. The two unit factors in
\[
 \pm J z^3=(z^3-s^3)(z^3-u^3)^2
\]
give \(j=2v_p(z^3-u^3)\). Therefore the square class at either tie is
supported on \(\{2\}\) and the given support of \(K_{\mathrm{tie}}\).
This argument also works at 3. [Tied evaluation in Lean](../lean/WholeSquareSpectralCubicBudget.lean) · [Square-class finiteness](WholeSquareTieTorus.md)

## What the two supports leave undetected

Suppose \(p\ne2\) is outside the two denominator supports and the
support of \(A\). Then \(j=2(h+k)\). If \(2k\le h\), this is at or
below the cubic threshold and carries no cubic digit. The remaining
possibility is a **private marked depth** \(2k>h\). At such a place
the two denominators and the common numerator can all be units even
though \(p\mid E\) and \(v_p(I)\) is nonzero modulo three. If all nine
roots are units there, the repeated parity pair forces simultaneous
axis collisions by the even Vandermonde identity. With nonunit roots
it is confined to the overlap with the root product. These are
exactly the physical overlaps used in the earlier two-direction
support argument. [Single-axis identity](../lean/WholeSquareTwistMenuDescentSupport.lean) · [Earlier support criterion](WholeSquareSpectralSupport.md#from-card-supports-to-primitive-gap-directions)

The private marked case occurs in the local nine-root equations.
For any prime \(p>7\), \(p\equiv2\pmod3\), take positive additive
cube values with translation \(T=1\), vertical adjacent gaps
\(p,1\), and horizontal adjacent gaps \(2p,2\). The values are
distinct and are units modulo \(p\). All nine have roots in
\(\mathbb Z_p\) because cubing is bijective on \(\mathbb F_p^\times\)
and Hensel's lemma applies. The two physical differences and the
axial product are
\[
 d_x=2+10p+6p^2,\quad
 d_y=p(10+14p+6p^2),\quad
 \Delta=8p^2(p+1)^2 .
\]
The normalized gap depths are 0 and 1 while the invariant depth
is 2. Thus the cubic digit is carried by \(E\).

The **unmarked** third gap can also evade all these supports.
Take fixed adjacent gaps \((1,2)\) and \((4,5)\) and translation
\(T=8+p\) at inert primes \(p>271\).
Then \(d_x=271+23p\), \(d_y=271+17p\), and \(\Delta=1080\).
The nine values are distinct units, so they again have local cube
roots. Both marked gaps and \(\Delta\) are units, while
\(d_x-d_y=6p\) has depth one. Even the arithmetic gcd \(K\) is
a unit there. These are primewise obstructions. They provide no
family of rational nine-root grids satisfying one global support
condition. The same fixed axes also display the difference between
the common and individual denominator controls. For large inert
primes, choose \(T\equiv-87/23\pmod p\) and lift it to make
\(v_p(23T+87)=1\). Then the other gap, the axial product and all
nine values are units. Exactly one denominator acquires depth two.
[Difference identities](WholeSquareSpectralSmithOverlap.md#exact-comparison-in-all-nine-roots) · [Specializations in Lean](../lean/WholeSquareSpectralCubicBudget.lean)

The open global step is to bound the private direction primes or
replace them by a global restriction on the rational nine-root lifts.
The two denominator supports, even along with the common numerator
support, leave both local cases above. The sufficient criterion with
\(K\) and the additional square-class menu states those inputs
explicitly. Lean checks the valuation threshold, reduced fraction
depths, cubic budget, collision reduction and specialization identities.
The finite-menu transfers, cube-class deductions and the tie theorem
are written arguments using the cited results.
[Lean](../lean/WholeSquareSpectralCubicBudget.lean) · [Kernel](../evidence/WholeSquareSpectralCubicBudget.kernel.log)
