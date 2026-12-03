# Effective height transfer for small Heron twists

Let \(D=-J=d u^6\) for a positive primitive integral cube grid, with
\(d\ne0\) the signed sixth-free integer and \(u\) a positive integer.
Write \(Z\) for the largest root. On \(E_{16d}:y^2=x^3+16d\), use the nine
normalized rectangle marks \(x_{rc}=4P_{rc}/u^2,\ y_{rc}=4t_{rc}/u^3\).
In any two-by-two block of this mark array, let \(M\) bound the four
multiplicative heights of the ordinates, and set \(C=1+16|d|\). Then
\[
                 Z^6\le C^{23}M^{32},\qquad u^3\le8C^{23}M^{32}.
\]
The resulting effective bound with a prescribed denominator prime set
needs only these four marks and holds for every rank. An effective bound
in \(|d|\) alone remains open. [Normalized coordinates and inverse](WholeSquareUnitaryScale.md) · [Block reconstruction](WholeSquareHeronTwoPackets.md)

## Cancellation in the inverse

For a reduced rational number \(s=A/B\), \(B>0\), put \(H(s)=\max(|A|,B)\).
All \(x_{rc}>0\). Write \(x_i=A_i/B_i\) with \(A_i,B_i>0\) over the nine
positions \(i\). Use omitted row and column coordinates for the inverse.
Its entry \(V_{rc}\) has the simplified monomial
\[
 V_{rc}=\frac{x_{rc}\prod_{i\ne r,\ j\ne c}x_{ij}}
              {4\bigl(\prod_{j\ne c} x_{rj}\bigr)\bigl(\prod_{i\ne r}x_{ic}\bigr)}
       =\frac{g_{rc}^4}{u^2}.
\]
Let \(L=4\prod_i A_i B_i\). Then \(LV_{rc}\) is exactly the square
of the product of the five \(A_i\)'s in the numerator positions
and the four \(B_i\)'s in the denominator positions. By primitive
scale recovery, the joint denominator of the \(V_{rc}\) is \(u^2\),
so \(u^2\mid L\). Since the entries are positive, clearing \(L\)
in the inverse gives the two bounds
\[
                 Z^2\le\prod_i H(x_i),\qquad u\le2\prod_i H(x_i).
\]
In particular the bound for \(Z^2\) uses only *one* of the two
integer factors of each rational abscissa. Bounding the inverse
height and its denominator separately would lose this cancellation.
[Joint denominator identity](WholeSquareUnitaryScale.md#the-inverse-of-the-full-abscissa-matrix) · [Lean cancellation](../lean/WholeSquareHeronSmallTwist.lean)

In each packet, two ordinates \(a,b\) determine the third as
\((-16d-ab)/(a+b)\); the denominator is nonzero on physical input.
Before reduction, the numerator and denominator of the quotient
are bounded in absolute value by \(C H(a)H(b)\): the numerator
uses coefficients \(16d,1\), and the denominator uses two cross
products. Starting with the chosen block, complete its two rows
and then the three columns. The two row completions and the first
two column completions have height at most \(CM^2\). The diagonally
opposite missing corner has height at most \(C^3M^4\). Therefore
\[
             \prod_i H(y_i)\le C^7M^{16}.
\]
Separately, \(x_i^3=y_i^2-16d\) yields
\(H(x_i)^3\le C H(y_i)^2\) by using the squared denominator of \(y_i\).
Multiplying all nine inequalities gives \((\prod_iH(x_i))^3\le C^{23}M^{32}\),
which yields the root and scale bounds. In Lean the block uses the
first two labels on each axis. The other choices use exactly the
same packet identities with permuted row and column labels.
[Packet completion and positivity](WholeSquareHeronTwoPackets.md)

## The exact effective denominator condition

For the four selected marks prescribe one finite set \(S\) of places
containing infinity and the primes of the four reduced ordinate
denominators. The corresponding \(x\)-denominators have the same
prime supports because the common integral constant gives
\(\operatorname{den}(x)^3=\operatorname{den}(y)^2\). No exponents are
prescribed. Write \(s=|S|\) and \(R=\prod_{p\in S,\ p<\infty}p\).
Apply Bérczes–Evertse–Győry Theorem 2.1 to
\[
                  f(Y)=Y^2-16d=X^3
\]
with base field \(\mathbb Q\), \(n=2,\ m=3\), \(b=1\) and
\(\widehat h=\log(16|d|)\). The quadratic is separable since \(d\ne0\),
and \(X,Y\) are in \(\mathbb Z[1/R]\). Its bound and the cancellation
above give
\[
 \log M\le (12s)^{3024s}R^{108}(16|d|)^{576},\qquad
 \log Z\le \frac{23}{6}\log C+
       \frac{16}{3}(12s)^{3024s}R^{108}(16|d|)^{576}.
\]
For the first inequality take \(M\) to be the maximum of the four heights.
A computable finite list of allowed supports depending on \(d\) would give a
computable cutoff by this formula. One may also take \(S\) to be the actual
unknown support, obtaining a necessary quantitative lower restriction on
its size. A uniform fixed \(S\) covers a logarithmic small-twist branch:
with \(A_S=23/6+(16/3)(12s)^{3024s}R^{108}\), the inequality gives
\(|d|\ge(\log Z/A_S)^{1/576}/16\) in this branch.
[Bérczes–Evertse–Győry, Theorem 2.1 and (2.4)](https://arxiv.org/html/1301.7168v1#S2) · [Denominator powers](WholeSquareUnitaryScale.md#the-nine-reduced-denominators-and-their-contents)

There is a polynomial alternative conditional on a different arithmetic
input. A bound \(M\le K C^B u^\theta\) for an available block with
\(0\le\theta<3/32\) would give
\[
                     u^{3-32\theta}\le8K^{32}C^{23+32B}
\]
and then a polynomial root bound by the first inequality. With \(Z\) in
place of \(u\), the corresponding subcritical exponent is \(3/16\).
For any proved polynomial bound \(Z\le K_0|d|^A\), the branch
\(|d|\le Z^\eta\) with \(A\eta<1\) has absolute cutoff
\(Z\le K_0^{1/(1-A\eta)}\). An arbitrary effective bound \(Z\le F(|d|)\)
instead removes just the region \(Z>F(|d|)\). The block inequalities
alone give lower bounds for \(M\), so an upper bound or a support
theorem is still needed.

## What goes wrong with the usual integral reductions

For a packet with three positive raw paired products \(a,b,c\), its
projective equation is
\[
 F_6(a,b,c)=(a^3+b^3-c^3)^2-4a^3b^3=d u^6 .
\]
The normalized \((a/u,b/u,c/u)\) are rational coordinates on the
affine chart \(u=1\). Their being obtained by clearing a common
denominator supplies a projective integer representative.
It supplies no fixed ring of integrality for the affine coordinates.
The map on cubed coordinates has quadric equation
\((A+B-C)^2-4AB=dU^2\). Equivalently a degree-two
cover of the projective product plane with square-root coordinate
\(\sqrt d\,u^3\) sits below the original sextic surface after
extending constants. Neither reading changes the denominators on
the chart under consideration.

The boundary \(F_6=0\) is geometrically irreducible. Over algebraically
closed constants it is the image of the Fermat cubic
\(\xi^3+\eta^3+\zeta^3=0\) under coordinatewise squaring. The Heron zero
equation makes \(c^3\) the square of a signed sum of square roots of
\(a^3,b^3\), giving the converse. On the nonzero chart the signs are
unique up to overall sign, since flipping a nonempty proper subset
of the three terms would force a term to be zero. Thus the cubic is
the normalization of this plane boundary. The nonzero derivative in
\(c\) makes the surface smooth at the generic point of the boundary.
Any projective surface component must meet \(u=0\) in a curve, so the
irreducible boundary with smooth generic point also proves that the
surface is irreducible. The derivative in \(u\) is nonzero off the
boundary. Its singularities are thus isolated, and the hypersurface
is normal.

On the natural affine chart there is one geometrically irreducible
divisor at infinity. The component count required for Runge already
fails for a fixed integral ring on this model. Adding the exceptional
components above its singular points on a resolution does not supply
Runge functions with poles on each component separately. A rational
function whose only poles are on an exceptional divisor extends across
the image point on the normal projective model and is constant there.
Those exceptional components have Iitaka dimension zero, whereas
Levin's Theorem 4(a) already requires positive Iitaka dimension on
every component. Adding divisors of the cell products would impose
unit conditions on moving root primes. These checks are specific to
the displayed packet model and this boundary divisor.
[Levin, Theorem 4](https://arxiv.org/html/0805.1345#S2)

There is a finite Kummer menu at fixed \(d\). For a rectangle trace \(t\),
put \(\alpha=(t+u^3\sqrt d)/2\) in the quadratic algebra of
\(\sqrt d\). Its norm is \(P^3\), with \(P\) the four-root product.
Outside primes over \(2d\), a non-split prime gives equal conjugate
orders and the norm makes them multiples of three. At a split prime
equal orders also give multiples of three. For unequal orders the
smaller is \(v_p(\alpha-\bar\alpha)=3v_p(u)\), so the larger again
is a multiple of three. The same split reasoning applies if the
quadratic algebra is globally split. Thus
\(\alpha\) belongs modulo cubes to the finite effectively computable
group of classes unramified in valuation outside \(2d\). This follows
from the \(S\)-unit group modulo cubes and the 3-torsion of the
\(S\)-ideal class group. It leaves the actual denominators free:
after choosing \(\alpha=\gamma z^3\) from this menu, the difference
equation is still the homogeneous cubic
\[
             \gamma z^3-\bar\gamma\bar z^3=\sqrt d\,u^3 .
\]
Its signature is \((3,3,3)\), and the rational trace equation
\(t^2=4P^3+d u^6\) has signature \((2,3,6)\).
Both sums of reciprocal exponents equal one. Darmon–Granville's
finiteness theorem for proper solutions requires the sum to be
strictly below one. Their §6 treats these two signatures as
genus-one cases. Coupling to the
third paired product and the other packets is additional
arithmetic, which the single-equation criterion does not use.
[Kummer valuations and class groups](WholeSquareUnitaryMordellLedger.md#prime-support-and-the-role-of-the-quadratic-class-group) · [Darmon–Granville, Theorem 2 and §6](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/paper.pdf)

The projective packet equation by itself has unbounded primitive
height at a fixed coefficient. On the excluded boundary \(a=0\)
and \(d=49\), it contains \(b^3-c^3=7u^3\). The point
\((b/u,c/u)=(2,1)\) gives \((84,756)\) on \(Y^2=X^3-432\cdot49\)
under the difference-of-cubes map. The rational torsion orders
divide six, by good-prime reduction. The order-two condition would
require \(432\cdot49\) to be a cube in \(\mathbb Q\); the displayed
point also misses both order-three abscissa cases. It is
nontorsion. Its multiples return infinitely often to a compact
neighborhood of this positive affine point on the real circle.
Primitive clearing gives \(u\) unbounded as otherwise only
finitely many rationals in that neighborhood have such denominators.
This illustrates the need to retain the positive nonzero packet
conditions and implies no unbounded physical family.
[Mordell torsion argument](WholeSquareHeronRankDensity.md#exclusion-of-an-actual-grid)

The known local all-unit constructions allow unrestricted visible
denominator primes even at fixed \(d\); they are compatible with
primitivity in each local field. The global requirement still
outstanding is to bound the height or support of the four
coordinates of at least one block for a *single* rational physical
grid, or to bound \(u\) by another simultaneous argument. The
qualitative packet count leaves that effective requirement open.
[Existing fixed-twist denominator controls](WholeSquareUnitaryScale.md#local-obstructions-at-fixed-twist) · [Qualitative fixed-twist theorem](WholeSquareHeronFixedTwist.md)

Lean verifies the fraction-height estimates, the five packet
completions, the exact square after inverse clearing, both
physical height inequalities, and the boundary identities.
The number-field and geometric
arguments, the \(S\)-integral theorem and its logarithmic
specialization are written inputs. [Lean](../lean/WholeSquareHeronSmallTwist.lean) · [Pinned audit and exact source SHA-256](../evidence/WholeSquareHeronSmallTwist.kernel.log)
