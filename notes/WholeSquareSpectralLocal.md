# Simultaneous growth of the six spectral denominators

For a sorted additive value table, write \(U_\sigma=\prod_i F_{i,\sigma(i)}\)
for its six raw transversal products. On a full cube grid these are the
cubes of the raw transversal scores. The denominators of \(4\Delta/(U-V)^2\)
are independent of the sign used for the parity branch. We use both parity
triples, with three unordered pairs in each.

The two physical charts with common endpoint \(z\) use the signed negative
parameter and always lie in \((-1,0)\) on a full grid. One uniformly bounded
denominator among those two charts would give a finite parameter menu.
Equivalently, for a nonzero difference \(d\) and integer \(M>0\),
\[
 \operatorname{den}(4\Delta/d^2)\mid M
 \quad\Longleftrightarrow\quad d^2\mid 4M\Delta .
\]
Thus a uniform upper bound \(B\) for the smaller denominator is equivalent
to one fixed \(M\) with this divisibility for some safe pair on every
grid. In one direction take \(M=\operatorname{lcm}(1,\ldots,B)\), and in
the other direction take \(B=M\). For any prime \(p\) the exponent to be
controlled is
\(\max(2v_p(d)-v_p(4\Delta),0)\). For full cubical grids
\(d=z^3-x^3=(z-x)(z^2+zx+x^2)\), or the analogous expression with \(y\).
The missing step is a uniform constraint on the excess from these
actual rational transversal roots. The controls below preserve the entire
positive additive table and local cubeness at any prescribed finite set.
[Physical spectral charts and finiteness input](../lean/WholeSquareSpectralDenominator.lean)

## Fixed gaps and one integer cube

Choose a finite set \(S\) of rational primes and put
\[
 q=9\prod_{p\in S}p,\quad T=(1+qt)^3,\quad
 F_{ij}=T+q(R_i+C_j),\qquad R=(0,1,3),\quad C=(0,4,9).
\]
Here \(t\) is any integer at least two. The offsets are \(0,4,9;1,5,10;3,7,12\),
so all nine values are positive and distinct. The cells \(T,T+q\) have gcd
one since \(T\equiv1\bmod q\), whence the value table is primitive. The
first cell is an exact integer cube. The other eight values lie strictly
between consecutive integer cubes: with \(n=1+qt\) we have
\(F_{ij}\le n^3+12q<(n+1)^3\). A rational number whose cube is an integer
has integer denominator one, so these eight cells have no rational roots.

At each \(p\in S\setminus\{3\}\), all cells are \(1\bmod p\) and Hensel at
\(1\) gives all nine roots in \(\mathbb Z_p\). At \(3\) the cells are
\(1\bmod9\). For \(1+9a\), the cube of \(1+3a\) agrees modulo \(27\),
and the derivative has valuation one, so the strict Hensel inequality
holds. All cells also have positive real roots. The local roots are
chosen in the indicated fields on the same nine integer values.
[Simultaneous local cube theorem](../lean/WholeSquareSpectralLocal.lean)

## All six pairs and the physical ordering

Both parity triples have the common polynomial part \(T^3+17qT^2\).
List the transversals in column order \(012,120,201\) for even and
\(021,102,210\) for odd. Their remaining coefficients, in units of
\(q^2T,q^3\), are
\[
 ((60,0),(82,120),(79,63)),\qquad
 ((70,0),(64,48),(87,135)).
\]
Write these scores as \(E_0,E_1,E_2\) and \(O_0,O_1,O_2\). The three even
differences \(E_1-E_0,E_2-E_0,E_1-E_2\), after division by \(q^2\), are
\(22T+120q,\ 19T+63q,\ 3T+57q\). The three odd differences
\(O_0-O_1,O_2-O_0,O_2-O_1\) give
\(6T-48q,\ 17T+135q,\ 23T+87q\). The changing sign of the first odd
pair at \(T=8q\) is outside the chosen range \(T\ge16q\).
In that range the physical ordering is
\[
 E_0<O_1<O_0<E_2<E_1<O_2.
\]
In the physical notation \(x^3=O_1,\ y^3=O_0,\ z^3=O_2\), so the last
two differences are the two safe pairs themselves.

The six physical gaps are \(q,2q,3q,4q,5q,9q\), so \(\Delta=1080q^6\).
The signed second-symmetric difference of the parity triples is exactly
this same integer for every \(T\). For each pair let \(L=(U-V)/q^2\) in
the ordering just given. We have \(L\ge3T\) and
\[
 \frac{4\Delta}{(U-V)^2}=\frac{4320q^2}{L^2},\qquad
 \operatorname{den}\!\left(\frac{4320q^2}{L^2}\right)
   =\frac{L^2}{\gcd(4320q^2,L^2)}
   \ \ge\ \frac{T^2}{480q^2}.
\]
Thus the minimum over all six denominators tends to infinity at the
fixed value of \(\Delta\). The parameters themselves tend to zero.
Both signed safe parameters remain in \((-1,0)\) for \(T\ge16q\),
by their two larger slopes.

The rotation construction in the moduli argument fixes the *sum* of the
two variances divided by the signed invariant and therefore fixes the
aggregate. This family fixes the signed invariant and the *difference*
of the variances. It gives simultaneous denominator growth with
local cube roots and primitive integral values. The sum of the variances
grows in this family, as does the moduli aggregate. These are distinct
controls on potential arguments using aggregate identities.
[Moduli aggregate and its rotations](../lean/WholeSquareSpectralModuli.lean)

## Two integer cubes with varying gaps

Keeping the positive gaps fixed while \(T\) tends to infinity eventually
excludes a second integer cube by the consecutive-cube bound. To retain
two exact cubes, choose \(m=9\prod_{p\in S}p\), set \(n=1+mt\), and use
\[
 T=n^3,\qquad q=(n+m)^3-n^3=m(3n^2+3mn+m^2).
\]
Then the first column starts with \(n^3,(n+m)^3\). The integers \(n,n+m\)
are coprime, since \((1+t)n-t(n+m)=1\). Their cubes are coprime, as are
\(T,q\), so the same primitivity proof applies. All values are
\(1\bmod m\), giving the same simultaneous local roots. For \(t\ge112\),
we have \(n\ge112m\), \(q\le7mn^2\), and \(T\ge16q\). The same
denominator estimate now gives
\[
 \min_{U,V}\operatorname{den}\!\left(\frac{4\Delta}{(U-V)^2}\right)
   \ge \frac{n^2}{23520m^2}.
\]
This construction imposes two actual rational roots while the gaps vary.
The fixed-gap construction supplies the result at fixed \(\Delta\).
Neither construction gives a rational grid of nine cubes.

Lean checks the additive value equation, distinctness, primitivity,
the signed invariant, the six differences and their common lower bound,
the ordering, the simultaneous finite-place construction, and the two
cubical cells and denominator bound in the varying-gap construction.
[Lean](../lean/WholeSquareSpectralLocal.lean) · [Lean audit](../evidence/WholeSquareSpectralLocal.kernel.log)
