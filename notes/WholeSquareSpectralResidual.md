# The third spectral difference and the full determinant cofactor

Work with a sorted primitive integral grid of positive cube roots.
Write \(\Delta\) for the product of the six physical axial gaps,
\(d_2\) for the second Smith divisor, and \(F=DIBP\) for the scalar
credited before the mixed determinant \(K\). Put
\[
  H=\Delta/d_2^3,\qquad W=KF/d_2^3,\qquad J=\gcd(H,W),\qquad E=H/J.
\]
Thus \(J\) is the credit remaining after the Smith cube in the
determinant-lattice lower bound. Let \(M=G_VG_H\) be the product of
the two axial contents and write \(\Delta=M^3 L\).
The three physical odd differences are \(MX,MY,M(X-Y)\), with
\(X=(z^3-x^3)/M,\ Y=(z^3-y^3)/M\). The two safe spectral denominators
use the numerator \(4ML\). In general \(4ML\) differs from the
post-Smith gap budget \(H=(M/d_2)^3L\).
[Spectral Smith comparison](WholeSquareSpectralSmithOverlap.md)
· [Smith credit and its size floor](WholeSquareDeterminantLattices.md)

## What the third difference adds at every prime

For \(g=\gcd(X,Y)\), both \(\gcd(X,X-Y)\) and \(\gcd(Y,X-Y)\) equal \(g\).
The three quotients by \(g\) are pairwise coprime. The positive
resultant bounds \(g\) by divisibility into the reduced resultant
after dividing by the slope gcd. Its bound on common content is
the same for each of the three pairs.

Take a positive budget \(N\) equal to either \(4ML\) or \(H\), and set
\(C_i=\gcd(N,X_i^2)\) for \(X_i\in\{X,Y,X-Y\}\).
At a prime \(p\) let \(c=v_p(g)\), \(n=v_p(N)\), and let \(e\) be
the excess of the largest of the three depths above \(c\).
The depths are \(c,c,c+e\) in some order. The three credits therefore
have common depth \(u=\min(n,2c)\), with extra depth
\(\min(n,2(c+e))-u\) at just one position. In particular
\[
 \prod_i C_i=\gcd(N,g^2)^2\,C,\qquad C=\operatorname{lcm}_i C_i .
\]
When \(v_p(X)\ne v_p(Y)\), the third difference has their smaller
depth. When they agree, the third direction can collect a private
factor if the two reduced residues agree. It adds coverage at \(p\)
only when \(v_p(X-Y)>v_p(g)\) and the original budget has depth
greater than \(2v_p(g)\). At the tie \(X=Y\), the formal third gcd is
\(N\) and there is no third spectral parameter.

Use \(N=H\) to compare against \(J\) exactly. Write \(j=v_p(J)\),
\(\gamma=v_p(C)\), \(h=v_p(H)\). The portions in \(J\), in \(E\) that
are visible to at least one of the three squares, and in \(E\) missed
by all three are respectively measured by
\[
 v_p(\gcd(J,C))=\min(j,\gamma),\qquad
 v_p(C/\gcd(J,C))=(\gamma-j)_+,\qquad
 v_p(H/\operatorname{lcm}(J,C))=h-\max(j,\gamma).
\]
In particular the exact global factorization is
\[
 E=\frac{C}{\gcd(J,C)}\,
       \frac{H}{\operatorname{lcm}(J,C)} .
\]
This comparison uses the full evaluated determinant credit. A
spectral factor above the determinant credit remains a factor of
\(E\). Bounds on this factor's support or on the common gcd do not
supply a lower estimate for \(J\).
[Exact common gcd, product exponent and cofactor factorization](../lean/WholeSquareSpectralResidual.lean)
· [The two-form resultant and its Bézout reduction](WholeSquareSpectralResultant.md)

## Simultaneous residue calculation on both axes

At a prime power where two rows agree in cube values, let their
common row be \((r_0,r_1,r_2)\). By additivity the remaining row is
\((r_0+b,r_1+b,r_2+b)\). A transversal product of cube values depends
only on the column \(i\) used by that remaining row. It equals
\((r_i+b)\prod_{k\ne i}r_k\), so the difference for columns \(i,j\) is
\[
                   b(r_j-r_i)r_\ell
           \qquad(\{i,j,\ell\}=\{0,1,2\}).
\]
In the physical axes \((0,v,w),(0,h,j)\), the collapse \(v=0\)
gives the three differences \(wj(T+h), wh(T+j), w(j-h)T\) in their
physical order. The other row choices have the same factors with
labels and signs as checked in Lean. Transposition preserves the
three odd permutations and gives all column cases.

The stronger congruences hold directly on the normalized forms.
For example \(\bar v=0\) in the normalized row coordinates gives
\(\bar w\bar j(T+G_H\bar h)\),
\(\bar w\bar h(T+G_H\bar j)\), and \(\bar w(\bar j-\bar h)T\).
In particular the precision does not lose the opposite axis content.
For each prime \(p\) dividing an axial gap, let \(t\) be the depth
of a chosen collapsing gap. Put \(k=t-v_p(G_V)\) for a row collapse.
The normalized cut for each corresponding difference \(X_i\) is
\[
 \min\bigl(v_p(X_i),k\bigr)=
 \min\bigl(v_p(b/G_V)+v_p((r_j-r_i)/G_H)
                +3v_p(\text{complementary root}),k\bigr)
\]
for a row collapse, and with axes exchanged for a column collapse.
This accounts for nonunit cells without choosing cube-root phases.
Only a positive primitive excess produces a nontrivial cut. One
can impose all these cuts at a prime and use the exact common-gcd
congruence for the surviving depths.

The field consequences apply to the normalized cuts even for
\(p\mid M\).

- If \(p\nmid\Delta\), it has zero depth in \(J,E\). The cubic-residue
  condition at a common spectral prime outside \(\Delta\) contributes
  no determinant credit.
- With a primitive excess on only one axis, the three normalized
  cuts vanish exactly at the complementary zero values in the
  repeated physical line. If the opposite content is a unit
  there is at most one such value. If it is a nonunit the whole
  physical line has one common residue. Whenever the repeated
  line has three units all three normalized cuts are units.
  Nonunits confined to the isolated line cannot change this
  conclusion.
- With a primitive excess on both axes one normalized cut vanishes
  automatically. The other two vanish exactly when the repeated
  \(2\times2\) rectangle is zero modulo \(p\). A zero confined to
  the remaining common-line cell does not make the other two
  vanish.

For \(p\mid M\), at least one entire axis is collapsed modulo \(p\)
and all raw differences vanish. If both contents are nonunits,
primitivity forces all nine roots to be units because all nine cube
values have one residue. With one nonunit content, a repeated
zero rectangle extends along that collapsed axis to two entire
zero lines. In that case \(p\mid d_2\), so the raw determinant
credit must be compared with the removed Smith cube before it can
count in \(J\). If a unit pivot attains the smallest
mixed-gap valuation and a primitive axis excess is active, the
previous six-score argument bounds the raw common depth by \(3v_p(M)\).
For a nonunit pivot its cube depth must be retained. These statements
hold in split, inert and ramified characteristics. At inert primes
the existing determinant and rectangle credits apply to \(J\)
independently. At split primes these field computations at the
cube-value level permit different root phases.
[All row and column collapse identities and field tests](../lean/WholeSquareSpectralResidual.lean)
· [Nine-pivot depth bound](WholeSquareSpectralResultant.md)
· Existing determinant gauge and inert credits

## The direct extra credit at a nonunit rectangle

In the double-collision case with repeated block zero and \(p\nmid M\),
the two cross cells are units. For a block in rows and columns
\(0,1\), these are \(g_{02},g_{20}\), since they are the two
nonzero isolated shifts of the common value. If
\(s_p=\min_{i,j\in\{0,1\}}v_p(g_{ij})>0\), every determinant term
has a root in that block, hence \(p^{s_p}\mid D\). A minor through
the two cross cells is a unit. Thus \(p\nmid d_2\), and the root
depth at the block gives \(v_p(J)\ge s_p\). This part uses no split
or inert assumption. Both corresponding axial gaps also have
depth at least \(3s_p\).

Let \(B_\square=\prod p^{s_p}\) over all such primes, allowing the
block to vary with the prime. The factorization across rational
primes gives
\[
 B_\square\mid J,\qquad
 B_\square^4\mid\prod_{i,j}g_{ij},\qquad
 B_\square^6\mid\Delta,\qquad E\le H/B_\square.
\]
If a prime was already credited by another mechanism, this is a
lower bound on its depth in \(J\), not another copy of the factor.
The height theorem \(Z^{88}<E^{27}\) now excludes the explicit
region \(Z^{88}B_\square^{27}\ge H^{27}\) of full grids. A cubic
upper bound in the remaining region still needs
\(J\ge H/(C_0Z^3)\). In particular there is no resulting lower
estimate of order \(\sqrt Z\) from \(B_\square\) or the spectral
resultant alone.
[Nonunit block determinant and post-Smith credit](../lean/WholeSquareSpectralResidual.lean)
· [Full-grid height inequality](../lean/WholeSquareCubicCofactor.lean)

The previous simultaneous Fourier profiles show why no general
factorwise comparison can reverse the accounting. Use the existing
offsets \(R=(0,1,3)\), \(C=(0,4,9)\), both scaled by \(q\), with
cube values \(1\bmod p\) at each prescribed split prime dividing
\(q\). Then \(M=q^2\) and the three normalized cuts modulo \(p\)
are \(23T,17T,6T\), all units at split primes. The existing
Fourier phase choice makes both determinants and the Smith divisor
units, and the inert and single-pair credits contribute nothing.
Consequently the full gap depth at each of those primes survives
in \(E\) and is missed by all three normalized cuts. The profiles
apply simultaneously to any prescribed finite collection of split
primes. An argument using all exact rational cube equations could
still control such moving factors.
[Fixed-shape spectral cuts](WholeSquareSpectralLocal.md)
· [Fourier unit determinants and cofactors](WholeSquareFaceNormChartMinimum.md#local-checks-at-full-depth)

Lean checks the normalized collapsed-row identities, the field tests, the
common gcd, the valuation sum, the exact formula for the actual
post-Smith cofactor, the excluded height region, and the block credit
with the block in rows and columns \(0,1\). The other locations follow by relabeling
rows and columns in the written argument. The global products
follow from the displayed primewise exponents.
[Lean audit](../evidence/WholeSquareSpectralResidual.kernel.log)
