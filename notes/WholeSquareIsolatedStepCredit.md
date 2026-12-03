# Isolated ordinary steps and the weighted square cover

On a sorted positive primitive grid let \(J=h^2s\) with \(s\) squarefree, \(A\) the least square cover of the unscaled \(N_1\), and \(G=\gcd(A,s)\). Put \(D=\det(g)\) and let \(E\) be the least correction in \(A^3J\mid\Delta^3E\). Thus \(E\) contains exactly the primes with \(v_p(J)=1\) and \(p\nmid KD\). Write \(C=\mathrm{cancelled}(g,1)\), \(M=\mathrm{medianQuotient}(g)\), and \(X=C^2M\), the actual weight of the joint numerator estimate. [Exact correction](../lean/WholeSquareQuarticCrossedCredit.lean) · [Weighted numerator](../lean/WholeSquareNumeratorNormCutoff.lean)

## A disjoint partition of the squarefree step support

Each prime of \(s\) belongs to one of three disjoint sets. Write \(j=v_p(J)\).

1. If \(j\ge3\), then \(j\) is odd and \(p\mid h\).
2. If \(j=1\) and \(p\nmid KD\), then \(p\mid E\) and \(p\nmid hX\).
3. If \(j=1\) and \(p\mid KD\), then \(p\mid C\), so \(p^2\mid X\).

For \(j=1\) exactly one of the eighteen steps is divisible by \(p\). On each gap the step gcd and the median quotient are consequently units. The six-gap identity \(\Delta^2(\mathrm{stepGcds})=J(\mathrm{packet})\) now gives \(v_p(\mathrm{packet})=2v_p(\Delta)-1\ge1\). The cancelled gcd sees the lesser of the packet depth and \(2v_p(KD)\). In particular
\[
 s\mid EhC,\qquad J^2\mid E^2h^6 X .
\]
One can assign the odd depths \(\ge3\) to \(\gcd(s,h)\) first and allocate the rest to \(E\) and \(C\). [Lean](../lean/WholeSquareIsolatedStepCredit.lean)

For cutoffs \(L,H>0\), use the first matching branch:

- \(E\le L\) gives \(A^3J\le\Delta^3L\).
- \(E>L,\ h\ge H\) gives \(A^3 H^2\le\Delta^3\), using \(E\mid s\).
- \(E>L,\ h<H\) gives \(X\ge J^2/(E^2H^6)\), which can be substituted in the weighted numerator bound. In particular \(J^2/(E^2H^6)\ge Z^{32}/C_0\) in this branch would give the existing explicit cutoff \(16^{11}Z<3^{120}C_0^5\).

The last branch still depends on \(J/E\). The divisibility allows \(E=J,\ h=X=1\), so large \(E\) alone supplies no large \(X\). The two direct bounds for \(A\) are the minimum of \((\Delta^3E/J)^{1/3}\) and \(3^6 Z^{239/20}G^{1/2}/(16^{1/20}X^{1/4})\). The partition gives \(G^2\le E^2h^2X\) and hence \(A<3^6 Z^{239/20}(Eh)^{1/2}/16^{1/20}\). This last envelope is smaller than the coarse norm envelope \(3^6 Z^{12}E^{1/3}\) exactly when \(E^{10}h^{30}<(16Z)^3\). Using the actual \(X\) retains the full cancellation. [Lean partition and bounds](../lean/WholeSquareIsolatedStepCredit.lean) · [Previous comparison](WholeSquareQuarticCrossedCredit.md)

## A single isolated collision can miss every nonaxial difference

Use the positive integer value table \(1+r_i+c_j\) with \(r=(0,31,999)\), \(c=(0,7,728)\), and the root residues modulo \(31\)
\[
 \begin{pmatrix}1&2&9\\1&10&14\\19&22&12\end{pmatrix}.
\]
The nine simple roots lift simultaneously. The only repeated root residue is the first vertical edge. Its cube gap is exactly \(31\); its quadratic factor is \(3\bmod31\), so its ordinary step has depth one. All other ordinary steps and every nonaxial difference are units. The only axial cube gap divisible by \(31\) joins the first two rows. The two determinants reduce to \(D=17,\ K=25\bmod31\). This gives \(v_{31}(E)=1\) with both \(h\) and \(X\) units in the local budget. The lift and the residue assertions are in Lean. In the corresponding real table the value \(32\) is not an integer cube, so the example concerns the local implication. [Lean isolated lift](../lean/WholeSquareIsolatedStepCredit.lean)

There is a different polynomial test. For a prime of \(E\), in the two nonaligned positions of the colliding row or column pair the two directed root ratios are nontrivial cube roots of unity. Both denominators are units, because a zero root would force its paired root to vanish and give a second aligned step. If the ratios agree, the \(2\times2\) ordinary minor of these positions vanishes modulo \(p\). If the ratios differ, their product is \(1\), so the paired products agree modulo \(p\). Multiplying by the aligned position gives equality of the two triple products on the colliding lines. There are nine possible quadratic minors and six cubic differences of line products. All are nonzero on full sorted positive grids. Their total degree is \(36\), exceeding the ordinary-step product's degree \(18\). [Lean phase test](../lean/WholeSquareIsolatedStepCredit.lean) · [Strict ordinary minors](../lean/WholeSquareTransversalSumNorm.lean)

## A degree barrier for local polynomial carriers

Consider a homogeneous polynomial \(P\) in the nine roots whose reduction is required to vanish at every simple isolated-step profile with unit determinants. Assume \(P\) is nonzero on the projective additive-cube fourfold \(V\). Then its degree is at least eight. For a finite list of polynomials, if at least one must vanish for each profile and their product is nonzero on \(V\), the same lower bound applies to the sum of their degrees.

Over \(\overline{\mathbb Q}\), \(V\) is the degree-\(81\) complete intersection of the four additive cubic equations. Indeed, coordinatewise cubing is finite over the linear additive-value space. The nine linear forms in that space are distinct, so valuations along their nine hyperplanes give independent cubic classes and irreducibility. The open part with nonzero roots is generically reduced by étaleness. For one of the six possible axial cube collisions, the three paired coordinates satisfy \(y_i=\lambda_i x_i\) for \(\lambda_i^3=1\). There are twelve choices with exactly one \(\lambda_i=1\). Each choice gives a distinct degree-\(9\) complete-intersection divisor. After the three linear identifications, its six remaining coordinates form the additive \(2\times3\) cubic model, with two cubics and six independent linear value forms. The six axes and twelve phase choices thus give 72 distinct divisors.

At the generic point of each divisor both determinants are nonzero and exactly the prescribed ordinary root equality holds. For a row collision use the two rows \(x_i,\lambda_i x_i\) and the third row \(z_i\) with \(z_i^3=x_i^3+t\). The three \(z_i\) have distinct cubic classes over the field of the \(x_i,t\), by their distinct simple zeros in \(t\). Hence their linear terms cannot cancel over that field. In \(D\) at least one coefficient of a \(z_i\) is nonzero since the first two rows are not proportional. In \(K\), a nonzero coefficient follows because the three differences \((\lambda_i-1)x_i\) are not constant. Row and column permutations merely change the signs of these determinants, and transposition gives the column case. Different cube values also exclude all other root equalities generically.

If a proposed \(P\) is nonzero at some such generic point, choose an algebraic point in the same open set with \(P\ne0\) and primes splitting completely in a field containing its coordinates and the phases. After removing the finite bad primes, all stipulated units and the nonzero value of \(P\) survive reduction. Perturb the coincident cube-row offset by \(p\), preserving additivity. Hensel gives all nine local roots on the selected phases with exactly the one ordinary step of depth one. Hence a universal local polynomial criterion forces \(P\) to vanish on the entire divisor. Bézout then gives \(81\deg P\ge72\cdot9\), proving the claim. This degree calculation is written. [Geometry of the ordinary-step branches](WholeSquareOrdinaryStepCover.md)

The degree barrier leaves open a carrier of degree \(8\) through \(17\). A degree-\(d\) carrier of bounded coefficients and nonzero value on every full grid would yield \(E\ll Z^d\), hence \(A\ll Z^{12+d/3}\) from the corrected norm estimate. The product of the eighteen actual steps has degree \(18\). The numerical inequalities themselves allow \(A=\Delta=J=E=s\) of order \(Z^{18}\) with \(h=X=1\) and \(N_1=A\). For example one can choose \(J\) as a product of eighteen distinct split primes of order \(Z\), taking their constant fractions of \(Z\) sufficiently small for the size envelopes. This example tests the scalar inequalities without the additive grid equation. A uniform exponent saving still needs control of the size of the exceptional product on actual grids or a stronger relation between \(J/E\) and the height.
