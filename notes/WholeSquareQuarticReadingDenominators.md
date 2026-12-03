# Physical denominators of the quartic numerator

Let \(g\) be a sorted positive primitive integral root grid and \(Z=g_{22}\). Write
\(N=\Delta^2/\gcd(\Delta^2,3^{18}(K\det g)^2J)\), with \(J\) the product of the eighteen ordinary axial differences. The existing divisibility \(N\mid Q_{\rm split}^2\) confines its support to primes \(p\equiv1\bmod3\). The ramified prime and all inert primes already have zero residual depth. [Quartic numerator](../lean/WholeSquareQuarticNumerator.lean)

## What the actual denominators capture

At pivot root \(t=g_{ij}\), the denominator of \((g_{rc}/t)^k\) has depth \(k(v_p(t)-v_p(g_{rc}))_+\). For \(k>0\) the lcm over the nine roots is exactly \(t^k\), since for every \(p\mid t\) some root is a \(p\)-unit by primitivity. Every individual square reading
\((g_{rj}^2+g_{ic}^2-t^2-g_{rc}^2)/t^2\) and every normalized complementary alternating reading has reduced denominator dividing \(t^2\). The gcd of the nine complementary denominators is \(1\), since a prime in the gcd would divide every pivot. The four-arm denominator of the \(Q_{ij}\) reading divides the product of the four physical arm cubes. [Lean](../lean/WholeSquareQuarticReadingDenominators.lean)

Let \(D_*\) be the lcm of any chosen collection of these reduced denominators. A reading \(S/T\) contributes denominator depth \((v_p(T)-v_p(S))_+\) when \(S\ne0\), and zero when \(S=0\). For \(Q_{ij}\) the raw numerator is the product of its four incident cube gaps. In particular every prime at which all nine roots are units has \(v_p(D_*)=0\), even after adding the sixth powers of every pivot root. Root-power denominators pooled over all pivots have exactly the support of the nine roots. Their lcm across distinct pivots can cost more than a single sixth power.

For any positive integer denominator budget \(D\), put \(G=\gcd(N,D)\) and \(R=N/G\). Then \(v_p(R)=(v_p(N)-v_p(D))_+\). A prime with nine unit roots retains all its \(N\)-depth. Taking \(D=t^6\) gives the square of the full common denominator for the normalized cubes in one frame. It leaves the unconditional floor
\[
 16Z^2 < 3^{18}R,
\]
because \(16Z^8<3^{18}N\) and \(G\le t^6\le Z^6\). The exact remaining inequality for any budget is \(GR\le C^2 Z^6\), or equivalently
\[
 \sum_{p\equiv1\bmod3}\big(2v_p(\Delta)-2v_p(K)-2v_p(\det g)-v_p(J)-v_p(D)\big)_+\log p
 \ \le\ 6\log Z+2\log C-\log G .
\]
For a proof by divisibility into \(D\) alone, every summand would have to vanish. [Lean](../lean/WholeSquareQuarticReadingDenominators.lean) · [Quartic cutoff](../lean/WholeSquareQuarticNumerator.lean)

## Unit primes and an ordinary diagonal

The existing family at \(31\) lifts all nine roots with two cube gaps of depth \(n\), on different axes. All other gaps have depth zero. Every root and ordinary step, \(K\), \(\det g\), and all nine complementary square numerators reduce to units. Both the pivot-power and the four-arm physical denominators therefore have zero depth, while \(v_{31}(N)=4n\) in the local budget. For the associated positive real table \(Z_{\mathbb R}^3=1728+93\cdot31^n\), so \(31^{4n}/Z_{\mathbb R}^6\) grows unboundedly. This profile concerns compatible local lifts and a positive real value table. [Existing lift](../lean/WholeSquareCofactorPivotLocal.lean) · [Lean comparison](../lean/WholeSquareQuarticReadingDenominators.lean)

There is an integral carrier for the shared depth in this profile. In a rectangle \((a,b;c,d)\), suppose \(p\ne3\), all roots and four ordinary steps are \(p\)-units, and \(p^s\) divides both perpendicular cube gaps. The four residues solve the same cubic. At least two coincide, and the step hypothesis forces that pair onto one of the two diagonals. If the coincident roots are \(x,y\), then \(x^2+xy+y^2\equiv3x^2\pmod p\) is a unit. Consequently \(p^s\mid x-y\). The carrier is an ordinary nonzero integer of size less than \(Z\) on a full grid.

The reciprocal \(1/Q_{ij}\) uses a gap denominator. In the local family the largest reciprocal denominator depth is \(2n\), since a pivot can include both deep gaps. Its square captures the local \(4n\), whereas the reciprocal at the pivot omitting both has depth zero. On an integral grid the direct upper bound for the squared reciprocal denominator is \(Z^{24}\), from the four incident gaps each smaller than \(Z^3\). A reciprocal reading would need a further reduction to reach the cubic cutoff. [Exact gap and arm formula](../lean/WholeSquarePivotDenominatorBalance.lean) · [Local pivot depths](../lean/WholeSquareCofactorPivotLocal.lean)

For split primes with just those two gaps of depths \(h,v>0\), the common depth \(\min(h,v)\) can thus be assigned to one of the two diagonals. The raw numerator depth \(2(h+v)\) is \(4\min(h,v)+2|h-v|\). If all selected primes use the same rectangle and \(h=v\) at each, their contribution to \(N\) is bounded by the fourth power of the product of the two ordinary diagonals, hence by \(Z^8\). If the repeated diagonal is also fixed, their contribution is below \(Z^4\). The local family at \(31\) exhibits the latter congruence, so this integral constraint explains why its positive real scale cannot come from an integral grid for large \(n\). A uniform cubic cap still requires an estimate that combines the contributions across different diagonals, controls the excess or single-axis depth, and covers any residual depth at primes dividing roots or steps. [Lean diagonal transfer](../lean/WholeSquareQuarticReadingDenominators.lean)
