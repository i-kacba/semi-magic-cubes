# A reduced numerator for the full cube grid

Let \(g\) be the sorted grid of positive integer roots with additive cubes, \(Z=g_{22}\), and \(\Delta\) the product of its six positive axial cube gaps. Each gap occurs on three parallel pairs. Let \(J\) be the product of all eighteen **ordinary** differences on those pairs. Let \(K\) be the determinant of the \(2\times2\) matrix of adjacent mixed root differences, and \(D=\det(g)\). For \(b>0\), define
\[
        N_b=\frac{\Delta^2}{\gcd(\Delta^2,b(KD)^2 J)}.
\]
It is the numerator of \(\Delta^2/(b(KD)^2 J)\) in lowest terms. Its computation uses a single gcd on the grid, with no choice of eligible primes or pivot. [Definitions and proof](../lean/WholeSquareQuarticNumerator.lean)

## Which part still needs an upper bound

The geometric estimate for the six gaps and the determinant comparison imply \(16Z^8(KD)^2J<\Delta^2\). Thus \(16Z^8<b N_b\) for every positive \(b\). On a primitive grid the joint divisibility of the eighteen root differences gives
\[
 N_1\mid E^2,\qquad N_{3^{18}}\mid Q^2
\]
for every eligible choice, where \(E\) is the after-inert cofactor and \(Q\) its split part. The second divisibility uses the joint ramified estimate on the same product \(J\). In particular all prime divisors of \(N_{3^{18}}\) are \(1\bmod3\). A uniform bound \(N_{3^{18}}\le (CZ^3)^2\) would give \(4Z<3^9 C\). For primitive grids the joint bound on the eighteen quadratic norms gives \(16N_1^{10}<3^{120}Z^{239}\). An upper exponent below eight remains open. [Uniform upper estimate](WholeSquareNumeratorNormMedian.md) [Quartic comparison](../lean/WholeSquareQuarticCofactor.lean) · [Joint ramified estimate](../lean/WholeSquareRamifiedCofactorBudget.lean) · [Kernel audit](../evidence/WholeSquareQuarticNumerator.kernel.log)

## A prime missed by a proposed carrier

For a prime \(p\), write \(v_p\) for its valuation. The exact exponent in \(N_b\) is
\[
 \max\{0,\,2v_p(\Delta)-v_p(b)-2v_p(K)-2v_p(D)-v_p(J)\}.
\]
Cancellation on all eighteen ordinary differences takes place before the positive part. For every primitive grid and positive integer \(V\) with \(3^9 V\le4Z^4\), there exists a prime \(p\equiv1\bmod3\) for which
\[
 2v_p(\Delta)>2v_p(K)+2v_p(D)+v_p(J)+2v_p(V).
\]
The prime may depend on the grid and on \(V\). It may already divide \(V\). If at every split prime the reverse weak inequality held for some \(V\le CZ^3\) on each grid, all nine primitive roots would belong to \([1,\lfloor(3^9C-1)/4\rfloor]\). This is an explicit conditional finite range. [Prime exponent, missing prime and finite box](../lean/WholeSquareQuarticNumeratorCenters.lean)

For a cell \(c\), set \(m_c=\sum_{ij}g_{ij}/3-g_c\). The sum is divisible by three, and \(0<m_c<3Z\). Since \(Z\ge342\), every product \(V=m_c m_d\) satisfies \(3^9 V\le4Z^4\). For three cells the same conclusion holds when \(Z\ge132861\), by \(3^9\cdot27=531441\). Both results allow arbitrary choices on each grid and repeated cells. They certify a missing prime power in the **square** of the proposed product after crediting both determinants and all differences. Coverage by higher powers of these products remains open. [Divisibility of the total](../lean/WholeSquareCofactorCenterCRT.lean) · [Height floor](../lean/WholeSquareQuarticCarrier.lean) · [All pairs and triples](../lean/WholeSquareQuarticNumeratorCenters.lean)
