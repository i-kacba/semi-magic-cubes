# The exact center, crossing divisors and ordinary spans

Let \(t=g_{11}\), \(Z=g_{22}\), and \(m_{ij}\) be the four-root content of the chart omitting row \(i\) and column \(j\). Choose a horizontal arm \(x=g_{1j}\) and vertical arm \(y=g_{i1}\) of the center, with \(i,j\ne1\). Their rectangle has fourth corner \(z=g_{ij}\), and content \(m\).

## Which center factors already occur in the scales

At every integer modulus \(d\), the exact cube equation \(t^3+z^3=x^3+y^3\) gives
\[
 d\mid m\quad\Longleftrightarrow\quad d\mid t,\ d\mid x,\ d\mid y
 \quad\Longleftrightarrow\quad d\mid t,\ d\mid x-t,\ d\mid y-t .
\]
For the forward implication restrict to the three roots, and for the reverse one use \(d^3\mid z^3\). A primitive ordinary slope with \(t\) as its starting endpoint has numerator dividing the corresponding raw root step. Hence a common divisor of \(t\) and the two reduced slope numerators already divides \(m\). The choice of the other endpoint may reverse the sign. If the two numerators are instead cleared at common denominators \(H,V\), with reduced denominators \(h,v\) on the two lines through \(t\), the common divisor divides
\[
 m\,\operatorname{lcm}(H/h,V/v).
\]
The two inflation factors arise from clearing against the opposite lines. A new common factor must come from these denominators, beyond the existing corner content. [Exact modulus and cleared numerator lemmas](../lean/WholeSquareOuterSlopeCenterCredit.lean)

Let \(L\) be the lcm of the four corner contents of rectangles through \(t\). If \(k=v_p(t)\), put \(a=\max(v_p(g_{10}),v_p(g_{12}))\), \(b=\max(v_p(g_{01}),v_p(g_{21}))\). Then
\[
 v_p(L)=\min(k,a,b),\qquad v_p(t/L)=k-\min(k,a,b).
\]
At a depth \(p^e\mid t\) the two complementary cases are that both axes contain a divisible arm or that all arms of at least one axis miss that depth. In the first case some central rectangle has content divisible by \(p^e\). In the second no common divisor of both reduced numerators through \(t\) can supply that depth. The bound for unreduced numerators names the additional denominator factor explicitly. In the two opposite pairs through \(t\), write \(U=m_{00}m_{22}\), \(W=m_{02}m_{20}\), and \(G=\gcd(U,W)\). Each internal pair is coprime. Thus \(L=\operatorname{lcm}(U,W)\), and the actual quotients satisfy
\[
 q_{00,22}q_{02,20}=\frac{t^2}{LG}.
\]
This describes which part of the central root can help the pair bounds, including overlap between the pairs. [Exact prime-depth calculation](../lean/WholeSquareOuterSlopeCenterCredit.lean) · [Crossing divisibility](../lean/WholeSquareOuterSlopeCharts.lean)

## A complete local test of the proposed extra credit

For \(n\ge1\) set \(\lambda=11^n\) and prescribe the additive integer values
\[
 F_{ij}=8\lambda^3+(\lambda^3+1)[(i-1)+3(j-1)] .
\]
The center is the exact cube \((2\lambda)^3\). In \(\mathbb Z_{11}\) choose that root before lifting the other eight. Their reductions modulo \(11\) are the other entries of
\[
 \begin{pmatrix}6&10&7\\2&0&9\\4&1&5\end{pmatrix}.
\]
Their derivatives \(3x^2\) are units, so all eight Hensel lifts exist. The residues are distinct, and the ordinary slope triples are \((4,6,8)\) and \((2,6,10)\) on the two axes. Lean checks the three distinct slopes in every reordering. Every root step, reduced slope numerator, denominator, difference between parallel slopes and corner content is consequently an \(11\)-adic unit. The center has depth \(n\), with no credit in those factors.

The same nine positive prescribed values have real cube roots between \(\lambda\) and \(3\lambda\). On either axis every adjacent cube gap is at least \(\lambda^3\). Factoring the gap bounds each real root step below by \(\lambda/27\). Thus the local cube conditions and a separate real spread comparison allow the proposed common factor to be absent at unbounded depth and all real line spans to be comparable to the maximum. These are compatible local and real data for the same values. A rational lifting condition is still needed. [Complete local control and spacing](../lean/WholeSquareOuterSlopeCenterLocal.lean)

## A second bound for every crossing pair

For a chart \(A\), let \(M_A\) be its largest corner and let \(\mathcal A_A\) be the product of the two ordinary root steps from its lower corner. Normalize all four corners by their exact content \(m_A\). The normalized positive mixed difference is a positive multiple of six, and the mixed-height inequality gives
\[
 3m_A M_A<\mathcal A_A .
\]
In the chart omitting \((0,0)\), this is \(3m_{00}Z<(g_{12}-t)(g_{21}-t)\). For example \(\mathcal A_{00}^2\le C m_{00}^2 Z\) implies \(9Z<C\), independently of the size of the slope budgets.

For any of the 18 crossing pairs \(A,B\), let \(w\) be their shared root and \(q=w/(m_A m_B)\). Put \(F=1\) if either chart contains \(Z\), and \(F=2\) otherwise. Then \(Z w\le F M_A M_B\). With \(J\) the product of the four slope budgets and \(X=\mathcal A_A\mathcal A_B/w^2\), the two bounds are
\[
 Z^2q^2\le F^2J,\qquad 9Z<FqX .
\]
Thus one bound improves as \(q\) grows and the other as it shrinks. Their product in squared form gives \(81Z^4<F^4 J X^2\). The geometry used on the width side is an exact ordinary step bound, so it remains applicable in the range where all slope budgets are large. [Weighted area, cutoff and crossing comparison](../lean/WholeSquareOuterSlopeCenterSpan.lean)

For fixed \(\theta\ge0\), \(C>0\), and \(\epsilon>0\), a sufficient global input is the following estimate in each of two complementary ranges, with one crossing pair selected for the grid. In \(q\le Z^\theta\) it suffices to show \(X\le C Z^{1-\theta-\epsilon}\). In \(q>Z^\theta\) it suffices to show \(J\le C Z^{2+2\theta-\epsilon}\). A separate sufficient joint input is \(JX^2\ll Z^{4-\epsilon}\). These are genuine full-grid estimates and remain open. The local example rules out filling the gap by forcing a common slope or corner divisor at every prime of \(t\), even alongside a uniform real spread test.

## Verification

The current sources were checked in the original environment in pinned Lean 4.33.1. The axiom prints contain only `propext`, `Classical.choice` and `Quot.sound`. The logs include the full source SHA-256 values and the FormalConjectures and Mathlib pins. [Center content kernel](../evidence/WholeSquareOuterSlopeCenterCredit.kernel.log) · [Local and geometric kernel](../evidence/WholeSquareOuterSlopeCenterSpan.kernel.log)
