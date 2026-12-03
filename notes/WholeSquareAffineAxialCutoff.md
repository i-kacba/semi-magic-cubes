# An axial gap criterion using the full common step

For a sorted primitive grid of nine cube roots let $Z$ be the largest root, $m$ the smallest, and $D>0$ any common divisor of their differences. Let $H$ be any one of the six positive axial cube gaps. The two inequalities are

$$2D^3<Z-m,\qquad 2^{23}Z D^{99}<H^{18}.$$

In particular, one can choose the gap and the divisor separately for each grid. If the chosen pair always satisfies $H^2\le C D^{11}$ with one explicit constant $C$, every primitive height satisfies $2^{23}Z<C^9$. This upper bound on the gap relative to the step is open. [Lean](../lean/WholeSquareAffineAxialCutoff.lean) · [Kernel audit](../evidence/WholeSquareAffineAxialCutoff.kernel.log)

To obtain the first inequality let $K$ be the determinant of the four adjacent mixed differences and $S$ their sum. The exact congruence gives $D^6\mid K$. Since $K>0$ and $4K\le S^2$ while $0<S<Z-m$, we have $2D^3<Z-m$. [Arithmetic divisibility](../lean/WholeSquareAffineMinorExact.lean) · [Mixed determinant bound](../lean/WholeSquareWeightedSpan.lean)

On either axis the step bound for separate horizontal and vertical divisors, specialized to $D$ in both directions, gives $D^5 Z^4<H^3$. Raising this to the sixth power and multiplying $(2D^3)^{23}<Z^{23}$ by $Z D^{30}$ gives the second inequality. Raising the proposed cap to the ninth power and cancelling $D^{99}$ yields the height cutoff. If all prime divisors of $D$ are $2\bmod3$, it suffices to check divisibility of the six axial cube gaps by $D$ to obtain the common root residue. [Step bound](../lean/WholeSquareRootStepProduct.lean) · [Inert divisors](../lean/WholeSquareInertSpacing.lean)
