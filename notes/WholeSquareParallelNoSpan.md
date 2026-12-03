# Bounded parallel steps and the far span

Let \(g\) be a sorted positive distinct integer cube-root grid. For the first pair of columns put
\[
 a_i=g_{i1}-g_{i0},\quad H=g_{21}^3-g_{20}^3,\quad
 x=g_{00},\quad b=g_{20},\quad Z=g_{22},\quad k=Z-g_{02}.
\]
Suppose \(a_i\le T\) for at least one row. Then every grid satisfies
\[
 kZ^2<b^3<6(T+1)kZ^2,\qquad
 k^2 Z^4<H^3<12348\,T^9(T+1)^2 k^2 Z^4 .
\]
This determines the role of the extra span in the Heron estimate. At bounded \(T\), bounding the critical quotient \(H^3/Z^4\), bounding \(b^3/Z^2\), and bounding \(k\) are equivalent up to the displayed factors. In particular on \(b^3\le LZ^2\) the span bound follows from the equations. [Lean estimates](../lean/WholeSquareParallelNoSpan.lean)

To prove the first comparison, let \(a=a_0\), \(c=a_2\), \(U=2x+a\), and \(V=2b+c\). Positive mixed differences imply \(c<a\) and \(c\le T\). The common gap gives \(3aU^2+a^3=3cV^2+c^3\), hence \(aU^2<cV^2\). The integer step separation gives \((c+1)(a-c)\ge a\). Thus
\[
 V^2<(c+1)(V^2-U^2)\le4(c+1)(b-x)V
\]
and \(b<2(T+1)(b-x)\). The full outer rectangle identifies \(Z^3-g_{02}^3=b^3-x^3\). Factoring the two cube differences gives the two bounds for \(b^3\). The first-pair expansion then gives \(b^2\le H\le7T^3b^2\), which yields the critical quotient comparison. [Proof](../lean/WholeSquareParallelNoSpan.lean)

## Cases that give a polynomial cutoff

If the product of any two steps on a chosen column pair is a square, the larger of those two steps being at most \(T\) suffices for \(Z^4<T^{21}\). The argument uses the difference of two integral squares and the strict fourth-power gap bound. It applies to all column pairs and, by transposition, all row pairs. This covers the case of three bounded steps where two of their square classes agree, with no restriction on the far span or endpoint ratios. [Square-pair theorem](../lean/WholeSquareParallelNoSpan.lean) · [Integral square-pair argument](../lean/WholeSquareCriticalHeronZero.lean)

For the outer pair of columns there is a stronger result. A single bound \(g_{i2}-g_{i0}\le T\) in row \(i<2\) gives \(3Z<T^3\). Compare that row \(x\) to the last row \(y\) on their common cube offset. The positive secant area is divisible by six and satisfies
\[
 6Z^2\le\operatorname{area}(x,y)Z^2
   <(x_1-x_0)(x_2-x_1)(x_2^2-x_0^2)
   \le 2T^3Z.
\]
Thus three bounded steps for the outer pair give a polynomial bound with just the first row's width. By transposition the same holds for the outer pair of rows. A single outer step in the last row also falls in this case if its ending root is comparable to the first row's ending root, by the propagation estimate below. [Outer-step cutoff](../lean/WholeSquareParallelNoSpan.lean) · [Secant-area estimate](../lean/WholeSquareSecantArea.lean)

In the first pair, if the bounded step is in row zero, mixed-difference positivity bounds all three steps by \(T\). If it is in row \(i\) and \(g_{i1}\le Lg_{01}\), the common cube gap gives \(a_j\le3TL^2\) for every row. The same comparison works for any chosen columns. It uses just the two ending roots, and allows all other endpoint ratios to vary. From one step with no comparability input, the monotonicity bound goes to the bottom step. [Step propagation](../lean/WholeSquareParallelNoSpan.lean)

A perpendicular step supplies another polynomial regime. If \(Z-g_{12}\le L\), the incident-arm bound gives \(g_{21}^3\le45T L Z^2\). The first comparison above yields \(k<45TL\). With all three parallel steps at most \(T\), the two-branch Heron bound therefore gives
\[
 Z\le175000000000000\,(T+45TL)^{71}.
\]
With just one horizontal step at most \(T\) in any row, the critical quotient cap \(12348T^9(T+1)^2(45TL)^2\) gives the polynomial height bound by the critical height theorem. A bounded perpendicular step for rows \(1,2\) in an earlier column also suffices, since the corresponding step decreases towards the last column. [Both polynomial transfers](../lean/WholeSquareParallelNoSpan.lean) · [Critical height theorem](../lean/WholeSquareCriticalGapPolynomial.lean)

## Where the preceding methods stop

The BEG reduction for three parallel steps writes
\[
 (4H-a_0^3)(4H-a_1^3)(4H-a_2^3)
   =27a_0a_1a_2\left(\prod_i(2g_{i0}+a_i)\right)^2 .
\]
The three factors are distinct and the coefficient bound is \(T^9\). The specialization over \(\mathbb Q\) bounds \(\log(4H)\) by \(12^{17172}T^{36450}\). It supplies an effective exponential height bound without any \(k\) hypothesis and uses only the first two columns, followed by \(Z^4<H^3\). The incident-arm estimates use a rectangle reaching the last row or column. Their product includes a perpendicular step. The three-step conclusion bounds the parallel steps polynomially in that input or gives height directly. Substituting it into the Heron bound still requires control of \(k\). The two-sided estimate above identifies the remaining quantitative input when it is absent. [BEG reduction](../lean/WholeSquareParallelExplicit.lean) · [Incident-arm inequality](../lean/WholeSquareFarArmSteps.lean) · [Parallel-step alternative](../lean/WholeSquareFarArmStepsLeading.lean)

For the first adjacent pair, the square-pair argument leaves triples in three distinct square classes. There a zero Heron discriminant would force the product of the first two steps to be a square, so the remaining branch requires a nonzero discriminant. Independent square classes already occur for three genuine positive equal-gap pairs \((72,115),(165,178),(618,619)\), with steps \(43,13,1\). This checks that the two-column arithmetic does not force the shared-square branch. For the isolated fixed triple of steps, the two quadrics at infinity have four points in one rational Galois orbit, so the ordinary rational Runge count cannot supply the needed second orbit. The exact third column introduces two further cubic equations and their simultaneous integer-root conditions. The present argument leaves open a polynomial bound on all full integer grids in this branch, and hence also a global reduction from one bounded step. [Fixed-step Runge calculation and integral example](WholeSquareRungeGapCharts.md)

## Exact controls for the missing implication

For every real \(b\ge2000\), use the fixed steps \(43,13,1\) and \(H=(b+1)^3-b^3\) to choose positive \(x_i\) with \((x_i+a_i)^3-x_i^3=H\) and \(x_2=b\). The bounds \(x_0+43<b/5<x_1\) and \(x_1+13<b/2\) separate the first six roots. Set \(z_i^3=x_i^3+(2b)^3\). All nine real roots give an exact sorted positive distinct grid with \(2b<Z\le3b\), \(b<60k\), and \(Z^4<H^3\). The limits \(x_i/b\to1/\sqrt{a_i}\) and \(z_i/b\to(8+a_i^{-3/2})^{1/3}\) also make every vertical ordinary step grow linearly in \(b\). Thus positivity, additivity, the fourth-power estimate, and fixed integer magnitudes of three parallel steps do not by themselves bound the opposite span. This control uses real roots. [Real witness in Lean](../lean/WholeSquareParallelNoSpanControl.lean)

There is an integral obstruction at two rows. The seed \((u,v)=(1237,343)\) satisfies \(u^2-13v^2=732\), and multiplication of \(u+v\sqrt{13}\) by \(649+180\sqrt{13}\) preserves that equation, oddness and positivity while making \(v\) grow. With \(x=(u-1)/2,\ y=(v-13)/2\), this gives \((x+1)^3-x^3=(y+13)^3-y^3\) and \(x-y\) arbitrarily large. For large \(v\), \(y+13<x\); the proof gives distinct positive roots throughout its iterated family. The opposite ordinary steps \(x-y\) and \(x-y-12\) both grow. These rectangles are primitive since one row contains consecutive roots. The control covers two rows and two columns. The independent third pair and the rationality of the additional roots in a full grid are extra arithmetic constraints. [Pell witness in Lean](../lean/WholeSquareParallelNoSpanControl.lean)

[Compiler pins, SHA-256 and axiom output](../evidence/WholeSquareParallelNoSpan.kernel.log)
