# The affine obstruction on all real shapes

Let \(J\) be the product of the eighteen ordinary steps, \(M\) the product of the nine positive ordinary minors, \(\Delta\) the six-gap product, and \(D,K\) the root and mixed-difference determinants. Let \(\mathcal A\) be the positive product of the six affine minors. For the exact paid cofactor \(E=CU\), put \(N=DK/\gcd(\Delta,DK)\) and \(R=\Delta/(E\gcd(\Delta,DK))\), so \(CU/N=\Delta/(DKR)\). [Signed cofactor sums and the five families](WholeSquareAdjugateCofactorBudget.md) · [Paid determinant](../lean/WholeSquareDeterminantPaid.lean)

## An affine estimate with the individual roots retained

For two increasing root columns \(x_i,y_i\) with \(y_i^3-x_i^3=H>0\), use \(u=x_1-x_0\), \(v=x_2-x_1\) and the two positive ordinary minors \(M_{01},M_{12}\). Write \(A=u(y_2-y_1)-v(y_1-y_0)\). Then
\[
\tfrac13 B\ \le A\le 3 B,\qquad
B=uv\left(\frac{M_{01}x_1}{y_1^3}+
                   \frac{M_{12}x_2}{y_1y_2^2}\right).
\]
The term \((x_1/y_1)^2\) separates the two adjacent secant slopes. Clearing each denominator gives a minor times a sum of three root products. The sums are between \(x_1y_1\) and \(3x_1y_1\), and between \(x_2y_1\) and \(3x_2y_1\), respectively. This keeps both terms positive and preserves the estimate when one of the roots tends to zero relative to \(Z\).

For a rectangle \((a,b;c,d)\) with cube gaps \(H=b^3-a^3\), \(V=c^3-a^3\), the exact ordinary-minor identity is \((bc-ad)Q(ad,bc)=HV\). Its complementary norm is between \((bc)^2\) and \(3(bc)^2\). For the positive mixed difference \(\mu=b+c-a-d\) the new bound is
\[
\mu\, b^2c^2d\le 6HV.
\]
Indeed, \(\mu Q(a,c)Q(b,d)=V[Q(b,d)-Q(a,c)]\), and the last norm difference is at most \(6d(b-a)\) because \(d-c\le b-a\). [Lean secant and mixed bounds](../lean/WholeSquareAdjugateShape.lean) · [Exact ordinary minor identity](../lean/WholeSquareCrossNormHeight.lean)

## Comparing all scales

Write the cube values in the form \(g_{ij}^3=g_{00}^3+X_i+Y_j\), with the two sets of axis nodes \(X=(0,V_0,V_0+V_1)\), \(Y=(0,H_0,H_0+H_1)\). Define \(W\) as the maximum of \(g_{00}\) and the four cube roots of the adjacent cube gaps. Then \(W\le Z\le2W\). Let \(w=\log W\). The normalized logs of those five positive quantities are \(t,a,b,c,d\), with the two adjacent gaps on each axis paired together.

All four gap coordinates are at least \(4/9\) by \(600Z^4<H^3\), and the maximum of the five coordinates is one. An integer step in a reading whose upper root is at least \(W\) makes that gap coordinate at least \(2/3\), since \(H=uQ(x,y)\ge y^2\). If the base or either first adjacent gap attains the maximum, there is such a reading of every gap. If the second adjacent gap on one axis attains it, there is such a reading of every gap on the opposite axis. This gives the three admissible alternatives used by the finite test. [Uniform gap lower bound](../lean/WholeSquareSharpAxialGap.lean) · [Normalized conditions](../lean/WholeSquareAdjugateShape.lean)

Use the following expressions first in unnormalized logs, with normalized values obtained by division by \(w\).

- A cell root is represented by the maximum of the base log and the logs of the summands that have entered its two coordinates. Its actual log is between this maximum and the maximum plus \(\log 2\).
- A gap log is three times the log of its cube root for adjacent gaps. The outer gap log lies between three times the maximum of the adjacent coordinates and this lower envelope plus \(\log 2\).
- The step model is its gap model minus twice the model of its larger root. The ordinary minor model is the sum of its two gap models minus twice the sum of the models of \(b,c\) in its rectangle. These follow from the exact cube norm factorizations.
- For an affine minor take the sum of its two ordinary step models and the maximum of the two log terms in \(B/(uv)\) above. Sum the six results to obtain \(A_0\).
- Put \(\mu_0=m_0-r_d\) in each rectangle, where \(m_0\) is the ordinary minor model and \(r_d\) the model of \(d\). Use \(D_0=(6w+3(\mu_{00,0}+\mu_{22,0}))/4\), where the mixed differences are from the lower and upper adjacent rectangles. This averages the log bounds from \(D\le3Z^3\) and \(D\le(9/5)ZK\le(9/5)Z\mu_{00}\mu_{22}\), with weights \(1/4,3/4\). [Root determinant upper bound](../lean/RootHeightCredit.lean) · [Determinant ratio](../lean/WholeSquareDetRatio.lean)
- Use the shorter **adjacent cube gap** on each axis and read its step on the last transverse line. The sum of the two step models is \(u_0\). For example on the first axis the expression is \(3\min(a,b)-2\max(t,a,c,d)\) in normalized coordinates. If the second gap is shorter then the first gap already supplies the lower bound on the larger root in this step. This expression depends only on max and min of the input coordinates.

Write \(S_0\) for the model of \(\log(JM/\Delta)\). The normalized margin
\[
110S_0-83D_0-137A_0-33u_0
\]
is at least \(13\) when the five coordinates range over \(0,4/9,2/3,1\) and satisfy the admissible alternatives. The finite check quantifies over all \(4^5\) tuples.

For a common \(q\) uniformly distributed on \([0,1)\), map each coordinate \(x\) in its level interval \([l,h]\) to \(h\) if \(q<(x-l)/(h-l)\), and to \(l\) otherwise. The map is monotone, fixes the four levels, and has mean \(x\). Every rounded tuple stays admissible because the lower thresholds and at least one coordinate of value one are preserved. The chosen **common** parameter makes all max and min of input coordinates commute with rounding. Thus their expectations give the exact original max and min. The terms \(S_0,D_0,u_0\) are linear combinations of those expressions, with exact expectations. Each term in \(A_0\) additionally takes a maximum of two such linear combinations. Its expectation is at least its original value, because the expectation of the maximum is at least either expectation. The negative coefficient of \(A_0\) now gives a lower bound of \(13\) for the original normalized margin. Homogeneity gives \(13w\) in unnormalized logs. [Finite margin and properties of the rounding map](../lean/WholeSquareAdjugateShape.lean)

## Consequence for the full paid ratio

An ordinary step is at least its modeled value divided by \(2^4\), using \(Q(x,y)\le3y^2\) and \(y\le2\) times its model. A minor is at least its modeled value divided by \(2^6\), using \(Q(ad,bc)\le3(bc)^2\). The gap product is at most its modeled value times \(2^6\). Hence
\[
\log(JM/\Delta)\ge S_0-132\log 2.
\]
An adjacent ordinary step is at most its model. Each of the two affine terms gets at most two binary logs from a minor, one from its numerator root, one from summing the terms and two from the factor three. Thus \(\log\mathcal A\le A_0+36\log 2\). The constant in \(\log D\le D_0+8\log 2\) allows three binary logs per adjacent mixed rectangle and two from \((9/5)Z\le4W\). Assembling these gives
\[
110\log(JM/\Delta)-83\log D-137\log\mathcal A-33u_0
\ \ge\ 13\log W-20116\log 2.
\]

Let \(L,I,F\) denote the logarithmic weights of double-line scales, private ordinary inert digits and all-equal nontrivial stripes. The five families together contribute \(18L+5I+2F\) to \(\log(JM/\Delta)\), at least \(2L+I+F\) to \(\log D\), and at least \(13L+4I+F\) to \(\log\mathcal A\). The double-column packet product divides each vertical step, and the double-row packet product divides each horizontal step. Therefore \(L\le u_0\). These counts permit any allocation across both axes. With the actual prime contributions outside the five families written as \(g_*,s_*,m_*,d_*,a_*\) in the five accounts, cancellation yields
\[
110(s_*+m_*-g_*)\ \ge\
13\log W-20116\log 2+83d_*+137a_*+81I.
\]
In particular a grid whose accounted primes use only the five families has \(13\log W\le20116\log 2\). This gives \(W\le2^{1548}\) and \(Z\le2^{1549}\) on every shape. On this branch \(CU/N\le\Delta\le Z^{18}\le2^{27882}\). Allowing extra factors in determinant or affine support alone preserves the height bound. On unrestricted grids the extra-prime factors satisfy
\[
 (J_*M_*/\Delta_*)^{110}
 \ \ge\ 2^{-20129}\,Z^{13} D_*^{83}\mathcal A_*^{137}\exp(81I).
\]
The latter inequality specifies how much step and minor mass the other prime families must supply. A bound for the full \(CU/N\) requires relating that mass to the exact removed depth \(R\) or to \(DK\). [Aggregate five-family counts](WholeSquareAdjugateCofactorBudget.md) · [Loss calculation and explicit cutoff](../lean/WholeSquareAdjugateShape.lean)

Lean checks the pointwise secant and rectangle estimates, the exact finite margin, the scalar properties of the rounding map, the weighted inequality and its height consequence. The common-parameter averaging argument and the application of the log envelopes to a real grid are written above. [Pinned audit](../evidence/WholeSquareAdjugateShape.kernel.log)
