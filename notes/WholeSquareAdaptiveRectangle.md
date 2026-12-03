# Adaptive width and parallel-edge weights across the nine rectangles

Index a rectangle by its omitted row and column. For its ordered corners \((a,b;c,d)\), let \(s\) be the four-root content, \(W\) its difference-normalized width, \(P,Q\) its two intrinsic side denominators, and \(w=MP\) the product of the two reduced parallel-edge numerators. The \(P\) in the product \(MP\) is a reduced edge numerator. The side denominators \(P,Q\) below refer only to the normalization by \(s\).

## Crossing charts with different maxima

Take any two crossing charts, with scales \(s_1,s_2\), largest entries \(d_1,d_2\), weights \(w_1,w_2\), and shared physical corner \(T\). The scales are coprime and both divide \(T\), so \(q=T/(s_1s_2)\) is a positive integer. If either chart contains the global maximum \(Z\), put \(F=1\). Otherwise the two omitted largest-axis indices belong to different charts. Their maxima are \(g_{12},g_{21}\), and the far adjacent rectangle gives \(Z^3=g_{12}^3+g_{21}^3-g_{11}^3\). In this case put \(F=2\). In both cases \(Z\le F\max(d_1,d_2)\) and \(T\le\min(d_1,d_2)\). The two parallel-edge bounds therefore give
\[
 Zq < 4F w_1w_2 .
\]
This covers all crossing pairs and keeps the actual quotient at their shared corner, including a corner smaller than \(Z\). Since the full difference content divides each opposite-edge gcd, both reduced edge numerators are at most \(W\). Hence \(Zq<4F W_1^2W_2^2\) for the same pair. A uniform bound on either crossing product would be effective. [Parallel-edge estimate](../lean/WholeSquareParallelStepHeight.lean) · [Coverage of the maximum](../lean/WholeSquareOuterSlopeAllCharts.lean) · [New transfer](../lean/WholeSquareAdaptiveRectangle.lean)

Write \(A_i,B_j\) for the two six-root band contents and \(O_{ij}=\gcd(P_{ij},Q_{ij})\). The side formulas give
\[
 P_{ij}=A_iO_{ij},\quad Q_{ij}=B_jO_{ij},\quad
 s_{ij}=\max(A_i,B_j)\min(P_{ij},Q_{ij}).
\]
On a common omitted row the gcd of two distinct \(P\)'s is exactly \(A_i\). On a common omitted column the gcd of two distinct \(Q\)'s is exactly \(B_j\). Any two denominators chosen from crossing charts are coprime, since each of the three denominators divides its chart scale by the pairwise lcm equations. These identities leave the larger band factor in the scale when only the smaller denominator is bounded. An adaptive cap on \(W,\min(P,Q)\) would already give qualitative full-grid finiteness by the one-rectangle theorem. [Nine chart normalizations](../lean/WholeSquareNineCornerCharts.lean) · [Single-rectangle theorem](../lean/WholeSquareRectangleWidth.lean)

If two distinct charts are aligned, their content gcd is the shared band. For a common omitted row \(i\), let \(T\) be a common root. Then \(s_2Q_{ij}=\operatorname{lcm}(s_1,s_2)\mid T\), so \(Q_{ij}\le T/s_2\le d_2/s_2<2w_2\). The common-column case gives \(P_{ij}<2w_2\). Also \(W_1\) is at most the largest primitive corner of the first chart, which is \(<2w_1\). Hence even a product bound on any two distinct weights would give qualitative finiteness. Crossing pairs give the explicit bound above, and aligned pairs give a width and side-denominator cap on the same chart.

## A single adjacent-gap ratio detects both escapes

Set \(h=b-a,\ k=c-a,\ \delta=b+c-a-d>0\). Let \(x,x'\) be the coprime positive numerators of \(h,d-c\) after dividing by their gcd \(U\), and \(y,y'\) the corresponding pair for \(k,d-b\) after dividing by \(V\). Then \(\delta=U(x-x')=V(y-y')\), with both differences positive. Consequently
\[
 \frac hk=\frac{x(y-y')}{y(x-x')}.
\]
Both integers in this representation are at most \(xy=w\). Independently, dividing \(h,k\) by the full difference content gives two positive integers at most \(W\) representing the same ratio. Thus if \(h/k\) lies outside the finite set of fractions representable by two positive integers at most \(B\), both \(W\) and \(w\) exceed \(B\). The weight implication uses positivity of the mixed difference and applies to an ordered array with a surrogate ninth entry. All nine ratios are determined by the eight non-southeast entries because each ratio uses the northwest, northeast, and southwest cells of its rectangle. [Ratio lemmas](../lean/WholeSquareAdaptiveRectangle.lean)

## Simultaneous eight-root obstruction

Use the fixed corners \((1,9;10,12)\) and two rational elliptic pairs
\[
 Y^3-X^3=728,\qquad V^3-U^3=999,\qquad
 \begin{pmatrix}
 1 & 9 & U\\
 10 & 12 & V\\
 X & Y & *
 \end{pmatrix}.
\]
On the connected real elliptic factors, the rational nontorsion points \((1,9)\) and \((1,10)\) each generate a dense subgroup. Take compact intervals with interiors around \(X=20,\ U=30\), with the upper roots determined by their positive real cube values. At the reference real point all eight roots and the true real ninth root \(z_*=(X^3+U^3-1)^{1/3}\) are positive, ordered and distinct. Shrink the intervals to keep these properties and to keep all nine mixed differences strictly positive. Positivity on a real cube rectangle follows from \((a+h+k)^3-(a+h)^3-(a+k)^3+a^3=3hk(2a+h+k)>0\). The density input is the established one for the same two gap cubics. [Nontorsion and real density](single_gap_limits.md) · [Existing fixed-gap construction](WholeSquareRungeSixScore.md)

The same construction works for any fixed positive primitive rectangle with four distinct roots. The two positive corner pairs on its gap cubics are nontorsion by the same general argument. Choose the moving real points sufficiently far beyond the original rows and columns, and separated from each other. The four affine denominator transports and the four disjoint moving-gap ratios use the original integer corner constants. The checked transfer is stated for arbitrary integer corners.

For a prescribed cap \(B\), choose the horizontal pair with \(P=\operatorname{den}(X)>B\). The bounded interval and a denominator cap would supply only finitely many rational points on that factor. Fix this pair. Then choose the vertical pair with \(Q=\operatorname{den}(U)>B\). In the four side rectangles adjacent to the fixed base, the gap ratios are \(2/(X-10),8/(X-1),(U-9)/3,(U-1)/9\). Membership in the finite ratio set would bound \(P\) or \(Q\), since clearing the denominator of the ratio or its reciprocal clears the corresponding affine function with integral coefficients.

In the four rectangles containing the unknown, the ratios are
\[
 (U-1)/(X-1),\quad (U-9)/(Y-9),\quad
 (V-10)/(X-10),\quad (V-12)/(Y-12).
\]
Once \(X,Y\) are fixed, each of these conditions of membership in the finite set excludes only finitely many vertical points. Either \(U\) or \(V\) is fixed by such a condition and the other is uniquely recovered by cubing. For this fixed \(X\), the actual rational ninth-root solutions in the positive distinct chamber are also finite by the earlier smooth-sextic slice. For the family exhibiting the obstruction, discard those finitely many vertical points. No numerical search or new local residue certificate is needed. [Finite exact ninth-root slice](../lean/WholeSquareRectangleWidth.lean)

Equal-denominator transport along an integral cubic gap gives \(\operatorname{den}(Y)=P,\ \operatorname{den}(V)=Q\). Clear the eight roots by \(s=\operatorname{lcm}(P,Q)\). This is the actual reference content, because the fixed entry \(1\) becomes \(s\). The eight cleared roots are primitive by minimality of \(s\). Take the integer nearest to \(s z_*\) as a surrogate. Its normalized error is at most \(1/(2s)\). Taking the denominators large keeps all strict real ordering and mixed-difference inequalities. By the ratio argument, all eight nonreference widths and weights exceed \(B\). The reference chart has both side denominators above \(B\). Every pair of distinct charts has weight product above \(B\), since at least one is a nonreference chart and the other weight is a positive integer. In particular this obstruction applies simultaneously to every placement of a crossing pair and to the adaptive width and side-denominator cap. The exact crossing content product still divides the shared corner on these eight-root arrays, by the known erasure lemma. [Erasure lemma](../lean/WholeSquareOuterSlopeChartDefect.lean) · [Simultaneous transfer in Lean](../lean/WholeSquareAdaptiveRectangle.lean)

## The arithmetic denominator diagram can also hold

The same escaping family can be chosen with \(\gcd(P,Q)=1\) and with the exact simple denominator diagram on all nine charts. For the concrete corners \((1,9;10,12)\), choose the horizontal pair \(2\)-adically near \((1,9)\) and the vertical pair \(3\)-adically near \((1,10)\), keeping both pairs integral at \(2,3,5\). After choosing the horizontal pair, also keep the vertical pair integral at every prime of \(P\). The real density persists under these finitely many local point restrictions by restricting the multiple of the marked point to one residue class. Thus the same finite exclusions of gap ratios and genuine ninth points still apply. [Real density with local neighborhoods](WholeSquareRungeSixScore.md#a-simultaneous-eight-cube-control-at-arbitrary-prescribed-finite-precision)

For this variant take the real intervals around a configuration with \(z_*=n=180\) and \(X=20\), choosing \(U=(n^3+1-X^3)^{1/3}\). This configuration is strictly ordered and distinct. Use \(s=PQ\) and the surrogate \(z=ns+1\), so its normalized value is close to \(n\), and \(\gcd(z,s a)=1\) for each fixed corner \(a\in\{1,9,10,12\}\). The strict inequalities persist on small intervals and for large \(s\). The four charts through the surrogate now have content one. The two other charts with omitted column \(2\) have content \(Q\): after dividing by \(Q\), their gcd divides the gcd of their two fixed corner coefficients, which is \(1\) or \(2\), and the moving numerator is odd. The two other charts with omitted row \(2\) have content \(P\) by the same reasoning, using the \(3\)-adic unit condition. The reference content is \(PQ\).

More explicitly, set \(A_2=P,\ B_2=Q\), and \(A_0=A_1=B_0=B_1=1\). These are the six actual band contents, since every other band includes the surrogate and at least one base corner. Direct reduction of the relevant root ratios gives
\[
  s_{ij}=A_iB_j,\qquad P_{ij}=A_i,\qquad Q_{ij}=B_j,\qquad R_{ij}=s_{ij}.
\]
In each one-sided chart the indicated moving endpoints are coprime to its scale by reducedness and \(\gcd(P,Q)=1\). Thus the side, center and cross-chart content formulas, including the three pairwise lcms, already hold on this variant. The proof of this arithmetic example is written here. The ratio and exact-residual implications used on it are checked in Lean. No local cubeness condition on the surrogate is used.

## The exact missing constraint

For the cleared values the missing integer is
\[
 N=(sX)^3+(sU)^3-s^3.
\]
It must be the cube of an integer \(z\). In each of the four rectangles meeting the hole the same defect \(z^3-N\) equals
\[
 3hk(2a+h+k)
 -\delta\bigl((a+h+k)^2+(a+h+k)z+z^2\bigr),
 \qquad\delta=a+h+k-z .
\]
The shared equality to zero is the part of the argument that needs the ninth rational root. An approximation to \(z_*\) supplies all the ratio comparisons and strict mixed inequalities above. Bounding either adaptive invariant on genuine full grids still requires an arithmetic upper estimate using this exact cube condition. [Kernel record](../evidence/WholeSquareAdaptiveRectangle.kernel.log)
