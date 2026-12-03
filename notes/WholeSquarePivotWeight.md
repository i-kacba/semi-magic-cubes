# Mixed step height at all nine pivots

For a pivot \(p=(r,c)\), put its row and column last and list the two complementary indices in increasing order. Write the resulting roots as
\[
\begin{pmatrix}A&B&E\\ C&D&F\\ H&I&W\end{pmatrix}.
\]
The chart need only be ordered on the retained row and column pairs. The lower product through the pivot is \(ADW\), since \(AD<BC\) on the ordered rectangle. Write \(G=G_T\) for the gcd of all six physical transversal products. Put
\[
 k_p=ADW/G,\qquad l_p=BCW/G,\qquad q_p=\gcd(k_p,l_p),\qquad
 w_p=k_p^2/q_p,\qquad \mu=\min_p w_p .
\]
Thus \(w_p=n_pk_p\) with \(n_p\) the reduced numerator of \(AD/(BC)\). Every pair of distinct transversals sharing a cell occurs among the nine pairs. Transposition exchanges the two retained axes and keeps the products and the weight. Reversing the ratio at a pivot replaces the smaller weight \(k_p^2/q_p\) by \(l_p^2/q_p\).

## One bound with the weight and physical centre in the same chart

The relative content is exact in every chart,
\[
\gcd(ADW,BCW)=Gq_p.
\]
Taking the alternating sum of the four other transversals gives the positive integer
\[
J_p=\frac{w_p BC(F-E)(I-H)}{DW}.
\]
Indeed \(G\) divides \(n_p ABC\) times each of \(FI,FH,EI,EH\), using \(n_pBC=(l_p/q_p)AD\) for the last term. The cube differences give \((F-E)F^2<C^3\) and \((I-H)I^2<B^3\). Consequently
\[
 DW(FI)^2<w_p(BC)^4.
\]

Set \(\delta_p=\min(D,W)\), \(U_p=\min(F,I)\), and let \(Z\) always denote the largest root of the original grid. The four lower-right cells of the chart contain \(Z\), and \(D^3+W^3=F^3+I^3\). If \(Z\) lies on the \(D,W\) diagonal, then \(\delta_p^3+Z^2<U_p^3\). If it lies on the \(F,I\) diagonal, then \(U_p^3+Z^2<\delta_p^3\). The extra \(Z^2\) comes from an integral root step from the larger root on the other diagonal to \(Z\). In either case,
\[
 Z^3\delta_p U_p^2<2w_p(BC)^4.
\]
For example, when \(\max(D,W)=Z\), the larger arm \(M=\max(F,I)\) satisfies \(Z^3<2M^3\le2ZM^2\). The second case has \(\max(F,I)=Z<2\max(D,W)\).

At any minimizing pivot this gives the lower bound \(\mu>Z^3\delta_p U_p^2/(2(BC)^4)\), or an upper bound on \(Z^3\) in terms of the same chart data. In the region \(D\le W\) and \(Z\le2U_p\), using \(BC\le D^2\) strengthens it to \(Z^5<8\mu D^7\). If also \(\mu\le B_0\) and \(D^3\le I_0 Z^2\), then \(Z<8^3B_0^3I_0^7\). These hypotheses apply to that minimizing chart. In particular at the diagonal pivots \((0,0)\) and \((1,1)\) the remaining rectangle already contains \(Z\), so its corner \(D=Z\) exceeds \(W\).

## Consequences on escaping primitive grids

Let \(k=T_{\mathrm{id}}/G\) and \(S\) be the smaller of the two adjacent transposition scores. Then
\[
k\le\mu\le k^2.
\]
Every off-diagonal pivot has \(w_p\ge S\), since its lower product is nonidentity. With the genus-four rectangle and abelian integral-point finiteness inputs, every sequence of primitive grids with \(Z\to\infty\) has \(S\to\infty\). Thus any bounded-\(\mu\) subsequence eventually has all minimizing pivots on the diagonal. Comparing the physical centre in a minimizing chart to the centre of a different chart requires an extra inequality.

There is a quantitative restriction even without the finiteness inputs. In the original order write \(d=x_{11}\), \(L=\min(x_{01},x_{10})\), \(U=\min(x_{12},x_{21})\), and \(N_1=n_1k\) for the lower rectangle's actual weight. The right-hand rectangle gives \(dS\le kU\). With \(L<d\), the physical mixed bound gives \(Z^3 U^2<4N_1 d^7\). Therefore
\[
Z^3 S^7<4N_1 k^7U^5,\qquad
\mu>\left(\frac{S^7}{4Z^2}\right)^{1/9}.
\]
The first inequality keeps the smaller arm even in the regime \(U/Z\to0\). For bounded \(\mu\) this gives \(S=O(Z^{2/7})\). The lower bound forces \(\mu\to\infty\) if \(S/Z^{2/7}\to\infty\). Present finiteness results force \(S\to\infty\) without a rate, so bounded \(\mu\) with slower \(S\) remains open on actual grids.

## Real compatibility with exact integral transversal products

Take cubed entries \(R_i+C_j-1\) for the rational vectors
\[
R=(1,1000/3,108386287233688000/19904298914163),\quad
C=(1,16145694169/343640337,246930132544/23041419).
\]
All nine cubes are positive and distinct, and the positive cube roots are strictly ordered along each axis. The anchored root ratios are
\((366/1265,183/1256,13359/48070,3111/47728)\) in row-major order. They come from the three rational points on the difference cubic \(x^3-y^3=7\). In lexicographic permutation order the six transversal products are one positive real factor times the primitive integer vector
\[
 (6222,\ 13359,\ 21505,\ 48070,\ 91688,\ 95456).
\]
A common real homothety makes the six products exactly \(m\) times this vector for any positive integer \(m\). Then \(G=m\), all nine relative gcds are exact, and
\[
 \Delta/G^6=75081812158155813910698743217 .
\]
The exact minimum \(\mu=211548\) is at the pivot \((0,0)\), with \(D=Z\), \(W=x_{00}\), and \(q_{00}=183\). The height tends to infinity and all pairwise root differences grow. Both orientations of the cube interval hold on their corresponding charts for all sufficiently large \(m\), since the gaps between the two cube coordinates grow faster than \(Z^2\). The archimedean inequalities for \(J_p\ge1\) also hold simultaneously because the real quotient expression scales with the square of the root homothety.

The ratio \(x_{10}/x_{00}\) cubes to \(1000/3\), whose valuation at 3 is \(-1\). These models admit no common rational-root scaling. The nine expressions \(J_p\) have only been bounded in these models. Their integrality on genuine integral grids uses coefficients formed from the physical roots. The fixed vector also keeps \(S\) bounded and therefore does not meet the escaping primitive-grid consequence above. It shows that the simultaneous height intervals, exact relative saturation of all transversals, and fixed integral \(\Delta/G^6\) alone give no universal numerical height cutoff or growing lower bound on \(\mu\).

[Integral charts and cutoff](../lean/WholeSquarePivotWeight.lean) · [Real control](../lean/WholeSquarePivotWeightReal.lean) · [Integral kernel](../evidence/WholeSquarePivotWeight.kernel.log) · [Real kernel](../evidence/WholeSquarePivotWeightReal.kernel.log)
