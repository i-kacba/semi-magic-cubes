# Matched primitive and labelled counts in the Euler cohort

Count sorted positive primitive eight-mark tables with pairwise distinct
values in the moving Euler image. The label records the sorted positions
and the fixed southeast hole. Let \(h_*\) be the real cube root of the
missing value, the maximum value in the sorted chart.
For a completion \(h_*=h_9\), its
integer maximum root. Use \(h_*\) for numerator and denominator below.
The density branch is included **before** its modulo-\(31\) deletion.

The branch in the denominator has the same eight coordinates as the
moving secant chart. For its corner roots \(a,b,c,d\) put \(\mu=3/4\) and
\[
 c_0=\frac{a-b+\mu(c-d)}{2(1-\mu^3)},\qquad
 p=\mu^2+\frac{c-d}{2c_0},\qquad q=\frac{c+d}{6c_0}.
\]
On the positive parameter box \(c_0\ne0,\ q\ne0\) and
\(p^2+3q^2=\mu\). The first four coordinates are exactly
\(c_0(a_E,b_E,c_E,d_E)\). Comparing the sum and difference in each
of the exterior pairs \((u,s)\), \((u_2,s_2)\) gives the same common scale \(c_0\) on the
other four coordinates. The grid order is
\((a,d,u;\ c,b,u_2;\ s,s_2,*)\).
This identifies the whole homogeneous density branch in the
moving surface, including its nonclosing points. Its gcd of eight
roots is one. When the ninth cube exists, the eight-root content
equals the full-root content, and the ninth positive root is unique.
Thus there is one completed primitive ordered grid per successful
shape. The moving-surface upper bound already allows the finite
Euler label choices used here. [Explicit density branch](WholeSquareRarityEulerDensity.md) · [Moving secant bound](WholeSquareRarityMovingEuler.md) · [Normalization](WholeSquareRarityScaleCount.md)

## Vanishing conditional proportion

For \(B\) a sufficiently large integer, let \(S_E[B,2B)\) count the
eligible primitive Euler shapes and \(P_E[B,2B)\) the completed
ones, both in this \(h_*\)-shell. The density construction gives
\(S_E[B,2B)\ge c B\) with \(c=3/(16\,\texttt{lowerCoefficient})>0\).
The bound on the entire
moving completion surface gives
\(P_E[B,2B)\ll B^{7/12}(\log(2B))^{12}\). Hence
\[
 \frac{P_E[B,2B)}{S_E[B,2B)}
       \ll B^{-5/12}(\log(2B))^{12}\ \longrightarrow\ 0 .
\]
The density input uses the cohort with the congruence branch retained.
The thinned Euler denominator and the complement of the Euler image
require separate lower bounds.

## Labelled dilation asymptotic

Let \(p_h\) count completed primitive Euler shapes of integer height
\(h\) in the same convention. If \(N_E(B)\) counts their labelled
positive integer dilations of height at most \(B\), then
\[
 N_E(B)=\sum_{h\le B}p_h\lfloor B/h\rfloor,\qquad
 L_E=\sum_{h\ge1}p_h/h .
\]
Each ray is unique by primitive normalization. The uniform cumulative
bound gives
\[
 \sum_{h>B}p_h/h \ll B^{-5/12}(\log(2B))^{12}.
\]
Indeed on \((2^kB,2^{k+1}B]\) divide the cumulative upper bound by
\(2^kB\) and sum the resulting geometric factor times the logarithmic
polynomial. This proves \(L_E<\infty\). The head floor deficit is
at most \(P_E([1,B])\); the tail deficit is \(B\sum_{h>B}p_h/h\).
Consequently
\[
 0\le L_E B-N_E(B)\ll B^{7/12}(\log(2B))^{12}.
\]
The labelled eligible Euler denominator, using the same real height,
is \(\gg B\log B\). Each sufficiently large dyadic primitive shell
below \(B/2\) contributes \(\gg B\) labelled dilations, using
\(\lfloor B/h_*\rfloor\ge B/(2h_*)\). Thus the labelled conditional
proportion up to \(B\) is \(O(1/\log B)\). The coefficient in the
asymptotic for completed dilations is the reciprocal-height sum \(L_E\).
[Exact dilation identity and deficits](WholeSquareRarityScaleCount.md#linear-labelled-growth-and-smoothing)

## Disjoint exceptional strata and the absolute threshold

Let \(E_i\) be disjoint sets of primitive completions in any larger
decomposition. If
\[
 \#\{g\in E_i:2^j\le h(g)<2^{j+1}\}\le 2^j a_{ij},
 \qquad a_{ij}\ge0,\qquad \sum_{i,j}a_{ij}<\infty ,
\]
write \(a_j=\sum_i a_{ij}\) and \(J=\lfloor\log_2 B\rfloor\). Their
combined reciprocal sum \(L_{\rm exc}\) converges, its tail above
\(B\) is at most \(\sum_{j\ge J}a_j\), and their labelled census
satisfies
\[
 0\le B L_{\rm exc}-N_{\rm exc}(B)
    \le \sum_{j\le J}2^j a_j+B\sum_{j\ge J}a_j=o(B).
\]
The normalized head sum tends to zero by splitting a fixed finite
prefix and using summability on the rest. A common cumulative bound
\(C_i B^\rho(\log(2B))^A\) with \(\rho<1,\ A\ge0\), and
\(\sum_i C_i<\infty\) recovers the corresponding power and logarithmic
error exactly as for Euler. Disjoint certification is needed before
adding labelled contributions. For the residual population,
\(N_{\rm all}=N_{\rm exc}+N_{\rm res}\) is exact. A separate global
asymptotic \(N_{\rm all}=B L_{\rm exc}+o(B)\) would force
\(N_{\rm res}=o(B)\), which excludes every residual ray by the lower
bound \(\lfloor B/h\rfloor\) for a single ray of height \(h\).

A subunit primitive residual bound requires an absolute estimate in
each remaining shell. For the displayed budget that would be
\(2^j a_j<1\) eventually on the residual cells. An abstract ray of
height \(2^j\) in each shell gives \(a_j=2^{-j}\) with a finite
reciprocal sum and a shell count equal to one. The Euler upper bound
grows with \(B\), so Euler completions remain in the primitive census.
Certified nonclosing strata and known finite populations can be removed
using their own proofs. An alternative absolute test uses the residual
labelled contrast \(N_{\rm res}(2B)-2N_{\rm res}(B)\), which credits every
primitive ray in \((B,2B]\) by one and all other rays by a nonnegative
amount. A subunit bound for that contrast needs control at the shell
scale beyond a linear asymptotic.

Lean checks the coordinate bridge, finite ratio transfer with the
exponent \(5/12\), reciprocal shell majorization, the floor deficit,
summable domination and the subunit distinction. The geometric
upper bound and linear dyadic lower bound are inputs from the cited
work. The asymptotic dyadic summations are written deductions.
[Lean](../lean/WholeSquareRarityEulerCohort.lean) · [Pinned audit](../evidence/WholeSquareRarityEulerCohort.kernel.log)
