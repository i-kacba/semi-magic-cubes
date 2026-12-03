# Deterministic counts in the real cusps

Use sorted primitive positive integral grids and an integer height interval \(I=[Z,Z+H)\subseteq[Z,2Z)\), \(Z\ge2,\ 1\le H\le Z\). Write \(X=g_{22}\), \(a=g_{21}-g_{20}\), \(b=g_{22}-g_{21}\), and \(E=a+b\). Let \(T_0\) bound the maximum \(g_{02}\) of the **first** row. When both first rows are small, \(C\) is the gcd of their six roots and \(D\) is its part supported on \(p\equiv2\bmod3\). All bounds count actual grids or finite sets of labels covering them. [Verified inert spacing](../lean/WholeSquareRarityCusp.lean) · [Lean count](../lean/WholeSquareRarityCuspCount.lean)

## Exact height and step labels

The outer cube span equals the first-row cube span, so
\[
  EX^2<X^3-(X-E)^3=g_{02}^3-g_{00}^3.
\]
At a fixed \(X\) the two steps determine the bottom row. Its first cube gap \(K=(X-b)^3-(X-b-a)^3\) is then fixed. Each upper row is specified by a positive divisor \(d\) of \(K\), its first ordinary step. The equation \(K=d(3z^2+3dz+d^2)\) has at most one positive start \(z\). The third coordinate is fixed by the second cube gap, using strict cube monotonicity. There are at most \(\tau(K)^2\) grids per bottom label, with no factor for interchanging the upper rows.

The Lean count assumes \(D^3\mid a,b\) and \(D\mid g_{00}\), with \(D=1\) allowed without a content condition. The cutoff and divisibilities for the two-row inert content are available together from the verified joint cutoff. Set
\[
 L_D(X)=\left\lfloor\frac{(T_0^3-D^3-1)_+}{D^3X^2}\right\rfloor,
 \qquad M(T_0)=\max_{1\le k\le T_0^3}\tau(k).
\]
The \(-1\) comes from strict integral inequality. The two positive integers \(a/D^3,b/D^3\) sum to at most \(L_D(X)\). Their cutpoints \(a/D^3-1,(a+b)/D^3-1\) form a two-element subset of \(\{0,\ldots,L_D(X)-1\}\). The Lean injection uses the height offset, those two cutpoints and the two divisor indices. In particular
\[
 N_I(T_0;D)\ \le\ M(T_0)^2\sum_{X\in I}\binom{L_D(X)}2
     \ \ll_\epsilon\ Z^\epsilon H\,\frac{T_0^6}{D^6 Z^4},
 \qquad 1\le T_0\le 2Z .
\]
The parametrization covers the first-row stratum at \(D=1\) even if the second row has height comparable to \(Z\). In the six-root content stratum one can choose the exact \(D\) for each grid, so counting by \(D\) gives disjoint classes.

There is a tighter integer span cap. When \(c\mid g_{0j}\) for all \(j\), put \(\Theta=(c\lfloor T_0/c\rfloor)^3-c^3\). The stratum is empty if \(\lfloor T_0/c\rfloor<3\), or \(<6\) if both rows have the same cap and content. Otherwise define
\[
 W_c(X)=X-\min\{r\in\mathbf Z_{\ge1}:r^3\ge X^3-\Theta\}.
\]
After just bottom positivity and the cube-span cap, the exact number of step pairs is \(\binom{\lfloor W_c(X)/D^3\rfloor}2\), interpreted as zero if the upper binomial index is below two. There are no admissible bottom rows when \(X\le2D^3\), or when
\[
 X^3-(X-2D^3)^3=6D^3X^2-12D^6X+8D^9>\Theta.
\]
This gives leading constant six at the discrete onset for fixed \(D\). Equality in the cube-span cap stays eligible. The coarser Lean bound may retain invalid bottom rows as labels. [Injection and exact minimum span](../lean/WholeSquareRarityCuspCount.lean)

## First-row content at nonunit heights

Let \(D_0\) be the inert part of the gcd of just the first row. If \(p^k\mid D_0\), every difference \(X^3-g_{2j}^3\) is divisible by \(p^{3k}\). At an inert prime the step valuation plus \(2\min(\nu_p X,\nu_p g_{2j})\) equals the cube-gap valuation. It is also at least that minimum. Hence the step valuation is at least \(3k-2\min(k,\nu_p X)\). The resulting joint modulus for both consecutive bottom steps is
\[
       D_0^3/\gcd(D_0,X)^2 .
\]
This includes nonunit heights. For two common small rows the bottom is a unit at every \(p\mid D\) on a primitive grid, recovering \(D^3\). [Inert valuation identity](../lean/NonunitGapDeterminant.lean) · [First-row modulus](../lean/WholeSquareRarityCuspCount.lean)

Write \(W=T_0^3/Z^2\). Summing the per-height count for exact \(D_0\) gives
\[
 N_I(T_0;D_0\text{ from one row})
 \ll_\epsilon Z^\epsilon W^2D_0^{-6}
                \sum_{X\in I}\gcd(D_0,X)^4 .
\]
The sum is at most \(\sum_{d\mid D_0}d^4(1+H/d)\le\zeta(3)(D_0+H)D_0^3\). In the full dyadic window \(D_0\le T_0\le2Z\), giving \(O_\epsilon(Z^\epsilon ZW^2/D_0^3)\). Thus \(D_0\ge Y\) costs \(O_\epsilon(Z^\epsilon ZW^2Y^{-2})\). The two-row unit tail \(D\ge Y\) gives \(O_\epsilon(Z^\epsilon H W^2Y^{-5})\), from summing \(D^{-6}\). The preliminary cutoffs are \(2D_0<W\) and \(2D^3<W\), respectively. The majorants converge even if one sums over all positive integers satisfying the cutoff.

## Full content and split primes

For the three outer roots \(x,y,z\), put \(a=y-x,b=z-y\), \(f=y^3-x^3\), \(h=z^3-y^3\), and \(Q=a^2+ab+b^2\). The exact integral identity is
\[
 ab(a+b)Q=3b(a+b)f+(2x+2y-z)(bf-ah).
\]
Consequently the cube of the **full first-row content**, even with no second-row cap or unit hypothesis, divides \(ab(a+b)Q\). Using \(4ab\le E^2\) and \(Q\le E^2\) gives \(4C^3\le E^5\) for any positive common divisor \(C\) of the first row. In particular \(T_0>4^{1/15}C^{1/5}Z^{2/3}\). All content, including its split part, is bounded when \(T_0\ll Z^{2/3}\). No distribution of arguments in a number field is assumed. [Lean content identity and bound](../lean/WholeSquareRarityCuspCount.lean)

For the exact two-row content \(C\) and its inert part \(D\), write \(a=D^3a',\,b=D^3b'\). The cube of \(C/D\) divides \(a'b'(a'+b')(a'^2+a'b'+b'^2)\), since it is coprime to \(D\). Thus \(C/D\ll(W/D^3)^{5/3}\). The other prime factors are bounded at any fixed normalized step-span cap \(W/D^3\).

For the common content \(C\) of two rows, every bottom root is a unit at every prime of \(C\) by primitivity. At a split \(p^k\parallel C\) their ratios to the maximum lie in the three cube-root-of-unity classes modulo \(p^{3k}\). A repeated phase forces the corresponding step or span to be a multiple of \(p^{3k}\). If all three phases differ, \(ab(a+b)\) is a unit at \(p\) and the displayed identity forces \(p^{3k}\mid Q\). In the latter case \(p^{3k}\le E^2\), and in a repeated phase \(p^{3k}\le E\). At \(3^k\parallel C\) all ratios have phase one modulo \(3^{3k-1}\): the units are congruent modulo three and their quadratic factor has valuation one. The inert factors have phase one modulo their full cube. [Inert spacing](../lean/WholeSquareRarityCusp.lean)

Let \(m=C^3/3^{\mathbf1_{3\mid C}}\), \(R(C)=3^{\omega_{\rm split}(C)}\), and \(W=\lfloor T_0^3/Z^2\rfloor\) in the following integer label counts. For a fixed \(X\) coprime to \(C\), the two other roots have at most \(R(C)\) residue classes modulo \(m\). They lie among \(W\) positive distances from \(X\), so the bottom label count is bounded above by
\[
 \binom{\min(W,\ R(C)(1+\lfloor(W-1)/m\rfloor))}2
\]
when \(W\ge1\). There are no labels when \(W=0\). One can also count in the opposite order. For each of the at most \(R(C)^2\) phase profiles of the lower two roots, write \(m=m_0m_1\) by putting a prime-power factor in \(m_0\) when both lower roots have phase one at that factor. Both distances are multiples of \(m_0\), with \(m_0\ge D^3\). At each factor in \(m_1\), one of \(a+b\equiv(1-\omega)X\) or \(b\equiv(1-\omega')X\) solves for \(X\), because the coefficient is a unit. Thus for that profile the number of bottom labels is at most
\[
     \left(1+\left\lfloor\frac{H-1}{m_1}\right\rfloor\right)
           \binom{\lfloor W/m_0\rfloor}{2}.
\]
In both formulas one pays \(M(T_0)^2\) for the other rows. The second count is \(O_\epsilon(Z^\epsilon W^2(D^{-6}+H/(mD^3)))\) after summing profiles, since \(R(C)=O_\epsilon(C^\epsilon)\). This can save a factor for large split content even with \(D=1\). The first count gives a separate bound \(O_\epsilon(Z^\epsilon H(1+W/m)^2)\). The root-of-unity lifting and CRT counts are written arguments with the interval roundoff retained.

## Counting six-root shapes and taking the window union

Let \(R\) cap \(g_{11}\), the largest root of the upper left rectangle. With two small rows one can take \(R=T_0\) when both rows have that same cap, or retain an independent cap on \(g_{11}\). For each exact \(C\), divide the upper left rectangle by \(C\). The normalized rectangle consists of four distinct positive integer roots of height at most \(\lfloor R/C\rfloor\). Heath-Brown's Fermat cubic surface bound off its lines gives \(O_\epsilon((R/C)^{4/3+\epsilon})\) such rectangles, summing over any further rectangle content. Distinctness removes every geometric line by its signed-pair description. Two exact gap-divisor choices extend the anchor, first to the actual six-root shape by the rightmost pair, and then to the outer row by its first pair. Given the first pair and the shape the third coordinate of the outer row is forced. The original gaps in those two divisor fibres are at most \(R^3\). Thus
\[
 N_I(T_0,R;C)\ll_\epsilon Z^\epsilon (R/C)^{4/3}.
\]
Lean checks the last reconstruction from the six roots and the bottom step. The tail for \(C\ge Y\) is \(O_\epsilon(Z^\epsilon R^{4/3}Y^{-1/3})\). At a given \(C\) one takes the minimum with the prime and step bounds above. When \(T_0\asymp Z^{2/3}\) and both rows are small, the \(O_\epsilon(Z^{8/9+\epsilon})\) rectangle bound is stronger than the \(O_\epsilon(Z^{1+\epsilon})\) step count at unit content. The latter remains a saving on the wider first-row-only stratum. [Rectangle and divisor transfer](WholeSquareDeterminantCount.md) · [Heath-Brown](https://doi.org/10.4064/aa-79-1-17-30)

In the real critical cusp the terminal row-gap value \(q\) is largest and the other four coordinates are at most the second-largest coordinate \(x_4\). The six roots in the first two rows are at most \((4x_4)^{1/3}\). Apply the horizontal estimates with the integer floor of this cap and transpose for the other terminal gap. Ties in the sector ordering can be assigned deterministically. At a common cap \(T\) with \(2T^3\le Z^3\) the two physical small-six sectors are disjoint, since both would imply \(g_{22}^3=g_{12}^3+g_{21}^3-g_{11}^3<2T^3\). At a larger cap the union bound of twice the single-axis count is valid. Disjoint dyadic small-root shells have \(T\) between the discrete cutoff and \(2Z\). Summing the powers \(T^6\) or \(R^{4/3}\) over shells up to a common cap costs a geometric series. The formula for each height already sums over all heights of the window. Rescaling of nonprimitive rectangles is accounted for in the surface count, and the full grids remain primitive. [Critical sectors of the smooth integral](WholeSquareRarityArchimedean.md) · [Disjointness in Lean](../lean/WholeSquareRarityCuspCount.lean)

More explicitly, on the layer \(2^{-\ell-1}<x_4/q\le2^{-\ell}\) one can take \(T=O(Z\,2^{-\ell/3})\). At \(H=Z\) the uniform count is
\[
   O_\epsilon\!\left(
       Z^\epsilon\min\{Z^{4/3}2^{-4\ell/9},\,Z^3 2^{-2\ell}\}\right).
\]
The cost of summing deeper layers is at most a constant times the bound at the first included layer. The inert cutoff restricts any contributing layer to \(2^\ell\ll Z/D^3\). The same estimates hold on the transposed cusp.

For the complement the available uniform bound is \(O_\epsilon(Z^\epsilon\min(Z^{4/3},HZ))\), by the whole-box rectangle estimate and the established single-height divisor bound. In particular the full dyadic window retains \(O_\epsilon(Z^{4/3+\epsilon})\). The real integral's bounded interior mass gives no comparison with actual integer closures. For the genuine two-row cusp below \(T=Z^\theta,\ \theta<1\), the deterministic majorant saves to \(O_\epsilon(Z^{4\theta/3+\epsilon})\), or the step alternative \(O_\epsilon(Z^{6\theta-3+\epsilon})\) with \(H=Z\). The step alternative alone saves on the first-row stratum for \(\theta<13/18\). Positive powers remain compatible with arbitrarily sparse occupied heights.

The missing estimate concerns simultaneous outer-row completions **on the actual six-root shapes**, including content one. For each exact shape the ordinary-divisor fibre bounds choices for its first pair and leaves the second gap at the required height as an additional arithmetic test. A power saving in the mean completion count large enough to beat the shape count on the surviving cusp scales would give decay there. The complementary interior needs its own simultaneous closure cancellation, such as a uniform estimate for the weighted final-cube dispersion on the actual eight-root candidates. Neither the finite local phase restrictions nor the archimedean cusp cutoff gives those bounds. [Single-height bound](../lean/WholeSquareHeightCorner.lean) · [Dispersion criterion](WholeSquareRarityCount.md)

Lean checks the pointwise integral cutoffs, the label injection and cardinal bound, the full-content identity, the first-row inert modulus, six-root reconstruction and the two-axis disjointness. The asymptotic divisor and determinant estimates, the CRT profile count and the transfer from the real sector sizes are written deductions with the indicated inputs. [Lean](../lean/WholeSquareRarityCuspCount.lean) · [Pinned audit](../evidence/WholeSquareRarityCuspCount.kernel.log)
