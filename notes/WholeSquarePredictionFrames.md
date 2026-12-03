# Nine complementary determinant predictions

Let \(T_{ij}\) be the mixed root difference on the rectangle complementary
to the omitted cell, with the two retained indices increasing on each axis.
The indices used in Lean label the three retained pairs \(01,02,12\). Let
\(K\) be the mixed minor in the original sorted grid. Put the omitted cell
last on both axes. With the new origin at \((0,0)\), write \(d_{ab}\) for the
anchored mixed differences and \(N=d_{21}d_{12}\). Then

\[
  T_{ij}d_{22}-N=\pm K,\qquad
  B_{ij}=\frac{T_{ij}}{\gcd(T_{ij},N)}
        =\frac{T_{ij}}{\gcd(T_{ij},K)}.
\]

The determinant-zero prediction for the omitted root has denominator
\(B_{ij}\). Changing the order of the retained indices changes the
sign of the coefficient or the determinant and preserves the denominator.
The gcd of all nine \(B_{ij}\) equals **one**. In fact if \(c\) is the gcd
of the nine \(T_{ij}\), then \(c^2\mid K\). Reducing against the same
integer \(K\) commutes with the gcd, so the resulting gcd is
\(c/\gcd(c,K)=1\). This holds for any integer table with positive
complementary mixed differences. [Lean](../lean/WholeSquarePredictionFrames.lean)

## The remaining cubic in the eight-mark chart

The eight roots determine \(P=T(g_{20}+g_{02}-g_{00})-N\) and the
additively forced cube \(A=g_{20}^3+g_{02}^3-g_{00}^3\), in the
coordinates of the chosen frame. Inserting a root \(z\) gives chart
minor \(k=P-Tz\). When the three retained rectangle equations hold,
integer completion of the additive cube equations is equivalent to

\[
    T\mid P-k,\qquad (P-k)^3=T^3A.
\]

The cubed mixed table already has determinant zero for **every** integer
insertion, because only one of its four anchored entries can be nonzero.
Thus imposing the determinant of that table loses precisely the scalar
equation \(z^3=A\). Positivity and distinctness must still be checked
for a physical completion. [Lean](../lean/WholeSquarePredictionFrames.lean)

## Simultaneous weight and its scale

For a genuine full grid, write \(m=g_{00}\), \(Z=g_{22}\), and let
\(Q_{ij}\) be the product of the other two cube gaps on each axis after
removing the two spanned by the complementary rectangle. For each chart

\[
    162m^{17}<35Z^6 B_{ij} Q_{ij}.
\]

The same strict inequality holds with \(\min_{ij} B_{ij}Q_{ij}\).
Let \(\Delta\) be the six-gap product. The two-sided estimate

\[
  \frac{2m\Delta}{21Z^6}\le T_{ij}Q_{ij}<\frac{2\Delta}{9m^5}
\]

holds in every chart. Thus for comparable \(m,Z\), minimizing the weighted
denominator is equivalent up to fixed factors to maximizing
\(\gcd(T_{ij},K)\). Changing the chosen axes does not gain a power from
the four gaps. Also \(Q_{ij}\le(UV)^2\) for the two outer cube spans
\(U,V\). Even perfect reduction in one chart gives a floor of order
\(m^{11/2}\) for \(UV\), short of the exponent six needed to rule out the
small-span sector in the spectral alternative.
[Lean](../lean/WholeSquarePredictionWeights.lean) · [Spectral alternative](WholeSquareSpectralSmithOverlap.md)

On the balanced narrow scale with \(W=Z-m=o(m)\), the weights all have
order \(m^8W^4\). Thus the strongest conclusion from a bounded denominator
and this inequality has exponent \(3/4\) for \(W\). Even the value
\(B=1\) leaves a range between \(m^{3/4}\) and \(o(m)\). A relative
gap would require a further estimate on the exact cubic and determinant
discrepancies in this range. In any fixed comparable-height sector a
strict power saving \(\min B_{ij}Q_{ij}=O(m^{11-\epsilon})\) would
exclude large grids in that sector. The gcd identity does not supply
such a saving.

## A moving-node control at the critical scale

For each odd integer \(n\ge1000\), the moving integer table in Lean is
positive, primitive, and strictly ordered with distinct entries. Its
least root is \(n^3\) and its width is between \(15n^2\) and \(16n^2\).
All nine denominators are at least \(n/103680\), their gcd is one,
and all nine weighted inequalities hold. Its mixed minor is \(103680\).
The table also passes the previous sixth-power narrow-width test.
Each of the four anchored cube defects is at most \(17\cdot10^9 n^4\)
in absolute value. The exact positive real interior roots determined by
the four axial nodes and the least root differ from the integer entries
by at most \(17\cdot10^9/n^2\). The real and integer nodes therefore
agree more closely than the determinant prediction errors, which are
of order \(1/n\) at every pivot.

The leading ordinary axial coefficients are \((2,4)\) and \((6,12)\).
The mixed differences are affine in \(n\). Their linear coefficients
are the bilinear outer product, and the next coefficients use the row
and column corrections \((0,6)\) and \((0,-30)\), respectively. The
product of their differences is \(-180=-15(4-2)(12-6)\). This cancels
the crossed term in the next cube-defect coefficient. The source checks
the resulting four polynomial cancellations directly.

The control concerns integer nodes with Taylor-order cube errors.
It is distinct from the exact eight-mark calculation above. The
remaining arithmetic is to exclude simultaneous **zero** defects or
gain a uniform reduction in a chart using the exact cubics. The shared
minor, denominator gcd, all nine weighted inequalities, and this order
of real approximation can coexist along \(W/m\to0\).
[Lean control](../lean/WholeSquarePredictionMoving.lean) · [Kernel audit and source hashes](../evidence/WholeSquarePredictionFrames.kernel.log)
