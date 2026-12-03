# An absolute root cutoff from two parallel cyclic Heron packets

Let \(Z\) be the largest root of a primitive positive integer grid. Use the nine original rectangle marks of the signed Heron class \(d\), with representatives on \(E_d:y^2=x^3+16d\). A packet is cyclic here if its three points generate a subgroup of rank at most one modulo torsion. If any two packets on the same axis are cyclic, then
\[
                       \boxed{\log Z<1\,629\,000.}
\]
This covers all grids for which the nine rectangle marks span a group of rank at most one, in particular all grids of ambient rank at most one on \(E_d(\mathbb Q)\). The cutoff holds for either sign of \(d\), with arbitrary sixth-power scale. [Original packets](WholeSquareHeronFixedTwist.md) · [Lean transfer](../lean/WholeSquareHeronRankOneCutoff.lean)

## A bound for the entire cyclic packet

Fix a sixth root \(\delta\) of \(d\). Normalize simultaneously by \(x=X/\delta^2,\ y=Y/\delta^3\) for the reduced rational coordinates \((X,Y)\), and let \(x=4w,\ y=8v+4\). The fixed cubic is \(F:v^2+v=w^3\) and its trace relation is
\[
                 \sum_{i<j}v_i v_j+\sum_i v_i+1=0.
\]
Use the Segre embedding of \(F^3\) in \(\mathbb P^{26}\) from the three plane cubic embeddings. The equation homogenizes to a hyperplane \(\mathcal H\) with seven coefficients equal to one. An elliptic translate contained in \(\mathcal H\) through a physical packet would meet the affine chart densely and lie in the projective closure of the trace surface. The pole exclusion forbids this since every abscissa at the physical packet is nonzero. The spherical Chow height of an irreducible curve \(C\) in a proper intersection with \(\mathcal H\) satisfies \(h_2(P)\le h_{\rm Ch}(C)+\frac12\deg(C)\log7\) for \(P\in C\cap\mathcal H\). The specialization proof applies to any translate, including a translate by a nontorsion point. At finite places the integral first Chow row has sup norm one. At infinity, factor the first-row polynomial into linear forms after fixing a generic second row. The excess over the first-row spherical mean is bounded by the degree times the sum of \(\log\sqrt7\) and half the harmonic correction. This correction cancels the change in Chow normalization. The point cycle has nonnegative point heights. [Cubic, Chow specialization and local height comparisons](WholeSquareHeronCyclicHeight.md) · [Geometric pole exclusion](WholeSquareHeronFixedTwist.md#a-geometric-exclusion-of-elliptic-translates) · [Zhang and height conventions, Checcoli–Veneziano–Viada §2.2](https://arxiv.org/html/1605.04801#S2.SS2)

Use the half-abscissa Néron–Tate height \(\widehat h\), summed over the three factors. The comparison on \(F\) applies over all number fields. In the notation \(M=\max(1,|w|)\), the affine point has sup norm \(M^{3/2}\) at finite places, and its squared Euclidean norm at infinity lies between \(M^3\) and \((37/8)M^3\). The abscissa duplication defects lie between \(-\log18\) and \(\log5\). Hence for a packet of height \(H=\widehat h(P)\),
\[
  3H-\tfrac32\log5\le h_2(P)\le 3H+\tfrac32\log(333/4).
\]
We use the weaker constants \(3,7\) and \(\frac12\log7\le1\). These comparisons apply as well to points with algebraic division parameters. A torsion packet already has \(h_2(P)\le7\).

For a rank-one packet write \(P_i=[n_i]Q+T_i\), with \(Q\) nontorsion and \(T_i\) torsion. Choose \(n_k\) of largest absolute value. Partition the two-dimensional unit square into \(7^2\) boxes and take the fractional parts of \(j n_i/n_k\) for \(i\ne k\), \(0\le j\le49\). Two indices in one box give \(1\le q\le49\) and an integer direction \(a\) with \(a_k=q\), \(|q n_i/n_k-a_i|\le1/7\) and \(|a_i|\le q\). Let \(L\) be its elliptic image and \(C=L+P\). The degree \(D_C\) satisfies \(D_C\le3\|a\|^2\le9\cdot7^4=21609\) by pulling back the three cubic line bundles. An imprimitive multiplier vector can only reduce the degree of the image. Translation preserves degree.

Choose \(Q_0\) with \([\|a\|^2]Q_0=[n\cdot a]Q\) and put \(P_\perp=P-([a_i]Q_0)_i\). Multiplying by \(\|a\|^2\) and using the quadratic height law gives
\[
  R:=\widehat h(P_\perp)=
   \left\|n-\frac{n\cdot a}{\|a\|^2}a\right\|^2\widehat h(Q)
   \le \frac{2 n_k^2\widehat h(Q)}{49q^2}.
\]
The torsion offsets make zero contribution. Thus \(D_C R\le18H/49\). The translates of torsion of \(L\) through \(P_\perp\) are dense in \(C\) and have canonical height \(R\). Zhang's upper inequality gives \(h_{\rm Ch}(C)\le D_C(6R+14)\). The hyperplane is proper on \(C\) by the pole exclusion above. Its specialization gives
\[
 3H-3\le h_2(P)\le 6D_C R+15D_C\le108H/49+324135.
\]
Eliminating \(H\) gives \(13h_2(P)\le15882723\), so \(h_2(P)\le1221748\). The estimate is independent of \(Q\) and all its multipliers. [Dirichlet projection on the fixed elliptic cube](WholeSquareTieEllipticPairEffectiveReview.md#bézout-with-the-quadric)

## Transfer through parallel packets

Use ordinary absolute logarithmic heights \(h\) for coordinates and projective tuples. The \(h_2\) of a Segre point is the sum of the three \(h_2\) heights and dominates \(\sum h(v_i)\). Complete two supplied rows of \(F^3\) marks by filling each column. The third ordinate from \(a,b\) is
\[
                         -\frac{(a+1)(b+1)}{a+b+1}.
\]
The denominator is \((y_a+y_b)/8\), which is nonzero on a physical column by the factored trace equation. On the tensor of the two homogeneous pairs \([a:1],[b:1]\), the completion map is linear with coefficients \(0,\pm1\), archimedean row sums at most \(4\), and nonarchimedean operator norm at most one. Therefore the height of the third ordinate is at most \(h(a)+h(b)+\log 4\). The sum of the heights of the nine ordinates is at most \(4\cdot1221748+3\log4\). The curve equation \(w^3=v(v+1)\) gives \(3h(w)\le2h(v)+\log2\), so
\[
                     3\sum_{rc}h(w_{rc})\le8\cdot1221748+21\log2.
\]

The nine abscissae \(w\) are a common scalar times the original rational four-root products, up to reindexing. Each entry of the homogeneous fourth-power inverse is the square of a product of five distinct abscissae. This gives \(4\log Z\le2\sum h(w_{rc})\), so \(\log Z\le(8\cdot1221748+21\log2)/6<1629000\). One may take the integer cutoff \(4^{1629000}\). Choosing any two labelled rows uses the same three column completions with permuted row indices. Two labelled columns give the same estimate with the axes exchanged. [Distinct-factor height transfer](../lean/WholeSquareHeronFixedHeightCycle.lean) · [Completion of the original ordered marks](../lean/WholeSquareHeronTwoPackets.lean)

## One cyclic packet

The normalized packet coordinates lie in \(\mathbb Q(\delta)\) of degree at most six. For each normalized affine coordinate, the height bound above gives an explicit finite list by enumerating the roots of integral minimal polynomials of degree at most six and coefficients bounded by \(2^6\exp(6\cdot1221748)\). The coefficient bound follows from the elementary symmetric sums and the Mahler measure formula. There is a nonzero ordinate \(y_i=8v_i+4\) since the normalized trace equation has right side \(-16\) in the \(y\) coordinates. Then \((w_i/(2v_i+1))^6=d(X_i/Y_i)^6\) gives a finite explicit twist menu. The fixed-twist theorem makes the sector with one cyclic packet qualitatively finite. The explicit root cutoff above uses a second parallel cyclic packet. [Fixed-twist finiteness](WholeSquareHeronFixedTwist.md) · [Sharper one-packet class bound](WholeSquareHeronCyclicHeight.md)

Lean checks the numerical packet cap from the degree, projection and Chow inequalities, the fixed-model equations for physical packets, the algebraic height bounds for bilinear completion and the degree-ten projective inverse, and the height transfer for the first two labelled rows of a physical model. The distinct-factor inverse and the sharper numerical cutoff are checked in the fixed-height cycle module. The geometric pole theorem, Néron–Tate height and torsion density, local comparison assembled into spherical height, Chow specialization and Zhang's inequality are written inputs. [Lean](../lean/WholeSquareHeronRankOneCutoff.lean) · [Pinned audit](../evidence/WholeSquareHeronRankOneCutoff.kernel.log)
