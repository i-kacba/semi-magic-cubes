# Ordinary increment products at the nine pivots

Write \(w_{ij}=MP\) for the product of the two reduced long-to-short increment numerators on the sorted rectangle omitting row \(i\) and column \(j\). The weight is determined by the rectangle and the ordering of its sides. A pivot \(p=(r,c)\) uses the four rectangles \(w_{ij}\) with \(i\ne r,j\ne c\). Its two products \(U_{p,D},U_{p,C}\) pair the opposite entries of this \(2\times2\) block.

## What the pivot identities retain

Each pair of rectangles with distinct omitted row and column has exactly one common cell. It gives one of the eighteen products. Every \(w_{ij}\) occurs four times, giving
\[
 \prod_p U_{p,D}U_{p,C}=\Big(\prod_{i,j}w_{ij}\Big)^4.
\]
At a fixed column span, write \(s_0>s_1>s_2\) for the three parallel ordinary steps. Their ratios satisfy \((s_0/s_1)(s_1/s_2)=s_0/s_2\). The product of the three reduced numerators is
\[
 \frac{s_0^2s_1}{\gcd(s_0,s_1)\gcd(s_0,s_2)\gcd(s_1,s_2)} .
\]
An identical calculation applies to a row span. Multiplying it over the six spans computes \(\prod_{i,j}w_{ij}\) exactly. The telescoping uses the same middle step in two opposite positions and does not by itself force a power of \(Z\) into any of the three gcds.

## A split-prime upper bound at every pivot

For a positive integer \(D\), write \(S(D)\) for its full part supported at \(p\equiv1\bmod3\). Take an edge with ends \(a<b\), step \(s=b-a\), and cube gap \(D=b^3-a^3\). At \(p\equiv2\bmod3\) the norm valuation is \(v_p(D)=v_p(s)+2\min(v_p(a),v_p(b))\le3v_p(s)\). At \(3\) the same formula has an extra digit \(\eta=0\) or \(1\). Whenever \(\eta=1\), the step depth exceeds the smaller endpoint depth, so \(v_3(D)\le3v_3(s)\) still holds. If \(s,t\) are the two steps with gap \(D\), the full nonsplit part \(D/S(D)\) therefore divides \(\gcd(s,t)^3\). Using \(s^3<D\) gives the strict inequality
\[
 \left(\frac{s}{\gcd(s,t)}\right)^3<S(D).
\]
The proof uses the actual integer root steps and does not require the arm lcm \(L\) to be large.

A sharper version for a single pair replaces \(S(D)\) by \(D/\gcd(D,\gcd(s,t)^3)\). The same proof applies with \(\gcd(D,\gcd(s,t)^3)\) in place of \(D/S(D)\). The residual is supported on split primes, and its depth at such a prime is \(\big(v_p(D)-3\min(v_p(s),v_p(t))\big)_+\). It records exactly the depths that this step-content argument leaves uncredited.

Let \(S_H(j)\) and \(S_V(i)\) be the split parts of the horizontal and vertical spans omitting column \(j\) and row \(i\), respectively. Both pairings at \(p=(r,c)\) satisfy
\[
 U_{p,\bullet}^{\,3}<B_p
 =\prod_{j\ne c}S_H(j)\prod_{i\ne r}S_V(i).
\]
Each of the six split parts occurs six times among the nine \(B_p\), and each \(B_p\) bounds two pairings. Multiplying the eighteen strict bounds and using the product identity therefore recovers just \(\prod_{i,j}w_{ij}<\prod_j S_H(j)\prod_i S_V(i)\), the product of the nine single-rectangle bounds. The adaptive gain comes from minimizing \(B_p\).

The minimizing pivot can be chosen by taking the two smallest split parts on each axis. Every two of the three spans meet at one axis index, and the two choices are independent. If \(B_{\min}\) is the corresponding product of four split parts, the earlier crossing height inequality \(Z<8U_{p,\bullet}\) now gives
\[
 Z^3<512 B_{\min}.
\]
In particular a uniform estimate \(B_{\min}\le C Z^{3-\delta}\) gives the explicit cutoff \(Z^\delta<512C\) and the desired exponent \(1-\delta/3\) for a numerator product. Simultaneous \(U_{p,\bullet}\ge Z^\theta\) at all pivots forces \(B_{\min}>Z^{3\theta}\). A uniform upper estimate on the split budget, including at small \(L\), remains open. [Earlier crossing height](../lean/WholeSquareAdaptiveRectangle.lean) · [Lean split budget](../lean/WholeSquareIncrementSplitBudget.lean)

## Rationality of the alternating weighted reading

On a positive ordered rectangle with rational cube values, the alternating sum \(b^2+c^2-a^2-d^2\) is rational exactly when all four roots are rational. The Lean proof uses the Galois group of the algebraic numbers inside \(\mathbb C\). An automorphism fixes the cubes of all four squared roots. Each squared root either stays fixed or moves to a cubic phase whose real part is minus half the original root square. If the alternating sum is rational, comparing real parts shows that the signed squares of the moved subset have sum zero.

A singleton cannot cancel. For two terms, cancellation would require equality of roots whose terms have opposite signs in the alternating reading. For three terms it would require \(a^2+b^2=c^2\) after relabeling, with the remaining root \(d\) on the side of \(c\). Positivity then gives \(a^3+b^3<c^3+d^3\), contradicting the cube equation. Cancellation of all four would contradict strict decrease of square increments as the base grows at a fixed positive cube gap. The Lean argument excludes every nonempty subset. This covers repeated classes because it rules out every nonempty moved subset, including roots constrained to move together. Hence the four squared roots are fixed by every automorphism, so they are rational. Dividing each rational cube by its nonzero rational square recovers the root.

At pivot \((r,c)\) the raw signed readings are \(W^{(r,c)}_{ij}=g_{ic}^2+g_{rj}^2-g_{rc}^2-g_{ij}^2\) at the four off-frame positions. Alternating these four readings cancels the three frame terms, leaving the alternating square sum of the complementary \(2\times2\) block, with a sign determined by orientation. One such rational reading recovers its four roots. Once its frame is rational, this already recovers the entire grid. Even without rational frames, rational readings at three pivots with distinct rows and columns recover all nine roots because the three complementary blocks cover the grid. Thus requiring all nine readings to be rational gives the original nine rational-root conditions on the additive value base. This comparison supplies no quantitative estimate on its split-prime budget. [Lean rationality equivalence](../lean/WholeSquareMixedReadingRational.lean)

[Split budget kernel audit](../evidence/WholeSquareIncrementSplitBudget.kernel.log) · [Rationality kernel audit](../evidence/WholeSquareMixedReadingRational.kernel.log)
