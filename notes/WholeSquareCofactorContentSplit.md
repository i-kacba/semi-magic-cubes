# Common gap content and the full after-inert cofactor

Let \(g\) be a sorted positive integral cube-additive grid with nine distinct roots, \(Z=g_{22}\), \(m=g_{00}\), and \(\Delta\) the product of the six positive axial cube gaps. Each axis has gaps with the relation \(a_1=a_0+a_2\). Put \(A=\gcd(a_0,a_2)\) and \(B=\gcd(b_0,b_2)\) on the two axes. Then \(G_0=\gcd(A,B)\) is precisely the gcd of the six cube gaps. It is the content of the differences of cube **values**. The ordinary step gcds used in reducing slopes measure differences of **roots**. [Lean](../lean/WholeSquareCofactorContentSplit.lean)

## Both factors of \(E\)

For every eligible \(S\), write \(E=\mathrm{afterInert}(g,S)=E_{\rm in}E_{\rm out}\), taking the full actual powers of \(E\) at primes dividing \(G_0\) in \(E_{\rm in}\). Both factors are positive. At a retained prime the exact combined exponent before support selection is
\[
 v_p(E)=\bigl(2\min_i v_p(a_i)+\max_i v_p(a_i)
      +2\min_j v_p(b_j)+\max_j v_p(b_j)-v_p(D)-v_p(K)\bigr)_+.
\]
At primes in \(S\) or congruent to \(2\bmod3\) the exponent is zero. The expression includes the retained contribution at \(3\). On either axis the two least depths are equal, and at most one gap has extra depth. At a prime outside \(G_0\), at least one axis has two unit gaps. The remaining cross-overlap depths on that axis can all be assigned to distinct pairs incident to its unique possible nonunit gap.

The supported factor is at most the full \(G_0\)-supported part of \(\Delta\), with determinant cancellation given exactly by the exponent formula. The outside factor satisfies \(G_0^6 E_{\rm out}\mid\Delta\), so the six copies of the common content can be removed before taking its upper bound. With \(W=Z^3-m^3\), the two geometrical estimates proved here are
\[
 16E_{\rm in}\le W^6,\qquad 16G_0^6 E_{\rm out}\le W^6.
\]
The shape-sensitive upper bound for \(16\Delta\) used in the proof is \(a_1^3 b_1^3\). At \(G_0=1\), \(E_{\rm in}=1\) and \(E_{\rm out}=E\). In the \(G_0<Z^2\) range the outside bound alone is still at least of sixth-degree order when evaluated at \(G_0\) comparable to \(Z^2\) and \(W\) comparable to \(Z^3\). A prime in \(G_0\) can have further depth on individual gaps, so replacing the supported factor by \(G_0^6\) would drop part of its budget. [Exact split and upper estimates](../lean/WholeSquareCofactorContentSplit.lean)

## Joined frames and the missing estimate

For each of the nine frames let \(N_{ij}\) be the lcm of its four reduced ordinary slope denominators. Let \(D_{ij}\) be the exact norm-and-line-content credit of that frame, \(R_{ij}=N_{ij}D_{ij}\) its two-span cube lcm, and \(X_{ij}\) the gcd of the same two cube spans. The two axes together give
\[
 E_{\rm in}^3 E_{\rm out}^3(\Delta/E)^3
   = \left(\prod_{i,j}N_{ij}\right)
     \left(\prod_{i,j}D_{ij}\right)
     \left(\prod_{i,j}X_{ij}\right).
\]
Every product here uses the same nine frames. On a prime outside \(G_0\), the sum of the nine cross-overlap depths is the sum of at most three terms at the pairs identified above. The existing corner and ninth-root comparisons apply to each actual frame using its joined ordinary denominator. Their height bounds alone give neither a lower bound for \(\Delta/E\) of the required size nor an upper bound for the full cofactor. To get \(E\le CZ^3\) from this identity, one needs the right side bounded by \(C^3 Z^9(\Delta/E)^3\). Such an estimate would imply \(4Z<C\). More generally, the existence of one such constant, allowing one eligible choice per grid, is equivalent to finiteness on any prescribed subset of sorted primitive full grids, including \(G_0=1\) and \(G_0<Z^2\). The reverse implication uses the maximum of \(E(g,\varnothing)\) on the finite subset. [Joined identities and cutoff](../lean/WholeSquareCofactorContentSplit.lean) · [Ninth-root frame comparison](../lean/WholeSquareOuterSlopeAdaptiveJoin.lean)

## What the eight-root family tests

The existing periodic Pell family already has primitive integral eight-root representatives, a positive distinct ninth cube **value**, \(G_0=1\), and all six gaps unbounded. It rules out a gap bound depending on \(G_0\) alone for that relaxed class. [Pell family](../lean/WholeSquareEightGapContentPell.lean)

The ellipse gives a test for the actual slope denominators. On an explicit arithmetic progression the gcd of the six gaps is one. An integer polynomial identity bounds the gcd of two gaps by a fixed constant. Specializing the four adjacent gaps modulo that constant to their values at parameter \(-1\) gives the unit gcd. For large parameter \(n\), each frame retains at least one of the first two complete rows. All three spans of either such row are at least \(n^2\). Quadratic elimination bounds the gcd of its two adjacent ordinary steps by a constant, so each joined denominator is at least \(n^2\) divided by a fixed constant. The largest cube value is \(O(n^6)\), making the real height \(O(n^2)\). The ninth value is a noncube modulo \(31\) on this same progression. The lower bound therefore applies to the partial data and to every hypothetical integer choice of the last entry in the slope readings. [Ellipse control](../lean/WholeSquareCofactorContentSplitControl.lean) · [Largest cube value](../lean/WholeSquareXiaoEightGap.lean)

The equality of the ninth value to an integer root cube is what makes the third complete row and column valid gap readings and puts the determinant, mixed minor and extracted factors of \(E\) in the same integer divisibility problem. The ellipse supplies no counterexample for \(E\) on the full class. The split and the frame identity exclude no new heights of full integral grids. A cubic cap on \(E\), even at \(G_0=1\), remains open.

Both modules passed Lean 4.33.1 in the original environment through the shared slot. The audit records the pinned FormalConjectures and Mathlib revisions, the two source SHA-256 hashes, and all 20 axiom prints. Each lists only `propext`, `Classical.choice` and `Quot.sound`. [Kernel audit](../evidence/WholeSquareCofactorContentSplit.kernel.log)
