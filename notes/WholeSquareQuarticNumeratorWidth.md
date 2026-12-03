# Width and the reduced six-gap numerator

Let \(g\) be a sorted positive integral grid of nine distinct roots with additive cubes. Put \(m=g_{00}\), \(Z=g_{22}\), \(W=Z-m\), \(K=\operatorname{minor}(g)\), \(D=\det(g)\), and let \(\Delta\) be the product of the six axial cube gaps. Each of the six rows and columns contributes three ordinary root differences to \(J\). For any positive integer \(b\), put \(N_b=\Delta^2/\gcd(\Delta^2,b(KD)^2 J)\).

## The width estimate

The three differences on one line are \(a,b',a+b'\). Their product is at most \((a+b')^3/4\). Of the six line spans, four form two pairs each summing to \(W\), by taking the two boundary paths from \(g_{00}\) to \(g_{22}\). The product of each pair is at most \(W^2/4\). The two middle spans are each at most \(W\). Combining these bounds gives \(4096^2J\le W^{18}\). This argument uses ordinary differences throughout. [Six-line estimate](../lean/WholeSquareQuarticNumeratorWidth.lean)

For the two determinants the established inequalities give \(243m^{16}K<5\Delta\), \(5D<9ZK\), and \(KZ^4<W^6\). Hence \(27m^{16}Z^3 KD<\Delta W^6\). Squaring and using the six-line estimate gives
\[
  (110592\,m^{16}Z^3)^2(KD)^2J<\Delta^2W^{30}.
\]
Multiplying by the gcd and cancelling gives
\[
  (110592\,m^{16}Z^3)^2 < bN_b W^{30}.
\]
These two inequalities hold at all heights and for every aspect ratio. [Determinant comparison and integer cancellation](../lean/WholeSquareQuarticNumeratorWidth.lean) · [Pinned audit](../evidence/WholeSquareQuarticNumeratorWidth.kernel.log)

## Consequences for a putative primitive grid

For a primitive grid and every eligible \(S\), write \(E=\mathrm{afterInert}(g,S)\). The divisibility \(N_1\mid E^2\) now yields
\[
  110592\,m^{16} Z^3 < E W^{15}.
\]
When \(Z\le2m\), we have \(W\le m\), so \(55296Z^4<E\). In particular an upper bound \(E\le CZ^3\) imposes \(55296Z<C\) on this whole branch. The unrestricted quartic lower bound \(4Z^4<E\) continues to apply to the complementary branch. An upper bound for \(E\) on either branch is open. [Full cofactor](../lean/WholeSquareQuarticWidthCover.lean) · [Earlier height bound](../lean/WholeSquareQuarticCofactor.lean)

## The remaining split-prime powers

The initial split-prime estimates are `cover_iff`, `width_of_cubic_cover`, `comparable_height`, `comparable_misses` and `comparable_three_centers`. The earlier center module supplies `numerator_depth`, `missed_split`, `center_value_bounds`, `two_centers`, `three_centers`, `height_of_cover` and `finite_of_cover`. The ramified result strengthens the coverage conclusions at every height. [Width estimates](../lean/WholeSquareQuarticWidthCover.lean) · [Earlier center estimates](../lean/WholeSquareQuarticNumeratorCenters.lean)

Write \(N=N_1\) and \(R=N/\gcd(N,V^2)\), with \(V>0\). On a primitive grid \(N_{3^k}=N\) for every \(k\ge0\), by the ramified valuation theorem. Each prime factor of \(R\) is \(1\bmod3\). A split prime can be missing even if it divides \(V\), because the exponent in \(V^2\) must cover its entire exponent in \(N\). [Ramified proof](../lean/WholeSquareRamifiedNumerator.lean) · [Equality and exact divisibility](../lean/WholeSquareUnramifiedWidthCover.lean)

For any \(V\le CZ^3\), the cancelled part \(\gcd(N,V^2)\) is at most \((CZ^3)^2\). Hence \(16Z^2<C^2R\). When \(Z\le2m\), comparison in the width estimate for \(N_1\) gives the stronger \(55296^2Z^2<C^2R\). At every height and aspect ratio, each product \(V\) of three chosen values \(\sum g_{ij}/3-g_c\) misses a split-prime exponent, including choices with repeated cells. Here \(V<27Z^3\), and the previous kernel height floor gives \(Z\ge342\). [Remainder and all triples](../lean/WholeSquareUnramifiedWidthCover.lean) · [Combined kernel audit](../evidence/WholeSquareUnramifiedWidthCover.kernel.log)

If fixed integers \(C,B\) suffice so that **each** primitive grid admits some \(0<V\le CZ^3\) with \(R\le B\), its nine roots all lie in the explicitly searchable interval
\[
  1\le g_{ij}\le \left\lfloor\sqrt{\left\lfloor(C^2B-1)/16\right\rfloor}\right\rfloor .
\]
The implementation uses a natural square root and takes the positive part before the root. The remaining arithmetic question is whether such uniform \(C,B\) exist. [Height and finiteness theorems](../lean/WholeSquareUnramifiedWidthCover.lean)
