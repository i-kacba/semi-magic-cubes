# Two comparisons on one band

Fix a band of three rectangles in a sorted primitive grid. Write \(r,s\) for the short rectangle ratios, so the long ratio is \(rs\). The two proportions of short to long defects are
\[
 X=\frac{1-r^3}{1-(rs)^3},\qquad Y=\frac{1-s^3}{1-(rs)^3}.
\]
Each belongs to \((0,1)\). The identities \(r^3=(1-X)/Y\) and \(s^3=(1-Y)/X\) recover the two short ratios uniquely. A finite set of \(X,Y\) therefore gives a finite set of rectangle ratios. The existing two-rectangle theorem applies since the two positions are distinct. For each grid the band may be any one of the three row bands or three column bands. Having a common finite set for both comparisons on one such band is equivalent to global finiteness, and to the existence of an absolute bound on the minimum axial gap, under the explicit rational-point hypotheses `FibreFinite` and `ShiftFiniteness`. This criterion supplies neither a common set nor an effective height cutoff. [Comparison and finiteness proofs](../lean/WholeSquareTwoBandProportions.lean) · [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean)

## The common divisor of the six gaps

Write \(X=n/d,\ Y=m/e\) in lowest terms with positive denominators and set \(F=nm-(d-n)(e-m)\). Then
\[
 F=nm(1-(rs)^3).
\]
The rightmost factor is strictly between zero and one. For a rectangle with opposite-diagonal root product \(B\), its defect is its axial gap product divided by \(B^3\). The gap product is divisible by \(G^2\), where \(G\) is the gcd of the six axial cube gaps. Primitivity makes \(B\) coprime to \(G\). Clearing denominators now gives \(G^2\mid F\) and hence \(G^2\le F<nm\). On each of the six bands at least one of the two reduced numerators exceeds \(G\). In particular a common cap on both comparisons already requires a common bound on \(G\). [Integral identity](../lean/WholeSquareBandNumerator.lean)

For the different mechanism using rank at most two of the shifted cube classes, the canonical shape of **each** physical grid passes one of two explicit translation tests. If \(M=(Z^3-g_{00}^3)/G\), then \(4Z^3\le M^3\) and \(4G^3<Z^6\). The shape varies across the candidates. [Canonical shape bridge](../lean/WholeSquarePlaneCanonicalShape.lean) · [Pinned canonical shape audit](../evidence/WholeSquarePlaneCanonicalShape.kernel.log)
