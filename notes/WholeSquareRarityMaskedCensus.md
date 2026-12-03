# Complete fixed-cap census on the common eight-position mask

The cap is the same as in the paired census, with core root height at most \(180\) and observed height at most \(700\). The population is primitive, positive, and sorted on the eight-position mask. It has unit spacing in the real roots of all eight displayed values, including the two candidate values before either cube test. The tests classify the same denominator in every row of the table. [Original exposure](WholeSquareRarityCalibration.md#population-and-shape) · [Common masked model](WholeSquareRarityMaskedCohorts.md)

| Region | Pre-test exposure | At least one arm | Both arms | Both given at least one |
| --- | ---: | ---: | ---: | ---: |
| Row face | 2,057,730 | 803 | 0 | \(0/803\) |
| Column face | 4,036,033 | 2,024 | 0 | \(0/2024\) |
| Interior | 6,712,520 | 2,865 | 1 | \(1/2865\) |
| Total | 12,806,283 | 5,692 | 1 | \(1/5692\) |

The two face denominators are positive at both stages. The unique retained double hit is the interior one already located by the masked archive filter. These are counts of marked scaffolds in a bounded integral population. [Prior masked filter](WholeSquareRarityMaskedCohorts.md#what-the-archive-identifies) · [Exact counts in Lean](../lean/WholeSquareRarityMaskedCensusData.lean)

The smaller fixed cap \(K=60,\ h_8\le200\) gives a separate kernel-reduction check with the same selection. Both faces have positive pre-test exposure. The row face has no exposure in the seven-union denominator at this smaller cap. [Kernel-reduced small cap](../lean/WholeSquareRarityMaskedCensusSmall.lean)

| Region | Pre-test exposure | At least one arm | Both arms |
| --- | ---: | ---: | ---: |
| Row face | 5,195 | 0 | 0 |
| Column face | 17,601 | 16 | 0 |
| Interior | 37,279 | 13 | 0 |

## Integer spacing and complete scope

For a core \(0<a<b<d<e\), require \(a^3+e^3=b^3+d^3\) and \(e\le180\). Write \(P=d^3-a^3\), \(Q=b^3-a^3\). For the two supplied roots \(x,y\), use the displayed values
\[
 a^3,b^3,d^3,e^3,\ C=x^3,\ T=x^3+P,\ G=y^3,\ U=y^3+Q .
\]
The shared outer order is \(x>b,\ y>d\). The order for the paired candidates follows by adding \(P,Q\) to the corresponding core cubes. Height and spacing are assessed before the tests on \(T,U\). The primitive filter is \(\gcd(a,b,d,e,x,y)=1\). The row face is \(4T\le U\); the column face is \(4U\le T\); the interior is the intersection of their strict complements. These are exactly the face cutoffs used by the symbolic eight-mask model. [Shared chart and spacing](WholeSquareRarityMaskedCohorts.md#a-selection-on-eight-visible-positions)

Let \(m,n\) be two nonnegative integer values, with real cube roots \(u,v\). The oriented spacing condition \(v-u\ge1\) is equivalent to
\[
 (n-m-1)^3\ge 27mn .
\]
Indeed \(n-m-1-3uv=(v-u-1)(v^2+u^2+1+vu+v-u)\), the second factor is positive, and real cubing is strictly increasing. Using either orientation checks spacing with integer arithmetic, including equality at one. Thus comparisons against cube roots require no floating-point tolerance. [Integer spacing certificate](../lean/WholeSquareRarityMaskedCensusCore.lean)

The roster enumerates increasing pairs of positive roots at most \(180\) and combines nested pairs of equal cube sum. Equal keys always go into the same bucket, and the leaf checks equality before emitting a core. The roster has 118 cores and every ordered core in the cap occurs exactly once. This construction reproduces the core part of the old census in a module with no seed dependencies. [Core scope](../lean/WholeSquareRarityMaskedCensusCore.lean) · [Old completeness proof](../lean/WholeSquareRarityCalibrationSupport.lean)

For each core use all \(1\le x,y\le700\). The individual arm tests enforce the outer order, the observed-value cap, spacing from the four core values, and spacing between the two entries of that arm. Core-to-core spacing follows from integer distinctness. The remaining four tests compare an entry from \(\{C,T\}\) to one from \(\{G,U\}\). A left arm belongs to its unique content class \(g=\gcd(a,b,d,e,x)\); the right list keeps \(\gcd(g,y)=1\). The list filtered on the right cube hit is a separate counting list for the flags, built from the same interval and spacing conditions. For a fixed left arm with a hit, the whole eligible right list contributes to the seven union and the right-hit list contributes to both; when the left arm fails, only the right-hit list contributes to the seven union, and the both count is zero. [Arm selection and flags in Lean](../lean/WholeSquareRarityMaskedCensus.lean)

## Certified interval counts

A right array is sorted by \(y\). Both entries \(G,U\) increase along it. Each cross-spacing test removes a half-open interval of indices. Its endpoints are the first index where the lower orientation stops passing and the first index where the upper orientation starts passing. The two orientations are disjoint, and the endpoint order follows from that fact. The two sector cuts are also monotone. Binary search gives the endpoints, with a proof that every array index satisfies the original inequality exactly when it lies on the appropriate side of the cut. For each region, recursively intersect its interval with the left and right complements of the four removed intervals. The remaining disjoint intervals contribute their lengths. This avoids expanding the earlier 51-million-record paired population into individual Lean proof cases. [Binary cuts and interval partition](../lean/WholeSquareRarityMaskedCensusRanges.lean) · [Cross-spacing and face-count equivalence](../lean/WholeSquareRarityMaskedCensusFace.lean)

The exact theorems use \(\mathtt{scanList}\), the reference count by the Boolean predicate on each right-array index. The checked arithmetic uses the interval count, and \(\mathtt{count\_exact}\) transfers it back to the scan. Row, column and interior are disjoint and exhaustive for positive \(T,U\). The independent Python replay computes the same records from the equal-sum core roster and uses integer bisection. The full-cap closed arithmetic was checked by \(\mathtt{native\_decide}\) in pinned Lean after stopping the long kernel reduction to release the shared slot. Its axiom audit names three generated evaluation axioms. The completeness and interval-count proofs use the ordinary kernel. For the smaller cap, the generated Lean module checks the roster and arithmetic in five core blocks in one bounded module using kernel reduction. Regenerate it with `python3 WholeSquareRarityMaskedCensus.py 200 60 --lean`. [Count transfer](../lean/WholeSquareRarityMaskedCensus.lean) · [Full-cap check](../lean/WholeSquareRarityMaskedCensusData.lean) · [Small-cap check](../lean/WholeSquareRarityMaskedCensusSmall.lean) · [Visible-only replay](../evidence/WholeSquareRarityMaskedCensus.py) · [Pinned audit](../evidence/WholeSquareRarityMaskedCensus.kernel.log)

## All-shell comparison and exceptions

The measured rates \(0/803\) and \(0/2024\) resolve the positivity of the finite denominators. They constrain only these caps and the fixed face boundaries \(T/U=1/4\) and \(U/T=1/4\). The entire fixed-core exposure with unit spacing satisfies \(h_8^2<K^3\). In the symbolic critical sectors, a growing interval of logarithmic radii requires a growing core cap above the scale \(H^{2/3}\). A single capped empirical instance cannot supply the conditional rate on that moving interval. [Height ceiling and moving cutoffs](WholeSquareRarityMaskedCohorts.md#moving-cutoffs-down-to-the-faces)

An all-shell transfer with exceptions would require a disjoint arithmetic removal and uniform bounds on the retained exposure and its hit flags. For example, on each of the three retained regions a proof of \(N_8(H)\ll H^{-2}N_{7,\cup}(H)\) and \(N_{7,\cup}(H)\ll H\log H\), with constants uniform on the chosen shell decomposition, would give an eventual subunit bound there. The removed families need their own arguments. In particular the compact Euler branch already contributes \(\gg H\) actual eight-mark shapes on observed-height shells for the uncapped common selection, with both arm hits built into the branch. A whole-population domination by the symbolic eight-mask mass \(J_8(H)\asymp H^{-1}\log H\) therefore needs a multiplier at least of order \(H^2/\log H\). The present count addresses the fixed-cap denominators. [Conditional model and actual Euler family](WholeSquareRarityMaskedCohorts.md#what-the-archive-identifies)
