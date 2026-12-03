# The defect across corner orientations and the two Pell directions

Start with an actual positive distinct primitive eight-mark scaffold, with
the southeast corner unmarked. Write its additive value table as
\(V_{ij}=R_i+C_j\), its exact missing value as \(F=V_{22}\), and a
positive integer probe as \(j_*\). Put \(\delta=F-j_*^3\). On the
integer root box with \(j_*\asymp H\), the integer arc in the dilation
test measures this error, with weight of order one for
\(|\delta|\ll H^{1/2}\). The original signed near-cube integral can
also use a narrower value window. The results below distinguish the
two notions of agreement of different orientations and give two
arithmetic exclusions on actual near scaffolds.
[Dilation and signed error](WholeSquareRarityDilation.md#prime-dilations-remove-the-nonintegral-rational-resonances) · [Earlier signed estimate](WholeSquareRaritySignedMinor.md)

## A single signed defect in all orientations

The rounded array of cubes is \(B=V-\delta e_{h}\), where \(h=(2,2)\).
For a pivot \((r,c)\), use its row and column as the five anchors and
predict \(B^\star_{ij}=B_{ic}+B_{rj}-B_{rc}\). Direct cancellation gives
\[
 B^\star_{ij}-B_{ij}
 =\delta(\mathbf1_{i=h_1}-\mathbf1_{r=h_1})
        (\mathbf1_{j=h_2}-\mathbf1_{c=h_2}).
\]
This covers all pivot choices, including the four corner
orientations and their transposes. Every cell is affected in some
orientation, and each reading is \(0,\delta\), or \(-\delta\). Exact
compatibility on the shared marks of two distinct exact deletion
charts forces \(\delta=0\). Indeed, after deleting any different cell
\(k\), choose another row and column distinct from the row and
column of both \(h\) and \(k\). The rectangle formed with \(h\)
avoids \(k\), has four supplied marks, and retains signed defect
\(\delta\). The second exact scaffold has already tested the
original closure.

If one relaxes the second chart, the same residual vector has
rank one as a function of \(\delta\). For any affected cell with
positive rounded root \(u\) and positive predicted root \(u'\),
\[
 |u-u'|=\frac{|\delta|}{u^2+uu'+u'^2}.
\]
On a comparable region with all rounded roots at least \(cH\) and
at most \(CH\), each predicted root is comparable to \(H\) when
\(|\delta|=o(H^3)\). Thus requiring root error at most \(H^{-3/2}\)
in all orientations contains the one-dimensional window
\(|\delta|\le c' H^{1/2}\), for a constant \(c'>0\), and is contained
in another constant multiple of that window. In the small-root
case a single affected cell with both roots at most \(T\) narrows the
value error to \(3T^2H^{-3/2}\); if that is below one, the test
forces exactness. In particular this applies at the critical
two-row scale \(T\asymp H^{2/3}\), after allowing a constant factor
in \(T\) for the predicted root. It does not give a new bound on
the exact population.

The same applies to multiplying fixed signed value windows.
For \(w_W(t)=(1-|t|/(W+1))_+\), the product over \(r\) nontrivial
readings is exactly \(w_W(\delta)^r\). It is at least \(2^{-r}\)
on \(|\delta|\le (W+1)/2\), with \(r\) fixed. Thus independent
integration in the Fourier variables for these tests gives one
value error with a modified weight. Treating the readings as
independent small errors would give a power gain that is absent
on the shared array.

Similarly, the earlier opposite-step congruence applies to each
of the four rectangles through \(h\). The lcm of all the resulting
step gcds divides \(\delta\). It can remove some nonzero errors
after the step labels are specified. When that modulus exceeds
the window it imposes exactness, just as the larger visible-gap
modulus in the signed sieve does. Using smaller effective moduli
would require a distribution result on the actual coupled tuple
of step gcds and the signed defect.
[Step congruences and the exact large-modulus sieve](WholeSquareRaritySignedMinor.md#near-window-spacing-and-the-gap-sieve)

## The two Pell directions when a defect is allowed

For a fixed column gap through the hole, let \(a\) be the rounded
bottom ordinary step and \(r\in\{b,c\}\) the two known steps. Use
\(V=2j_*-a\) for the bottom doubled midpoint, and \(U_r\) for the
known sum of roots. Since \(4((x+t)^3-x^3)=3t(2x+t)^2+t^3\),
the two norm equations read
\[
 3\big((aV)^2-arU_r^2\big)=a(r^3-a^3-4\delta).
\]
Their difference recovers the equality of the two known gap
representations. Transposition gives the corresponding two
norms for either row gap through the hole. If the perpendicular
step ending at \(j_*\) is \(e\), its shared coordinate obeys
\[
 e\,a(2j_*-a)-a\,e(2j_*-e)=ae(e-a).
\]
Thus endpoint agreement links the two systems but leaves the
same signed \(\delta\). The strips avoiding the hole are still
exact. These formulas apply to the two consecutive gaps and the
outer spans wherever they involve the probe.

For fixed bottom steps \(a,b\), the first gap is
\(P=(j_*-b)^3-(j_*-a-b)^3\). The second is
\(Q=j_*^3-(j_*-b)^3+\delta\). Hence
\[
 aQ-bP=ab(a+b)(3j_*-a-2b)+a\delta.
\]
Both visible rows have this same contrast. Subtracting their
readings again loses \(\delta\), so the genuine additional
constraint is on their shared integral data and the probe.
The uniform two-row bounds for exact shifts do not estimate the
new signed distribution in the varying \(\delta\)-window.
[Two shared norms and height hypotheses](WholeSquareSimultaneousPell.md) · [Two-gap elimination](WholeSquareRarityCuspSteps.md) · [Two-row translation](WholeSquareRarityCuspDoubleRow.md)

When \(a=ks^2,\ r=kt^2\) with positive integers, the norm factors
as
\[
 3k(tU_r-sV)(tU_r+sV)=4\delta-r^3+a^3.
\]
In the zero-factor case this forces \(r^3-a^3=4\delta\). In
particular, when \(r>a\), this case requires a positive defect.
In one damaged rectangle write its lower-left-in-root-order
entry as \(x\), its adjacent small-side readings as \(x+B,x+D\),
and the probe as \(x+B+D-S\). The two rounded opposite steps
are \(B-S,D-S\). With \(S>0\) and these steps positive, simultaneous
zero factors would require
\[
 B^3-(B-S)^3=D^3-(D-S)^3=4\delta.
\]
The difference is \(3S(B-D)(B+D-S)\), which is nonzero for the
actual distinct roots. At most one of the two square-direction
comparisons can have zero norm on this rectangle.
For the short error window the needed \(S>0\) also follows
directly from
\((x+B+D)^3-F=3BD(2x+B+D)\). This exceeds the error bound
whenever the adjacent-root sum exceeds a fixed multiple of \(W\);
the known far-root size floors give that for \(W=O(H^{1/2})\).
[Physical size floors](WholeSquareRaritySignedMinor.md#near-window-spacing-and-the-gap-sieve)

There is a separate exclusion for one zero factor in a small-row
cusp. Let \(r>a\ge1\) be the known and rounded steps, let
\(j_*\ge H\) be the far endpoint, and let \(T\) bound the upper
endpoint of the known pair. Put \(|\delta|\le W\). Its exact
gap \(G\) satisfies \(G\le3rT^2\) while the rounded gap
\(G-\delta\ge aH^2\). The resonance \(r^3-a^3=4\delta\)
implies \(r^2\le4W\), so
\[
 H^2\le 6 T^2\sqrt W+W .
\]
For \(W\asymp H^{1/2}\) it requires \(T\gg H^{7/8}\), well
outside the critical two-small-row scale. In the separated
small-row cusp \(T\le H/2\), the two gap bounds already give
\(r>a\) for \(W<H^2/4\). The nonsquare systems with moving
coefficients, and nonzero norm factors of large size, remain.
At this short-window scale, in every physical rectangle with a resonance the perpendicular
ordinary step is \(\gg H/\sqrt W\). Indeed the mixed product floor
from the signed analysis gives a product \(\gg H\) of the two known
ordinary steps, and the resonant step is at most \(2\sqrt W\).
In particular at the integer-arc scale the perpendicular step
is \(\gg H^{3/4}\).

## The leading cusp boundary for actual near misses

The first two visible rows have exactly the same span before the
probe is read. Write them as \((x,\ldots,z)\) and \((w,\ldots,y)\)
with \(y>z>0\) and \(x>0\). For the rounded bottom row let
\(E=a+b\ge2\) with first root \(j_*-E>0\). Then
\[
 z^3-x^3=y^3-w^3=j_*^3-(j_*-E)^3+\delta.
\]
For \(j_*\ge9\) and \(|\delta|\le j_*\), these hypotheses imply
**\(y^3>6j_*^2\)** on the actual near population. If \(E\ge3\),
the shared span exceeds \(6j_*^2\), since even \(E=3,\delta=-j_*\)
gives \(9j_*^2-28j_*+27>6j_*^2\). If \(E=2\) and
\(y^3\le6j_*^2\), the second-row start satisfies
\(w^3\le13j_*\). But \(w^3=y^3-z^3+x^3>3z^2\) by integer
spacing, and the first span gives \(z^3>4j_*^2\).
Comparison of the sixth powers contradicts \(j_*\ge9\).
This is an effective exclusion of both exact and nonzero errors
through the earlier two-row onset, with both signs of defect.
It transposes and holds without a common-content hypothesis.
For applying it to the actual probes with \(|\delta|\le j_*\),
the signed spacing proof uses \(F\ge j_*^3/2\) and gives both
incident cube gaps greater than \(j_*^{4/3}/16^{1/3}\).
Thus for \(j_*>16\) the probe is above both incident roots,
so the rounded bottom steps are indeed positive.

The general leading-constant boundary also persists. If
\(y^3\le3E j_*^2\), the span gives
\(2z^3>E j_*^2\) for \(j_*\ge2\) and \(|\delta|\le j_*\),
using \(j_*^3-(j_*-E)^3>E j_*^2\) and \(2j_*\le E j_*^2\).
The second-row start is at most \(3E^2j_*+j_*\) in cube value.
Together with \(w^3>3z^2\) this gives \(z^2<2E^2j_*\).
Taking powers and cancelling yields the effective bound
**\(j_*<32E^4\)**. In particular for fixed rounded span step \(E\)
the leading window excludes sufficiently large near scaffolds
before applying any congruence to the missing cube.
[Exact onset and boundary for comparison](WholeSquareRarityCuspSteps.md#uniform-count-and-the-two-row-boundary)

The boundary statement also controls the full weighted integer arc
on the leading cusp. At \(JL\asymp H^{3/2}\) the weight of an error
\(\delta\ne0\) is \(O(\min(1,H/\delta^2))\). In a two-row or
two-column stratum capped by \(T\), its portion with
\(|\delta|>j_*\) is \(O_\eta(T^{4/3+\eta}/H)\), by the known small
anchor count. Hence this tail tends to zero for
\(T\le H^\theta\) with fixed \(\theta<3/4\).
In particular, for either cap \(T^3\le6H^2\) the onset removes
the whole \(|\delta|\le j_*\) contribution and the remaining
weighted tail is \(O_\eta(H^{-1/9+\eta})\). Here any integer-arc
probe is at least the integer shell endpoint \(H\).
For comparable roots the whole-box bound gives only
\(O_\eta(H^{1/3+\eta})\) for the corresponding tail.
[Small-anchor bound](WholeSquareRarityFreeAnchors.md#a-uniform-target-using-nonzero-integer-errors) · [Integer-arc weights](WholeSquareRarityDilation.md#prime-dilations-remove-the-nonintegral-rational-resonances)

## Stability under rearranging the nine rounded roots

The separated cusp also permits comparing different permutations
of the same nine distinct rounded cubes. Assume six are at most
\(M\) and three are above \(M\), with least and greatest cubes
\(m,X\). Consider sorted assignments of these values for which
every rectangle has absolute defect at most \(W\). This includes
any rounded one-hole assignment with error at most \(W\).
If \(m+X-W>2M\), then the sum of the lower-left and upper-right
values exceeds \(2M\). At least one of them exceeds \(M\), and
its full far row or column is the ordered triple of greatest
values. Transpose where needed to put this triple at the bottom.
Write it as \(b_0,b_1,b_2\).

For \(i=1,2\), the approximate outer rectangle with bottom
positions \(0,i\) reconstructs the \(i\)-th first-row value within
\(W\) of \(L_i=m+b_i-b_0\). There is at most one positive integer
cube in that interval provided \(L_i-W\ge0\) and
\[
 (L_i-W)^2>(2W)^3 .
\]
Indeed a difference of two positive cubes exceeds the square
of their larger root. If both cubes are in the interval, this
would force the sixth power of the larger root to be at most
\((2W)^3\), contradicting its cube value at least \(L_i-W\).
The first-row initial value is already \(m\), and the ordered
middle row consists of the three remaining cubes. Thus the sorted
near arrangement is unique up to transposition under these
explicit inequalities. In the separated two-row cusp the far
roots are \(\asymp H\), their positive cube gaps are \(\gg H^2\),
and \(M=o(H^3)\). The inequalities therefore hold throughout
the \(q=1\) range \(W=O(H^{5/4})\) for sufficiently large \(H\).
Even an alternative permutation of the same nine integers in
that cusp cannot supply another independent signed error.
[Exact rearrangement for comparison](WholeSquareRarityCuspDoubleRow.md#rearranging-the-actual-entries)


## Remaining estimate

On the entire primitive eight-mark population, the comparable
region still requires a genuinely coupled estimate for the actual
short nonzero errors, as well as exact closures. For the weighted
integer-window count in the dilation criterion it is enough to
make the limsup below one after the indicated arithmetic
exclusions. Equivalently, on the narrower window of the existing
signed integral one can seek a subunit bound from the signed
complementary-arc term, with its known small contribution from
the main arcs. In that formulation, inserting only the shared
orientation conditions replaces the one error weight by its
fixed power. Inserting a modulus that is already larger than
the window returns the exact count. Neither gives the needed
signed cancellation across different real anchors and their
consistent Pell data. No uniform cutoff for the residual shapes
follows from the displayed identities.
[Signed minor arcs](WholeSquareRaritySignedMinor.md#what-the-conditioned-moments-control) · [Weighted integer window](WholeSquareRarityDilation.md#prime-dilations-remove-the-nonintegral-rational-resonances)

## Verification

Lean checks the complete pivot-defect formula, reachability of
every cell, second-deletion exactness, the subunit small-root
test, the signed Pell norm and overlap identities, the perturbed
two-gap contrast, the square-factor and resonance constraints,
the near-defect cusp onset and boundary, and the integer
inequalities for the near rearrangement. The comparison of
orientation windows, the congruence interpretation, the
rearrangement deduction and the asymptotic estimates are written
arguments.
[Lean](../lean/WholeSquareRarityCornerDefect.lean) · [Pinned audit](../evidence/WholeSquareRarityCornerDefect.kernel.log)
