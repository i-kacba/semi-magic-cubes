# Rectangle masks and translation phases

The four-hit cap and the shared opposite branch projections are compatible
with almost uniform phase weights on both axes. The construction below uses
all nine local cube roots of a common additive value array. Its weighted
obstruction applies to local data and incidence. A uniform height bound on
primitive grids of nine rational cubes remains open.

## Exact transfer at a common-width prime

Use the orientation of `WholeSquareMixedCubicBand.ratio`. For rows \(r<s\)
and columns \(c<d\), write \(q=g_{rc}g_{sd}/(g_{rd}g_{sc})\). The mask
at \(p\) reads the digit \(v_p(a^3+2b^3)\bmod 3\) for \(q=a/b\) in lowest
terms. At a hit away from 2 and 3, \(q\) is a unit. On the unit chart the
digit is precisely \(v_p(q^3+2)\bmod 3\). Reducing \(q^3+2\) to zero
therefore supplies a candidate hit. Exact depth one supplies a hit.
[Mask and four-hit cap](../lean/WholeSquareSixShiftGlobal.lean) · [Digit and valuation transfer](../lean/WholeSquarePhaseMaskTransfer.lean)

Suppose the first row is marked, with physical cubes \(w^3 A_j\),
\(A_j=a_j^3\), and \(v_p(w)=e>0\). Suppose both shifted rows have full
width at \(p\), so their physical cubes \(U_{ij}\) are units. Additivity
gives \(U_{id}=U_{ic}+w^3(A_d-A_c)\). After cancellation the exact transfer is

\[
 q_{0i,cd}^3+2
  =\frac{(A_c+2A_d)U_{ic}+A_c w^3(A_d-A_c)}{A_dU_{ic}}.
\]

If the marked row is later in the ordered pair, the corresponding
expression is
\[
 q_{i0,cd}^3+2
  =\frac{(A_d+2A_c)U_{ic}+2A_c w^3(A_d-A_c)}{A_cU_{id}},
\]
where the subscript \(i0\) denotes the marked row as the later row, regardless
of its physical index. In the first formula with \(A_c,A_d\) units, if
\(v_p(A_c+2A_d)<3e+v_p(A_d-A_c)\) then the valuation is exactly
\(v_p(A_c+2A_d)\), for either partner row. The same calculation with the
reversed expression uses \(A_d+2A_c\) away from 2. At or beyond the
correction depth the unit cube in the partner row can affect the digit.
If the primitive roots have equal positive valuation, factor out their
common power before applying the formula. Unequal valuations give a
nonunit ratio and no hit away from 2 and 3. The three rectangles on the
two unit rows are neutral since \(q^3\equiv1\pmod p\). Thus the first
formula describes six rectangles, in two groups of three.
[Exact oriented formulas and transposition](../lean/WholeSquarePhaseMaskTransfer.lean)

At \(p>3\), replacing any local root by a unit cube-root-of-unity multiple
preserves \(q^3+2\) exactly on all nine rectangles. It changes the phase
of the corresponding point on \(C_{H,K}\). If the two unit rows have
starts congruent modulo \(p^{3e}\), reference roots can be chosen to
agree in reduction. At split primes any of the 27 relative phase triples
can then be prescribed with the same nine mask digits. For a split prime
where \(-2\) has no cube root, all nine positions are neutral for the
mask. Those primes can still carry phase weights. At inert primes the
relative phase is unique on rational lifts. A mask hit there is possible
since cubing on residue units is bijective. The four-hit cap supplies no
lower bound for the share of width carried by inert primes. At 2 or 3 the
four-hit input is unavailable. Unequal widths and nonintegral normalized
shift differences also fall outside the sufficient \(4e\) contact input.
[Phase invariance and prescription](../lean/WholeSquarePhaseMaskTransfer.lean) · [Contact hypotheses](WholeSquareTranslationRepulsion.md)

## Opposite branch projections and the physical pair

An integral normalized difference of the two shifted rows at \(p^e\mid w\)
charges \(p^{3e}\) to the same difference of the two opposite primitive
cube values. The marked row and perpendicular contents are coprime. For
every ordering of the three opposite primitive values, this difference or
its negative is one of \(H_v,K_v,K_v-H_v\). The discriminant of the monic
sextic is \(3^6 16^3 H_v^4 K_v^3(K_v-H_v)^3\), so \(p^{9e}\) divides all
six expressions. The three choices of denominator for either of the two
opposite marks thus use the same branch-collision support. Which factor
receives exponent four depends on the ordering. These charges are repeated
readings of the same shift difference.
[Physical divisibility and all six orderings](../lean/WholeSquarePhaseMaskTransfer.lean) · [Sextic and discriminant](WholeSquarePolarNumerators.md)

At such a prime the marked row has an integral point, while both shifted
rows reduce at infinity. Only the pair of those two shifted rows can earn
the common-width contact. Switching to either other physical pair cannot
recover a missing phase. Changing the marked content along one axis
rescales the three points on the same curve by a rational cube scaling.
At a prime assigned to a different mark, the common-width pair is the
complement of that mark. It has its own distribution of the 27 labels.
On common unit entries write the root phases as
\(x_{ij}\in\mathbf F_3\) relative to compatible reference roots. The
horizontal pair reads \(\alpha_j=x_{2j}-x_{1j}\). The perpendicular
column pair \(c,d\) reads \(\beta_i=x_{id}-x_{ic}\), so
\(\beta_2-\beta_1=\alpha_d-\alpha_c\). Setting the first unit row to any
phase triple and the second to its sum with \(\alpha\) realizes every
\(\alpha\) and all these identities at once. The paired roots in the
other axis encounter a branch collision there, and cannot be counted a
second time as good common-width places. The three genus-two quotient
characters \(x+y-z,x+z-y,y+z-x\) together give a bijection on
\(\mathbf F_3^3\), so balancing all 27 triples balances the three quotient
labels together.
[Phase differences and quotient bijection](../lean/WholeSquarePhaseMaskTransfer.lean)

## A weighted mixture on one additive array

Use primes \(p>7\) splitting completely in
\(\mathbf Q(\zeta_3,\sqrt[3]{-2})\), assigning disjoint finite sets to row
and column marks. For a prime assigned to the first row at depth \(e\),
take the local template

\[
 X_{0j}=p^{3e}A_j,\qquad
 X_{1j}=1+p^{3e}A_j,\qquad
 X_{2j}=1+p^{3e}(A_j+1).
\]

Take \(A_j=a_j^3\) with residues \((4,-2,1)\). Their differences are
units. For the adjacent column pairs \(01,12\), arrange exact depth one
of \(A_c+2A_d\). For \(02\) the combination is a unit. To choose the
lifts, fix \(a_2\) and choose \(a_1\) modulo \(p^2\) to avoid the one
forbidden lift for \(12\). Then choose \(a_0\) to avoid the one forbidden
lift for \(01\). The two derivatives are units. At \(31\) the integral
representatives \((28,11,1)\) already work. The mask has exactly four
hits. Write pair labels in repository order \(0=12,1=02,2=01\). The four
positions are \(\{1,2\}\times\{0,2\}\). The normalized shift difference
has valuation zero. All six shifted unit roots can be lifted by Hensel
from any independently chosen phase. Transposition gives the same
construction on column marks. At the last row, reverse \(A_j\) in the
marked row and place the two unit rows before it. The reversed formula
gives the four positions \(\{0,1\}\times\{0,2\}\).
[Depth-one certificate and oriented mask profiles](../lean/WholeSquarePhaseMaskTransfer.lean)

For data covering every rectangle as well as every prescribed support
prime, use these first and last profiles and their transposes. They miss
only \((1,1)\). A first-row profile with residues \((-2,8,1)\) has just
the \(02\) hit, again at depth one after choosing a lift. It fills
\((1,1)\) and keeps all active branch gaps units. At \(31\) one can use
\((11,2,1)\). Thus every prescribed good width prime can have a nonempty
mask, and all nine classes can be hit somewhere. The four-hit profiles
can carry arbitrarily close to all the weight, since the finite set of
additional primes can have fixed depth. The additional plane theorems
require a two-dimensional span of the nine classes. That hypothesis
would preclude these different nonempty masks; it is separate from the
universal four-hit cap. If middle marks are included,
use the first-row cube template on the middle row and put one unit row
on either side. The two forward adjacent hits still work and the reverse
readings are units in the shifted expression away from 2 and 3. This
permits separate bad-concentration groups for any middle marks as well.
[Coverage of all nine positions](../lean/WholeSquarePhaseMaskTransfer.lean)

Assign one distinct prime to each of the 27 phase triples on each marked
axis. Set \(e_p=\lceil T/\log p\rceil\). The weight at each rational prime
is between \(T\) and \(T+\log p\). In the deck field each of its two
places has half this weight and the two labels are negatives. For any
fixed label the resulting matched weight is at most
\(T+\max_p\log p\), up to a bounded contribution from additional places.
The total on each axis is at least \(27T\). Thus the largest matched share
on each axis approaches \(1/27\), the sharp floor when all places have
full width on the chosen pair and an integral difference. For each fixed
rotation the local contact orders at uniform weights are \(4e,e,e\) on
three of the 27 labels and zero on the others, with no extra depth from
the unit shift difference. This gives leading contact \(2\log(w)/9\)
per rotation, the same size as the gap inequality with zero pairing and
sum of start heights \(6\log(w)\). For a single genus-two quotient the
corresponding contact is \(2\log(w)\) per rotation. The six opposite
branch expressions and the nine nonempty mask positions therefore add
no strict margin to either leading calculation.
[Exact equal-weight model](../lean/WholeSquarePhaseMaskTransfer.lean) · [Unaveraged contact coefficients](WholeSquareTranslationRepulsion.md)

All these prime conditions can hold on the same nine cube *values*.
At each prime prescribe the five independent additive parameters of the
template modulo \(p^L\), with \(L>3e+2\). CRT on those parameters gives
one exact integer additive array. Unit Hensel lifting gives the required
root at each of the nine positions over every prescribed completion.
The parameters may be taken to give positive real values, strictly rising
on both axes and with all nine distinct. The assertion concerns the
chosen prime support and its weights. The unprescribed primes of a global
class and rational cube roots of the array are further constraints.
[Existing integer CRT and Hensel construction](WholeSquareRungeJoint.md)

For the first-row and first-column marks one can make the support of
both start denominators exact in this model. Let \(D_h,D_v\) be the
products of the assigned powers on those two marks. Prescribe roots for
the five entries in the first row and first column, including their
phases, to the required precision at every prescribed prime. Choose the
corner root as \(D_hD_v r\) by CRT, with \(r\) a unit at the assigned
primes. Choose the two other roots on the first row to be divisible by
\(D_h\), and the two other roots on the first column by \(D_v\).
Their free factors retain all prescribed residues. Impose that one free
factor on each mark be coprime to \(r\), by further congruences at its
prime divisors. The prescribed residues already make the free factors
coprime to the opposite content and make the two shifted starts units
at the primes of their own content. Thus the marked contents are exactly
\(D_h,D_v\) and the two start denominators are \(D_h^3\) in the row
normalization and \(D_v^3\) in the column normalization. Taking the nine
additive values determined by the five chosen cubes preserves every local
requirement. This leaves four entries to be cubes over \(\mathbb Q\).

## Simultaneous real windows and the missing global bound

For the first-row and first-column marks on an actual primitive grid,
\(d_hd_v\mid g_{00}\). If the shifted root starts satisfy
\(g_{20}/d_h\le R\) and \(g_{02}/d_v\le S\), then \(d_v\le R\),
\(d_h\le S\), and the corner identity gives \(Z^3\le2(RS)^3\).
Thus two fixed real windows at this corner already bound the grid.
In the full-width slice the sum of the two start heights on **each** axis
is at least \(6\log(d_hd_v)\), because each reduced start numerator is the
cube of a root at least \(g_{00}\). Writing \(u=\log d_h,v=\log d_v\),
contact of exactly \(4e\) at matched places cannot beat both leading
budgets: it would require \(4\theta_hu,4\theta_vv\) each strictly greater
than \((22/9)(u+v)\), with \(\theta_h,\theta_v\le1\). This calculation
specifically concerns corner marks and contact with no additional valuation
of the normalized difference.
[Corner bound and margin in Lean](../lean/WholeSquarePhaseMaskTransfer.lean)

The missing global input is a weighted bound for the actual rational roots.
For one marked line in the full-width window it would suffice to find a
single rotation with mass fraction at least \(11/18+\epsilon\) at good,
integral-difference places, and to control the start-window and curve-height
errors as the line varies. More generally the quantity to lower-bound is
\(\sum_{\mathfrak p\text{ matched}}(4e_{\mathfrak p}+v_{\mathfrak p}(\delta))
\log N\mathfrak p/[F:\mathbf Q]\), compared directly with
\((11/27)(h(t_P)+h(t_Q))+C_C\). Counting hits, branch projections or
physical pairs supplies neither of these weighted controls.
[Height cutoff](WholeSquareTranslationRepulsion.md)
