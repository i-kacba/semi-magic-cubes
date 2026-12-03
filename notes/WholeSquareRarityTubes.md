# Four residual cube tubes

Let \(H\) be a positive integer and \(0<h\le 1/4\). Work on the sorted
additive chart of positive, pairwise distinct values
\[
 V=
 \begin{pmatrix}
 a&d&e\\
 b&x&y\\
 c&z&w
 \end{pmatrix},\qquad
 x=b+d-a,\quad y=b+e-a,\quad z=c+d-a,\quad w=y+z-x .
\]
The three rows are increasing down every column, and the three columns are
increasing across every row. The shell is \(H^3\le w<8H^3\). The optional
minimum cutoff is \(a\ge\epsilon H^3\). Here \(h\) is a tolerance in raw
cube-value units. Define \(T_h\) to be the portion of the chart where each of
\(x,y,z,w\) is within strict distance \(h\) of a positive integer cube. Use
Lebesgue measure \(\mu\) in the five **anchor roots**. The assertions below are
about this four-constraint continuum tube and about the mass assigned to each
actual grid under a specified packing. The all-nine-cell weighted integral
uses a different density. [All-nine-cell estimate](WholeSquareRarityArchimedean.md)

## Coordinates and exact labels

Replace \((a,b,c,d,e)\) by \((a,b,x,y,z)\). The inverse is
\[
 (a,b,c,d,e)=(a,b,b+z-x,\ a-b+x,\ a-b+y).
\]
The matrix has determinant \(1\), so the volume element in the root chart is
\[
 d\mu=\frac1{3^5}(abcde)^{-2/3}\,da\,db\,dx\,dy\,dz .
\]
This follows by applying \(dt^{1/3}=\frac13 t^{-2/3}dt\) to each of the five
anchor values, followed by the linear substitution. In particular the
density on a fixed interior \(a\ge\epsilon H^3>0\) is bounded above and below
by constants depending at most on \(\epsilon\), times \(H^{-10}\).
Equivalently, writing \(\alpha=a^{1/3}\), \(\beta=b^{1/3}\), one can
keep the free coordinates in root units:
\[
 d\mu=\frac1{3^3}(cde)^{-2/3}\,d\alpha\,d\beta\,dx\,dy\,dz .
\]

If \((X,Y,Z,W)\) are the four integer cube labels at any point in \(T_h\), then
\[
 |X+W-Y-Z|<4h\le 1.
\]
Thus \(X+W=Y+Z\). The label is unique since any two integer cubes differ by at
least 1. In the three errors
\((\eta_x,\eta_y,\eta_z)=(x-X,y-Y,z-Z)\), the normal set before clipping by
the chart is
\[
 |\eta_x|,|\eta_y|,|\eta_z|<h,\qquad
 |\eta_y+\eta_z-\eta_x|<h .
\]
It has exact volume \(16h^3/3\). After reflecting \(\eta_x\) and scaling the
cube to \([0,1]^3\), the last inequality restricts the sum of the three
coordinates to \((1,2)\). The two discarded simplices each have volume
\(1/6\) in the unit cube. In particular the fourth tolerance leaves the
power \(h^3\). A fixed smooth bump supported in the tolerance interval and
positive on a smaller core gives the same order. For lower estimates with
that bump, use a fixed shrunken copy of each normal box.

## Disjoint boxes at actual grids

Take any subset \(G\) of the actual positive, distinct **integer** cube
grids in the shell on this chart, for example just the primitive ones. At a
grid \(g\) with minimum root \(A_g\), set \(L=A_g^2/16\). Translate the box
\[
 \Delta a,\Delta b\in[0,L),\quad
 \eta_x\in[0,h/4),\quad
 \eta_y,\eta_z\in[h/4,h/2)
\]
to its \((a,b,x,y,z)\) coordinates. The last residual error satisfies
\(0<\eta_w<h\). Each of the nine value shifts has magnitude less than \(L+h\).
Since \(A_g\ge1\), \(L+h\le5A_g^2/16\), while every gap between distinct original
cube values is at least \(3A_g^2\). The entire strict order persists, and
\(a\) remains at least \(A_g^3\). The lower shell endpoint persists because
\(\eta_w>0\). The upper endpoint persists because the largest integral root
is at most \(2H-1\), and the gap to \((2H)^3\) exceeds \(h\).

Distinct labels give disjoint boxes. For a common label, distinct grids
differ in at least one of the free coordinates \(a,b\). Each forward interval
ends before the next integer cube, even when the chosen lengths differ, so
these boxes are also disjoint. The value volume is
\(L^2(h/4)^3=2^{-14}A_g^4h^3\). All five anchor values are \(\le8H^3\), so the
root volume of the box is at least
\(3^{-5}2^{-24}A_g^4h^3H^{-10}\). Consequently, for
\(G_\epsilon=\{g\in G:A_g^3\ge\epsilon H^3\}\),
\[
 \sum_{g\in G}A_g^4\le 3^5 2^{24} H^{10}h^{-3}\mu(T_h),
 \qquad
 |G_\epsilon|\le 3^5 2^{24}\epsilon^{-4/3}H^6h^{-3}
             \mu(T_h\cap\{a\ge\epsilon H^3\}).
\]
These are deterministic inequalities, including when there are zero grids.
On a fixed positive interior, the boxes have mass comparable to
\(h^3H^{-6}\), since \(A_g\asymp H\). More generally, any box inside that
interior with one residual label and bounded root distance in the two free
coordinates has mass \(O_\epsilon(h^3H^{-6})\). In fact each free coordinate
takes values in an interval of length \(O(H^2)\) in raw value units, and the
normal volume is \(O(h^3)\). Using the whole single-label fibre can raise this
credit to at most \(O_\epsilon(h^3H^{-4})\), from two free value ranges of
length at most \(8H^3\).

Let \(R_H\) count the exact labels with nonempty fibre in \(T_h\). The fibre
upper bound with the cutoff retained gives
\[
 \mu(T_h\cap\{a\ge\epsilon H^3\})
 \le 3^{-3}\frac{64}{3}\epsilon^{-2}h^3H^{-4} R_H.
\]
In root units the density is at most \(3^{-3}\epsilon^{-2}H^{-6}\), the two
free-root ranges have area at most \(4H^2\), and the unclipped normal volume
is \(16h^3/3\). Combined with the preceding packing it gives an upper bound
of order \(\epsilon^{-10/3}H^2R_H\), explicitly exhibiting the two
free-root directions that the continuum argument leaves.

## Interior mass with nonintegral anchors

For \(H\ge144\) take each integer \(n\) in \([H/9,H/8]\) and set \(u=n^3\).
Use the exact residual rectangle \((X,Y,Z,W)=(u,729u,1000u,1728u)\), from
\(1^3+12^3=9^3+10^3\). Allow
\[
 a\in[u/4,5u/16),\qquad b\in[u/2,9u/16),\qquad
 \eta_x,\eta_y,\eta_z\in[-h/4,h/4).
\]
Throughout the box the nine values satisfy
\(a<b<d<x<e<y<c<z<w\). This follows by inserting the endpoint
bounds into the linear formulas for \(c,d,e,w\). In particular all rows and
columns are strictly sorted. The base cutoff is
\(a\ge n^3/4\ge H^3/2916\). The largest value differs from \(1728n^3\) by
at most \(3h/4\), so \(H^3\le w<8H^3\). For any
\(0<\epsilon\le1/2916\) these boxes already lie in the truncated interior.
Their raw volume is \(2^{-11}n^6h^3\) each. The same density lower bound
\(3^{-5}2^{-10}H^{-10}\) gives \(\gg h^3H^{-4}\) per box. The labels are
disjoint and the interval for \(n\) contains at least \(H/144\) integers.
Thus
\[
 \mu\bigl(T_h\cap\{a\ge\epsilon H^3\}\bigr)\gg h^3H^{-3}
 \qquad(0<\epsilon\le1/2916).
\]
This lower bound also holds for all sufficiently large \(H\) after requiring
\(\operatorname{dist}(a^{1/3},\mathbb Z)\ge1/4\). The interval for \(a^{1/3}\)
has length \(\bigl((5/16)^{1/3}-(1/4)^{1/3}\bigr)n\). In each full unit
subinterval keep its central half. Once the interval has length at least 4
this keeps at least one quarter of its root length. The derivative of the
cube on this interval is bounded above and below by constants times \(n^2\),
so a fixed proportion of the value volume survives as well. This is a
family of real tube points with explicitly nonintegral base roots. The
homothetic labels enter because the tube conditions ask only for a residual
cube rectangle. Primitivity of a full grid is a further arithmetic condition
on the nine snapped roots.

The same ratio persists if the two free roots must be within
\(0<\sigma\le1/4\) of integers. Restrict the family to \(7\mid n\).
In the two free root intervals keep intervals of radius \(\sigma\) around
integers \(A\equiv1\pmod7\) and \(B\equiv-1\pmod7\), respectively.
For large \(H\) there are \(\gg H\) such centres in each interval with their
full radius inside. Their raw value area is \(\gg \sigma^2H^6\), since the
cube derivative is \(\asymp H^2\) in each free direction. There are also
\(\gg H\) allowed labels. The resulting mass is \(\gg \sigma^2h^3H^{-3}\).
At each kept point the rounded free roots are \(A,B\), and the chosen
label requires the anchor \(d=A^3-B^3+n^3\equiv 2\pmod7\). The cube
residues modulo \(7\) are \(0,1,-1\), so none of these rounded pairs can
complete for its label. A single-label credit confined to one such pair of
free-root neighbourhoods has mass \(O_\epsilon(\sigma^2h^3H^{-6})\).
Thus merely localizing the two free roots to their lattice at any positive
scale in this range leaves the factor \(\gg H^3\) in the mass comparison.

One can also keep \(\gcd(n,A,B)=1\), the primitivity test on the six
specified roots. Restrict \(n/H\) to a sufficiently short interval inside
\((1/9,1/8)\) so that both free-root intervals contain common subintervals
of length proportional to \(H\), with room for radius \(\sigma\).
In this product of three intervals, the specified residues modulo \(7\)
give \(CH^3+O(H^2)\) integer triples for some \(C>0\). For each prime
\(p\ne7\), the number with \(p\mid n,A,B\) is at most
\(CH^3/p^3+O(H^2/p^2+H/p+1)\), by the Chinese remainder theorem in
each coordinate. The union over \(p\le H\) removes at most
\(CH^3\sum_{m\ge2}m^{-3}+O(H^2+H\log H)\), and \(7\) divides neither
free centre. As \(\sum_{m\ge2}m^{-3}<1\), there are still \(\gg H^3\)
disjoint boxes on these triples. Each has mass
\(\gg \sigma^2h^3H^{-6}\).

## The remaining discrete estimate

For the unfiltered four-residual tube, total mass divided by the best possible
uniform single-grid credit from bounded-root-size neighbourhoods in this
interior is \(\gg H^3\). Even charging a whole fibre per grid leaves a ratio
\(\gg H\) for this comparison. Both statements are uniform in \(h\), so a
smaller \(h\) or any cutoff \(\epsilon\le1/2916\) leaves the obstruction in
place. In normalized coordinates with tolerance \(\delta=h/H^3\), root
volume is divided by \(H^5\). The interior mass is \(\gg H\delta^3\), and
bounded-root-size credit is \(O_\epsilon(\delta^3H^{-2})\).
The comparison concerns the full positive mass with these per-grid credits.
Arithmetic deletion of labels or localization within fibres would change
that mass.

For each exact residual rectangle the discrete problem is to choose two
integer roots \(A,B\) with \(a=A^3,b=B^3\), and test jointly whether
\[
 B^3+Z-X,\qquad A^3-B^3+X,\qquad A^3-B^3+Y
\]
are positive integer cubes. One must retain the order, shell, distinctness
and primitivity of all nine roots. This test is equivalent to grid
completion for the fixed rectangle. The continuum estimate gives no
discrepancy bound for this conditional intersection. For the explicit
packing inequality here, a filtered measure retaining all the designated
grid boxes and satisfying
\[
 \mu_{\rm filtered}<3^{-5}2^{-24}\epsilon^{4/3}h^3H^{-6}
\]
would suffice to exclude a grid in the truncated shell. This threshold is
specific to the displayed packing inequality.

A concrete finer scale permits certifying integer completion by rounding.
Suppose each of the five anchor roots in a tube point is within \(\sigma\le1\)
of an integer root. Before rounding all five roots are at most \(2H\), so
each rounded anchor changes in value by at most \(27H^2\sigma\), by the mean
value theorem on \([0,3H]\). Each residual is a signed sum of three anchors.
If \(h+81H^2\sigma\le1\), every rounded residual differs by strictly less than
one from its original cube label and is an integer. It therefore equals that
label exactly. One still checks positivity, distinctness, shell and
primitivity on the snapped grid. For example \(\sigma=1/(120H^2)\) suffices
for this rounding test when \(h\le1/4\).

On the truncated interior the optimal order of the single-label credit
inside radius \(\sigma\) in **all five anchor roots** of an actual grid is
\[
 \asymp_\epsilon \sigma^2H^{-6}\min(h,H^2\sigma)^3
 \qquad(0<\sigma\le1/4).
\]
For the upper bound, use the two free-root intervals of length \(2\sigma\).
In every normal coordinate, the anchor-root proximity moves each
closure value by \(O(H^2\sigma)\), in addition to the tolerance \(h\).
The three-anchor density in these coordinates is \(O_\epsilon(H^{-6})\).
For the lower bound, use the same disjoint forward boxes as before with
\(L=A_g^2\sigma/16\) and with \(h\) in the box replaced by \(\min(h,L)\).
All anchor values stay at least \(A_g^3\) and move by less than
\(2L=A_g^2\sigma/8\). The derivative of the positive cube on the relevant
root intervals is at least \(3A_g^2\), so the boxes lie in the prescribed
root neighbourhoods. Their mass is
\(\gg H^{-10} L^2\min(h,L)^3\), giving the asserted lower bound because
\(A_g\asymp_\epsilon H\). In particular for fixed positive \(h,\epsilon\)
and \(\sigma=1/(120H^2)\), both bounds have order \(H^{-10}\). An upper
estimate of \(o(H^{-10})\) for the filtered mass in that setting would
suffice for eventual exclusion. [Conditional counting route](WholeSquareRarityCount.md)

## Verification

The Lean module checks the two coordinate maps and unit determinant, exact
and unique integer labels, normal core inequalities, the two rectangular
value volumes, the shift and gap bounds, the ordered interior example and
its shell, the subunit rounding implication, and the modulus-\(7\)
obstruction on the rounded free roots. The cross-section simplex
volume, changes of variables for the root density, measure estimates,
disjoint union over labels and final counting comparison are written proofs
above. [Lean](../lean/WholeSquareRarityTubes.lean) · [Pinned audit](../evidence/WholeSquareRarityTubes.kernel.log)
