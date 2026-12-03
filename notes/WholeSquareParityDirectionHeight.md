# Height of one distinct parity direction

Let \(A,B,C,X,Y,Z_*\) denote the **cubed physical transversal products**,
with \(A\) the identity and \(Z_*\) the reverse permutation, in the
label convention of \(\texttt{WholeSquareCyclicGrowth}\). The largest
physical root is \(Z\), so \(Z_*\) and \(Z^3\) refer to different
quantities. Set
\[
 e_1=C-A,\quad e_2=B-A,\qquad
 o_1=Z_*-X,\quad o_2=Z_*-Y .
\]
All four differences are positive. Their pairwise gcds are \(g_e,g_o\),
and write \(D_e=\max(e_1,e_2)/g_e,\ D_o=\max(o_1,o_2)/g_o\).
Sorting within either triple, its affine direction is represented by
\((0,m/n,1)\), where \(m,n\) are the reduced differences from the
smallest cubed score. The denominator \(n\) equals \(D_e\) or \(D_o\).
Subtracting one gap from the other or exchanging the gaps preserves
their gcd and the full span. This covers the odd convention using
distances from the largest score as well. A distinct reference side
has \(0<m<n\). The double-tie exclusion guarantees that at least one
side is distinct on every integer grid. [One-direction transfer and inputs](WholeSquareSpectralOneDirection.md) · [Double-tie exclusion](../lean/WholeSquareBalancedTrace.lean)

## The additive axes and the two resultants

Let \(T=g_{00}^3\), use \(p,u\) for the adjacent horizontal cube gaps
and \(r,v\) for the vertical gaps, and put \(H=p+u,\ V=r+v\).
The physical cube values are \(T\) plus the two axial offsets.
The two pairs of differences are affine in \(T\). The even forms are
\[
\begin{aligned}
 e_1&=(pr+Hv)T+pr(H+V)+pHv,\\
 e_2&=(pr+Vu)T+pr(H+V)+rVu .
\end{aligned}
\]
The odd forms are
\[
 o_1=(Hv+ur)T+pHv+Vur,\qquad
 o_2=(pV+ur)T+(H+r)pV+Vur.
\]
Write \(\Pi_H=puH,\ Q_H=p^2+pu+u^2\) and
\(\Pi_V=rvV,\ Q_V=r^2+rv+v^2\).
The slope–offset resultants, taking the first slope times the second
offset minus the second slope times the first offset, are
\[
 R_e=\Pi_V Q_H-\Pi_H Q_V,\qquad
 R_o=\Pi_V Q_H+\Pi_H Q_V>0 .
\]
The coefficients corresponding to the two signs are made from exactly
the same physical axes. [Lean](../lean/WholeSquareParityDirectionHeight.lean) · [Earlier odd resultant](WholeSquareSpectralResultant.md)

Put \(G=\gcd(p,u)\gcd(r,v)\), and let \(H_0=H/\gcd(p,u)\) and
\(V_0=V/\gcd(r,v)\). Both slopes of each side are multiples of \(G\).
Cross-multiplication of the two differences therefore gives
\[
             Gg_e\mid R_e,\qquad Gg_o\mid R_o.
\]
The sum of the two slopes on each side is at least \(HV\), and every
offset is positive. Each maximal difference is at least \(HV T/2\).
Consequently
\[
 HV T G\le2R_oD_o,\qquad
 HV T G\le2|R_e|D_e\quad(R_e\ne0).
\]
Since \(4R_o\le H^2V^2(H+V)\) and \(|R_e|\le R_o\), each applicable
height satisfies
\[
                         D\ \ge\ \frac{2T}{H_0 V_0(H+V)}.
\]
For \(R_e\ne0\) the bound applies to the smaller usable height even
on a single tie. In the range of bounded normalized spans and
\(g_{00}/Z\to1\), it forces that height to infinity. A cap \(D\le D_0\)
in these cases gives the direct restriction
\(2Z^3\le(2+D_0H_0V_0)(H+V)\).
The bound retaining \(R_e\) is stronger by the factor
\(R_o/|R_e|\) when the two axial terms nearly cancel.

## Exact even cancellation

When \(R_e=0\), the direction is the ratio of the two even slopes and
is independent of \(T\). If its two differences were equal, their
positive common value and the zero resultant would force the slopes
to be equal. Then \(Hv=Vu\), and the difference of the offsets becomes
\((p-r)Hv\), so \(p=r\), contrary to distinctness of \(g_{01},g_{10}\).
The even direction is therefore usable on this entire locus. Removing
\(G\) from its two slopes gives
\[
                             D_e\le H_0V_0 .
\]
Writing each axis as its content times its primitive pair, cancellation
also gives
\[
 \frac{\gcd(r,v)}{\gcd(p,u)}
  =\frac{\Pi_{H,0} Q_{V,0}}{\Pi_{V,0} Q_{H,0}}.
\]
Thus bounded primitive axial spans fix a finite list of complete
projective gap quadruples in this locus. For each quadruple, the
cubical values have the form \(t+\delta_i\) up to a common scale, with
nine distinct offsets. Any three such nonzero linear forms with
different zeros require a connected degree-27 cubic-root cover of the
translation line, branched at the three zeros and infinity with index
three. The genus is ten by Riemann–Hurwitz. Faltings gives a finite
list of translations and hence finitely many primitive grids. This
argument supplies qualitative finiteness using the rational-point
theorem. The earlier fixed-axis theorem handles both prescribed
shapes without the resultant condition. The axial shape menu is
still an extra hypothesis. [Fixed axial shapes](WholeSquareFixedAxisSupport.md)

## All-integer escape restrictions

Write the six scores after division by their common gcd as
\(k<p'\le q'<b'\le c'<z'\), keeping \(k,b',c'\) on the even side, and
write \(S=p'\). The exact common product gives \(p'q'z'=k b'c'\),
so \(q'/z'<k/S\) and \(S^2<k b'\). If the odd side is distinct,
its gcd divides \(q'^3-p'^3\), hence is smaller than \(q'^3\).
Therefore
\[
                          S^3<k^3(1+D_o).
\]
The order of the scores and the common product suffice for this
inequality, which is invariant under the choice of common scaling.

For either distinct parity, divide its three positive integer root
scores by their **own** gcd and sort them as
\(\kappa<u'<M\). A reduced affine direction \(m/n\) gives the exact
binary cubic equation
\[
                  n u'^3-m M^3=(n-m)\kappa^3.
\]
For fixed \(m,n,\kappa\) with \(m/n\) a noncube, Thue's theorem gives
finitely many positive solutions. If \(m/n=(s/t)^3\) in lowest terms,
then \(m=s^3,n=t^3\) and the difference of the two positive integer cubes
\((tu')^3-(sM)^3\) exceeds the square of each root. In particular
\(M^2<n\kappa^3\). A bound on the direction and on the smallest
score of the chosen primitive parity therefore bounds that whole
primitive triple. Fixing one projective parity gives a genus-ten
Hesse cube-root cover for the other parity, using its fixed sum of
cubes and product. The common profile then gives the known genus-82
grid fibre. These geometric steps give qualitative finiteness.
The direction and smallest-score bounds need only hold on one usable
parity per grid. [Hesse cover and lift](WholeSquareIdentityBoundary.md#a-single-finite-prime-condition-for-both-regimes)

There is also a quantitative lower direction bound at bounded identity
score. Apply the same even binary cubic equation using the common
normalization \(G_T\), so \(\kappa=k\) in that equation. Let
\(D=\max(3,D_e)\). For the noncube case Bugeaud–Győry's degree-three
bound applied to \(n U^3-m V^3\) with coefficient bound \(D\)
and right-hand bound \(Dk^3\) gives
\[
           \log M<3^{108}D^4(\log D)^5\log(D k^3).
\]
The rational cube case satisfies \(M^2<Dk^3\) and obeys the same
weaker logarithmic bound. The larger even score \(M\) exceeds \(S\).
With \(k\le K\) and \(Z\to\infty\), the bounded-nonidentity theorem
forces \(S\to\infty\), while the odd bound above is stronger when
that side is usable. Thus for every fixed \(K,\epsilon>0\) the
**adaptive minimum of the usable direction heights** eventually
satisfies
\[
         \min_{\text{distinct parity}} D_{\rm parity}
            \gg_{K,\epsilon}(\log S)^{1/(4+\epsilon)} .
\]
This covers both ties. The quantitative Thue bound is an external
input with the displayed dependence on the moving direction height.
At bounded \(B>0\) in the fast region \(Z^2\le BS^7\), the same lower
bound holds with \(\log Z\) in place of \(\log S\).
[Bugeaud–Győry, Theorem 3 and equation (3.3)](https://doi.org/10.4064/aa-74-3-273-292) · [Bounded nonidentity scores](WholeSquareProjectiveTransversalFiniteness.md)

For a fixed direction, there is a separate constraint allowing the
identity to grow. With \(\alpha=(m/n)^{1/3}\),
\((u'/M)^3-\alpha^3=(1-m/n)(\kappa/M)^3\).
For a noncube direction Roth's theorem yields
\(\kappa^3\gg M^{1-\epsilon}\) for each \(\epsilon>0\).
The reduced denominator of \(u'/M\) is at most \(M\), and the
difference from the fixed target is at most a constant times
\((\kappa/M)^3\). A finite direction menu permits a common constant
by taking the minimum over its fixed targets. On the even side
\(M/\kappa>(S/k)^2\) by the same product inequality. In particular
a bounded even direction requires \(S\ll k^{2+\eta}\) for any
\(\eta>0\). For a cube direction the stronger quadratic step gives
\(S\ll k^{5/4}\). A bounded odd direction already gives \(S\ll k\).
Thus any escaping sequence with one bounded usable direction has
\(k\to\infty\). In the fast region at bounded \(B\) the three cases
respectively require \(k\gg Z^{1/7-\epsilon}\) for every \(\epsilon>0\),
\(k\gg Z^{8/35}\), and \(k\gg Z^{2/7}\).
[Roth](https://doi.org/10.1112/S0025579300000644)

## A control using the already constructed algebraic grids

The earlier fixed-offset Kummer control uses row offsets
\((0,10,35)\) and column offsets \((0,2,7)\). Its value translation
\(T\) runs through a positive integer progression. The axes and
\(\Delta=612500\) are fixed while \(Z^3=T+42\). The two pairs of
physical cubed-score differences are
\[
 (195T+1190,195T+2590),\qquad (225T+2100,120T+2940).
\]
For \(T>8\) both sides are distinct. The even content divides 1400,
and \(5g_o\mid409500\). Hence \(T\le8D_e\) and \(T\le364D_o\).
The same real control therefore has unbounded height on both
directions, with a fixed cubic class and fixed axis shapes. The
private valuations in the existing construction place the roots in
a real number field of degree \(3^9\). The construction supplies
all nine real equations and does not furnish primitive rational
grids. The remaining step for a global upper bound must use that
the nine physical roots are rational integers up to scale.
[Existing control and private valuations](WholeSquareBiaxialMarkedIndex.md)

Lean checks the two physical affine expansions, both resultants,
usable parity selection, exact cancellation and its height estimate,
the two general height floors, the product comparison, the binary
cubic reduction and positive cube-direction cutoff, the finite
Thue box under its explicit finiteness premise, and the two numerical
bounds for the fixed-offset control. The rational-point and
approximation theorems above are written inputs. A uniform upper
bound for a usable direction, or an absolute root-height cutoff,
remains open.
[Lean](../lean/WholeSquareParityDirectionHeight.lean) · [Pinned audit](../evidence/WholeSquareParityDirectionHeight.kernel.log)
