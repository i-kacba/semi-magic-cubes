# Pair repulsion for the two axes of a primitive cube grid

Choose a marked primitive row \(a_0<a_1<a_2\) and its physical
content \(d>0\). Write \(H=a_1^3-a_0^3\), \(K=a_2^3-a_0^3\)
and divide the grid by \(d\). The three rows give points \(P_i\)
on the smooth genus-ten curve \(C_{H,K}\), with starts
\(t_i=(g_{i0}/d)^3\). All three positive starts are distinct.
The common reduced root denominator in row \(i\) is \(w_i\);
the start denominator is \(w_i^3\). The marked row has width one,
and the lcm of the other two widths equals \(d\). The same
statements hold for a marked column, with independent normalization.
The genus-two projection considered here is \(u=xy/z\),
\(v=2t+H-u^3\) and \(v^2=u^6+(4K-2H)u^3+H^2\).
[Exact complete-row and sextic models](WholeSquareFixedRowMordell.md) · [Both axes in Lean](../lean/WholeSquareTranslationRepulsion.lean)

## The exact quantitative threshold

Use Garcia-Fritz–Pasten's conventions for the canonical
map \(j(P)=[\omega_C-2(g-1)P]\), the canonical height for
\(2\Theta\), and its pairing. Write \(A=\hat h(j(P))\),
\(B=\hat h(j(Q))\), \(J=\langle j(P),j(Q)\rangle\).
Their Theorem 1.2 has the form
\[
 A+B-2gJ\ \ge\ -M(C).
\]
Its proof, in Section 5.1, keeps the additional term
\(8g(g-1)^2 I(P,Q)\) on the right if the nonnegative finite
intersection \(I(P,Q)\) of the sections is retained. The
archimedean Green-function bound and vertical correction are
unchanged. All heights and intersection sums can be divided
by the field degree together. Below \(M\) uses the same
normalization as the other terms.

For \(A,B>0\), set \(r=\sqrt{\max(A/B,B/A)}\), \(s=\sqrt{AB}\).
The angular bound forces \(\cos\angle\le\kappa\) as soon as
\(M\le (2g\kappa-r-r^{-1})s\). A strict margin requires
\(g\kappa>1\) and \(r<g\kappa+\sqrt{(g\kappa)^2-1}\).
In particular the canonical **height ratio** thresholds for
any positive angular separation, before charging \(M/s\), are
\[
 (10+\sqrt{99})^2=199+20\sqrt{99}\quad (g=10),\qquad
 (2+\sqrt 3)^2=7+4\sqrt 3\quad (g=2).
\]
For \(\kappa=1/2\) the genus-ten threshold is
\(49+10\sqrt{24}\). The genus-two estimate has no strict
margin at that angle, even for equal heights.

For the difference height \(D=\hat h(j(P)-j(Q))\) this gives
\[
 D\ge (1-1/g)(A+B)+8(g-1)^2 I(P,Q)-M/g.
\]
Thus an upper estimate \(D\le\mu(A+B)+C_0\) would yield the
explicit cutoff
\[
 A+B\le \frac{gC_0+M}{g-1-g\mu}
 \qquad\text{if }\mu<1-1/g.
\]
The two critical coefficients are \(9/10\) and \(1/2\). The
upper estimate is an additional arithmetic input on the
difference. Repulsion itself supplies the lower estimate.

For the relative height over \(\mathbb Q\), \(M(C)\) has
coefficients \(297\) and \(22\) on the Faltings delta
invariant and the finite model correction
\(\sum_p\varphi_p\log p\), respectively, for genus ten.
Its additive term is \(1620(30\log 10+16)\).
For genus two the corresponding coefficients are \(2\)
and \(6\), with additive term \(24\log 2+64\).
Theorem 3.4 bounds the sum of delta invariants by
\(12h_F(J)+4g[F:\mathbb Q]\log(2\pi)\) in the paper's
relative normalization. This separates the curve and
reduction-model terms from the hypotheses on \(r\) and
the two point heights. Even a supplied uniform bound
on \(M\) makes the separation criterion applicable;
it still gives no upper estimate on \(D\).
[Garcia-Fritz–Pasten, Theorem 1.2, equation (1.2), Theorem 3.4 and Section 5.1](https://arxiv.org/abs/2503.10443) · [Threshold and scalar height transfer](../lean/WholeSquareTranslationRepulsion.lean)

## What happens when all three phases or all 27 phases are used

Let \(\pi:C\to\mathbb P^1_t\) be the start map, of degree \(n=27\)
on the full curve and \(n=3\) on the chosen genus-two quotient.
Over \(F=\mathbb Q(\zeta_3)\) these are Galois deck groups.
For the quotient this follows directly from
\(u^3=t(t+H)/(t+K)\) and \(v=2t+H-u^3\).
Put \(c_g=8g(g-1)^2\). The line bundle \(j^*(2\Theta)\)
has degree \(c_g\), by the degree \(g\) of the theta
polarization on an Abel–Jacobi curve and multiplication by
\(2(g-1)\). The canonical point height is deck-invariant.
Averaging its line bundle over the deck group gives the
pullback of its norm to \(\mathbb P^1\). The height
comparison is therefore
\[
 \hat h(j(P))=\frac{c_g}{n}h(t(P))+O_C(1).
\]
The two coefficients are \(240\) and \(16/3\).
This is a fixed-curve bounded height comparison. Its constant
must be tracked when the primitive line and curve vary.

Take two different starts and apply the retained intersection
inequality to \(P,\sigma Q\) for every deck map \(\sigma\).
The pairing terms sum to zero because
\(\sum_\sigma\sigma_*=\pi^*\pi_*\) on the Jacobian and
\(\mathbb P^1\) has trivial Jacobian. At good primes away
from the branch collision and residue characteristics 2 and
3, the pullback of the diagonal on the start line is the sum
of the deck graphs. Evaluating it on the pair of sections
gives the valuation of the start cross determinant.
For \(t_i=A_i/B_i\) in lowest terms, the averaged inequality is
\[
 \log |A_jB_i-A_iB_j|_{\rm good}
 \le h(t_i)+h(t_j)+O_C(1).
\]
The leading coefficient is exactly one, since the averaging
factor \(n\) cancels \(c_g/n\). This bound at good primes
already follows from the elementary inequality
\(|A_jB_i-A_iB_j|<\max(A_i,B_i)\max(A_j,B_j)\)
for positive starts. Averaging has absorbed the individual
phase information into rational separation on the start line.
[Deck groups and quotient geometry](WholeSquareGenusTenDemjanenko.md) · [Averaging and elementary determinant bound in Lean](../lean/WholeSquareTranslationRepulsion.lean)

For the actual grid put \(V_{ij}=g_{j0}^3-g_{i0}^3\) for
\(i<j\). There is an exact simultaneous identity
\[
 A_jB_i-A_iB_j=\frac{V_{ij}}{d^3}w_i^3w_j^3.
\]
Thus the product over the three pairs is
\(\Delta_v(w_0w_1w_2)^6/d^9\), where
\(\Delta_v=\prod_{i<j}V_{ij}\).
Use \(w_{\rm mark}=1\) and let \(G_h\) be the gcd of the two
other widths. The expression is \(\Delta_v G_h^6/d_h^3\).
Transposition gives \(\Delta_h G_v^6/d_v^3\), so the
six-pair product is
\[
 \Delta_h\Delta_v\,\frac{(G_hG_v)^6}{(d_hd_v)^3}.
\]
The corresponding averaged height bounds still hold by applying
the elementary determinant estimate to all six positive pairs.
The directed product \((A'_1/A'_0)(A'_2/A'_1)(A'_0/A'_2)\)
of nonzero canonical point heights \(A'_i\) equals one on
each axis. This produces no cycle of increasing heights.
The sum of the three canonical difference heights is
\(3\sum_i A'_i-\hat h(\sum_i j(P_i))\). Combining it
with the three lower estimates bounds this sum-point height
above in terms of \(\sum_i A'_i\), rather than bounding the
point heights. Orthogonal vectors of arbitrary equal norm
satisfy all the pairwise angle inequalities. There is also no
identification of the two orientations' Jacobian height
pairings from the scalar cycle.
[Three-pair identity and scalar cycle](../lean/WholeSquareTranslationRepulsion.lean) · [Centered gap obstruction and difference-height transfer](WholeSquareLineDifference.md)

## A subcritical mechanism before averaging

Write \(I_\sigma=I(P,\sigma Q)\).
The unaveraged genus-ten inequality, using Cauchy–Schwarz
and the point-height comparison, gives
\[
 I_\sigma\le \frac{11}{27}\bigl(h(t_P)+h(t_Q)\bigr)+C_C .
\]
For the positive lifts on the genus-two quotient the
hyperelliptic conjugate sends \(j(Q)\) to \(-j(Q)\).
It is distinct from \(P\), since \(u^3=t(t+H)/(t+K)\) is
strictly increasing for positive \(t\). Apply the gap
principle to \(P,\iota Q\) as well. This improves the
unaveraged upper bound there to
\[
 I(P,Q)\le \frac23\bigl(h(t_P)+h(t_Q)\bigr)+C_C'.
\]
If \(E_{10}\) and \(E_2\) majorize the sum of the two
bounded point-height errors on the respective curves, one
may take \(C_C=(11E_{10}+M)/6480\) and
\(C_C'=(E_2+M)/8\), each with its own curve's \(M\).

A concrete application supposes the two shifted rows both
have width \(w\). At a good prime of depth \(e\) in \(w\)
where \(\delta=t_Q-t_P\) is integral, match the three leading
root phases by one fixed deck map. On the full curve both
sections then lie at the same infinity point, with local
parameter \(s=1/x\). The identity
\(s_P^3-s_Q^3=\delta/(t_Pt_Q)\) has order \(v(\delta)+6e\).
The quadratic factor of the difference has order \(2e\)
at a matched phase in residue characteristic different from
three. Thus the local contact has order \(v(\delta)+4e\).
The two other rotations with the same projective infinity
point contribute order \(e\) each. All other rotations
reduce to different infinity points. On the sextic, using
\(s=1/u\), the numerator of the corresponding cubic
difference has extra factor
\(t_Pt_Q+K(t_P+t_Q)+HK\). The product term dominates at a
common width prime, giving the same order calculation.
[Exact reciprocal identity](../lean/WholeSquareTranslationRepulsion.lean) · [Good infinity chart](WholeSquareShiftDisk.md)

Let one fixed rotation capture at least the fraction \(\theta\)
of \(\log w\) in such matched and integral-difference places.
Over the deck field the fraction is measured by
\(\sum e_{\mathfrak p}\log N\mathfrak p/[F:\mathbb Q]\),
so it applies separately at conjugate split places.
Then \(I_\sigma\ge4\theta\log w\).
On any supplied bounded real start window the sum of the
two start heights is at most \(6\log w+B_0\).
The genus-ten bound gives
\[
 \log w\le
 \frac{(11/27)B_0+C_C}{4\theta-22/9}
 \qquad(\theta>11/18).
\]
Here \(d=w\) and the existing height reconstruction bounds
\(Z\) on this slice. For the sextic the leading test gives
\(4\theta>4\), so even complete matching is at the critical
coefficient. On the full curve this yields a new sufficient
contact criterion, but no global argument selects such a
fraction on either axis. Primitivity alone supplies neither
integrality of this normalized difference nor common phases
at most denominator places. Without a real start window, an
upper bound on the two start heights relative to \(\log w\)
would also be needed. For a varying marked row any resulting
constant would still have to be compared with the height of
the curve.
[Conditional cutoff in Lean](../lean/WholeSquareTranslationRepulsion.lean) · [Joint phase distributions in local controls](WholeSquareRungeJoint.md)

There is a specific cross-axis charge at every prime used by
that criterion. Let \(D\mid d_h\) and suppose
\(D^3\mid V_{12}\), as happens on the selected integral-difference
part when the marked row is first. Perpendicular line contents
are coprime by primitivity. Writing
\(V_{12}=d_v^3(K_v-H_v)\) for the other axis gives
\(D^3\mid K_v-H_v\). In particular these primes occur in the
branch-collision factor \(16K_v(K_v-H_v)\) of the standard
vertical sextic and lie outside the good-branch set used for
the deck average on that axis. The divisibility also gives
\(D\le a_{v,2}\), the largest root of the primitive column.
These are upper bounds in terms of the other line and provide
no lower concentration on the other axis. In particular one
cannot count the same charges a second time by assuming that
both standard models are good there.
[Perpendicular transfer in Lean](../lean/WholeSquareTranslationRepulsion.lean) · [Line-content coprimality](../lean/WholeSquareRungeJointGrid.lean)

## Eight cubes test a specific ratio claim

Use the existing central-hole family with exterior corners
\(1,10,9,12\), horizontal middle pair \(\ell,m\) satisfying
\(m^3-\ell^3=728\), and vertical middle pair \(h,k\) satisfying
\(k^3-h^3=999\). The real intervals and the congruence at 73
enforce eight distinct rational cubes and a noncube center.
Let \(v\) be the common denominator in \(\ell,m\) and \(u\)
that in \(h,k\). Both can tend to infinity on this same
family. In the primitive first-row normalization the complete
row starts are \(v^3,(9v)^3\). In the primitive first-column
normalization they are \(u^3,(10u)^3\). The two ratios of
logarithmic Weil heights therefore tend to one. The relative
differences of starts are exactly \(728\) and \(999\), and
the absolute differences grow on both axes. Hence comparable
Weil heights alone do not force a small gap in the
two-complete-line problem.

The horizontal moduli parameter
\((\ell^3-1)/999\) has denominator between \(v^3\) and
\(999v^3\): writing \(\ell=A/v\) in lowest terms, its numerator
before cancellation is \(A^3-v^3\), coprime to \(v\).
The same reasoning applies to \((h^3-1)/728\).
Their heights are \(3\log v+O(1)\) and \(3\log u+O(1)\).
After geometrically normalizing the outer gap to one, the
two horizontal starts are \(1/999,729/999\) and the two
vertical starts are \(1/728,1000/728\). The unbounded start
heights above are in the primitive integral row and column
scales.
The moduli parameters grow on the same logarithmic scale. The
Weil-height ratios give no bound for the curve-height error
relative to the canonical point heights. This test involves only two complete
lines on each axis, and makes no claim about the third
canonical mark or the genus-ten contact concentration hypothesis.
[Existing global eight-cube control](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large) · [Exact start ratios in Lean](../lean/WholeSquareTranslationRepulsion.lean)

## Scope of newer relative gap results

Normalize the four branch positions by scaling to \(K=1\)
over an extension of degree at most three. The branch-ratio
base \(\lambda=H/K\) is one-dimensional and quasi-finite in
curve moduli after avoiding degeneracies and passing to level
structure. Indeed a fixed curve of genus at least two has
finitely many automorphism subgroups, and each eligible deck
quotient determines the unordered four branch positions up
to projective equivalence. In the proof of
Dimitrov–Gao–Habegger Theorem 6.2 the number of differences
needed on such a base is at least \(\dim S+1=2\).
Thus the image of the **three** marks under
\((P_0,P_1,P_2)\mapsto(P_1-P_0,P_2-P_0)\) does meet
their nondegeneracy criterion in the normalized family, for
either genus. Theorem 1.6 then gives a lower bound for
the sum of the two difference heights in terms of
\(h(\lambda)\) on its nondegenerate open. The exceptional
locus and the reverse bound needed for a height cutoff are
separate. The raw common twist scale is isotrivial and
cannot replace the branch-ratio base.
[Dimitrov–Gao–Habegger, Theorem 1.6 and proof of Theorem 6.2](https://arxiv.org/abs/2001.10276)

The Vojta and Mumford versions in Gao–Ge–Kühne's Appendix
A separate points in close directions at different or
comparable norms. A cycle of three positive starts imposes
no such angular hypothesis. Uniform small-point estimates
control counts or lower heights using a height of the moduli,
and Lin–Lu–Yap's newer extension also gives lower bounds
for heights of generating subvarieties. None supplies the
strict upper comparison on actual grid differences.
The automorphism height theorem of Garcia-Fritz–Pasten also
needs its field-and-rank condition. The natural deck group
fails its rank gate on full grids with good reduction at five,
by the existing rank argument.
[Gao–Ge–Kühne, Appendix A](https://arxiv.org/abs/2105.15085) · [Lin–Lu–Yap](https://arxiv.org/abs/2610.11905) · [Rank gate for these fibres](WholeSquareFixedRowMordell.md#tests-of-effective-mordell-theorems)

The distribution of finite contact among deck graphs before
averaging, or another strict upper bound on the two actual
difference heights, remains the global input. The Arakelov
inequality, its retained intersection term, the line-bundle
height comparison, the good-model intersection computation
and the moduli argument are external mathematics. Lean
checks the scalar thresholds, sextic difference identity,
actual six-pair arithmetic and the eight-cube comparison.
[Pinned audit](../evidence/WholeSquareTranslationRepulsion.kernel.log)
