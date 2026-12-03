# Crossed taxicab conditions at the maximal root

Two taxicab equalities sharing an entire pair allow both primitive edge denominators to grow without bound. There is a rational family with all six other displayed roots strictly ordered in `(0,1)`, plus the common maximal root `1`. With all four crossing equations imposed, bounding either endpoint denominator does give a bound for the other by Faltings. The resulting bound is non-effective and depends on the first denominator. No absolute cap for the full system follows.

## What the taxicab literature controls

A single crossing is a rational point on the smooth cubic surface `X³+Y³=D³+W³`, with `D=1` in the normalized chart. Its three real lines are the two matchings across the equality and the opposite-pair cancellation line. Positive distinct crossings avoid these lines. Planes through a line also yield residual conics, and the single-equation parametrizations extend beyond either kind of locus. Heath-Brown's counting problem orders points by an *input* height. Bounds on that count do not give a maximum height for points participating in a second incidence. Frei–Sofos give lower bounds after an extension of small degree. Their result concerns one smooth cubic surface. [Three lines and residual conic formula](conic_exclusion.md) · [Heath-Brown](https://doi.org/10.4064/aa-79-1-17-30) · [Frei–Sofos](https://arxiv.org/abs/1409.6224)

Euler and taxicab parametrizations give infinite single-equality families, even with one pair constrained to be consecutive in the construction of arXiv:2206.00465. Reznick classifies representations of binary sextics as sums of two cubes of quadratic forms and extends Ramanujan's example to three equal sums. Those identities impose a common sum but have a different incidence requirement from the four crossings split across two fixed edges. Morgenstern's four-taxicab construction addresses the required incidence for a selected parametrized family, as recorded in the existing source audit. Its bounded search leaves the global projective edge-shape problem open. [Consecutive-cube families](https://arxiv.org/abs/2206.00465) · [Reznick](https://arxiv.org/abs/2002.00888) · [Morgenstern's construction and search scope](WholeSquareLiterature.md#exact-target-and-near-misses)

For **two** equalities with the same opposed pair `(x,1)`, the two free pairs are points of the *same* plane cubic `Y³-W³=(1-x³)D³`. Fixing `x` leaves a product of two copies of that elliptic curve, with the coincidence and sign conditions deleted. Keeping this entire pair in common is therefore a different constraint from supplying a new pair for both `x₀` and `x₁`. Exclusions of lines, conics and plane cubics through a distinct positive point of the *whole-grid* locus apply when every crossing is present. The rational curve below lies in the two-equation incidence space. [Whole-grid conic exclusion](conic_exclusion.md) · [Plane-cubic exclusion](plane_cubic_exclusion.md) · [Earlier generic four-cycle obstruction](common_sum_incidence.md)

## A rational curve with both denominators unbounded

For `y>w>0` and `y³<2w³`, put

\[
Y(y,w)=\frac{w(2y^3-w^3)}{y^3+w^3},\qquad
W(y,w)=\frac{y(2w^3-y^3)}{y^3+w^3}.
\]

The cube difference is preserved. Indeed, with `A=y³, B=w³`, the numerator identity is `B(2A−B)³−A(2B−A)³=(A−B)(A+B)³`. The inequalities imply `0<W<Y<w`. Thus the tangent construction descends through a positive ordered part of one cubic. [Gap identity and positivity](../lean/WholeSquareCrossedTaxicab.lean)

Start at `(1,x)` for `99/100<x<1`, and let `(y₀,w₀)=(Y(1,x),W(1,x))` and `(y₁,w₁)=(Y(y₀,w₀),W(y₀,w₀))`. Since `x³>97/100`, the ratio `w₀/y₀` exceeds `(94/100)/(103/100)>9/10`. Both steps therefore meet the positivity condition. The output satisfies

\[
0<w_1<y_1<w_0<y_0<x<x'=(1+x)/2<1,
\qquad x^3+y_j^3=1+w_j^3\quad(j=0,1).
\]

Both taxicab points are off the three lines. The first projection of this family to a taxicab surface is a rational quartic, parametrized by `[s:r]` as `[s(r³+s³):s(2r³−s³):r(r³+s³):r(2s³−r³)]` in the coordinate order `[x:y₀:1:w₀]`. The four homogeneous forms have no common zero in characteristic zero and recover `s/r`. The two-step incidence curve is still rational, since the parameter is recovered as the ratio of the first edge coordinate to the normalized root. This gives an explicit low-degree construction that remains after deleting the surface lines. The two equations for `x'` are outside the construction. [Pinned two-step identity and strict ordering](../lean/WholeSquareCrossedTaxicab.lean)

The function `y₀(x)=3x/(1+x³)−x` is strictly decreasing on this interval. In fact for `x<t` in the interval the numerator comparison for `x/(1+x³)>t/(1+t³)` is `(t−x)(xt(x+t)−1)>0`. The rational numbers in `(0,1)` with denominator at most a fixed integer form a finite set. Thus the two denominator conditions `den(x)≤M` and `den(y₀)≤N` exclude only finitely many parameters. We can make `lcm(den(x),den(x'))` and `lcm(den(y₀),den(y₁))` exceed independent arbitrary thresholds **on the same pair** of taxicab surfaces. Clearing denominators and dividing the common gcd produces primitive integral projective representatives with the same normalized ratios. The unboundedness concerns those projective ratios. [Finite denominator menu and unboundedness](../lean/WholeSquareCrossedTaxicab.lean)

## All four crossings and the bound they would need

Fix `0<x₀<x₁<1`. Set `H=x₁³−x₀³` and `K=1−x₀³`. A positive `y` admits both positive crossing roots if and only if `t=x₀³+y³−1` is in `starts H K`. The two crossing roots and `y` have cubes `t,t+H,t+K`. In a full crossed pair both `y₀` and `y₁` satisfy this fibre condition, and `y=1` is already marked by the opposing edge. Cubing is injective over the rationals, so distinct `y` give distinct starts. [Kernel equivalence](../lean/WholeSquareCrossedTaxicab.lean)

The external curve is the smooth `(3,3)` complete intersection in `P³` with equations `B³−A³=HD³` and `C³−A³=KD³`. For `D=0` all three root coordinates are nonzero. For `D≠0` at most one root coordinate vanishes, and the two Jacobian rows are independent, using `A` in the vanishing-coordinate case. The projective complete intersection is geometrically connected. Adjunction gives genus `1+9(3+3−4)/2=10`, so Faltings supplies the `ShiftFiniteness` hypothesis. This is the same full shift curve as in the existing one-axis analysis. [Genus-ten model](three_rational_translates.md) · [Faltings](https://doi.org/10.1007/BF01388432)

If the first endpoint denominator is at most `M`, then the ordered ratios `(x₀,x₁)` lie in a finite rational menu in `(0,1)²`. Taking the union over their finite genus-ten fibres gives a finite menu for the other root coordinates. Therefore there exists a bound `B(M)` for the other endpoint denominator, and transposition gives `lcm(a,b)≤M B(M)` whenever `min(a,b)≤M`. In particular any infinite family of distinct normalized crossed solutions must escape bounded denominators on *both* axes. This gives neither a computable `B(M)` from Faltings nor a universal constant. Uniform rational-point **counts**, including results depending on genus, field degree and rank, do not locate the points within their fibres. [Pinned bounded-side implication](../lean/WholeSquareCrossedTaxicab.lean) · [Dimitrov–Gao–Habegger uniformity](https://arxiv.org/abs/2001.10276)

A quantitative sufficient input would be two height transitions with cross-coefficients whose product is less than one. In the maximal-root normalization the projective edge heights are `log a, log b`. If `h₁≤A+p h₂` and `h₂≤B+q h₁` hold with fixed constants, `p,q≥0` and `pq<1`, then `h₁≤(A+pB)/(1−pq)` and `h₂≤(B+qA)/(1−pq)`, yielding an absolute bound on the lcm. The two-fibre finiteness argument gives no such estimates. Any theorem giving only finite or count-bounded fibres would need an extra quantitative restriction to force a height cap. [Kernel height implication](../lean/WholeSquareCrossedTaxicab.lean)

Lean 4.33.1 in the original environment checked all thirteen printed declarations at Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The smooth-curve geometry and Faltings are external. The rational equivalence, the bound-function implication, the explicit unbounded family, the quartic equations and the conditional height inequality are kernel-checked. [Axiom and SHA-256 transcript](../evidence/WholeSquareCrossedTaxicab.kernel.log)
