# Scaling, primitive height, and an adaptive eight-mark sieve

A single positive Euler fibre forces `Ω(B log B)` labelled eight-mark scaffolds under
positivity alone. A sieve with a logarithmically growing prime cutoff reduces the
labelled survivors to `O_F(B)` on each fixed geometrically noncube rational-parameter
family of projective root degree at least two. The family constants and coverage matter
when passing to the whole population.

## Exact normalization and height

Work in the sorted additive chart `Vᵢⱼ=Aᵢ+Bⱼ`, with positive distinct values. Mark
eight cube roots and keep the hole label. For coverage of full grids one can fix the
southeast hole, since sorting precedes deletion. Counting every hole as a separate label
gives nine marked versions of each sorted full grid. Root scaling preserves the label,
order, positivity and distinctness. The missing value is determined by the three known
corners of a rectangle through the hole. Write it as `M=x³+y³−z³`.

Let `g` be the gcd of the eight roots. It gives the unique integer representative
of content one after division by `g`. The identity `g³ | M` makes this a valid additive
table with integral cube values on the eight marked positions. If `M=w³`, then `g|w`,
so eight-root content is exactly full-root content for any completion. A rational cube
root of the normalized integral value is integral. Positive rational scalings of a
marked form therefore give the same unique primitive integer representative.

Use `h₈=max(marked roots)` and `h₉=max(all roots)` if the table completes. At a non-southeast
hole `h₉=h₈`; at the southeast hole, `M=V₂₁+V₁₂−V₁₁<2h₈³`, using zero-based indices.
Thus `h₈≤h₉<2^(1/3)h₈`. Positivity alone gives the sharp constant: the sorted additive
value array `[1,3,n+4; 2,4,n+5; n+1,n+3,2n+4]` has nine distinct positive entries for
`n≥6`, and `(2n+4)/(n+5)→2`. This shows sharpness in the positive value chart.

A ray of primitive height `h` has exactly `⌊B/h⌋` positive integral dilations of height
at most `B`. Use `h=h₈` for scaffolds and `h=h₉` for full grids. For the completed marked rays
the two labelled counts satisfy `N_full(B) ≤ N_comp,8(B) ≤ N_full(2^(1/3)B)` with the same
label convention. If `p_h` denotes the number of primitive shapes of exact height `h`,
`P(B)=Σ_{h≤B}p_h`, and `a_n` counts labelled shapes of exact height `n`, then

```text
N(B) = Σ_{h≤B} p_h floor(B/h) = Σ_{k≤B} P(floor(B/k))
a_n  = Σ_{h|n} p_h
p_n  = Σ_{k|n} μ(k) a_{n/k}.
```

Nonnegative scale-invariant weights give the same identities with weighted `p_h`.
To turn a sub-one bound into exclusion, each surviving primitive completion must carry
a weight bounded below by the chosen threshold. The frozen experiment fixes a core
cap as well as an eight-value height cap. Its counts remain observations in that mask
and envelope. [Frozen calibration](WholeSquareRarityCalibration.md)

## Linear labelled growth and smoothing

With nonnegative weights, `N(B)/B→L=Σ_h p_h/h` as an extended positive real. Each finite
prefix tends to its reciprocal-height sum, and `N(B)/B≤L`. In particular `N(B)=O(B)`
is equivalent to `L<∞`, while `N(B)=o(B)` forces the population to be empty. For the
Dirichlet series, `D_N(s)=ζ(s)D_P(s)` in the common region of absolute convergence.
Even an analytic `D_P` at `s=1` allows infinitely many primitive rays. Exact smoothed
counts also admit Möbius inversion. If `P_φ(B)=Σ_h p_h φ(h/B)` and
`N_φ(B)=Σ_d P_φ(B/d)` for a compactly supported weight, then
`P_φ(B)=Σ_d μ(d)N_φ(B/d)`. The sums at each `B` are finite. A uniform small error for
this inverted count needs control of the aggregate error across the dilated arguments.

When `L` is finite, the unsmoothed deficit is exact and nonnegative:

```text
BL − N(B) = Σ_{h≤B} p_h {B/h} + B Σ_{h>B} p_h/h .
```

An eventual uniform bound `BL−N(B)≤R` implies finitely many primitive shapes in the
unweighted census. Average over integer `B` for each finite prefix of the first sum.
The mean of `{B/h}` is `(h−1)/(2h)≥1/4` for `h≥2`, giving `Σ_{h≥2}p_h≤4R`.
The bound controls cardinality. A ray of arbitrarily large height can still satisfy it.
In contrast, `p_h=1` at `h=2^j`, `j≥1`, and zero otherwise gives infinitely many rays
with `L=1` and `N(B)=B−s₂(B)`, where `s₂` counts binary digits equal to one. The error
is at most logarithmic and equals one at the dyadic sampling points. Here
`D_P(s)=1/(2^s−1)` is analytic at one.

For a smooth annular weight `φ` compactly supported in `(0,∞)`, a ray contributes
`Σ_{k≥1}φ(kh/B)=(B/h)∫φ + O_{φ,m}((h/B)^m)` for `h≤B`, by Euler–Maclaurin,
since all boundary derivatives at zero vanish. The same lacunary example has
`Σ_h p_h Σ_k φ(kh/B)=B∫φ+O_φ(1)` uniformly. The small-ray errors sum geometrically,
there are boundedly many larger heights in the support window, and the remaining
linear tail is bounded. An annular smooth dyadic difference cancels the leading term
even in this infinite example.

A sign-controlled smooth difference has a useful exact cutoff criterion. Choose a smooth
probability density `ρ` supported on `[1,2]`, positive inside, and average cumulative
counts `S(B)=∫N(tB)ρ(t)dt`. Then the contribution to `S(2B)−2S(B)` of a ray of height
`h` is `∫ 1_{{tB/h}≥1/2}ρ(t)dt ≥0`. For `B≤h≤2B` this is bounded below by

```text
κ = min(∫_[1,5/4] ρ(t)dt, ∫_[15/8,2] ρ(t)dt) > 0.
```

Indeed `B/h≤4/5` permits the first interval, and `B/h≥4/5` permits the second interval.
Subtract the exact contributions of any established primitive rays. Bounding the
residual difference by a number strictly below `κ` for every dyadic `B≥B₀` rules out
all residual rays of height at least `B₀`. This is a uniform absolute bound at each
scale. A relative density tending to zero or an error `o(B)` alone cannot give it.

## An Euler fibre at the critical exponent

On the `μ=3/4` fibre the eight root coordinates are quadratic polynomials in a rational
parameter `t`. At `t=1` their ordering and distinctness are strict, with southeast hole.
The affine table then forces the missing value to exceed both visible adjacent values,
so its positivity and distinctness follow from the strict gaps. The same marks stay
physical in an open real interval about one. After homogenizing the eight polynomials
and clearing their fixed denominators, the primitive root height is at most `C H(t)²`.
A ratio of two mark coordinates is nonconstant, so at most two parameters in the open
interval give the same primitive tuple in that fixed order. The interval contains
`≫T²` reduced fractions of height at most `T`, by counting coprime pairs. Consequently
this single fibre contributes `P₈(B)≫B` and hence `N₈(B)≫B log B`, by partial summation
of `Σ_{h≤B}p_h/h` and `⌊B/h⌋≥B/(2h)` there.
[Quadratic fibre and chord identities](../lean/WitnessTripleContact.lean) · [Euler analysis](witness_search.md#8-designed-families-the-ellipse-family)

The square-free sextic for this fibre has six nontrivial branch points, giving a
genus-four cube cover. Faltings gives finiteness of completions on that fixed fibre
without an effective exhaustion. The published project control at `μ=9/16` gives
a signed point on its cube cover. In the displayed Euler chart, positivity of the
two roots `a,b` would require `q>0` and `1<μ(p+3q)≤2μ^(3/2)`, by Cauchy–Schwarz
on `p²+3q²=μ`. The control's value of `μ` violates that necessary bound.
[Signed control and physical fibre](../lean/WitnessTripleContact.lean)

A fixed set of sufficiently large good split primes still leaves positive proportions
of parameter residues on the critical fibre by the cubic character estimate below.
CRT and coprime-pair counting in the real open interval then retain `≫B` primitive
scaffolds and `≫B log B` labelled dilations. For an arbitrary fixed finite local filter,
the same obstruction holds on any critical fibre with a positive real interval and
a nonempty local open patch at each tested prime. The bounded sample of checked primes
alone does not establish those patches for every prime.

## Growing the cutoff by primitive height

Form the eight-mark ratio `R(X)=M/a³` for any chosen visible root `a>0`. It is unchanged
under rational dilation. Define the filter on the primitive representative of height
`h=h₈` by requiring `R(X)∈ℚ_p^{×3}` at every prime `p≤(1/100) log(2h)`. Membership is
determined by the valuation modulo three and the unit residue. At a split prime the
unit residue must be cubical modulo `p`. At inert primes every unit passes. At `p=3`
the unit is required to be `±1 mod 9`. Every full grid passes. In particular any single surviving
primitive ray keeps all its dilations. The cutoff here is a theoretical predicate on
the eight known marks.

Consider a fixed nonconstant rational map from `ℙ¹` to the projective marked root
coordinates, of degree `d≥2` after canceling the common homogeneous factor. Restrict
to its positive distinct chamber and suppose its function `R(t)` is geometrically
noncube. Its primitive marked height satisfies `h ≍_F H(t)^d`. To see effectivity,
clear fixed denominators in the homogeneous root forms `G_i`, then use homogeneous
Bézout identities `Σ A_i G_i = c₁ X^k` and `Σ B_i G_i = c₂ Y^l`. These bound the
evaluated gcd by `|c₁c₂|` at coprime inputs and bound the largest evaluated coordinate
below by a constant times `H(t)^d`. The reverse bound follows from the coefficients.

For sufficiently large good primes `p≡1 mod 3`, the multiplicative character estimate
gives a fraction `1/3+O_F(p^(-1/2))` of projective residues at which `R(t)` is a
nonzero cube. Allowing all zeros and poles changes the estimate by `O_F(1/p)`.
Good reduction here excludes the finite set where the branch data change. Thus the
surviving fraction among primitive residue pairs is at most `1/2`. On a parameter shell
`T≤H(t)<2T` use all such primes up to `(1/200) log T`. For large `T` they lie below the
height-dependent cutoff, and their product `M₀` is at most `T` by the Chebyshev bound.
If there are `k` primes, CRT retains at most `M₀² 2^(-k)` residue pairs modulo `M₀`.
Counting lifts in the square `|a|,|b|≤2T` gives `O(T²2^(-k))`. The prime number theorem
in the fixed progression `1 mod 3` gives `k≫ log T/log log T` beyond an effective
family-dependent threshold. This proves an effective shell bound

```text
surviving parameters ≪_F T² exp(−c log T/log log T).
```

The reciprocal-height contribution of dyadic shell `2^j` is therefore bounded by
`O_F(2^((2−d)j) exp(−c'j/log(2+j)))`. Its sum is finite even at `d=2`, with an
effective reciprocal-height tail `O_F(exp(−c_F√log H))` above primitive height `H`.
Splitting the nonnegative deficit at `H=√B` gives
`N_F(B)=L_F B+O_F(B exp(−c_F′√log B))` after absorbing the `O_F(√B)` shallow contribution.
This is an effective remainder for labelled survivors on the fixed family. The sieve
has relative density zero in the parameter lattice. For
`d>2`, summability on this family already holds from height growth. An identically
geometrically cubic ratio is a separate case `c·g(t)³`. If `c` is a noncube rational,
one prime with `v_p(c)` nonzero modulo three eventually rejects the family. If `c`
is rationally cubic, a physical rational parameter on the chart would give a full grid.
[Character estimate used here](WholeSquareRarityLocal.md#joint-closure-marginal-closure-and-the-product) · [Effective primes in progressions](https://arxiv.org/abs/1802.00085)

The argument is per fixed family. One cannot sum its constants or thresholds over
moving fibres. The character error requires primes large relative to the branch count,
and the good-prime threshold also depends on the family discriminants. A cutoff
logarithmic in primitive height can lie below either threshold in a varying family.
Rational one-parameter curves also do not supply coverage of every primitive
eight-mark scaffold. For a global linear labelled bound, the missing
estimate is a summable dyadic majorant for `2^(-j)` times the number of surviving
primitive scaffolds with `2^j≤h<2^(j+1)`, uniformly across the entire positive chamber.
For an effective completion cutoff one needs the stronger absolute absence criterion
on the residual completed population, such as the sub-`κ` smoothed difference above.
The fibrewise sieve gives neither global estimate.

## Formal scope

Lean checks unique primitive normalization, equality of marked and completed content,
scale invariance of the ratio, the height inequality, exact dilation cardinality,
and the dyadic floor indicator with its two real capture intervals. It also checks
the archived Euler fibre's eight quadratic forms, strict order and distinctness at one,
and its nonconstant coordinate ratio.
The analytic counting, smoothing, finite-field character estimate and use of Faltings
are written arguments in this note. [Lean](../lean/WholeSquareRarityScaleCount.lean) · [Pinned `#print axioms` and source SHA-256](../evidence/WholeSquareRarityScaleCount.kernel.log)
