# The diagonal three-point quotient of a fixed-ratio twist family

Rows of a grid with row-gap ratio `λ = q/p` are points of the genus-10 curve
`C_{p,λp}: Y³−X³ = pW³, Z³−X³ = λpW³`. For fixed `λ` the curves for different
`p` are cubic twists of one curve, and three rows on one twist give a rational
point on a quotient of `C³` by the diagonal twist group. This note asks whether
that quotient, or a symmetric or exterior quotient of it, maps to a fixed curve
of high genus and low rank, and what uniform statements survive.

**Outcome.** No witness and no disproof.

- **No constant-curve bridge.** The diagonal quotient `V_λ`, every further
  quotient of it (symmetric, alternating, the sum-zero "exterior" group, deck
  quotients) and the whole family over the `λ`-line admit no nonconstant map to
  a curve of genus at least two. Every map to an abelian variety factors
  through the three row images in `D_λ³`, the cube of a fixed genus-one curve.
  So no Chabauty or Mordell–Weil argument attached to the quotient can see the
  twist (Theorem A).
- **The twist class is not group-theoretic.** It is not constant on any coset
  of a finite-index subgroup of `D_λ(Q)`. Outside the equal-gap orbit, the only
  self-maps of `D_λ` that preserve it up to cubes are nine automorphisms, and
  only the identity is real (Proposition B). Seed certificates refute the
  Kummer-map version.
- **Both ratios fixed gives finiteness (new, unconditional, ineffective).** The
  column ratio is a function of the row images, so the twist drops out. Faltings'
  theorem on an ample surface in `D_λ³` then leaves finitely many grids for
  each pair of same-axis ratios (Theorem C).
- **Two-row families.** For `λ` outside the equal-gap orbit, no curve of genus
  at most one carries even two distinct rows sharing both gaps. This sharpens
  the [constant-ratio theorem](constant_gap_ratios.md). Under Bombieri–Lang for
  the single surface `S_λ = C_λ²/Δμ_3`, each ratio would have finitely many
  grids (Lemma D).
- **No usable uniform bound.** The surviving uniform statements bound counts by
  constants that grow with a Mordell–Weil rank. None reaches two, and the
  statement that would suffice is the problem itself (section 5).

## 1. The twist family and its quotients

Fix `λ ∉ {0,1}`, put `C = C_λ: Y³−X³ = W³, Z³−X³ = λW³` and
`σ(X:Y:Z:W) = (X:Y:Z:ζW)`. The map `W ↦ p^{1/3}W` identifies `C_{p,λp}` with
`C` over `Q(p^{1/3})`, so `C_{p,λp}` is the twist of `C` by the class of `p` in
`Q*/Q*³ = H¹(Q,μ_3)`, acting through `σ`.

The fixed points of `σ` are the nine points `(1:ω:ω':0)` with `W=0`.
Riemann–Hurwitz gives `18 = 3(2g'−2) + 9·2`, so `C/⟨σ⟩` has genus one. It is
the plane cubic

```text
D = D_λ:  (λ−1)X³ − λY³ + Z³ = 0,      π(X:Y:Z:W) = (X:Y:Z).
```

It does not depend on `p`, and `O = (1:1:1)` is rational. On `D` the function
`g = (Y³−X³)/X³` has divisor `𝒵 − 3𝒳`. Here `𝒵 = D ∩ {X³=Y³=Z³}` consists of
nine simple zeros, since each line `Y=ωX` meets `D` at three distinct points,
and `𝒳 = D ∩ {X=0}` consists of three points. The map `C → D` is the cube-root
cover `w³ = g`, `w = W/X`. A point `P ∈ D(Q)` with `g(P) ∈ Q*` lies under
exactly one rational point of exactly one twist, the twist by the class of `g(P)`.

Let `Δσ = (σ,σ,σ)` and `V_λ = C³/⟨Δσ⟩`. Twisting `C³` diagonally gives
`(C_{p,λp})³` and does not change the quotient. Every triple of rational points
on one twist is therefore a rational point of `V_λ`. The map `V_λ → D³` is the
`(μ_3)²`-cover

```text
cube roots of g(P_1)/g(P_2) and g(P_1)/g(P_3),   branched along the 27 divisors {P_i ∈ 𝒵}.
```

A point of `D(Q)³` with finite nonzero values of `g` lies under a rational
point of `V_λ` exactly when the three values lie in one cube class. So a grid
with row ratio `λ` is a positive triple in `D(Q)` of this kind, as in
[global_height_bound.md §1](global_height_bound.md).
The pair quotient `S_λ = C²/⟨(σ,σ)⟩` plays the same role for two rows. Both
quotients are of general type. On `S_λ` the 81 fixed points have type
`1/3(1,1)`, so the minimal resolution has `K² = 648/3 − 81/3 = 189` and
irregularity two. A surface with `K² > 0` and irregularity two is of general
type: Kodaira dimension 0 or 1 forces `K² ≤ 0`, and a ruled surface of
irregularity two has `K² ≤ −8`. On `V_λ` the 729 fixed points have type
`1/3(1,1,1)`, of age one, hence canonical, and `K` pulls back to the big
canonical class of `C³`.

## 2. Theorem A: no curve quotient, Albanese `D_λ³`

**Theorem A.** Let `n ≥ 1` and let `G` be a finite group of automorphisms of
`C^n` over `C` that contains `(σ,…,σ)`. Examples are `Δσ ⋊ S_n` (symmetric
quotient), the sum-zero group `{(σ^a,σ^b,σ^c) : a+b+c ≡ 0}` for `n=3`
(exterior quotient), and products with any diagonal deck group.

1. Every rational map `C^n/G ⇢ B` to a curve of genus at least two is constant.
2. Every rational map `C^n/G ⇢ A` to an abelian variety has the form
   `x ↦ Σ k_i(π(x_i))` plus a constant, with morphisms `k_i: D → A`.
3. Statement 1 holds for the family of all `V_λ` over the `λ`-line.

*Proof.* (1) Pull the map back to a `G`-invariant rational map `F: C^n ⇢ B`.
Composed with `B ⊂ J(B)` it is a rational map from a smooth variety to an
abelian variety, hence a morphism, so `F` is a morphism.
Fix all coordinates but the first. Nonconstant maps from a curve to a curve of
genus at least two are rigid (de Franchis), and constant maps form one
component of the space of maps. The connected family of restrictions is
therefore either constant or always equal to one fixed map. By induction
`F = φ∘pr_i` for some `i` and some `φ: C → B`, or `F` is constant. Invariance
under `Δσ` gives `φ∘σ = φ`, so `φ` factors through `C/⟨σ⟩ = D`. A genus-one
curve maps only constantly to `B`.

(2) A morphism from a product of curves to an abelian variety is a sum
`Σ f_i(x_i)` plus a constant, by rigidity
([Milne, *Abelian Varieties*, §I.1](https://www.jmilne.org/math/CourseNotes/AV.pdf)).
The pullback is defined on all of `C^n`, as in (1). Invariance gives
`Σ [f_i(σx_i) − f_i(x_i)] = 0`. Each bracket depends on a different variable,
so `f_i∘σ − f_i` is a constant. It vanishes at a fixed point of `σ`, so
`f_i∘σ = f_i` and `f_i = k_i∘π`.

(3) On a general fibre the map is constant by (1). It therefore factors
through the base, and a rational line maps constantly to `B`. ∎

Consequences.

- A resolution of `V_λ` has Albanese `J(D_λ)³`, and `H¹(V_λ) = H¹(D_λ)³`. The
  pieces of `H³(C³)` whose `σ`-eigencharacters multiply to one are the
  twist-independent "exterior" parts. Rational points reach none of them,
  since the Abel–Jacobi map on zero-cycles sees only the Albanese.
- The positive real locus is Zariski dense in `V_λ`, so positivity cannot
  single out a subvariety with a curve quotient.
- The natural twist-independent targets of `V_λ` are `S_λ`, by forgetting a
  row, and products of `D_λ`. By the theorem with `n = 2` and `n = 1`, neither
  has a curve quotient of genus at least two. Every Chabauty or Mordell–Weil
  sieve attached to the three-point quotient is therefore a condition on
  `(π(P_1),π(P_2),π(P_3)) ∈ D_λ(Q)³`. By Proposition B these images do not
  determine the twist.

## 3. Proposition B: the twist class is not group-theoretic

Write `G_9 = {(X:ζ^aY:ζ^bZ)}`. It preserves `D`, `𝒵` and `g`, and acts simply
transitively on `𝒵`. Its elements `T = (X:ζY:ζ²Z)` and `T²` have no fixed
point on `D`, since a fixed point needs two vanishing coordinates. They are
translations of order three. The other six nontrivial elements are rotations
fixing the points with `X=0`, `Y=0` or `Z=0`.

**Proposition B.** Let `λ ∉ {0, 1, 2, 1/2, −1}`.

1. If `φ: D → D` is a morphism with `g∘φ/g` a constant times a cube in
   `C(D)`, then `φ ∈ G_9`. In particular the only real such `φ` is the identity.
2. If `D(Q)` is infinite, the class of `g` is not constant on any coset of any
   finite-index subgroup of `D(Q)` (origin `O`).

*Proof.* (1) A constant `φ` fails because `g` has simple zeros. Otherwise `φ`
is étale of some degree `d`, `φ*𝒵` is reduced of degree `9d`, and
`div(g∘φ/g) ≡ φ*𝒵 − 𝒵 (mod 3)`. This forces `φ*𝒵 = 𝒵`, so `d=1` and `φ` is an
automorphism preserving `𝒵`.

The rotation `(X:Y:ζZ)` commutes with the translation by `T`, so `T` is fixed
by its linear part, a primitive cube root of unity, and `⟨T⟩ = ker(1−ζ)`. This subgroup is
stable under every endomorphism. Every automorphism of `D` therefore descends
to `Q = D/⟨T⟩`. The map `(X:Y:Z) ↦ (u,w) = ((Y/X)³, YZ/X²)` identifies `Q`
with the curve `w³ = λu(u−b)`, `b = 1−1/λ`, of the
[constant-ratio note](constant_gap_ratios.md), and sends `𝒵` onto its fibre
`S = {u=1}`.

That note shows that no nontrivial translation preserves `S`. The stabilizer
of `S` thus embeds into the units of `Z[ζ]`. It contains the order-three
rotations `[ζ]` about the pole of `u`, so it has order three or six. An element
of order two has the form `ι(P) = 2s−P` for some `s ∈ S`, because `|S|=3` is
odd. On the model `Y² = X³+1`, with origin at the pole of `u`,
`S = {s, ζs, ζ²s}`. The condition `ι(ζs) ∈ {ζs, ζ²s}` means
`2(1−ζ)s = 0` or `3s = 0`.

The twelve points of `ker 2(1−ζ)` are `O`, `(0,±1)`, the three points with
`Y=0` and the six points `(2ζ^k, ±3)`. Indeed `(2,3) − ζ(2,3) = (−ζ²,0)`. The
3-torsion has `Y ∈ {±1, ±√−3}`. Every point of `S` has
`Y = 2/b − 1 = (λ+1)/(λ−1)`. This equals `0, 3, −3` for `λ = −1, 2, 1/2` and
never `±1` or `±√−3`. Hence the stabilizer of `S` is `⟨[ζ]⟩`.

The automorphisms of `D` preserving `𝒵` map to this group, with kernel the
translations by `⟨T⟩`. So there are at most nine of them, and `G_9` supplies
nine.

(2) Fix `P` with `g(P) ∈ Q*`. The points of a coset `P+Λ` in the class of
`g(P)` lie under rational points of the twist by `g(P)`. There are finitely
many of these by Faltings, while `P+Λ` is infinite. ∎

The excluded ratios are the equal-gap orbit. A positive grid has both ratios
greater than one and different from two, since adjacent equal gaps are
impossible ([gap_product_ranks.md](gap_product_ranks.md)).

**Seed certificates** ([log](../evidence/three_point_twist.log), part 2). On the source
ratio `8727992/152551`, `D` is `64477X³ − 65624Y³ + 1147Z³ = 0`. For
`R ∈ {A, B, A+B, A−B}` and `k ∈ {1,2}`, the point `A + 3kR` lies in the coset
`A + 3⟨A,B⟩`. Its value `Y³−X³` is outside the class of `p`, certified by a
cubic character at `l = 7` or `13`. Two of these points are positive. So
the twist class is not a function on `D(Q)/3D(Q)`.

## 4. Theorem C: both same-axis ratios fixed

Put `h = 1/g = X³/(Y³−X³)` on `D_λ`. Scale the rows to the common gap `p`.
Their first roots satisfy `x_i³ = p·h(P_i)`, with `P_i = π(row i)`. The column
ratio is therefore

```text
μ = (x_2³ − x_0³)/(x_1³ − x_0³) = (h(P_2) − h(P_0))/(h(P_1) − h(P_0)),
```

a rational function on `D³` that does not involve the twist. Let
`Y_{λ,μ} ⊂ D³` be the closure of `{h(P_2) − h(P_0) = μ(h(P_1) − h(P_0))}`.

**Theorem C.** For rational `λ, μ > 1`, only finitely many grids of nine
distinct positive cubes, up to scaling, have row ratio `λ` and column ratio `μ`.

*Proof.* The surface `Y = Y_{λ,μ}` is the preimage under `h³` of the
`(1,1,1)`-divisor

```text
L_μ:  t_0 t_1 s_2 − (1−μ) s_0 t_1 t_2 − μ t_0 s_1 t_2 = 0     in (P¹)³,
```

which is irreducible for `μ ≠ 0,1`. Since `h` has degree nine, `Y` is an ample
divisor on `D³`.

`Y` is irreducible. The map `h` is the `G_9`-cover of `P¹` branched over
`0, −1, −λ`, with inertia groups `⟨(ζ²X:Y:Z)⟩`, `⟨(X:ζY:Z)⟩`, `⟨(X:Y:ζZ)⟩`.
These generate `G_9`. `L_μ` is the graph of `t_2 = (1−μ)t_0 + μt_1`. It
meets each branch divisor `t_i = c`, `c ∈ {0,−1,−λ}`, transversally in a line
of the `(t_0,t_1)`-plane, and the nine lines are distinct for `μ ≠ 0,1`. The
local monodromy around each is the inertia group in factor `i`, so the
monodromy of the restricted `G_9³`-cover is all of `G_9³`.

A translate `B` of an abelian surface satisfies `B·B ≡ 0` and so `B³ = 0`,
while `Y³ > 0`. Thus `Y` contains no such translate.

`D_λ` has the rational point `O`, so it is an elliptic curve over `Q`.
Faltings' theorem on subvarieties of abelian varieties writes `Y(Q)` as a
finite set together with the rational points of finitely many translates of
elliptic curves `Γ ⊂ Y` (Faltings 1994, see the references).

A grid is determined by its three row images, so grids inject into `Y(Q)`.
The grids over some `Γ(Q)` are rational points of the preimage curve `Γ'` in
the grid variety. A component of `Γ'` with infinitely many rational points is
geometrically irreducible of genus at most one, by Faltings' theorem for
curves. It parametrizes a nonconstant grid with constant same-axis ratio `λ`
through a positive distinct grid, which [constant_gap_ratios.md](constant_gap_ratios.md)
excludes. ∎

The theorem is ineffective. It is symmetric under transposition, and it
covers all twists of both axes at once. For fixed `λ`, the grids are a
disjoint union over `μ ∈ Q` of finite sets. Finiteness for fixed `λ` is thus
equivalent to finiteness of the set of column ratios that occur.

Rémond's quantitative Mordell–Lang bounds the points of `Y_{λ,μ}(Q)` off its
elliptic translates by a constant depending on `λ` only, through
`rank D_λ(Q)` and the fixed degree of `Y_{λ,μ}`, uniformly in `μ`
(Rémond 2000, see the references). The constant is astronomically large, and
the elliptic translates are not controlled uniformly.

## 5. Fixed ratio, two rows, and uniform bounds

**Lemma D.** Let `λ ∉ {0,1,2,1/2,−1}`. No curve of geometric genus at most one
parametrizes a nonconstant family of two rows with common gaps `p, λp` and
generically distinct cube entries. Equivalently, every curve of genus at most
one on `S_λ` consists of pairs with equal cube entries.

*Proof.* A point of `S_λ` determines its six roots up to one common cube root
of unity, so a curve on `S_λ` is a projective family of pairs of rows with
common gaps. In genus zero both row maps to `Q` are constant and the family is
constant. In genus one the
[constant-ratio argument](constant_gap_ratios.md#two-gaps-along-one-axis)
shows that both row maps are nonconstant and differ by an automorphism of `Q`
preserving `S`. By the proof of Proposition B that automorphism lies in
`⟨[ζ]⟩`, which fixes `u`. The two rows then have equal `u = y³`, and the
common gap makes their cube entries equal. ∎

The constant-ratio note allowed at most two distinct rows. Lemma D allows only
one.

**Consequences for fixed `λ`.**

- Every curve on `S_λ` carries finitely many pairs of distinct real rational
  rows. Curves of genus at least two have finitely many rational points by
  Faltings, and Lemma D covers genus at most one.
- `S_λ` is a surface of general type. Bombieri–Lang for `S_λ` would place
  `S_λ(Q)` on finitely many curves and points. Only finitely many twists of
  `C_λ` would then carry two distinct real rows, and `λ` would have finitely
  many grids.
- This is unconditionally open. The Albanese map of `S_λ` is onto
  `D_λ²`, so Faltings' theorem says nothing, and Theorem A rules out curve
  quotients.

**Uniform bounds.** The available unconditional statements are the following.

| Regime | Statement | Why it does not reach two |
|---|---|---|
| One twist `C_{p,λp}` | Finite (Faltings). Dimitrov–Gao–Habegger give `c(10)^{1+r}` with `r = rank J(C_{p,λp})(Q)` | `J ≈ J(D_λ) × A^{(p)}`. The nine-dimensional twisted part has rank depending on `p`, and the constant is huge |
| Rank at most `g−3 = 7` | Katz–Rabinoff–Zureick-Brown: at most `84g²−98g+28 = 7448` points | The source twist has rank at least ten ([elliptic-chabauty.md](elliptic-chabauty.md)) |
| Fixed `λ` and `μ` | Finite up to scaling (Theorem C). The four-coordinate proof also bounds the count for a fixed pair | The ambient product and rank can depend on both ratios. No bound on root heights is obtained. [Independent proof](three_point_twist_review.md) |
| Fixed `λ` | Conditional on Bombieri–Lang for `S_λ` | No unconditional route: Theorem A |

The statement that would suffice is (K) of
[global_height_bound.md](global_height_bound.md): no cube class contains three
positive points of `D_λ(Q)`. That is the problem itself. Theorem A shows that
no fixed curve attached to the twist family can supply it.

## 6. Seed computations

`python3 -B three_point_twist.py > three_point_twist.log` runs in about four
minutes in pure Python with exact integers. It uses the chord–tangent law on
`D` with origin `O`. Twist classes are compared by cubic-residue signatures at
40 split primes, followed by an exact cube test. [Output](../evidence/three_point_twist.log)

1. The 1,477 primitive two-row configurations of `seeds-20000.txt` have 1,477
   distinct ratios. No ratio is shared by two twists with two rows each.
2. The Kummer-map certificates of section 3.
3. For every configuration, the positive points `mA+nB` with `|m|,|n| ≤ 12`
   (`≤ 30` on the source ratio) were scanned, 214,635 distinct points in all.
   The only class with two positive points is the seed twist itself, `{A,B}`.
   No class contains three.
4. On the source ratio `D(Q)` has rank five. PARI's `ellrank` gives bounds
   five and five on the 3-isogenous curve `V² = U³ + 16(pq(q−p))²`, which
   receives `D` by `(X:Y:Z) ↦ (4pq·YZ/X², 4pq(2q(Y³−X³)/X³ + p + q))`. The image
   of `D(Q)` is the index-27 subgroup on which `(Y/X)³ = 1 + (V − 4pq(p+q))/(8pq²)`
   is a cube. Starting from a basis of the elliptic curve saturated at primes
   up to 1000, an LLL basis of that subgroup was lifted to `D`. It is stored
   in the script, which checks it on `D`. In this basis
   `A = −P_1` and `B = −P_1 + P_4`. Among the 105,520 positive points with
   coefficients in `[−6,6]⁵`, the only class with two points is again `{A,B}`.

These searches are evidence for the fixed-ratio picture only. They exclude no
grid beyond the scanned points.

## 7. What would be needed

- For one ratio: finiteness of the column ratios that occur, equivalently
  Bombieri–Lang for `S_λ` or `V_λ`. No current method gives this, since every
  abelian or curve-valued invariant factors through `D_λ` by Theorem A.
- For the problem: (K) for every `λ`, or an absolute height bound. Theorem C
  reduces each pair `(λ, μ)` to a finite set, but gives no bound and no way to
  limit the pairs that occur.

## References

- G. Faltings, *The general case of S. Lang's conjecture*, in Barsotti
  Symposium in Algebraic Geometry, Perspect. Math. 15, Academic Press (1994),
  175–182.
- G. Rémond, *Décompte dans une conjecture de Lang*, Invent. Math. 142 (2000),
  513–545.
- V. Dimitrov, Z. Gao, P. Habegger, *Uniformity in Mordell–Lang for curves*,
  Ann. of Math. 194 (2021), [arXiv:2001.10276](https://arxiv.org/abs/2001.10276).
- E. Katz, J. Rabinoff, D. Zureick-Brown, *Uniform bounds for the number of
  rational points on curves of small Mordell–Weil rank*, Duke Math. J. 165
  (2016).
