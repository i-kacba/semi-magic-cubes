# Whole-square blackboard: scale classes on the row cubic

Round 1, 2026-12-01. **No witness and no disproof.** The route chosen here gives one conditional, scale-uniform exclusion per rank-one row ratio. It fails as a complete strategy because it cannot reach row ratios of rank at least two. The adversarial control closes one constructive idea for positive grids. Kernel status of each claim is in §6. Unverified computations are stated as open propositions and are not claimed as results.

## 1. The statement on its own

- **Rows.** By the README equivalence, a square is three positive rows `(x,y,z)` of cubes with common gaps `y³−x³=p`, `z³−x³=q`, `0<p<q`.
- **Row cubic.** Fix the ratio `k=q/p` with `p,q` coprime integers. Every row whose gaps are in ratio `k`, at *any* scale, is a rational point `P=(x:y:z)` of
  `E_k : q y³ = p z³ + (q−p) x³`.
  Its **scale** is `s(P) = (y³−x³)/(p x³)` in `Q*/Q*³`. Two positive points are rows of one square exactly when `s(P)/s(Q)` is a positive rational cube. The target is three such points with one scale. This is statement (K) of [global_height_bound.md](global_height_bound.md).
- **Base point and zeros.** `E_k` has `j=0` and Jacobian `x³+y³=pq(q−p)`. Its base point is `O=(1:1:1)`, the start at infinity. The zeros of `s` are the nine points `(1:ω^a:ω^b)`.
  - Over `Q`, only `O` is a zero.
  - Modulo an inert prime `ℓ ≡ 2 (mod 3)`, the only `F_ℓ`-rational zero is `O`.
  - Modulo a split prime, all nine zeros are `F_ℓ`-rational. They are `O`, the 3-torsion points `±T` with `T=(1:ω:ω²)`, and six `K`-points. The six come in conjugate pairs summing to the tangent point `O'` of §5.1, so they are non-torsion whenever `O'` is.

## 2. Three global attacks

| | Direction | Idea | Status |
|---|---|---|---|
| A | nonexistence, all scales at once | At an inert prime the scale sees only the `O`-depth of `P`. On a rank-one ratio that depth is the elliptic divisibility sequence (EDS) of a generator, so primitive divisors separate indices. | chosen, §4–§6 |
| B | constructive | The `Q(ω)`-points and the Galois-twisted forms of [eisenstein_rationality.md](eisenstein_rationality.md) are abundant. Find their mechanism and transfer it to the untwisted form. | closed for positive grids by §5.1 |
| C | nonexistence, conditional | Truncated Vojta inequality on the nine-hyperplane arrangement | already run in the sibling files [WholeSquareLiterature.md](WholeSquareLiterature.md) and [WholeSquareFlats.lean](../lean/WholeSquareFlats.lean); not duplicated |

**Overlap with the record.**
- **A.** The README has inert valuations of cube differences ([SlopeInertGapValuation.lean](../lean/SlopeInertGapValuation.lean)) and split-prime patterns at the fixed scale 133 ([ThirdRowExclusivePatterns.lean](../lean/ThirdRowExclusivePatterns.lean)). [global_height_bound.md](global_height_bound.md) says that finiteness of three-point scale classes is open for every ratio of positive rank. Tying *all scales of one ratio* to one EDS is new here. Nothing below extends scale 133, the same-gap enumeration or the twisted-cubic certificate.
- **B.** [eisenstein_rationality.md](eisenstein_rationality.md) lists the mechanism behind the twisted classes as "Not done".

## 3. Route A in one paragraph

Let `ℓ ≡ 2 (mod 3)` be a prime not dividing `3pq(q−p)`, and let `P=(x:y:z)` be primitive integral. Then `x²+xy+y²` is an `ℓ`-unit, so `v_ℓ(s(P)) ≡ v_ℓ(y−x) (mod 3)`. Rows at one scale therefore have equal inert `O`-depth modulo 3 at every good inert prime.

On a ratio with `E_k(Q)=⟨G⟩`, the depth of `nG` at `ℓ` is positive exactly when `ord_ℓ(G) ∣ n`. Let `r` be the largest index among the three rows. A good inert prime of order `r` with depth `≢ 0 (mod 3)` forces `r` to divide the other two indices. Then all three indices are `±r`, so at most two of the rows are distinct. This holds for every scale at once, because the argument never names the scale.

## 4. Exact hypotheses and the all-scale obstruction

Fix coprime `0<p<q`, `q≠2p`, with `E_k(Q)=ZG` (rank one, trivial torsion).

- **(V) inert valuation.** Proved: `inert_scale_valuation`, `same_scale_sync`. If `ℓ%3=2`, `ℓ∤p`, the point is primitive and `y≠x`, then `v_ℓ(y³−x³)=v_ℓ(y−x)`. Two such points whose scales differ by a rational cube have equal `v_ℓ(y−x)` modulo 3.
- **(EDS) Open proposition, standard but not formalised.** For `ℓ∤3pq(q−p)` inert, `v_ℓ((y−x)(nG))>0` iff `ord_ℓ(G) ∣ n`.
- **PD(R₀) Open proposition, per ratio.** For every `r>R₀` there is an inert `ℓ∤3pq(q−p)` with `ord_ℓ(G)=r` and `v_ℓ((y−x)(rG)) ≢ 0 (mod 3)`.
- **(B) Open proposition, finite check per ratio.** No three distinct `n` with `|n| ≤ R₀` give positive `nG` with pairwise positive-cube scale ratios.

**Conditional theorem.** (V), (EDS), PD(R₀) and (B) together imply that no positive square, at any scale, has row-gap ratio `k`. The same holds with rows and columns exchanged. Its combinatorial core is proved as `index_bound`. Its hypothesis `sync` is needed only at a prime whose order `r` equals the largest index. There (V), (EDS) and PD(R₀) supply it: the largest point `±rG` has depth `≢ 0 (mod 3)`, so every same-scale index has positive depth and is divisible by `r`. The conclusion is that all three indices lie in `[−R₀,R₀]`.

**Obstruction for all scales.** The scale class enters only through its inert part, which (V) identifies with the inert part of `y−x`. No scale is fixed anywhere in the argument.

**What the route can yield at best.** Suppose (EDS), PD(R₀) and (B) hold on every rank-one ratio, each with its own `R₀`. Then a square needs both axis ratios of rank at least two. The route cannot go further, because §5.1 exhibits a rank-two same-scale triple `{A, B, A+B}` in a twisted form.

## 5. The linchpin against adversarial controls

### 5.1 Twisted control `D_β`, `β=−1584−720ω` (three rational starts)

- **Configuration.** The starts `c=−2,10,17` give points `A,B,C` on the twisted row cubic
  `5u³−33u²v+18uv²+5v³=5x³`, where `y=u+vω`, with base point `O=(1,1,0)`.
  - `O, A, B` are collinear.
  - `C` is the tangent point at `O`, so `A+B=C` in the group with origin `O`.
  - Kernel-checked as `twisted_starts` (the three Eisenstein cubes) and `twisted_configuration`. [Log](../evidence/WholeSquareBlackboard_twisted.log)
- **Second class.** Type-a class 1, with rational roots `−20,−34,4 = −2·(10,17,−2)`, shows the same configuration at the rational zero `2T`. [Log](../evidence/WholeSquareBlackboard_twisted_all.log)
- **Linchpin failure.** In the twisted form `T` is a rational zero of the scale. Every inert prime therefore sees three zeros `O,T,2T`, so the twisted analogue of (V) fails exactly where a valid argument must fail.
- **No hidden identity.** On four untwisted curves, take `A=nG` with `n≤6` and `B` the third point on the line `OA`. Neither `s(A)/s(B)` nor `s(A)s(B)s(O')^k` (k = 0, 1, 2) is a rational cube for any of them. The control needed two separate coincidences. [Log](../evidence/WholeSquareBlackboard_identity.log)
- **Consequence for B.** On the untwisted cubic the tangent point at `O` is `O'=(p+q : q−2p : p−2q)` (`tangent_point`), and `O` is the only rational zero of the scale. No rescaling of `O'` is positive (`tangent_point_not_positive`). The control's mechanism therefore cannot produce a positive grid, and route B is closed in this form. Signed grids are not addressed.

### 5.2 The 6355 saved same-scale pairs

Every pair in [seeds-20000.txt](../evidence/seeds-20000.txt) was mapped to its row cubic. The Néron–Tate regulator of the two starts was estimated by four doublings.

- **Result.** Every pair is independent. The relative regulator `R/(ĥ(A)ĥ(B))` is at least `0.491` and nothing was flagged.
- **Reading.** No known same-scale pair lies in one cyclic subgroup, so the data contradicts nothing the separation predicts. This is floating-point evidence only.
- [Script](../evidence/WholeSquareBlackboard_seeds.py) · [Log](../evidence/WholeSquareBlackboard_seeds.log)

### 5.3 Everest–Ingram–Stevens and the falsifier the parent asked for

- **Their setting.** [EIS, arXiv:math/0703553](https://arxiv.org/abs/math/0703553), Theorem 1.1, uses `U³+V³=mW³` with `m` cube-free, identity `(−1:1:0)`, and `W_n` the `W`-coordinate of `nR` in lowest terms. For every `n>1`, `W_n` has a primitive divisor.
- **Match with this route.**
  - At an inert `ℓ`, the only `F_ℓ`-point at infinity is the identity. So the `ℓ`-part of `W_n` is the `O`-depth used here, and EIS is exactly the unrestricted version of PD.
  - At a split `ℓ`, `W_n` also records reductions to the two other points at infinity, the 3-torsion points `±T`.
  - EIS controls neither the residue class of the primitive divisor nor its exponent modulo 3.
- **Where inert primitive divisors come from.** The `n=2` term comes from the duplication formula, the `n=3` term from the 3-torsion flexes at `U=0` and `V=0`.
  - `n=2`: the good inert prime factors of `U−V`.
  - `n=3`: the good inert prime factors of `UV`.
  - Both are arbitrary integers. I found no formula that forces the primitive divisors of infinitely many `n` to be split, so there is **no global falsifier**.
- **Concrete negatives.** [Probe](../evidence/WholeSquareBlackboard_pd2.py) on 60 rank-one ratios with `q ≤ 40`, `n=2..8`; [log](../evidence/WholeSquareBlackboard_pd2.log).
  - 369 cases have an inert primitive divisor with exponent `≢ 0 (mod 3)`.
  - 28 cases fail with a complete factorisation.
  - 23 cases are undecided.
  - Failures cluster at small `n`. Counts for `n=2..8` are 9, 11, 3, 1, 1, 2, 1. The undecided cases are 4, 8, 6, 5 at `n=5..8`.
  - The curves with a rational flex (`q−p` a cube, e.g. `N=9, 28`) fail at several small `n`. For `N=28`, `G=(1:0:−3)` fails at `n=2,3,5,7,8`.
  - **So PD(1) is false, and `R₀` must be taken per curve.**

## 6. Results of this round

**Lean, kernel-checked.** [WholeSquareBlackboard.lean](../lean/WholeSquareBlackboard.lean), source SHA-256 `937468a3926f0488b249c21a0c54c3d51eed3f35eeb66cdc897d3b862dd6340c`. It was built with `bin/slot bin/build-module WholeSquareBlackboard` on the pinned Lean 4.33.1 checkout (exit 0, no `sorry`, no `native_decide`). The seven printed theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; `twisted_starts` and `twisted_configuration` need only `propext`. [Kernel output](../evidence/WholeSquareBlackboard_kernel.log)

- `inert_scale_valuation` and `same_scale_sync`: hypothesis (V) of §4.
- `tangent_point` and `tangent_point_not_positive`: the closure of route B in §5.1.
- `twisted_starts` and `twisted_configuration`: the structure of the control.
- `index_bound`: the combinatorial core of the conditional theorem.
- The helper lemmas `inert_norm_zero`, `inert_norm_not_dvd`, `padicValInt_pow`, `ecube_formula` and `Ftw_formula` are checked in the same module.
- Not formalised: (EDS), PD(R₀) and (B), stated as open propositions in §4.

**Computations (not established).**

| Open proposition | Evidence | Missing for a proof |
|---|---|---|
| For each of the 248 rank-one ratios with `q ≤ 45` and a point in the box `|x|,|z| ≤ 80` (124 up to `p↔q−p`), no two positive multiples `nG`, `mG` with `0<|n|,|m| ≤ 30` share a scale. | [script](../evidence/WholeSquareBlackboard_rankone.py), [log](../evidence/WholeSquareBlackboard_rankone.log): 0 pairs. 12 further ratios had no point in the box. | `G` was the smallest point found, not a certified generator. The coverage claim needs saturation and a kernel check of the cube tests. |
| Same-scale seed pairs are independent. | §5.2 | Exact regulator bounds |
| PD(R₀) holds for some explicit `R₀` on some rank-one ratio. | §5.3 | Every index above `R₀`. No known theorem prescribes the residue class of EDS primitive divisors. |

## 7. Verdict and abandonment criterion

- **Verdict.**
  - Route A turns the uniform two-point bound for one rank-one ratio into a Zsigmondy-type hypothesis with a residue-class condition, plus a finite check. No other unconditional progress.
  - Its ceiling is "both axis ratios have rank at least two", and the twisted rank-two control shows the inert linchpin is all the method has.
  - Route B, transferring the twisted-form mechanism, is closed for positive grids by `tangent_point_not_positive`.
- **Abandon route A** (recommended unless (1) is met) if any of these holds:
  1. No theorem is found giving EDS primitive divisors on `x³+y³=m` in the class `2 (mod 3)`, or a split-prime separation replacing it, for all large `n`. Without one, PD(R₀) stays open on every curve.
  2. The PD probe, extended with split-prime separation (≤ 9 residues per prime), shows a failure density on `r ∈ [R,2R]` that does not decrease from `R=8` to `R=64`.
  3. A same-scale positive triple appears on a rank-one ratio. That is a witness: stop and hand it over.
- **Not run.** No new search of roots or gaps was started. The witness worker was left untouched. The shared slot ran three `build-module WholeSquareBlackboard` jobs: two failed on a lemma name, then one passed. All other computations were short local runs at reduced priority.
