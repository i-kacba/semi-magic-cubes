# Rank zero for the 64477/67 rectangle quotient

The curve

```text
E:  Y² = X³ + (201 X + c)²,   c = 4·67·64477² = 1114151985772,
```

is the quotient curve `E(n,m): Y² = X³ + (3nX + 4nm²)²` for the rectangle ratio `m/n = 64477/67`.
It has exactly three rational points: `E(Q) = {O, (0, c), (0, −c)}`. In particular no rational
point has `X > 0`, or any `X ≠ 0`.

The proof is a 3-isogeny descent with no Sha, class group or GRH input. It needs only `Q`,
`Z[ζ₃]` and local solvability at ten primes. Lean checks all of it, closing the descent by a
3-adic measure instead of heights: [RectangleQuotientRankTermination.lean](../lean/RectangleQuotientRankTermination.lean)
(`hesseOnlyPoint`). The certificate [rectangle_quotient_rank.py](../evidence/rectangle_quotient_rank.py)
([log](../evidence/rectangle_quotient_rank.log), about 2 minutes) computes the Selmer groups independently.

## Curves and maps

Write `n = 67`, `m = 64477 = 7·61·151`, `a = 3n = 201`, `b = c = 4nm²`, so
`2b = 2³·7²·61²·67·151² = 2228303971544`, and `κ = 2b − 8n³ = 8n(m² − n²) = 2⁹·3·5·19·67·113·2017`.
All identities below are checked symbolically in section 1 of the script.

| Object | Equation or map |
|---|---|
| `E` | `Y² = X³ + (aX + b)²`; with `X = n²x`, `Y = n³y` it is `y² = x³ + (3x + 4(m/n)²)²` |
| `E` minimal model | `[1, −1, 0, 27993034637505, 19395759613034383554381]` (`u = 2`), conductor `1015260265090190070 = 2·3⁴·5·7·19·61·67²·113·151·2017` |
| `T = (0, c)` | rational 3-torsion: the tangent `Y = aX + b` meets `E` only at `X = 0` |
| `U = Y + aX + b`, `U' = Y − aX − b` | `U·U' = X³`, `U − U' = 2(aX + b)` |
| `H` (`= E' = E/⟨T⟩`) | `t³ − v³ − 2a·tvw = 2b·w³`, i.e. `t³ − v³ − 402tvw = 2228303971544 w³`, origin `O' = (1:1:0)` |
| `φ̂ : H → E` | `(t:v:w) ↦ (tv/w², (t³ + v³)/(2w³))`, and `U = (t/w)³` on `H` |
| `E'` minimal model | `[1, −1, 0, −251937651787710, −523689467993641640334700]`; PARI's `ellfromeqn(H)` gives the same reduced model as `ellisogeny(E, T)` |
| `φ̂`-coverings `C_d` | `d²t³ − v³ − 2ad·tvw − 2bd·w³ = 0`, with `U = d(t/w)³`, `X = tv/w²`; `C_{2b}(t,v,w) = 4b²·H(t, w, v/(2b))` |
| `Z[ζ]` factorization on `H` | `L₀·N(L₁) = κ w³ + H`, `L₀ = t − v − 2nw`, `L₁ = ζt − ζ²v − 2nw = (v − 2nw) + (t + v)ζ` |
| `φ`-coverings `D_e` | `N(e)(c₁ − 2c₀) − 6n N(e) N(f,g) μ − κ μ³ = 0`, `e(f + gζ)³ = c₀ + c₁ζ`; with `t = c₁ − c₀ − 2nw`, `v = c₀ + 2nw`, `w = N(f + gζ) μ` one has `H = N(f + gζ)³ D_e` |
| `D₁` | a cubic model of `E`: its line `μ = 0` carries the three rational points `(1:−1:0), (1:2:0), (2:1:0)` |

The descent maps are `α(P) = U ∈ Q*/Q*³` on `E` and `α̂(P') = L₁ ∈ Q(ζ)*/(Q*·Q(ζ)*³)` on `H`.
Both are normalized so that the origin maps to 1: `L₁(O') = ζ − ζ² = ζλ`, and `λ ≡ ζ²` modulo
`Q*·Q(ζ)*³` because `λ² = −3ζ`. Their kernels are `φ̂(E'(Q))` and `φ(E(Q))`, and `α(T) = 2b`.

## Selmer groups

Candidates. A prime dividing both `U` and `U'` divides `2b`, so `α(E(Q)) ⊂ ⟨2, 7, 61, 67, 151⟩`,
which has 243 classes. A prime of `Z[ζ]` dividing two of `L₀, L₁, L̄₁` divides `3κ`. Inert and
ramified primes contribute nothing to the anti-invariant part, so
`α̂(E'(Q)) ⊂ ⟨ζ, π₁₉/π̄₁₉, π₆₇/π̄₆₇, π₂₀₁₇/π̄₂₀₁₇⟩`, which has 81 classes.

Local test. A class lies in the local image at `p` exactly when its covering curve `C_d` or `D_e`
has a `Q_p`-point. The script decides this by a complete search. It covers `P²(Q_p)` by the
charts `(u,v,1)`, `(u,1,pv)` and `(1,pu,pv)`. A smooth zero mod `p` lifts by Hensel. A singular
zero is refined to the next level, and an empty level proves insolubility. Each local set is
checked to be a subgroup.

| `p` | 2 | 3 | 5 | 7 | 19 | 61 | 67 | 113 | 151 | 2017 |
|---|---|---|---|---|---|---|---|---|---|---|
| codim of the `α` condition (of 5) | 1 | 0 | 0 | 0 | 1 | 0 | 1 | 0 | 0 | 1 |
| codim of the `α̂` condition (of 4) | 0 | 1 | 0 | 1 | 0 | 1 | 1 | 0 | 1 | 0 |

The result is `Sel^α = ⟨2b⟩ = {1, 2b, (2b)²}`, of dimension 1, and `Sel^α̂ = 0`.

- The `α` side needs exactly the primes `{2, 19, 67, 2017}`. No proper subset suffices.
- The `α̂` side is cut out by any four of `{3, 7, 61, 67, 151}`, for example `{7, 61, 67, 151}`,
  which avoids the prime 3.

## Rank, torsion and the rational points

- **Torsion.** `T` has order 3. For the 22 good primes `11 ≤ p ≤ 109` the gcd of `#E(F_p)` is 3,
  and `E(Q)_tors` injects into `E(F_p)` for good `p ≥ 3`. So `E(Q)_tors = ⟨T⟩`.
- **Rank.** `E(Q)[3] = ⟨T⟩ = ker φ` and `E'(Q)[φ̂] = 0`, since `ker φ̂ = μ₃`. The isogeny exact
  sequences give
  `3^(r+1) = |α(E(Q))|·|α̂(E'(Q))| ≤ |Sel^α|·|Sel^α̂| = 3`
  ([Cohen–Pazuki, Prop. 2.2](https://doi.org/10.4064/aa140-4-6)). So `r = 0` and
  `E(Q) = {O, (0, ±c)}`.
- **The isogenous curve.** `α̂(E'(Q)) ⊂ Sel^α̂ = 0`, so `E'(Q) = φ(E(Q)) = {O'}`. In the Hesse
  model this is `HesseOnlyPoint`: `t³ − v³ − 402tvw = 2228303971544 w³` forces `w = 0`.

Independent agreement:

- PARI 2.19.1 `ellrank` gives `[0,0,0,[]]` for both `E` and `E'`. This is a 2-descent with
  unconditional 2-Selmer rank, per the PARI manual.
- `elltors` gives `Z/3` for `E` and the trivial group for `E'`.
- The root number is `+1`.
- The team script [isogeny_descent.py](../evidence/isogeny_descent.py), which uses sampled local points
  certified by Tate duality, gives the same dimensions 1 and 0.

## Elementary proof of the `α` side

This section is formalized in [RectangleQuotientRank.lean](../lean/RectangleQuotientRank.lean). Let
`P = (X, Y) ∈ E(Q)` with `X ≠ 0`.

**Support.** Suppose `v_p(X) < 0`. Then `v_p(X) = −2k`, `v_p(Y) = v_p(U) = −3k`. Otherwise `X, Y`
are `p`-integral. A prime dividing `U` and `U'` divides `X` and `2(aX + b)`, hence `2b`.

**At 2** (`v₂(U) ≡ 0 mod 3`). Here `v₂(b) = 2` and `a` is odd.

- `v₂(X) = 0` makes `U` a unit.
- `v₂(X) = 1` is impossible: `Y² ≡ 12 mod 16`.
- `v₂(X) = 2` gives `8 ∣ Y`, `U = 8u₁` with `u₁u₁'` odd.
- `v₂(X) ≥ 3` gives `v₂(Y) = 2`. Then one of `(Y ± (aX + b))/4` has valuation exactly 1, so
  `v₂(U) ∈ {3, 3v₂(X) − 3}`.

**At 19 and 2017.** Both primes divide `m² − n²` exactly once and divide none of `6nm(m² − 5n²)`.
Modulo `p`, `b ≡ 4n³` and `X³ + (aX + b)² ≡ (X + n²)(X + 4n²)²`.

- At a smooth point, `s = Y/(X + 4n²)` satisfies `s² = X + n²` and `U ≡ (s + n)³`.
- If `s ≡ −n` the point reduces to `−T`. Then `U' ≡ −2b ≡ −(2n)³` is a unit and `U = X³/U'`.
- The node `X ≡ −4n²` is impossible. There `f(−4n²) = 16n²(m² − 5n²)(m² − n²)` has valuation 1
  and `p ∣ f'(−4n²) = 24n²(m² − n²)`, so `v_p(Y²) = 1`.
- If `v_p(X) < 0`, the unit part of `U` is `(Y/X)³` mod `p`.

So the unit part of `U` is a cube mod `p`.

**At 67 = n.** Here `67 ∣ a, b`, and the claim is that the class of `U` lies in
`{(0,·cube), (1, 8m²·cube), (2, (8m²)⁻¹·cube)}` in (valuation, unit class).

- If `v(X) ≤ 0`, then `U ≡ Y ≡ (Y/X)³`.
- If `v(X) ≥ 1`, then `Y = 67Y₁` with `Y₁ ≡ ±4m²`. The `+` sign gives `U/67 ≡ 8m²`. The `−` sign
  gives `v(U') = 1` and `U = X³/U'`.

**Combination.** Write `U = 2^e₂ 7^e₇ 61^e₆₁ 67^e₆₇ 151^e₁₅₁ · r³`. The cubic residue symbols are:

- `χ₁₉`: `(2,7,61,67,151) ↦ (1,0,2,2,0)`;
- `χ₂₀₁₇`: `(2,7,61,67,151) ↦ (0,1,0,2,1)`;
- `χ₆₇`: `(2,7,61,151) ↦ (1,2,1,1)`.

The four conditions are:

- `e₂ = 0`;
- `e₂ + 2e₆₁ + 2e₆₇ = 0`;
- `e₇ + 2e₆₇ + e₁₅₁ = 0`;
- `e₂ + 2e₇ + e₆₁ + e₁₅₁ = 2e₆₇`.

They force `e = e₆₇·(0,2,2,1,2)`, the class of `2b`.

Then `U ∈ {1, 2b, (2b)²}·Q*³` gives a rational point of `H` with `w ≠ 0`:

- `U = r³` gives `(r, X/r, 1)`;
- `U = 2b·r³` gives `(r, 1, X/(2br))`;
- `U = (2b)²r³` gives the second case applied to `(X, −Y)`.

So `HesseOnlyPoint` implies `X = 0`.

## Lean

Six modules, checked by the kernel of Lean 4.33.1 (commit `819816b2e0a3`). They use no `sorry`,
no `native_decide` and no new axiom. Finite tables use `decide` / `decide +kernel`. Every listed
result depends only on `propext`, `Classical.choice` and `Quot.sound`. Logs:
[rank](../evidence/rectangle_quotient_rank_lean.log) and [chain](../evidence/rectangle_quotient_rank_chain_lean.log). The
chain log covers the whole import chain from fresh oleans, with `#print axioms`.

| Module (imports) | Results |
|---|---|
| [RectangleQuotientRank](../lean/RectangleQuotientRank.lean) (Mathlib) | `int_class`: the `α` class of every rational point lies in `{1, 2c, (2c)²}`. `x_eq_zero_of_hesse`, `not_pos_of_hesse`, `points_of_hesse` hold under the hypothesis `HesseOnlyPoint`. |
| [RectangleQuotientRankScale](../lean/RectangleQuotientRankScale.lean) (`SuppliedShapeExclusion`, `RectangleQuotientRank`) | `eight_scale_excluded`: the rectangle of `RectangleQuotient.eight_ratio_point` exists at no positive common scale. `eight_not_realizable`: `¬ Realizable eightOffsets`. Both take `HesseOnlyPoint` as a hypothesis. |
| [RectangleQuotientRankDual](../lean/RectangleQuotientRankDual.lean) (Mathlib) | `norm_L1`; `dual_local_nodal` (7, 61, 151); `dual_local_67`; `classify_dual` (750 candidates); `dual_trivial`. `dualDescent_of_dualClass : DualClass → DualDescent`. |
| [RectangleQuotientRankDescent](../lean/RectangleQuotientRankDescent.lean) (`RectangleQuotientRankDual`, `RectangleQuotientRank`) | `D1_eq`, `E_point` (division by `φ`), `exists_primitive`. |
| [RectangleQuotientRankFactorization](../lean/RectangleQuotientRankFactorization.lean) (`RectangleQuotientRankDual`) | `common_prime_dvd`, `cube_part`, `dualClass : DualClass`, `dualDescent : DualDescent`. The Mathlib inputs are `IsCyclotomicExtension.Rat.three_pid` (class number one) and `IsCyclotomicExtension.Rat.Three.Units.mem` (units `±η^k`). |
| [RectangleQuotientRankTermination](../lean/RectangleQuotientRankTermination.lean) (`RectangleQuotientRankFactorization`, `RectangleQuotientRankDescent`, `RectangleQuotientRankScale`) | `three_dvd`, `trip_val`, `descent_step`, **`hesseOnlyPoint : HesseOnlyPoint`**. Unconditional `x_eq_zero`, `not_pos`, `points`, `not_positivePoint`, `eight_scale_excluded` and `eight_not_realizable`. |

`RectangleQuotientRank` formalizes the `α` side of this note:

- `integral_model` gives `X = x/z²`, `Y = y/z³` with `x, z` coprime.
- `val_support` and `int_cube` place `U` in `2^e₂ 7^e₇ 61^e₆₁ 67^e₆₇ 151^e₁₅₁·ℚ*³`.
- The four local lemmas are `local_two`, `local_nodal` (at 19 and 2017, including the node
  exclusion modulo `p²`) and `local_67`.
- `classify` decides the 243 exponent vectors.
- `case_cube`, `case_D` and `case_D2` give a Hesse point with `w ≠ 0` in each class.

## `HesseOnlyPoint` in Lean

The descent cycle is `H → E → H`. Lean uses no heights and no group law: the explicit maps
together with one 3-adic valuation suffice.

1. **φ side, local.** `L₁ = (v − 134w) + (t + v)ζ`. Eisenstein integers are pairs of integers,
   and `L₀·N(L₁) = κw³` on `H`.
   - The candidates are `e = ζ^k ρ₁₉ ρ₆₇ ρ₂₀₁₇ (√−3)^j`, with each `ρ_p ∈ {1, π, π², π̄, π̄²}`, so
     `3·5³·2 = 750` of them.
   - Five representatives are needed for an integral factorization. `π²` and `π̄` have the same
     class modulo `ℚ*·ℚ(ζ)*³`, but `π² = s·π̄·γ³` has no solution with `s ∈ ℤ`, since
     `π²/π̄ = π³/p`.
   - `dual_local_nodal` handles 7, 61 and 151. On the smooth reduction `A(t − z²v)³ = B(t − zv)³`.
     At the node `A ≡ B`. At the two flexes the class is that of `κ`, which is a cube mod 7, 61
     and 151.
   - These three conditions leave only `e* = ζ·π₁₉·π₂₀₁₇` and its square, up to the choice of
     representative. Both are units at 67, and `dual_local_67` forces `A/B ≡ −1` and kills them.
   - `classify_dual` checks all 750 candidates by kernel computation. Only `k = 0`, `ρ = 1`
     survives, with `j ∈ {0, 1}`.
2. **φ side, unique factorization.** This is `RectangleQuotientRankFactorization`, in
   `𝓞K = ℤ[η]`.
   - `prod_eq`: `ℓ₀·X·X̄ = κw³` with `X = L₁(η)` and `ℓ₀ = t − v − 134w`.
   - `common_prime_dvd`: a prime dividing two of `ℓ₀, X, X̄` divides `κ`, hence the
     discriminant `3κ`. Such a prime divides `w`, and then `(η^i − η^j)·v`. Since
     `(η^i − η^j)² = −3·unit` and `3 ∣ κ`, it divides `v`, then `t`. That contradicts the Bézout
     relation of a primitive triple.
   - `kappa_eq`: `κ = −η²·2⁹·5·113·λ²·(π₁₉π̄₁₉)(π₆₇π̄₆₇)(π₂₀₁₇π̄₂₀₁₇)` with `λ = η − 1`. The ten
     factors are irreducible: they have prime norm, or are inert because a norm is never
     `≡ 2 (mod 3)`.
   - `cube_part`: remove the maximal powers of the ten primes from `X`, leaving `G`. Then `G` is
     coprime to `ℓ₀X̄Bκ²`, and `G·(ℓ₀X̄Bκ²) = (κw)³`, so `G = u·d³`. Equivalently,
     `v_q(X) ≡ 0 (mod 3)` at every prime `q ∤ 3κ`.
   - No case is omitted:
     - the units are exactly `±η^k`;
     - `λ = −η²√−3` and `λ² = −3η` give `λ^n = s·η^k·(√−3)^j·γ³`, and `λ` is the only ramified
       prime (`3 = −η²λ²`);
     - `2, 5, 113` are inert and go into `s`;
     - `π^a π̄^b = p^{min(a,b)}·ρ·γ³` with `ρ ∈ {1, π, π², π̄, π̄²}`.

     This gives `dualClass`, and with item 1 `dualDescent`: `L₁ = s·(√−3)^j·γ³` for every
     primitive point with `w ≠ 0`. The factor `√−3` cannot be dropped. On the rank-one control
     `E(1,20)`, the point `3Q` with `Q = (20 : −40 : 3)` has `L₁ = −2·√−3·γ³`.
3. **Division by φ.** `E_point` takes `γ' = (√−3)^j γ` and `(F, G, M) = ((−1)^j s N(γ) γ', w)`,
   which satisfies `D₁(F,G,M) = H(t,v,w)`. The image point `Q = (−2cM/ℓ₂, −3cF/ℓ₂)` lies on `E`,
   and `ℓ₂ ≠ 0` because `ℓ₂ = 0` forces `M = 0` on `D₁` (`ell_ne_zero`).
4. **The maps.** In the coordinates `(F, G, M) = (2Y, Y + 201X + 3c, 3X)` of the cubic model `D₁`
   of `E`:
   - `φ̂(t : v : w) = (t³ + v³ : t³ + 2cw³ : 3tvw)` on `H`;
   - `φ(F : G : M) = (c₁ − c₀ − 134w : c₀ + 134w : w)` with `c₀ + c₁ζ = (F + Gζ)³` and
     `w = N(F + Gζ)·M`.

   `Φ = φ ∘ φ̂` (`trip`) is a self-map of `H` given by forms of degree 9.
   - On `z = F + Gζ`, translation by `T` is `z ↦ ζz` and negation is `z ↦ ζ²z̄`.
   - The class `2c` gives the swap `z ↦ ζz̄`, which is negation followed by a translation.
   - Since `φ` depends only on `z³` and `N(z)`: `φ(G, F, M) = ι φ(F, G, M)` and
     `φ(−F, G − F, M) = ι φ(F, G, M)` (`phi_swap`, `phi_neg`), with `ι(t : v : w) = (−v : −t : w)`.
5. **Link** (`descent_step`). Let `P'` be primitive with `w ≠ 0`.
   - Items 2 and 3 give `Q ∈ E(ℚ)` with `φ(Q) = λ·P'`, where `λ = 3^j s² N(γ)³` (`phi_dual`).
   - `int_class` puts `Q` in class `1`, `2c` or `(2c)²`. The Hesse points of `case_cube`,
     `case_D` and `case_D2` are `P'' = (r : X/r : 1)`, `(r : 1 : X/(2cr))`, and the latter
     for `−Q`.
   - Then `φ̂(P'')` is, in `D₁`-coordinates, `Q`, the swap of `Q`, or the swap of `−Q`
     (`class_one`, `class_two`, `class_three`).
   - Hence `Φ(P'') = κ·P'` or `κ·ι(P')`, with explicit `κ ∈ ℚ`. The three cases differ by the
     translations by `O, ±T` on the `D₁` side. Lean uses only this identity, not the group law.
6. **3-adic termination.**
   - `three_dvd`: mod 9, every integer point of `H` has `3 ∣ w` and `t ≡ v (mod 3)`. A
     primitive point has `3 ∤ t, v`, so `H(ℚ)` lies 3-adically near `O' = (1 : 1 : 0)`.
   - `trip_val`: for a primitive point, `v₃(N(F + Gζ)) = 1`. Hence `v₃(w(ΦP)) = v₃(w) + 2`
     while `v₃(v(ΦP)) = 1`. After the common factor 3 is removed, the depth `v₃(w)` rises by
     exactly one (checked by `decide` mod 9).
   - Combined with item 5, `v₃(w(P'')) = v₃(w(P')) − 1` (`measure_drop`).
   - `hesseOnlyPoint` follows by infinite descent on `v₃(w) ∈ ℕ`. No `|w|` estimate is needed;
     the earlier `|w|` formulation was dropped.

## Boundary

- **Formal.** Everything, from the curve equations to `eight_not_realizable`. Lean proves
  `E'(ℚ) = {O'}` and `E(ℚ) = {O, (0, ±c)}`. The only library inputs are Mathlib's class number
  one and unit group for `ℚ(ζ₃)`.
- **External.** None of the Lean results depends on external input. The Python certificate
  (`Sel^α̂ = 0`, `Sel^α = ⟨2b⟩`) and PARI's 2-descent are independent cross-checks.

## Controls

The same code reproduces the following:

- `E(1,20)` has `Sel^α = ⟨2b⟩` and bound 1. The known point `(120, 2360)` has class `(2,1) ∈ Sel^α`.
- `E(19,5)` has bound 1. The known point `(7980, 846640)` lies in `Sel^α`.
- `E(49,13)`, the ratio 13/49, has `dim Sel^α̂ = 2` and bound 2. So that control is harder
  for this method than 64477/67.
