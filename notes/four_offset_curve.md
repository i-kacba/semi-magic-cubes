# Four offsets: what is proved and what remains

Both supplied tables are excluded unconditionally by four-offset subsets, through rectangle quotients rather than the genus-two method here:
- the first table by `SuppliedFirstDescent.first_excluded`, using `{0, 1, 45, 46}` at ratio `1/45` ([supplied_first_descent.md](supplied_first_descent.md));
- the second table by `SuppliedSecondDescent.second_not_realizable`, using `{3, 63, 231, 291}` at ratio `19/5` ([supplied_second_descent.md](supplied_second_descent.md)).

The 84-control `84·(1 + {0,25,52} + {0,18,33})` is handled here, through the genus-two curve `s² = 16t⁶ + 96t³ + 9` of its cells `84·{44,53,59,71}`. Lean proves `FourOffsetColeman.control_excluded : SieveInputs → ColemanInputs → ¬ Realizable {3696, 4452, 4956, 5964}`. The finite certificates at 7 and 89, the sieve logic and the Chabauty–Coleman disk analysis are kernel-checked. `SieveInputs` (G1–G3) and `ColemanInputs` (G4) collect the global inputs, and the last section lists their status.

Lean ([FourOffsetCurve.lean](../lean/FourOffsetCurve.lean), [FourOffsetSieve.lean](../lean/FourOffsetSieve.lean), [FourOffsetColeman.lean](../lean/FourOffsetColeman.lean)) does four things:

- It turns the geometric claim used throughout the notes into precise statements, with the external inputs separated out.
- It reduces the exclusion of explicit four-subsets to explicit genus-two curves.
- It proves that the search for special quotients is complete.
- It reduces the 84-control to the explicit global inputs `SieveInputs` and `ColemanInputs`.

Realizability is unchanged by scaling the offsets, so the control is used as `{1, 19, 26, 34, 44, 53, 59, 71, 86}`. The target theorems keep the factor 84.

## Three kinds of points

| object | Lean | signs |
|---|---|---|
| shape curve `X_d ⊂ ℙ³` | `OnCurve d y`, `curvePoints d` | `yᵢ³ = b + L dᵢ`; any signs; `L = 0` allowed (the trivial point `(1:1:1:1)`); points of `ℙ³(ℚ)`, i.e. primitive integer vectors up to sign |
| realizations | `ShapeTranslate.Realizable` | `b > 0`, `L > 0`, `yᵢ > 0`; one shared base and scale |
| shapes | `shapesOf D` | the ratios `b/L` of realizations; `Realizable D ↔ (shapesOf D).Nonempty` |

## Kernel-checked

- `onCurve_iff`: `X_d` is cut out by the two diagonal cubics `F2 d`, `F3 d`.
- `jacobian_rank_two`: take any field with `3 ≠ 0` and four distinct offsets. At every non-zero common zero, some `2×2` minor of the Jacobian of `(F2 d, F3 d)` is non-zero. The derivatives are Mathlib's `MvPolynomial.pderiv`. So `X_d` is a smooth complete intersection of two cubics in `ℙ³`.
- `shapes_finite`, `shapesOf_finite`: if `X_d(ℚ)` is finite, there are finitely many shapes. This holds for the four offsets and for every offset set containing four distinct offsets.
- `pair_quotient`: a realization gives `t = y₁y₂/(y₃y₄) > 0` and `x = b/L` with `(x+d₁)(x+d₂) = t³(x+d₃)(x+d₄)`. It also gives a point on `C: s² = (d₃−d₄)² t⁶ + B t³ + (d₁−d₂)²`, where `B = 4d₁d₂ + 4d₃d₄ − 2(d₁+d₂)(d₃+d₄)`.
- `not_realizable_of_pair_curve`: suppose `d₁+d₂ ≠ d₃+d₄`, `C` has no rational point with `t > 0` and `t ≠ 1`, and the `t = 1` shape fails one cube test. Then `¬ Realizable {d₁,d₂,d₃,d₄}`.
- `kummer_cover`, `phi1_on`, `phi2_on`, `phi1_pullback`, `trace_zero_diff`, `diff_independent`, `exponent_three_span`, `extra_disk_images`: the algebraic inputs of the `control_target_small` argument below.
- `first_special`, `second_special`, `control_special`: an enumeration over all 126 four-subsets of each table. They list every four-subset with no 3-term progression, not a rectangle, and with a pairing whose gaps `g, h` make `g h²` a perfect cube:
  - none in the second table;
  - in the first table, `{1,46,59,105}` and `{1,105,106,119}` (gaps 104 and 13, ratio 8);
  - in the control, `{26,34,44,71}` and `{26,34,59,86}` (gaps 8 and 27).

## External inputs, never assumed in Lean except as named hypotheses

1. **Genus and irreducibility.** A smooth complete intersection of two cubics in `ℙ³` is a geometrically irreducible curve of genus `1 + 9·2/2 = 10`. This follows by adjunction and connectedness of complete intersections, and is not formalized.
2. **Faltings.** A genus-10 curve over `ℚ` has finitely many rational points. Inputs 1 and 2 together give `FaltingsShapeInput`, which Lean uses only as a hypothesis.
3. **The target hypotheses `hC`**, listed below. For `control_target_small`, `hC` follows from `SieveInputs` and `ColemanInputs` (last section); the other targets are open.

## Quotients: why no cheap exclusion exists here

These are computations and standard theory, not Lean.

- The group `μ₃⁴/μ₃` acts on `X_d`. Forgetting one cube gives the four triple curves, which have genus 1 and, by `TripleUniversal`, infinitely many points.
- The subgroups `{ζ₁ζ₂ = ζ₃ζ₄}` give the three genus-two curves `C` above, one per pairing. `pair_quotient` checks the map.
- When a pairing's gap ratio is a cube `m³`, the involution `t ↦ m²/t` is defined over `ℚ`, and `C` maps to two elliptic curves. For all four such subsets PARI gives positive rank for both (`ellrank`):
  - `{1,46,59,105}`: `[3,3]`, `[3,3]`;
  - `{1,105,106,119}`: `[2,2]`, `[2,2]`;
  - `{26,34,44,71}`: `[2,2]`, `[1,1]`;
  - `{26,34,59,86}`: `[1,1]`, `[1,1]`.
- Rectangles carry the extra reflection symmetry. They are the `E(m,n)` cases handled elsewhere.

So every elliptic quotient known for these tables has positive rank. The remaining route is through genus-two curves. PARI has no genus-two descent, but for `control_target_small` the curve maps over `ℚ(∛6)` to an elliptic curve, and an elliptic 2-descent over that field plus a sieve suffice (last section).

## Explicit targets (Lean reductions; hypotheses external)

| theorem | offsets | curve in `hC` | conductor | evidence (external) |
|---|---|---|---|---|
| `second_target` | `0, 63, 133, 231` | `s² = 576t⁶ − 408t³ + 361` | — | no `t > 0, t ≠ 1` of height ≤ 30000 |
| `first_target` | `14, 45, 46, 59` | `s² = 49t⁶ + 179t³ + 256` | 145035297225 | same |
| `control_target` | `84·(26, 44, 53, 59)` | `s² = t⁶ + 39t³ + 9` | 178623225 | same; `lfungenus2`: `L(1) ≈ 2.98` |
| `control_target_small` | `84·(44, 53, 59, 71)` | `s² = 16t⁶ + 96t³ + 9` | 1476225 | `hC` from G1–G4 (`FourOffsetColeman.hC_of_inputs`) |

- The `L(1)` values come from `lfungenus2` with the conductor exponent at 2 unknown. For `control_target_small` the value was misleading: that Jacobian has rank 1.
- The smallest-conductor Kacper-table candidates (about `8·10¹⁰`) are listed by `fo/g2cond.py` in the scratch directory. For example, `s² = 169t⁶ − 1324t³ + 2116` for `{0,46 | 1,14}`.

## `control_target_small`: the curve `C: s² = 16t⁶ + 96t³ + 9`

**Status.** `C(ℚ) = {(0, ±3), (1, ±11), ∞±}`, so `hC` holds and the control is excluded. Lean proves this conditionally on `SieveInputs` (G1–G3) and `ColemanInputs` (G4). Each input below is a standard theorem, a standard local fact or a reproducible PARI computation; none is kernel-checked.

Notation: `K = ℚ(y)` with `y³ = 6`, `m = y/2` (so `m³ = 3/4`). `E: Y² = X³ + 9X² − 36X + 36` (`[0,0,0,−63,198]` shifted by `X ↦ X − 3`). `φ₁(t,s) = (6mt/(t+m)², 3s/(2(t+m)³))`, `R = φ₁(1,11)`, `T = (0,6)`, `Λ = ker(Tr: E(K) → E(ℚ))`. Primes `𝔭₇ = (7, y − 5)` (`m ≡ 6`) and `𝔭₈₉ = (89, y − 19)` (`m ≡ 54`).

### Lean interface

```lean
-- FourOffsetSieve.lean
structure SieveInputs where
  Λ : Type; [grp : AddCommGroup Λ]
  R T g : Λ
  gen     : ∀ x : Λ, ∃ a b : ℤ, x = a • g + b • T                -- (G1)
  red7    : Λ →+ E7.toAffine.Point                              -- (G3)
  red89   : Λ →+ E89.toAffine.Point                             -- (G3)
  red7_R  : red7 R = 0;      red7_T  : red7 T = T7               -- (G3)
  red89_R : red89 R = R89;   red89_T : red89 T = T89             -- (G3)
  pt      : ℚ → ℚ → Λ                                            -- (G2)
  pt_red  : ∀ t s, s^2 = F t → ¬ 7 ∣ t.den → redQ t + 6 ≠ 0 →
              xy (red7 (pt t s)) = some (36·t̄/(t̄+6)², 3·s̄/(2(t̄+6)³))   -- (G3)

-- FourOffsetColeman.lean
structure ColemanInputs where
  a b : ℚ_[7]
  hb : ‖b‖ = 1;  hab : ‖a - 4 * b‖ < 1                           -- (G4a) differential data
  I : ℚ → ℚ → ℚ_[7];  Iinf : Bool → ℚ_[7]                        -- Coleman integral ∫_B^P ω
  vanish : ∀ t s, s^2 = F t → I t s = 0;  vanish_inf : ∀ σ, Iinf σ = 0   -- (G4b) annihilator
  disk : ∀ c ∈ known4, ∀ t s, s^2 = F t → ¬ 7 ∣ t.den → redQ t = c.t̄ → redQ s = c.s̄ →
    ∃ e : ℕ → ℚ_[7], (∀ k, ‖e k‖ ≤ 1) ∧ e 0 = (a + b·c.t)/c.s ∧
      HasSum (fun k => 7^(k+1)/(k+1) * e k * ((t - c.t)/7)^(k+1)) (I t s - I c.t c.s)   -- (G4c)
  diskInf : ∀ t s, s^2 = F t → 7 ∣ t.den →
    ∃ σ e, (∀ k, ‖e k‖ ≤ 1) ∧ e 0 = -b/(±4) ∧
      HasSum (fun k => 7^(k+1)/(k+1) * e k * ((1/t)/7)^(k+1)) (I t s - Iinf σ)            -- (G4c)

theorem hC_of_inputs (S : SieveInputs) (C : ColemanInputs) :
    ∀ t s : ℚ, 0 < t → s^2 = 16t⁶ + 96t³ + 9 → t = 1
theorem control_excluded (S : SieveInputs) (C : ColemanInputs) :
    ¬ Realizable {3696, 4452, 4956, 5964}
```

Here `E7`, `E89` are Mathlib Weierstrass curves over `ZMod 7`, `ZMod 89`. `redQ q = q.num / q.den` in `ZMod 7`, `xy` reads affine coordinates, `T7 = T89 = (0, 6)`, `R89 = (32, 62)`. `known4` lists the centres `(0, 3)`, `(0, −3)`, `(1, 11)`, `(1, −11)` with their residues mod 7 (`known4_ok`).

### Kernel-checked pieces

Build: pinned Lean 4.33.1, exit 0, no warnings, no `sorry` or `native_decide`. All 34 `#print axioms` reports (20 in `FourOffsetSieve`, 14 in `FourOffsetColeman`) list only `propext`, `Classical.choice` and `Quot.sound` (`omega_coeffs` needs only `propext` and `Quot.sound`). See [four_offset_sieve_lean.log](../evidence/four_offset_sieve_lean.log).

- **Finite certificates:** these are computed in Mathlib's group `WeierstrassCurve.Affine.Point` by `decide +kernel`.
  - `E7_three_torsion`: every point of `E(F₇)` is killed by 3.
  - `E89_order`: every point of `E(F₈₉)` is killed by 99.
  - `R89_33`: `33 • (32, 62) ≠ 0`.
  - `T89_three`: `3 • T89 = 0`.
  - `E7_disc`, `E89_disc`: good reduction, and `E_disc`: the integral model has `Δ = −2⁸·3⁶·5`.
- **Reduction values** (`red_link`): `5³ ≡ 6`, `m ≡ 6` and `1 + m ≡ 0 (mod 7)`. Hence `R` has a pole at `𝔭₇` and reduces to `O`. At 89, `19³ ≡ 6`, `m ≡ 54` and `φ₁(1, 11) ≡ (32, 62)`.
- **3-saturation modulo torsion** (`saturation`): `R ≠ 3y + bT` for every `y ∈ Λ` and `b ∈ ℤ`. Reducing at `𝔭₈₉` would give `33 • R̄ = 0`.
- **The sieve** (`sieve_core`): from `gen` and the reduction values, every element of `Λ` reduces at `𝔭₇` into `{O, ±T7}`. This uses `three_span` (exponent 3, `3 ∤ a`) and `zmultiples_T7`.
- **Rational points mod 7:**
  - `red_point`: `7 ∤ den t` forces `7 ∤ den s` and `s̄² = F(t̄)`.
  - `C7_points`: `C(F₇)` is the eight points with `t̄ ∈ {0,1,2,4}`, `s̄ ∈ {3,4}`, plus `∞±`. There is no Weierstrass point.
  - `extra_disk_link`: the four extra disks map to `(2, 1)` or `(2, 6)`.
  - `omega7_zero`: `(t + 4) dt/s` vanishes mod 7 only at `t = 3`, where there is no point.
- **Chabauty–Coleman disks** (`FourOffsetColeman.lean`, 7-adic analysis using only Mathlib):
  - `strassmann_one`: for `g(z) = Σ c_k z^{k+1}` with `‖z‖ ≤ 1`, `‖c₀‖ = 1/7` and `‖c_k‖ ≤ 1/49` for `k ≥ 1`, `‖g(z)‖ = ‖z‖/7`. It uses Mathlib's ultrametric `tsum` bound.
  - `tiny_coeff`: `‖7^{k+1}/(k+1) · e‖ ≤ 1/49` for `k ≥ 1` and `‖e‖ ≤ 1`, via `v₇(k+1) ≤ k − 1`.
  - `affine_param`, `inf_param`: the disk parameters `(t − t₀)/7` (for `t ≡ t₀`) and `(1/t)/7` (for `7 ∣ den t`) are 7-integral; the second is non-zero.
  - `centre_of_expansion`, `lead_unit`: an expansion with unit `e₀` vanishes only at `z = 0`. `‖a + b t₀‖ = 1` for `t₀ = 0, 1`, from `‖b‖ = 1` and `‖a − 4b‖ < 1`.
  - `known_disk`, `no_infinite_disk`, `known_points`: a rational point on a known affine disk is its centre, and no affine rational point lies on a disk at infinity. Outside the four extra disks every affine rational point has `t ∈ {0, 1}`; this is the former `coleman` input, now a theorem.
  - `omega_coeffs`, `differential_mod7`: `ω = λ₂η₁ − λ₁η₂ = (a + bt) dt/s` with `a = 2(λ₂m₁² − λ₁m₂²)` and `b = −2(λ₂m₁ − λ₁m₂)`. With `m₁ ≡ 5`, `m₂ ≡ 6` (cube roots of `3/4` mod 7) and `λ₁/7 ≡ 1`, `λ₂/7 ≡ 6`, this gives `(a/7, b/7) ≡ (4, 1)`.
- **Conclusion:** `FourOffsetColeman.hC_of_inputs` combines `no_extra_points` (sieve) with `known_points` (Coleman), and `control_excluded` applies `FourOffsetCurve.control_target_small`.
- **Algebra behind (G2):** `phi1_on`, `phi1_pullback`, `trace_zero_diff`, `phi1_base` (`φ₁(0, 3) = (0, 6)`).

### Global inputs and their status (audit)

**(G1) `gen`: `Λ = ℤg + ℤT`.**
- **Mordell–Weil over `K`:** a standard theorem.
- **`rank E(K) ≤ 2`** (computation: PARI 2-descent, `sel2b.gp`).
  - The 2-Selmer group over `K` has dimension 2, and `E(K)[2] = 0` because `x³ − 63x + 198` is irreducible over `K` (`nffactor`).
  - `S = {2, 3, 5}` contains the bad primes, since `Δ = −2⁸3⁶5` (`E_disc`).
  - The local images at `S` reach the dimension `dim E(K_v)[2] + [K_v:ℚ₂]·[v|2]`, so they are exact. The real place is imposed by positivity at the unique real place of `A`.
  - The class and unit groups of `K` and `A = K[x]/(f)` are certified by `bnfcertify`.
  - Trusted: PARI's `nfislocalpower`, `bnfsunit` and the sampling script. As validation, the script reproduces `rank E(ℚ) = 1` over `ℚ`.
- **`rank E(ℚ) ≥ 1`:** `(−9, 6)` on `[0,0,0,−63,198]` is non-torsion (PARI `ellorder`), so `rank Λ = rank E(K) − rank E(ℚ) ≤ 1`.
- **Torsion `E(K)_tors = ⟨T⟩`:** `gcd #E(F_𝔮)` over good `𝔮` of norm `< 200` is 3. Torsion of order prime to `q` injects into `E(F_𝔮)`, and many residue characteristics are used. The point counts come from PARI.
- The Jacobian of `C` is **not** used. The rank of `J(C)(ℚ)` (rank 1, via `J(C) ~ ker(Tr: Res_{K/ℚ}E → E)⁰`, which needs Weil restriction and the Albanese property) is informational only.

**(G2) `pt`: `φ₁(C(ℚ)) ⊆ Λ`.**
- `Σ_σ φ₁^σ: C → E` pulls back `dX/2Y` to `Σ −2mⱼ(t − mⱼ) dt/s = 0` (`phi1_pullback`, `trace_zero_diff`). So it is constant: a non-constant morphism of curves in characteristic 0 pulls back a non-zero differential.
- It equals `3T = O` at `(0,3)` (`phi1_base`).
- For rational `P`, `Tr φ₁(P) = Σ_σ φ₁^σ(P)`.
- Standard; not formalized: invariance of the differential under addition, and the constancy step.

**(G3) Reduction maps.** `E` has good reduction at `𝔭₇` and `𝔭₈₉` (`E_disc`). Reduction `E(K) → E(F_𝔭)` is a group homomorphism. A point with `𝔭`-integral coordinates reduces coordinatewise, and a point with a pole reduces to `O`.
- This gives `red7_R` (pole, `red_link`), `red7_T`, `red89_R`, `red89_T` (coordinates, `red_link`).
- It gives `pt_red`: `t + m` is a `𝔭₇`-unit when `t̄ ≠ 1`, so the coordinates of `φ₁(t, s)` are integral and reduce by the formula.
- Standard; not in Mathlib.

**(G4) Chabauty–Coleman at 7, split into three inputs.**
- **(G4a) Differential data:** `‖b‖ = 1` and `‖a − 4b‖ < 1`, i.e. `ω̄ = (t + 4) dt/s`. PARI computes the 7-adic elliptic logarithms `λⱼ = 2 logⱼ R` at the embeddings `m ≡ 5, 6, 3` (`coleman7.gp`, `mu7.gp`), with residues `λⱼ/7 ≡ 1, 6, 0`. `differential_mod7` then derives `(4 : 1)` in Lean from those residues. Trusted: the residues `λⱼ/7 mod 7`, which come from PARI's `ellformallog` and `ellmul` over `ℚ₇`.
- **(G4b) Global annihilator:** `I(P) = ∫_B^P ω` vanishes on `C(ℚ)` and at `∞±`.
  - For `P ∈ C(ℚ)`, `φ₁(P) − φ₁(B) ∈ Λ` by (G2), and `rank Λ ≤ 1` by (G1).
  - Hence `λ₂ log₁(φ₁(P) − φ₁(B)) − λ₁ log₂(φ₁(P) − φ₁(B)) = 0`, and this function is the Coleman integral of `ω` along `φ₁` at the two embeddings.
  - Standard (not formalized): the elliptic logarithm is a homomorphism killing torsion, and the pullback of `log_E` along `φ₁` is the Coleman integral of `φ₁*(dX/2Y)`.
  - The Jacobian of `C` is not used.
- **(G4c) Tiny integrals:** on each residue disk, `I` minus its value at the centre is `Σ eₖ wᵏ⁺¹/(k+1)`.
  - Here `w = t − t₀` (or `τ = 1/t`), and `Σ eₖ wᵏ` is the expansion of `(a + bt)/s` (or of `−(aτ + b)/S`, `S = sτ³`).
  - `e₀` is `(a + bt₀)/s₀` (resp. `−b/(±4)`). `‖eₖ‖ ≤ 1` because `s₀` is a unit, `a, b` are integral, and `(1 + u)^{−1/2}` has coefficients in `ℤ[1/2]`.
  - Standard (the defining property of Coleman integration on a residue disk) and not formalized. This includes the convergence (`HasSum`) and the integrality of the `eₖ`.

The disk analysis, Strassmann's bound, the 7-adic valuations of the coefficients and the parameter integrality are now kernel-checked.

**Not needed:** the Frobenius-trace match, `lfungenus2`, the q-adic zero counts at other primes, and the sieve runs at further primes. They are kept in [four_offset_control_small.log](../evidence/four_offset_control_small.log) as consistency evidence.

The Kummer factorizations (`kummer_cover`) define the same degree-9 cover `X → C` as `pair_quotient`. They cannot separate realizations from the trivial point and are not used.
