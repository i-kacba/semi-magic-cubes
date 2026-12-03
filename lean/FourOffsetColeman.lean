import FourOffsetSieve

/-!
# The 84-control: Chabauty–Coleman at 7 on the six known disks

`C : s² = 16t⁶ + 96t³ + 9`.  An annihilating differential `ω = (a + b t) dt/s` with
`b` a 7-adic unit and `a ≡ 4b (mod 7)` (normalized reduction `(t + 4) dt/s`) has a Coleman
integral `I(P) = ∫_B^P ω` that vanishes on `C(ℚ)` because `rank Λ ≤ 1`.  On each residue disk
`I` is the formal antiderivative of the disk expansion of `ω` (tiny integrals).

Kernel-checked here:

* `strassmann_one`: if `g(z) = Σ c_k z^{k+1}` on `‖z‖ ≤ 1` with `‖c₀‖ = 1/7` and
  `‖c_k‖ ≤ 1/49` for `k ≥ 1`, then `‖g(z)‖ = ‖z‖/7`.
* `tiny_coeff`: the tiny-integral coefficients `7^{k+1} e_k/(k+1)` with `‖e_k‖ ≤ 1` satisfy
  `‖·‖ ≤ 1/49` for `k ≥ 1`.
* `known_disk`, `no_infinite_disk`: on the four affine known disks and the two disks at
  infinity, a rational point is the centre (resp. does not exist).
* `coleman_conclusion`: outside the four extra disks every affine rational point has
  `t ∈ {0, 1}`.
* `hC_of_inputs`, `control_excluded`: `hC` and the exclusion of the 84-control from
  `SieveInputs` (G1–G3, `FourOffsetSieve`) and `ColemanInputs` (G4).
* `differential_mod7`: the reduction `(ā : b̄) = (4 : 1)` from the residues
  `λ_j/7 ≡ 1, 6` of the 7-adic logarithms at the embeddings `m ≡ 5, 6`.
-/

namespace OMA.SemiMagicCubes.FourOffsetColeman

open OMA.SemiMagicCubes.FourOffsetSieve ShapeTranslate

/-! ### A Strassmann bound -/

/-- **Strassmann, first coefficient dominant.** -/
theorem strassmann_one {c : ℕ → ℚ_[7]} {z S : ℚ_[7]} (hz : ‖z‖ ≤ 1) (h0 : ‖c 0‖ = 7⁻¹)
    (hk : ∀ k, 1 ≤ k → ‖c k‖ ≤ 49⁻¹) (hS : HasSum (fun k => c k * z ^ (k + 1)) S) :
    ‖S‖ = ‖z‖ / 7 := by
  have hT : HasSum (fun k => c (k + 1) * z ^ (k + 2)) (S - c 0 * z) := by
    have := (hasSum_nat_add_iff' 1).mpr hS
    simpa [Finset.sum_range_one] using this
  have hTle : ‖S - c 0 * z‖ ≤ ‖z‖ / 49 := by
    rw [← hT.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    rw [norm_mul, norm_pow]
    have h1 := hk (k + 1) (by omega)
    have h2 : ‖z‖ ^ (k + 2) ≤ ‖z‖ := by
      calc ‖z‖ ^ (k + 2) = ‖z‖ * ‖z‖ ^ (k + 1) := by ring
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
        _ = ‖z‖ := mul_one _
    calc ‖c (k + 1)‖ * ‖z‖ ^ (k + 2) ≤ 49⁻¹ * ‖z‖ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ‖z‖ / 49 := by ring
  have hlead : ‖c 0 * z‖ = ‖z‖ / 7 := by rw [norm_mul, h0]; ring
  rcases eq_or_ne z 0 with rfl | hz0
  · have : S = 0 := by
      have := hS.tsum_eq
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero, tsum_zero] at this
      exact this.symm
    simp [this]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hne : ‖S - c 0 * z‖ ≠ ‖c 0 * z‖ := by
      rw [hlead]; intro e; rw [e] at hTle; linarith
    have := Padic.add_eq_max_of_ne hne
    rw [sub_add_cancel, hlead] at this
    rw [this, max_eq_right]
    linarith

/-- `k + 1 < 7^k` for `k ≥ 1`. -/
theorem succ_lt_pow (k : ℕ) (hk : 1 ≤ k) : k + 1 < 7 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- Tiny-integral coefficients beyond the first have norm at most `1/49`. -/
theorem tiny_coeff (k : ℕ) (hk : 1 ≤ k) {e : ℚ_[7]} (he : ‖e‖ ≤ 1) :
    ‖(7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * e‖ ≤ 49⁻¹ := by
  set v := padicValNat 7 (k + 1)
  have hv : v + 1 ≤ k := by
    have h1 : 7 ^ v ≤ k + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : 7 ^ v < 7 ^ k := lt_of_le_of_lt h1 (succ_lt_pow k hk)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 7)).mp h2
    omega
  have hn : ((k + 1 : ℕ) : ℚ_[7]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hnorm : ‖((k + 1 : ℕ) : ℚ_[7])‖ = (7 : ℝ) ^ (-(v : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hn, Padic.valuation_natCast]
    norm_num
    try rfl
  have h7 : ‖(7 : ℚ_[7]) ^ (k + 1)‖ = (7 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    have := Padic.norm_p_pow (p := 7) (k + 1)
    simpa using this
  rw [norm_mul, norm_div, h7, hnorm]
  have hz : (7 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / (7 : ℝ) ^ (-(v : ℤ)) ≤ 49⁻¹ := by
    rw [← zpow_sub₀ (by norm_num)]
    calc (7 : ℝ) ^ (-((k + 1 : ℕ) : ℤ) - -(v : ℤ)) ≤ (7 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
      _ = 49⁻¹ := by norm_num
  calc _ ≤ (7 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / (7 : ℝ) ^ (-(v : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 49⁻¹ := by rw [mul_one]; exact hz

/-! ### Disk parameters -/

theorem norm_seven : ‖(7 : ℚ_[7])‖ = 7⁻¹ := by
  have := Padic.norm_p (p := 7)
  simpa using this

/-- A rational integer prime to 7 is a 7-adic unit. -/
theorem norm_int_unit {n : ℤ} (hn : ¬ (7 : ℤ) ∣ n) : ‖(n : ℚ_[7])‖ = 1 := by
  refine le_antisymm (Padic.norm_int_le_one n) (not_lt.mp fun h => hn ?_)
  exact_mod_cast Padic.norm_intCast_lt_one_iff.mp h

/-- On an affine disk `t ≡ t₀ (mod 7)`, the parameter `(t − t₀)/7` is 7-integral. -/
theorem affine_param {t : ℚ} (ht : ¬ 7 ∣ t.den) (t0 : ℤ) (h : redQ t = t0) :
    ‖(((t - t0) / 7 : ℚ) : ℚ_[7])‖ ≤ 1 := by
  have hd : (t.den : ZMod 7) ≠ 0 := fun e => ht ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have hdiv : (7 : ℤ) ∣ t.num - t0 * t.den := by
    have h0 : ((t.num - t0 * t.den : ℤ) : ZMod 7) = 0 := by
      unfold redQ at h
      rw [div_eq_iff hd] at h
      push_cast
      rw [h]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0
  have hden : ‖((t.den : ℤ) : ℚ_[7])‖ = 1 :=
    norm_int_unit fun h7 => ht (by exact_mod_cast h7)
  have hnum : ‖((t.num - t0 * t.den : ℤ) : ℚ_[7])‖ ≤ (7 : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
    (Padic.norm_int_le_pow_iff_dvd _ 1).mpr (by simpa using hdiv)
  have hden0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have ht' : ((t - t0) / 7 : ℚ) = ((t.num - t0 * t.den : ℤ) : ℚ) / (((t.den : ℤ) : ℚ) * 7) := by
    conv_lhs => rw [← Rat.num_div_den t]
    push_cast
    field_simp
  rw [ht', Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, norm_div, norm_mul,
    hden, one_mul, show ((7 : ℚ) : ℚ_[7]) = 7 by norm_num, norm_seven]
  have : ‖((t.num - t0 * t.den : ℤ) : ℚ_[7])‖ ≤ 7⁻¹ := by simpa using hnum
  rw [div_le_one (by norm_num)]
  linarith

/-- On the disks at infinity (`7 ∣ den t`), the parameter `(1/t)/7` is 7-integral and non-zero. -/
theorem inf_param {t : ℚ} (ht : 7 ∣ t.den) :
    ‖(((1 / t) / 7 : ℚ) : ℚ_[7])‖ ≤ 1 ∧ (((1 / t) / 7 : ℚ) : ℚ_[7]) ≠ 0 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  have hnum : ‖((t.num : ℤ) : ℚ_[7])‖ = 1 := by
    refine norm_int_unit fun h7 => ?_
    have h1 : 7 ∣ t.num.natAbs := Int.natCast_dvd.mp h7
    exact absurd (Nat.eq_one_of_dvd_coprimes t.reduced h1 ht) (by norm_num)
  have hden : ‖((t.den : ℤ) : ℚ_[7])‖ ≤ (7 : ℝ) ^ (-((1 : ℕ) : ℤ)) :=
    (Padic.norm_int_le_pow_iff_dvd _ 1).mpr (by simpa using Int.natCast_dvd_natCast.mpr ht)
  have hnum0 : (t.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr ht0
  have ht' : ((1 / t) / 7 : ℚ) = (((t.den : ℤ) : ℚ)) / ((t.num : ℚ) * 7) := by
    conv_lhs => rw [← Rat.num_div_den t]
    have : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · rw [ht', Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, norm_div, norm_mul,
      hnum, one_mul, show ((7 : ℚ) : ℚ_[7]) = 7 by norm_num, norm_seven]
    have : ‖((t.den : ℤ) : ℚ_[7])‖ ≤ 7⁻¹ := by simpa using hden
    rw [div_le_one (by norm_num)]
    linarith
  · have : ((1 / t) / 7 : ℚ) ≠ 0 := by positivity
    exact_mod_cast this

/-! ### From a disk expansion to the centre -/

/-- A tiny integral with unit leading coefficient vanishes only at the centre of its disk. -/
theorem centre_of_expansion {e : ℕ → ℚ_[7]} {z : ℚ_[7]} (hz : ‖z‖ ≤ 1)
    (he : ∀ k, ‖e k‖ ≤ 1) (he0 : ‖e 0‖ = 1)
    (hS : HasSum (fun k => (7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * e k * z ^ (k + 1)) 0) :
    z = 0 := by
  have h0 : ‖(7 : ℚ_[7]) ^ (0 + 1) / ((0 + 1 : ℕ) : ℚ_[7]) * e 0‖ = 7⁻¹ := by
    rw [norm_mul, he0, mul_one]
    norm_num [norm_seven]
  have := strassmann_one hz h0 (fun k hk => tiny_coeff k hk (he k)) hS
  rw [norm_zero] at this
  exact norm_eq_zero.mp (by linarith [norm_nonneg z])

/-! ### The interface for G4 -/

/-- Centres of the four affine known disks with their residues mod 7. -/
def known4 : List (ℚ × ℚ × ZMod 7 × ZMod 7) :=
  [(0, 3, 0, 3), (0, -3, 0, 4), (1, 11, 1, 4), (1, -11, 1, 3)]

theorem known4_ok : ∀ c ∈ known4, c.2.1 ^ 2 = 16 * c.1 ^ 6 + 96 * c.1 ^ 3 + 9 ∧
    redQ c.1 = c.2.2.1 ∧ redQ c.2.1 = c.2.2.2 := by decide +kernel

/-- G4: an annihilating differential `ω = (a + b t) dt/s` and its Coleman integral `I`. -/
structure ColemanInputs where
  a : ℚ_[7]
  b : ℚ_[7]
  /-- (differential data) normalized reduction `(t + 4) dt/s` -/
  hb : ‖b‖ = 1
  hab : ‖a - 4 * b‖ < 1
  /-- `I t s = ∫_B^{(t,s)} ω` on affine points, `Iinf σ` at `∞±` -/
  I : ℚ → ℚ → ℚ_[7]
  Iinf : Bool → ℚ_[7]
  /-- (global annihilator, from `rank Λ ≤ 1`) `I` vanishes on `C(ℚ)` -/
  vanish : ∀ t s : ℚ, s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → I t s = 0
  vanish_inf : ∀ σ, Iinf σ = 0
  /-- (local, tiny integrals) expansions on the four affine known disks -/
  disk : ∀ c ∈ known4, ∀ t s : ℚ, s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → ¬ 7 ∣ t.den →
    redQ t = c.2.2.1 → redQ s = c.2.2.2 →
    ∃ e : ℕ → ℚ_[7], (∀ k, ‖e k‖ ≤ 1) ∧ e 0 = (a + b * (c.1 : ℚ_[7])) / (c.2.1 : ℚ_[7]) ∧
      HasSum (fun k => (7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * e k *
        (((t - c.1) / 7 : ℚ) : ℚ_[7]) ^ (k + 1)) (I t s - I c.1 c.2.1)
  /-- (local, tiny integrals) expansions on the two disks at infinity, `τ = 1/t`, `S = s τ³` -/
  diskInf : ∀ t s : ℚ, s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → 7 ∣ t.den →
    ∃ (σ : Bool) (e : ℕ → ℚ_[7]), (∀ k, ‖e k‖ ≤ 1) ∧ e 0 = -b / (if σ then 4 else -4) ∧
      HasSum (fun k => (7 : ℚ_[7]) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[7]) * e k *
        (((1 / t) / 7 : ℚ) : ℚ_[7]) ^ (k + 1)) (I t s - Iinf σ)

/-- `‖a + b t₀‖ = 1` for `t₀ = 0, 1`. -/
theorem lead_unit (C : ColemanInputs) (n : ℤ) (hn : n = 0 ∨ n = 1) :
    ‖C.a + C.b * (n : ℚ_[7])‖ = 1 := by
  have h4 : ‖((4 + n : ℤ) : ℚ_[7])‖ = 1 := norm_int_unit (by rcases hn with rfl | rfl <;> decide)
  have hu : ‖C.b * ((4 + n : ℤ) : ℚ_[7])‖ = 1 := by rw [norm_mul, C.hb, h4, one_mul]
  have e : C.a + C.b * (n : ℚ_[7]) = (C.a - 4 * C.b) + C.b * ((4 + n : ℤ) : ℚ_[7]) := by
    push_cast; ring
  rw [e, Padic.add_eq_max_of_ne (by rw [hu]; exact C.hab.ne), hu]
  exact max_eq_right C.hab.le

/-- A rational point on a known affine disk is its centre. -/
theorem known_disk (C : ColemanInputs) {c : ℚ × ℚ × ZMod 7 × ZMod 7} (hc : c ∈ known4)
    {t s : ℚ} (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) (ht : ¬ 7 ∣ t.den)
    (h1 : redQ t = c.2.2.1) (h2 : redQ s = c.2.2.2) : t = c.1 := by
  obtain ⟨hcC, hct, -⟩ := known4_ok c hc
  obtain ⟨e, he, he0, hS⟩ := C.disk c hc t s h ht h1 h2
  rw [C.vanish t s h, C.vanish _ _ hcC, sub_zero] at hS
  have hc' : c = (0, 3, 0, 3) ∨ c = (0, -3, 0, 4) ∨ c = (1, 11, 1, 4) ∨ c = (1, -11, 1, 3) := by
    simpa [known4] using hc
  -- the centre's `t` as an integer, its `s` a unit
  obtain ⟨n, hn, hcn, hs⟩ : ∃ n : ℤ, (n = 0 ∨ n = 1) ∧ c.1 = n ∧ ‖(c.2.1 : ℚ_[7])‖ = 1 := by
    rcases hc' with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, by simp, by simpa using norm_int_unit (n := 3) (by decide)⟩
    · exact ⟨0, by simp, by simp, by simpa using norm_int_unit (n := -3) (by decide)⟩
    · exact ⟨1, by simp, by simp, by simpa using norm_int_unit (n := 11) (by decide)⟩
    · exact ⟨1, by simp, by simp, by simpa using norm_int_unit (n := -11) (by decide)⟩
  have hrn : redQ t = (n : ZMod 7) := by
    rw [h1, ← hct, hcn]
    simp [redQ]
  have hz := affine_param ht n hrn
  have he0' : ‖e 0‖ = 1 := by
    rw [he0, norm_div, hs, div_one, hcn]
    simpa using lead_unit C n hn
  rw [hcn] at hS
  have z0 := centre_of_expansion hz he he0' hS
  have : ((t - n) / 7 : ℚ) = 0 := by exact_mod_cast z0
  rw [hcn]
  linarith [show t - n = 0 by linarith [this, div_eq_zero_iff.mp this]]

/-- No affine rational point lies on a disk at infinity. -/
theorem no_infinite_disk (C : ColemanInputs) {t s : ℚ}
    (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) (ht : 7 ∣ t.den) : False := by
  obtain ⟨σ, e, he, he0, hS⟩ := C.diskInf t s h ht
  rw [C.vanish t s h, C.vanish_inf, sub_zero] at hS
  obtain ⟨hz, hz0⟩ := inf_param ht
  have h4 : ‖((if σ then 4 else -4 : ℚ_[7]))‖ = 1 := by
    cases σ
    · simpa using norm_int_unit (n := -4) (by decide)
    · simpa using norm_int_unit (n := 4) (by decide)
  have he0' : ‖e 0‖ = 1 := by rw [he0, norm_div, norm_neg, C.hb, h4, div_one]
  exact hz0 (centre_of_expansion hz he he0' hS)

/-- **Chabauty–Coleman at 7**, the former `coleman` input: outside the four extra disks every
affine rational point has `t ∈ {0, 1}`. -/
theorem known_points (C : ColemanInputs) {t s : ℚ} (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9)
    (hx : ¬ (¬ 7 ∣ t.den ∧ (redQ t = 2 ∨ redQ t = 4))) : t = 0 ∨ t = 1 := by
  by_cases ht : 7 ∣ t.den
  · exact (no_infinite_disk C h ht).elim
  obtain ⟨-, hred⟩ := red_point h ht
  obtain ⟨ht4, hs4⟩ := (C7_points.2.2.1 (redQ t) (redQ s)).mp hred
  have h01 : redQ t = 0 ∨ redQ t = 1 := by
    rcases ht4 with h0 | h1 | h2 | h4
    · exact Or.inl h0
    · exact Or.inr h1
    · exact (hx ⟨ht, Or.inl h2⟩).elim
    · exact (hx ⟨ht, Or.inr h4⟩).elim
  rcases h01 with h0 | h1 <;> rcases hs4 with s3 | s4
  · left; exact known_disk C (c := (0, 3, 0, 3)) (by simp [known4]) h ht h0 s3
  · left; exact known_disk C (c := (0, -3, 0, 4)) (by simp [known4]) h ht h0 s4
  · right; exact known_disk C (c := (1, -11, 1, 3)) (by simp [known4]) h ht h1 s3
  · right; exact known_disk C (c := (1, 11, 1, 4)) (by simp [known4]) h ht h1 s4

/-- **`hC` from G1–G4.** -/
theorem hC_of_inputs (S : SieveInputs) (C : ColemanInputs) :
    ∀ t s : ℚ, 0 < t → s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → t = 1 := by
  intro t s ht h
  rcases known_points C h (fun ⟨h1, h2⟩ => no_extra_points S h h1 h2) with h0 | h1
  · exact absurd h0 ht.ne'
  · exact h1

/-- **The 84-control is excluded** under G1–G4. -/
theorem control_excluded (S : SieveInputs) (C : ColemanInputs) :
    ¬ Realizable {3696, 4452, 4956, 5964} :=
  FourOffsetCurve.control_target_small (hC_of_inputs S C)

/-! ### The differential data mod 7 -/

/-- `ω = λ₂η₁ − λ₁η₂` with `ηⱼ = −2mⱼ(t − mⱼ) dt/s` is `(a + b t) dt/s` with
`a = 2(λ₂m₁² − λ₁m₂²)`, `b = −2(λ₂m₁ − λ₁m₂)`. -/
theorem omega_coeffs {K : Type*} [CommRing K] (l1 l2 m1 m2 t : K) :
    l2 * (-2 * m1 * (t - m1)) - l1 * (-2 * m2 * (t - m2)) =
      2 * (l2 * m1 ^ 2 - l1 * m2 ^ 2) + (-2 * (l2 * m1 - l1 * m2)) * t := by ring

/-- With `m₁ ≡ 5`, `m₂ ≡ 6` (cube roots of `3/4` mod 7) and `λ₁/7 ≡ 1`, `λ₂/7 ≡ 6` (PARI), the
normalized coefficients are `(a/7, b/7) ≡ (4, 1)`: `ω̄ = (t + 4) dt/s`. -/
theorem differential_mod7 :
    (5 : ZMod 7) ^ 3 = 3 / 4 ∧ (6 : ZMod 7) ^ 3 = 3 / 4 ∧
      2 * ((6 : ZMod 7) * 5 ^ 2 - 1 * 6 ^ 2) = 4 ∧ -2 * ((6 : ZMod 7) * 5 - 1 * 6) = 1 := by
  decide +kernel

#print axioms strassmann_one
#print axioms tiny_coeff
#print axioms affine_param
#print axioms inf_param
#print axioms centre_of_expansion
#print axioms known4_ok
#print axioms lead_unit
#print axioms known_disk
#print axioms no_infinite_disk
#print axioms known_points
#print axioms hC_of_inputs
#print axioms control_excluded
#print axioms omega_coeffs
#print axioms differential_mod7

end OMA.SemiMagicCubes.FourOffsetColeman
