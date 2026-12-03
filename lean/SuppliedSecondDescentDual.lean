import RectangleQuotientRankDual

/-!
# The φ-side (dual) arithmetic of the 19/5 descent

`H₂ : t³ − v³ − 30tvw = 14440 w³` is the 3-isogenous curve of `E₂ : Y² = X³ + (15X + 7220)²`
(`n = 5`, `m = 19`, `2b = 14440 = 2³·5·19²`). Its φ-descent element is
`L₁ = (v − 10w) + (t + v)ζ`, with `L₀·N(L₁) = κw³ + H₂`, `L₀ = t − v − 10w`,
`κ = 8n(m² − n²) = 13440 = 2⁷·3·5·7` (`norm_L1`). Eisenstein integers are pairs of integers,
with the pair algebra of `RectangleQuotientRankDual`.

* `dual_local_nodal`: at a split prime `p ∣ 2b`, `p ∤ 3κ` with `κ` a cube mod `p` (here 19,
  `z = 7`), every factorization `L₁ = s·e·γ³` has `e(z)^k = e(z²)^k`.
* `dual_local_five`: at the inert prime `5 = n`, `e⁸ = 1` in `𝔽₂₅ = ℤ[ζ]/5`.
* `classify_dual`: of the 30 candidates `e = ζ^k ρ (√−3)^j`, `ρ ∈ {1, π, π², π̄, π̄²}`,
  `π = 3 + 2ζ` (norm 7), only `k = 0`, `ρ = 1` passes 19 and 5.
* `dualDescent_of_dualClass`: the unique-factorization input `DualClass` gives
  `L₁ = s·(√−3)^j·γ³`. `DualClass` is proved in `SuppliedSecondDescentFactorization`.
-/

namespace OMA.SemiMagicCubes.SuppliedSecondDescentDual

open RectangleQuotientRankDual (zmul zcube zsmul znorm zconj ev zpowζ rep sqrt3pow ev_zmul
  ev_zcube ev_zsmul ev_norm root_sq sq_sq znorm_zmul znorm_zcube znorm_zsmul znorm_eq_zero
  dvd_iff fermat not_unit_of_prime' Primitive)

/-- The φ-descent element of `(t : v : w)`. -/
def L1 (t v w : ℤ) : ℤ × ℤ := (v - 10 * w, t + v)

/-- `L₀ · N(L₁) = κ w³ + H(t, v, w)`. -/
theorem norm_L1 (t v w : ℤ) :
    (t - v - 10 * w) * znorm (L1 t v w) =
      13440 * w ^ 3 + (t ^ 3 - v ^ 3 - 30 * t * v * w - 14440 * w ^ 3) := by
  simp only [znorm, L1]; ring

/-- On `H₂`, a factorization `L₁ = s e γ³` gives `L₀ s² N(e) N(γ)³ = κ w³`. -/
theorem norm_relation {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ))) :
    (t - v - 10 * w) * (s ^ 2 * (znorm e * znorm γ ^ 3)) = 13440 * w ^ 3 := by
  have h := norm_L1 t v w
  rw [hdec, znorm_zsmul, znorm_zmul, znorm_zcube] at h
  linear_combination h + hH

section Eval

variable {R : Type*} [CommRing R] {z : R}

lemma ev_L1 (t v w : ℤ) : ev z (L1 t v w) = ((v : R) - 10 * w) + ((t : R) + v) * z := by
  simp only [ev, L1]; push_cast; ring

lemma ev_dec (hz : z ^ 2 + z + 1 = 0) {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ))) :
    ev z (L1 t v w) = (s : R) * ev z e * ev z γ ^ 3 := by
  rw [hdec, ev_zsmul, ev_zmul hz, ev_zcube hz]; ring

end Eval

/-! ## The nodal prime 19 -/

section Local

variable {p : ℕ} [hp : Fact p.Prime]

/-- The two evaluations of `L₁` vanish together only at a point divisible by `p`. -/
lemma not_both_zero {z : ZMod p} (hz : z ^ 2 + z + 1 = 0) (h3 : (3 : ZMod p) ≠ 0)
    (h10 : (10 : ZMod p) ≠ 0) {t v w : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 30 * t * v * w = 0)
    (hA : ev z (L1 t v w) = 0) (hB : ev (z ^ 2) (L1 t v w) = 0) : False := by
  rw [ev_L1] at hA hB
  have hzz : (z - z ^ 2) ^ 2 = -3 := by linear_combination (z ^ 2 - 3 * z + 3) * hz
  have hz2 : z - z ^ 2 ≠ 0 := by
    intro h; rw [h] at hzz; exact h3 (by linear_combination hzz)
  have htv : (t : ZMod p) + v = 0 := by
    have : ((t : ZMod p) + v) * (z - z ^ 2) = 0 := by linear_combination hA - hB
    exact (mul_eq_zero.mp this).resolve_right hz2
  have hv : (v : ZMod p) = 10 * w := by
    rw [htv] at hA; linear_combination hA
  have ht : (t : ZMod p) = -10 * w := by linear_combination htv - hv
  rw [ht, hv] at hcurve
  have hw : (w : ZMod p) = 0 := by
    have : (10 : ZMod p) ^ 3 * (w : ZMod p) ^ 3 = 0 := by linear_combination hcurve
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h10))
  apply hprim
  refine ⟨(dvd_iff t).mpr ?_, (dvd_iff v).mpr ?_, (dvd_iff w).mpr hw⟩
  · rw [ht, hw]; ring
  · rw [hv, hw]; ring

/-- At a root where `L₁` vanishes mod `p` (reduction at a flex), the class is that of `κ`. -/
lemma nodal_degenerate (k : ℕ) (hk : p - 1 = 3 * k) {z : ZMod p} (hz : z ^ 2 + z + 1 = 0)
    (h3 : (3 : ZMod p) ≠ 0) (h10 : (10 : ZMod p) ≠ 0) (hB0 : (14440 : ZMod p) = 0)
    (hκ : (13440 : ZMod p) ≠ 0) (hκk : (13440 : ZMod p) ^ k = 1)
    {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod p) ≠ 0)
    (hA : ev z (L1 t v w) = 0) :
    ev z e ^ k = ev (z ^ 2) e ^ k := by
  have hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 30 * t * v * w = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hH
    push_cast at this; rw [hB0] at this; linear_combination this
  have hz2 := root_sq hz
  have hB : ev (z ^ 2) (L1 t v w) ≠ 0 := fun hB =>
    not_both_zero hz h3 h10 hprim hcurve hA hB
  have hEE := ev_norm hz e
  have hEz : ev z e ≠ 0 := fun h => he (by rw [← hEE, h, zero_mul])
  have hEz2 : ev (z ^ 2) e ≠ 0 := fun h => he (by rw [← hEE, h, mul_zero])
  have hAd := ev_dec hz hdec
  have hBd := ev_dec hz2 hdec
  have hs : (s : ZMod p) ≠ 0 := fun h => hB (by rw [hBd, h]; ring)
  have hG2 : ev (z ^ 2) γ ≠ 0 := fun h => hB (by rw [hBd, h]; ring)
  have hG : ev z γ = 0 := by
    have h0 : (s : ZMod p) * ev z e * ev z γ ^ 3 = 0 := by rw [← hAd, hA]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_ne_zero hs hEz)
    · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
  have hrel := norm_relation hH hdec
  have hNγ : (znorm γ : ZMod p) = 0 := by rw [← ev_norm hz γ, hG, zero_mul]
  have hw : (w : ZMod p) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hrel
    push_cast at this
    rw [hNγ] at this
    have h0 : (13440 : ZMod p) * (w : ZMod p) ^ 3 = 0 := by linear_combination -this
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp h0).resolve_left hκ)
  have hzne : z ≠ 0 := by
    intro h; rw [h] at hz; exact one_ne_zero (by linear_combination hz)
  have htz : (t : ZMod p) = z * v := by
    have hA' := hA
    rw [ev_L1, hw] at hA'
    have : z * ((t : ZMod p) - z * v) = 0 := by linear_combination hA' - (v : ZMod p) * hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hzne)
  have hv : (v : ZMod p) ≠ 0 := by
    intro h
    apply hprim
    refine ⟨(dvd_iff t).mpr (by rw [htz, h, mul_zero]), (dvd_iff v).mpr h, (dvd_iff w).mpr hw⟩
  have hz1 : z - 1 ≠ 0 := by
    intro h
    have : z = 1 := sub_eq_zero.mp h
    rw [this] at hz; exact h3 (by linear_combination hz)
  have hBv : ev (z ^ 2) (L1 t v w) = (1 - z) * v := by
    rw [ev_L1, hw, htz]; linear_combination ((v : ZMod p) * z) * hz
  have hNγ0 : znorm γ ≠ 0 := by
    intro h
    have hγ := znorm_eq_zero h
    apply hG2; rw [hγ]; simp [ev]
  obtain ⟨g, N₁, w₁, hg, hgcd, hN, hW⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left w hNγ0)
  have hg0 : ((g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hrel1 : (t - v - 10 * w) * (s ^ 2 * (znorm e * N₁ ^ 3)) = 13440 * w₁ ^ 3 := by
    have h1 : (t - v - 10 * w) * (s ^ 2 * (znorm e * (N₁ * g) ^ 3)) =
        13440 * (w₁ * g) ^ 3 := by
      rw [← hN, ← hW]; exact hrel
    have h2 : ((g : ℤ) ^ 3) * ((t - v - 10 * w) * (s ^ 2 * (znorm e * N₁ ^ 3))) =
        ((g : ℤ) ^ 3) * (13440 * w₁ ^ 3) := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hg0) h2
  have hcop : IsCoprime N₁ w₁ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hN1 : (N₁ : ZMod p) ≠ 0 := by
    intro h
    have hpN : (p : ℤ) ∣ N₁ := (dvd_iff N₁).mpr h
    have hpw : (p : ℤ) ∣ w₁ := by
      have h2 : (p : ℤ) ∣ 13440 * w₁ ^ 3 := by
        rw [← hrel1]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
          (dvd_pow hpN (by norm_num)) _) _) _
      rcases Int.Prime.dvd_mul' hp.out h2 with h3' | h3'
      · exact absurd ((dvd_iff _).mp h3') (by exact_mod_cast hκ)
      · exact Int.Prime.dvd_pow' hp.out h3'
    exact not_unit_of_prime' hp.out (hcop.isUnit_of_dvd' hpN hpw)
  have hL0 : (t : ZMod p) - v - 10 * w = (z - 1) * v := by rw [htz, hw]; ring
  have hrelp := congrArg (Int.cast : ℤ → ZMod p) hrel1
  push_cast at hrelp
  rw [hL0] at hrelp
  have hw1 : (w₁ : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hrelp
    have h0 : (z - 1) * (v : ZMod p) * ((s : ZMod p) ^ 2 * ((znorm e : ZMod p) * N₁ ^ 3)) = 0 := by
      linear_combination hrelp
    exact mul_ne_zero (mul_ne_zero hz1 hv)
      (mul_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero he (pow_ne_zero 3 hN1))) h0
  have hN13 : ((N₁ : ZMod p) ^ 3) ^ k = 1 := by rw [← pow_mul]; exact fermat hk hN1
  have hw13 : ((w₁ : ZMod p) ^ 3) ^ k = 1 := by rw [← pow_mul]; exact fermat hk hw1
  have hk1 : ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) * (znorm e : ZMod p) ^ k
      = 1 := by
    have h2 : ((z - 1) * (v : ZMod p) * ((s : ZMod p) ^ 2 * ((znorm e : ZMod p) * N₁ ^ 3))) ^ k
        = ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) * (znorm e : ZMod p) ^ k *
          ((N₁ : ZMod p) ^ 3) ^ k := by simp only [mul_pow, ← pow_mul]; ring
    calc ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) * (znorm e : ZMod p) ^ k
        = ((z - 1) * (v : ZMod p) * ((s : ZMod p) ^ 2 * ((znorm e : ZMod p) * N₁ ^ 3))) ^ k := by
          rw [h2, hN13, mul_one]
      _ = ((13440 : ZMod p) * (w₁ : ZMod p) ^ 3) ^ k := by rw [hrelp]
      _ = 1 := by rw [mul_pow, hκk, hw13, mul_one]
  have hk2 : ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) * ev (z ^ 2) e ^ (2 * k)
      = 1 := by
    have hB2 : (1 - z) * (v : ZMod p) = (s : ZMod p) * ev (z ^ 2) e * ev (z ^ 2) γ ^ 3 := by
      rw [← hBv, hBd]
    have hG6 : (ev (z ^ 2) γ ^ 3) ^ (2 * k) = 1 := by
      rw [← pow_mul, show 3 * (2 * k) = 2 * (3 * k) by ring, pow_mul', fermat hk hG2, one_pow]
    have hzv : ((z - 1) * (v : ZMod p)) ^ (3 * k) = 1 := fermat hk (mul_ne_zero hz1 hv)
    have e1 : (s : ZMod p) ^ (2 * k) * ev (z ^ 2) e ^ (2 * k) =
        ((1 - z) * (v : ZMod p)) ^ (2 * k) := by
      rw [hB2, mul_pow, mul_pow, hG6, mul_one]
    have e2 : ((1 - z) * (v : ZMod p)) ^ (2 * k) = ((z - 1) * (v : ZMod p)) ^ (2 * k) := by
      rw [show (1 - z) * (v : ZMod p) = -((z - 1) * v) by ring, Even.neg_pow ⟨k, by ring⟩]
    calc ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) * ev (z ^ 2) e ^ (2 * k)
        = ((z - 1) * (v : ZMod p)) ^ k * ((s : ZMod p) ^ (2 * k) * ev (z ^ 2) e ^ (2 * k)) := by
          ring
      _ = ((z - 1) * (v : ZMod p)) ^ k * ((z - 1) * (v : ZMod p)) ^ (2 * k) := by rw [e1, e2]
      _ = ((z - 1) * (v : ZMod p)) ^ (3 * k) := by ring
      _ = 1 := hzv
  have hcan : ((z - 1) * (v : ZMod p)) ^ k * (s : ZMod p) ^ (2 * k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hz1 hv)) (pow_ne_zero _ hs)
  have hNe : (znorm e : ZMod p) ^ k = ev (z ^ 2) e ^ (2 * k) :=
    mul_left_cancel₀ hcan (by rw [hk1, hk2])
  have hprod : ev z e ^ k * ev (z ^ 2) e ^ k = (znorm e : ZMod p) ^ k := by rw [← mul_pow, hEE]
  apply mul_right_cancel₀ (pow_ne_zero k hEz2)
  rw [hprod, hNe, two_mul, pow_add]

/-- Local condition at a nodal split prime: `e(z)^k = e(z²)^k`. -/
theorem dual_local_nodal (k : ℕ) (hk : p - 1 = 3 * k) {z : ZMod p} (hz : z ^ 2 + z + 1 = 0)
    (h3 : (3 : ZMod p) ≠ 0) (h10 : (10 : ZMod p) ≠ 0) (hB0 : (14440 : ZMod p) = 0)
    (hκ : (13440 : ZMod p) ≠ 0) (hκk : (13440 : ZMod p) ^ k = 1)
    {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod p) ≠ 0) :
    ev z e ^ k = ev (z ^ 2) e ^ k := by
  have hz2 := root_sq hz
  by_cases hA : ev z (L1 t v w) = 0
  · exact nodal_degenerate k hk hz h3 h10 hB0 hκ hκk hprim hH hdec he hA
  by_cases hB : ev (z ^ 2) (L1 t v w) = 0
  · have := nodal_degenerate k hk hz2 h3 h10 hB0 hκ hκk hprim hH hdec he hB
    rw [sq_sq hz] at this
    exact this.symm
  have hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 30 * t * v * w = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hH
    push_cast at this; rw [hB0] at this; linear_combination this
  have hAd := ev_dec hz hdec
  have hBd := ev_dec hz2 hdec
  have hs : (s : ZMod p) ≠ 0 := fun h => hA (by rw [hAd, h]; ring)
  have hG : ev z γ ≠ 0 := fun h => hA (by rw [hAd, h]; ring)
  have hG2 : ev (z ^ 2) γ ≠ 0 := fun h => hB (by rw [hBd, h]; ring)
  have hzz : (z - z ^ 2) ^ 2 = -3 := by linear_combination (z ^ 2 - 3 * z + 3) * hz
  -- `A (t − z² v)³ = B (t − z v)³` on the nodal reduction
  have key : ev z (L1 t v w) * ((t : ZMod p) - z ^ 2 * v) ^ 3 =
      ev (z ^ 2) (L1 t v w) * ((t : ZMod p) - z * v) ^ 3 := by
    rw [ev_L1, ev_L1]
    set T : ZMod p := (t : ZMod p)
    set V : ZMod p := (v : ZMod p)
    set W : ZMod p := (w : ZMod p)
    linear_combination (T + V) * (2 * z + 1) * hcurve +
      (-T ^ 4 - T ^ 3 * V + 3 * T ^ 2 * V ^ 2 * z ^ 3 - 6 * T ^ 2 * V ^ 2 * z ^ 2 +
        3 * T ^ 2 * V ^ 2 * z + 30 * T ^ 2 * V * W - T * V ^ 3 * z ^ 5 + T * V ^ 3 * z ^ 4 +
        4 * T * V ^ 3 * z ^ 3 - 5 * T * V ^ 3 * z ^ 2 + T * V ^ 3 * z + T * V ^ 3 -
        30 * T * V ^ 2 * W * z ^ 2 + 30 * T * V ^ 2 * W * z + 30 * T * V ^ 2 * W -
        V ^ 4 * z ^ 5 + 2 * V ^ 4 * z ^ 3 - 2 * V ^ 4 * z ^ 2 + V ^ 4 * z + V ^ 4 +
        10 * V ^ 3 * W * z ^ 4 - 10 * V ^ 3 * W * z ^ 3) * hz
  -- `A^k = B^k`
  have hAB : ev z (L1 t v w) ^ k = ev (z ^ 2) (L1 t v w) ^ k := by
    by_cases h1 : (t : ZMod p) - z * v = 0
    · have h2 : (t : ZMod p) - z ^ 2 * v = 0 := by
        rw [h1] at key
        have h0 : ev z (L1 t v w) * ((t : ZMod p) - z ^ 2 * v) ^ 3 = 0 := by rw [key]; ring
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
          ((mul_eq_zero.mp h0).resolve_left hA)
      have hv : (v : ZMod p) = 0 := by
        have h0 : (z - z ^ 2) * (v : ZMod p) = 0 := by linear_combination h2 - h1
        rcases mul_eq_zero.mp h0 with h | h
        · rw [h] at hzz; exact absurd (by linear_combination hzz) h3
        · exact h
      have ht : (t : ZMod p) = 0 := by rw [hv] at h1; linear_combination h1
      rw [ev_L1, ev_L1, hv, ht]; ring
    by_cases h2 : (t : ZMod p) - z ^ 2 * v = 0
    · exfalso
      rw [h2] at key
      have h0 : ev (z ^ 2) (L1 t v w) * ((t : ZMod p) - z * v) ^ 3 = 0 := by rw [← key]; ring
      exact (mul_ne_zero hB (pow_ne_zero 3 h1)) h0
    · have h3k : (ev z (L1 t v w) * ((t : ZMod p) - z ^ 2 * v) ^ 3) ^ k =
          (ev (z ^ 2) (L1 t v w) * ((t : ZMod p) - z * v) ^ 3) ^ k := by rw [key]
      have e1 : (ev z (L1 t v w) * ((t : ZMod p) - z ^ 2 * v) ^ 3) ^ k =
          ev z (L1 t v w) ^ k * ((t : ZMod p) - z ^ 2 * v) ^ (3 * k) := by rw [mul_pow, ← pow_mul]
      have e2 : (ev (z ^ 2) (L1 t v w) * ((t : ZMod p) - z * v) ^ 3) ^ k =
          ev (z ^ 2) (L1 t v w) ^ k * ((t : ZMod p) - z * v) ^ (3 * k) := by rw [mul_pow, ← pow_mul]
      rw [e1, e2, fermat hk h1, fermat hk h2, mul_one, mul_one] at h3k
      exact h3k
  have e1 : ev z (L1 t v w) ^ k = (s : ZMod p) ^ k * ev z e ^ k * ev z γ ^ (3 * k) := by
    rw [hAd, mul_pow, mul_pow, ← pow_mul]
  have e2 : ev (z ^ 2) (L1 t v w) ^ k =
      (s : ZMod p) ^ k * ev (z ^ 2) e ^ k * ev (z ^ 2) γ ^ (3 * k) := by
    rw [hBd, mul_pow, mul_pow, ← pow_mul]
  rw [e1, e2, fermat hk hG, fermat hk hG2, mul_one, mul_one] at hAB
  exact mul_left_cancel₀ (pow_ne_zero k hs) hAB

end Local

/-! ## The inert prime 5 -/

/-- Multiplication in `𝔽₂₅ = 𝔽₅[ζ]`, on pairs. -/
def zmul5 (x y : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- `x ↦ x⁸`, the cubic character of `𝔽₂₅*`. -/
def pow8 (x : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  zmul5 (zmul5 (zmul5 x x) (zmul5 x x)) (zmul5 (zmul5 x x) (zmul5 x x))

/-- Reduction mod 5. -/
def red5 (x : ℤ × ℤ) : ZMod 5 × ZMod 5 := ((x.1 : ZMod 5), (x.2 : ZMod 5))

lemma red5_zmul (x y : ℤ × ℤ) : red5 (zmul x y) = zmul5 (red5 x) (red5 y) := by
  simp only [red5, zmul, zmul5]; push_cast; rfl

lemma red5_dec (s : ℤ) (e γ : ℤ × ℤ) :
    red5 (zsmul s (zmul e (zcube γ))) =
      zmul5 ((s : ZMod 5), 0) (zmul5 (red5 e) (zmul5 (red5 γ) (zmul5 (red5 γ) (red5 γ)))) := by
  simp only [zsmul, zcube, zmul, red5, zmul5, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- At `5 = n`: for a primitive point of `H₂`, every factorization `L₁ = s e γ³` has
`e⁸ = 1` in `𝔽₂₅`. -/
theorem dual_local_five {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ (((5 : ℕ) : ℤ) ∣ t ∧ ((5 : ℕ) : ℤ) ∣ v ∧ ((5 : ℕ) : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ))) :
    pow8 (red5 e) = (1, 0) := by
  have dvd5 : ∀ a : ℤ, (5 : ℤ) ∣ a ↔ (a : ZMod 5) = 0 := fun a => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).symm
    exact_mod_cast this
  have hcurve : (t : ZMod 5) ^ 3 = (v : ZMod 5) ^ 3 := by
    have := congrArg (Int.cast : ℤ → ZMod 5) hH
    push_cast at this
    rw [show (30 : ZMod 5) = 0 by decide, show (14440 : ZMod 5) = 0 by decide] at this
    linear_combination this
  have cube_inj : ∀ a b : ZMod 5, a ^ 3 = b ^ 3 → a = b := by decide
  have htv : (t : ZMod 5) = v := cube_inj _ _ hcurve
  -- `5 ∤ v`: otherwise `125 ∣ L₀ N(L₁) = κ w³` with `5 ∤ w`
  have hv : (v : ZMod 5) ≠ 0 := by
    intro hv0
    have hv5 : (5 : ℤ) ∣ v := (dvd5 v).mpr hv0
    have ht5 : (5 : ℤ) ∣ t := (dvd5 t).mpr (by rw [htv, hv0])
    have hw5 : ¬ (5 : ℤ) ∣ w := fun hw => hprim (by push_cast; exact ⟨ht5, hv5, hw⟩)
    obtain ⟨t', rfl⟩ := ht5
    obtain ⟨v', rfl⟩ := hv5
    have hrel := norm_L1 (5 * t') (5 * v') w
    simp only [znorm, L1] at hrel
    have h25 : (25 : ℤ) * ((t' - v' - 2 * w) *
        ((v' - 2 * w) ^ 2 - (v' - 2 * w) * (t' + v') + (t' + v') ^ 2)) = 2688 * w ^ 3 := by
      have h5 : (5 : ℤ) * (25 * ((t' - v' - 2 * w) *
          ((v' - 2 * w) ^ 2 - (v' - 2 * w) * (t' + v') + (t' + v') ^ 2))) =
          5 * (2688 * w ^ 3) := by
        linear_combination hrel + hH
      exact mul_left_cancel₀ (by norm_num) h5
    have hw0 : (w : ZMod 5) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod 5) h25
      push_cast at this
      have key : ∀ a b : ZMod 5, 25 * b = 2688 * a ^ 3 → a = 0 := by decide
      exact key _ _ this
    exact hw5 ((dvd5 w).mpr hw0)
  -- `L₁ ≡ v(1 + 2ζ) (mod 5)`
  have hL : red5 (L1 t v w) = ((v : ZMod 5), 2 * (v : ZMod 5)) := by
    simp only [red5, L1, Prod.mk.injEq]
    push_cast
    rw [htv, show (10 : ZMod 5) = 0 by decide]
    constructor <;> ring
  have key : ∀ (σ : ZMod 5) (ε g : ZMod 5 × ZMod 5),
      (zmul5 (σ, 0) (zmul5 ε (zmul5 g (zmul5 g g)))).2 =
        2 * (zmul5 (σ, 0) (zmul5 ε (zmul5 g (zmul5 g g)))).1 →
      (zmul5 (σ, 0) (zmul5 ε (zmul5 g (zmul5 g g)))).1 ≠ 0 → pow8 ε = (1, 0) := by
    decide +kernel
  rw [hdec, red5_dec] at hL
  exact key _ _ _ (by rw [hL]) (by rw [hL]; exact hv)

/-! ## The candidate classes -/

instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- `ζ^k ρ (√−3)^j` with `ρ = rep π a`, `π = 3 + 2ζ` of norm 7. -/
def eRep (k : Fin 3) (a : Fin 5) (j : Fin 2) : ℤ × ℤ :=
  zmul (zpowζ k) (zmul (rep (3, 2) a) (sqrt3pow j))

/-- The conditions at 19 and 5 leave only `k = 0`, `ρ = 1`. -/
theorem classify_dual : ∀ (k : Fin 3) (a : Fin 5) (j : Fin 2),
    (znorm (eRep k a j) : ZMod 19) ≠ 0 ∧
    (ev (7 : ZMod 19) (eRep k a j) ^ 6 = ev ((7 : ZMod 19) ^ 2) (eRep k a j) ^ 6 →
      pow8 (red5 (eRep k a j)) = (1, 0) → k = 0 ∧ a = 0) := by
  decide +kernel

/-- A factorization `L₁ = s e γ³` of a primitive point of `H₂` over a candidate has trivial class
part. -/
theorem dual_trivial {t v w s : ℤ} {γ : ℤ × ℤ} {k : Fin 3} {a : Fin 5} {j : Fin 2}
    (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (eRep k a j) (zcube γ))) :
    k = 0 ∧ a = 0 := by
  obtain ⟨n19, h⟩ := classify_dual k a j
  have l19 := dual_local_nodal (p := 19) 6 (by norm_num) (z := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by exact_mod_cast hprim 19 (by norm_num))
    hH hdec n19
  exact h l19 (dual_local_five (hprim 5 (by norm_num)) hH hdec)

/-- The unique-factorization input: `L₁` of a primitive point of `H₂` with `w ≠ 0` is `s e γ³`
for a candidate `e`. Proved as `SuppliedSecondDescentFactorization.dualClass`. -/
def DualClass : Prop :=
  ∀ t v w : ℤ, Primitive t v w → t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3 →
    w ≠ 0 → ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (a : Fin 5) (j : Fin 2),
      L1 t v w = zsmul s (zmul (eRep k a j) (zcube γ))

/-- The φ-descent: `L₁ = s (√−3)^j γ³`, i.e. the point lies in `φ(E₂(ℚ))`. -/
def DualDescent : Prop :=
  ∀ t v w : ℤ, Primitive t v w → t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3 →
    w ≠ 0 → ∃ (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2),
      L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))

lemma eRep_zero (j : Fin 2) : eRep 0 0 j = sqrt3pow j := by
  fin_cases j <;> decide

theorem dualDescent_of_dualClass (h : DualClass) : DualDescent := by
  intro t v w hprim hH hw
  obtain ⟨s, γ, k, a, j, hdec⟩ := h t v w hprim hH hw
  obtain ⟨rfl, rfl⟩ := dual_trivial hprim hH hdec
  exact ⟨s, γ, j, by rw [hdec, eRep_zero]⟩

end OMA.SemiMagicCubes.SuppliedSecondDescentDual

#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentDual.dual_local_nodal
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentDual.dual_local_five
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentDual.classify_dual
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentDual.dual_trivial
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescentDual.dualDescent_of_dualClass
