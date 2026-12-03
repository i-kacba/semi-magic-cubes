import Mathlib

/-!
# The φ-side (dual) arithmetic of the 64477/67 descent

`H : t³ − v³ − 402tvw = 2228303971544 w³` is the isogenous curve `E' = E/⟨(0,c)⟩`
([rectangle_quotient_rank.md](rectangle_quotient_rank.md)). The φ-descent class of a point of `H`
is the class of
`L₁ = ζt − ζ²v − 134w = (v − 134w) + (t + v)ζ` in `ℚ(ζ)*/(ℚ*·ℚ(ζ)*³)`.
Eisenstein integers `a + bζ` (`ζ² = −1 − ζ`) are pairs of integers. No ring of integers is used.

* `norm_L1`: `L₀ · N(L₁) = κ w³ + H(t,v,w)`, `L₀ = t − v − 134w`, `κ = 8·67·(64477² − 67²)`.
* `dual_local_nodal`: at a split prime `p ∤ 3κ` where `H` reduces to the nodal cubic
  `t³ − v³ − 402tvw` and `κ` is a cube (`p = 7, 61, 151`), every factorization `L₁ = s·e·γ³` with
  `p ∤ N(e)` has `e(z)^k = e(z²)^k`, `p = 3k + 1`, `z² + z + 1 ≡ 0`.
* `dual_local_67`: the same at `67` for `e` a unit at 67.
* `classify_dual`: among the 750 candidates `e = ζ^k ρ₁₉ ρ₆₇ ρ₂₀₁₇ (√−3)^j`, where each
  `ρ_p ∈ {1, π, π², π̄, π̄²}`, only `k = 0`, `ρ₁₉ = ρ₆₇ = ρ₂₀₁₇ = 1` passes 7, 61, 151 and 67.
  Five representatives are needed for an integral factorization: `π²` is not `s·π̄·γ³` with
  `s ∈ ℤ`, although the two have the same class modulo `ℚ*·ℚ(ζ)*³`.
* `dualDescent_of_dualClass`: the unique-factorization input `DualClass` gives `DualDescent`,
  `L₁ = s·(√−3)^j·γ³`. The factor `√−3` is necessary: on the rank-one control `E(1,20)` the point
  `3Q` with `Q = (20 : −40 : 3)` has `L₁ = −2·√−3·γ³` and no factorization `s·γ³` with `s ∈ ℤ`.
  `DualClass` is proved in `RectangleQuotientRankFactorization`.
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRankDual

lemma not_unit_of_prime' {p : ℕ} (hp : p.Prime) : ¬ IsUnit (p : ℤ) := by
  rw [Int.isUnit_iff]
  rintro (h | h)
  · exact hp.ne_one (by exact_mod_cast h)
  · omega

/-! ## Eisenstein integers as pairs -/

/-- `x · y` for `x = x₁ + x₂ζ`, `y = y₁ + y₂ζ`. -/
def zmul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def zcube (x : ℤ × ℤ) : ℤ × ℤ := zmul x (zmul x x)

def zsmul (s : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (s * x.1, s * x.2)

/-- The norm `x₁² − x₁x₂ + x₂²`. -/
def znorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Conjugation `ζ ↦ ζ²`. -/
def zconj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)

/-- The φ-descent element of `(t : v : w)`. -/
def L1 (t v w : ℤ) : ℤ × ℤ := (v - 134 * w, t + v)

/-- Evaluation `ζ ↦ z`. -/
def ev {R : Type*} [CommRing R] (z : R) (x : ℤ × ℤ) : R := (x.1 : R) + (x.2 : R) * z

lemma znorm_zmul (x y : ℤ × ℤ) : znorm (zmul x y) = znorm x * znorm y := by
  simp only [znorm, zmul]; ring

lemma znorm_zcube (x : ℤ × ℤ) : znorm (zcube x) = znorm x ^ 3 := by
  simp only [zcube, znorm_zmul]; ring

lemma znorm_zsmul (s : ℤ) (x : ℤ × ℤ) : znorm (zsmul s x) = s ^ 2 * znorm x := by
  simp only [znorm, zsmul]; ring

lemma znorm_eq_zero {x : ℤ × ℤ} (h : znorm x = 0) : x = (0, 0) := by
  simp only [znorm] at h
  have h2 : x.2 = 0 := by nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]
  have h1 : x.1 = 0 := by rw [h2] at h; nlinarith [sq_nonneg x.1]
  exact Prod.ext h1 h2

/-- `L₀ · N(L₁) = κ w³ + H(t, v, w)`. -/
theorem norm_L1 (t v w : ℤ) :
    (t - v - 134 * w) * znorm (L1 t v w) =
      2228301565440 * w ^ 3 + (t ^ 3 - v ^ 3 - 402 * t * v * w - 2228303971544 * w ^ 3) := by
  simp only [znorm, L1]; ring

/-- On `H`, a factorization `L₁ = s e γ³` gives `L₀ s² N(e) N(γ)³ = κ w³`. -/
theorem norm_relation {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ))) :
    (t - v - 134 * w) * (s ^ 2 * (znorm e * znorm γ ^ 3)) = 2228301565440 * w ^ 3 := by
  have h := norm_L1 t v w
  rw [hdec, znorm_zsmul, znorm_zmul, znorm_zcube] at h
  linear_combination h + hH

section Eval

variable {R : Type*} [CommRing R] {z : R}

lemma ev_zmul (hz : z ^ 2 + z + 1 = 0) (x y : ℤ × ℤ) : ev z (zmul x y) = ev z x * ev z y := by
  simp only [ev, zmul]; push_cast; linear_combination (-((x.2 : R) * y.2)) * hz

lemma ev_zcube (hz : z ^ 2 + z + 1 = 0) (x : ℤ × ℤ) : ev z (zcube x) = ev z x ^ 3 := by
  simp only [zcube, ev_zmul hz]; ring

lemma ev_zsmul (s : ℤ) (x : ℤ × ℤ) : ev z (zsmul s x) = (s : R) * ev z x := by
  simp only [ev, zsmul]; push_cast; ring

lemma ev_norm (hz : z ^ 2 + z + 1 = 0) (x : ℤ × ℤ) : ev z x * ev (z ^ 2) x = (znorm x : R) := by
  simp only [ev, znorm]; push_cast
  linear_combination ((x.1 : R) * x.2 + (x.2 : R) ^ 2 * (z - 1)) * hz

lemma root_sq (hz : z ^ 2 + z + 1 = 0) : (z ^ 2) ^ 2 + z ^ 2 + 1 = 0 := by
  linear_combination (z ^ 2 - z + 1) * hz

lemma sq_sq (hz : z ^ 2 + z + 1 = 0) : (z ^ 2) ^ 2 = z := by
  linear_combination (z * (z - 1)) * hz

lemma ev_L1 (t v w : ℤ) : ev z (L1 t v w) = ((v : R) - 134 * w) + ((t : R) + v) * z := by
  simp only [ev, L1]; push_cast; ring

/-- `ev` of a factorization `s e γ³`. -/
lemma ev_dec (hz : z ^ 2 + z + 1 = 0) {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ))) :
    ev z (L1 t v w) = (s : R) * ev z e * ev z γ ^ 3 := by
  rw [hdec, ev_zsmul, ev_zmul hz, ev_zcube hz]; ring

end Eval

/-! ## Local conditions -/

section Local

variable {p : ℕ} [hp : Fact p.Prime]

lemma dvd_iff (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

lemma fermat {a : ZMod p} {k : ℕ} (hk : p - 1 = 3 * k) (ha : a ≠ 0) : a ^ (3 * k) = 1 := by
  rw [← hk]; exact ZMod.pow_card_sub_one_eq_one ha

/-- The two evaluations of `L₁` vanish together only at a point divisible by `p`. -/
lemma not_both_zero {z : ZMod p} (hz : z ^ 2 + z + 1 = 0) (h3 : (3 : ZMod p) ≠ 0)
    (h134 : (134 : ZMod p) ≠ 0) {t v w : ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 402 * t * v * w = 0)
    (hA : ev z (L1 t v w) = 0) (hB : ev (z ^ 2) (L1 t v w) = 0) : False := by
  rw [ev_L1] at hA hB
  have hzz : (z - z ^ 2) ^ 2 = -3 := by linear_combination (z ^ 2 - 3 * z + 3) * hz
  have hz2 : z - z ^ 2 ≠ 0 := by
    intro h; rw [h] at hzz; exact h3 (by linear_combination hzz)
  have htv : (t : ZMod p) + v = 0 := by
    have : ((t : ZMod p) + v) * (z - z ^ 2) = 0 := by linear_combination hA - hB
    exact (mul_eq_zero.mp this).resolve_right hz2
  have hv : (v : ZMod p) = 134 * w := by
    rw [htv] at hA; linear_combination hA
  have ht : (t : ZMod p) = -134 * w := by linear_combination htv - hv
  rw [ht, hv] at hcurve
  have hw : (w : ZMod p) = 0 := by
    have : (134 : ZMod p) ^ 3 * (w : ZMod p) ^ 3 = 0 := by linear_combination hcurve
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 h134))
  apply hprim
  refine ⟨(dvd_iff t).mpr ?_, (dvd_iff v).mpr ?_, (dvd_iff w).mpr hw⟩
  · rw [ht, hw]; ring
  · rw [hv, hw]; ring

/-- At a root where `L₁` vanishes mod `p` (reduction at a flex), the class is that of `κ`. -/
lemma nodal_degenerate (k : ℕ) (hk : p - 1 = 3 * k) {z : ZMod p} (hz : z ^ 2 + z + 1 = 0)
    (h3 : (3 : ZMod p) ≠ 0) (h134 : (134 : ZMod p) ≠ 0) (hB0 : (2228303971544 : ZMod p) = 0)
    (hκ : (2228301565440 : ZMod p) ≠ 0) (hκk : (2228301565440 : ZMod p) ^ k = 1)
    {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod p) ≠ 0)
    (hA : ev z (L1 t v w) = 0) :
    ev z e ^ k = ev (z ^ 2) e ^ k := by
  have hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 402 * t * v * w = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hH
    push_cast at this; rw [hB0] at this; linear_combination this
  have hz2 := root_sq hz
  have hB : ev (z ^ 2) (L1 t v w) ≠ 0 := fun hB =>
    not_both_zero hz h3 h134 hprim hcurve hA hB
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
  -- the integer relation and `p ∣ w`
  have hrel := norm_relation hH hdec
  have hNγ : (znorm γ : ZMod p) = 0 := by rw [← ev_norm hz γ, hG, zero_mul]
  have hw : (w : ZMod p) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hrel
    push_cast at this
    rw [hNγ] at this
    have h0 : (2228301565440 : ZMod p) * (w : ZMod p) ^ 3 = 0 := by linear_combination -this
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp h0).resolve_left hκ)
  -- the reduction is `t ≡ z v`, `w ≡ 0`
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
  -- cancel the common part of `N(γ)` and `w`
  have hNγ0 : znorm γ ≠ 0 := by
    intro h
    have hγ := znorm_eq_zero h
    apply hG2; rw [hγ]; simp [ev]
  obtain ⟨g, N₁, w₁, hg, hgcd, hN, hW⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left w hNγ0)
  have hg0 : ((g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hrel1 : (t - v - 134 * w) * (s ^ 2 * (znorm e * N₁ ^ 3)) = 2228301565440 * w₁ ^ 3 := by
    have h1 : (t - v - 134 * w) * (s ^ 2 * (znorm e * (N₁ * g) ^ 3)) =
        2228301565440 * (w₁ * g) ^ 3 := by
      rw [← hN, ← hW]; exact hrel
    have h2 : ((g : ℤ) ^ 3) * ((t - v - 134 * w) * (s ^ 2 * (znorm e * N₁ ^ 3))) =
        ((g : ℤ) ^ 3) * (2228301565440 * w₁ ^ 3) := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hg0) h2
  have hcop : IsCoprime N₁ w₁ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hN1 : (N₁ : ZMod p) ≠ 0 := by
    intro h
    have hpN : (p : ℤ) ∣ N₁ := (dvd_iff N₁).mpr h
    have hpw : (p : ℤ) ∣ w₁ := by
      have h2 : (p : ℤ) ∣ 2228301565440 * w₁ ^ 3 := by
        rw [← hrel1]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
          (dvd_pow hpN (by norm_num)) _) _) _
      rcases Int.Prime.dvd_mul' hp.out h2 with h3' | h3'
      · exact absurd ((dvd_iff _).mp h3') (by exact_mod_cast hκ)
      · exact Int.Prime.dvd_pow' hp.out h3'
    exact not_unit_of_prime' hp.out (hcop.isUnit_of_dvd' hpN hpw)
  -- `k`-th powers in `ZMod p`
  have hL0 : (t : ZMod p) - v - 134 * w = (z - 1) * v := by rw [htz, hw]; ring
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
      _ = ((2228301565440 : ZMod p) * (w₁ : ZMod p) ^ 3) ^ k := by rw [hrelp]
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
    (h3 : (3 : ZMod p) ≠ 0) (h134 : (134 : ZMod p) ≠ 0) (hB0 : (2228303971544 : ZMod p) = 0)
    (hκ : (2228301565440 : ZMod p) ≠ 0) (hκk : (2228301565440 : ZMod p) ^ k = 1)
    {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((p : ℤ) ∣ t ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod p) ≠ 0) :
    ev z e ^ k = ev (z ^ 2) e ^ k := by
  have hz2 := root_sq hz
  by_cases hA : ev z (L1 t v w) = 0
  · exact nodal_degenerate k hk hz h3 h134 hB0 hκ hκk hprim hH hdec he hA
  by_cases hB : ev (z ^ 2) (L1 t v w) = 0
  · have := nodal_degenerate k hk hz2 h3 h134 hB0 hκ hκk hprim hH hdec he hB
    rw [sq_sq hz] at this
    exact this.symm
  have hcurve : (t : ZMod p) ^ 3 - (v : ZMod p) ^ 3 - 402 * t * v * w = 0 := by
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
        3 * T ^ 2 * V ^ 2 * z + 402 * T ^ 2 * V * W - T * V ^ 3 * z ^ 5 + T * V ^ 3 * z ^ 4 +
        4 * T * V ^ 3 * z ^ 3 - 5 * T * V ^ 3 * z ^ 2 + T * V ^ 3 * z + T * V ^ 3 -
        402 * T * V ^ 2 * W * z ^ 2 + 402 * T * V ^ 2 * W * z + 402 * T * V ^ 2 * W -
        V ^ 4 * z ^ 5 + 2 * V ^ 4 * z ^ 3 - 2 * V ^ 4 * z ^ 2 + V ^ 4 * z + V ^ 4 +
        134 * V ^ 3 * W * z ^ 4 - 134 * V ^ 3 * W * z ^ 3) * hz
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

/-! ## The prime 67 -/

instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩
instance fact_prime_151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩

lemma dvd67 (a : ℤ) : (67 : ℤ) ∣ a ↔ (a : ZMod 67) = 0 := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 67).symm
  exact_mod_cast this

/-- At 67, for a unit `e`, `L₁` does not vanish at a root `z ≠ 1`. -/
lemma ne_zero_67 {z : ZMod 67} (hz : z ^ 2 + z + 1 = 0) (hz1 : z ≠ 1)
    {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((67 : ℤ) ∣ t ∧ (67 : ℤ) ∣ v ∧ (67 : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod 67) ≠ 0) :
    ev z (L1 t v w) ≠ 0 := by
  have hp67 : Prime (67 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hκ' : ¬ (67 : ℤ) ^ 2 ∣ 2228301565440 := by decide
  have hκ67 : (67 : ℤ) ∣ 2228301565440 := by decide
  have e134 : (134 : ZMod 67) = 0 := by decide
  intro hA
  have hrel := norm_relation hH hdec
  have hAd := ev_dec hz hdec
  have hEE := ev_norm hz e
  have hEz : ev z e ≠ 0 := fun h => he (by rw [← hEE, h, zero_mul])
  have hAd0 : (s : ZMod 67) * ev z e * ev z γ ^ 3 = 0 := by rw [← hAd, hA]
  have hzne : z ≠ 0 := by
    intro h; rw [h] at hz; exact one_ne_zero (by linear_combination hz)
  have hAx : ((v : ZMod 67) - 0 * w) + ((t : ZMod 67) + v) * z = 0 := by
    have h := hA; rw [ev_L1, e134] at h; exact h
  have htz : (t : ZMod 67) = z * v := by
    have : z * ((t : ZMod 67) - z * v) = 0 := by linear_combination hAx - (v : ZMod 67) * hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hzne)
  by_cases hv : (v : ZMod 67) = 0
  · -- `67 ∣ t, v`, so `67 ∤ w`, while `67² ∣ L₀ s² N(e) N(γ)³ = κ w³`
    have ht : (t : ZMod 67) = 0 := by rw [htz, hv, mul_zero]
    have hw : ¬ (67 : ℤ) ∣ w := fun hw => hprim ⟨(dvd67 t).mpr ht, (dvd67 v).mpr hv, hw⟩
    have hcop : IsCoprime ((67 : ℤ) ^ 2) (w ^ 3) :=
      ((Prime.coprime_iff_not_dvd hp67).mpr hw).pow
    have h2 : (67 : ℤ) ^ 2 ∣ 2228301565440 * w ^ 3 := by
      rw [← hrel]
      rcases mul_eq_zero.mp hAd0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · have hs : (67 : ℤ) ∣ s := (dvd67 s).mpr h
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hs 2) _) _
        · exact absurd h hEz
      · have hG : ev z γ = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
        have hN : (67 : ℤ) ∣ znorm γ := (dvd67 _).mpr (by rw [← ev_norm hz γ, hG, zero_mul])
        have : (67 : ℤ) ^ 2 ∣ znorm γ ^ 3 :=
          dvd_trans (pow_dvd_pow_of_dvd hN 2) (pow_dvd_pow _ (by norm_num))
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left this _) _) _
    exact hκ' (hcop.dvd_of_dvd_mul_right h2)
  · -- `t ≡ z v` with `v` a unit: `L₀` is a unit at 67
    have hL0 : ((t - v - 134 * w : ℤ) : ZMod 67) ≠ 0 := by
      push_cast
      rw [htz, e134]
      have h' : z * (v : ZMod 67) - v - 0 * w = (z - 1) * v := by ring
      rw [h']
      exact mul_ne_zero (sub_ne_zero.mpr hz1) hv
    have hs : (s : ZMod 67) ≠ 0 := by
      intro hs0
      have hz2 := root_sq hz
      have hBd := ev_dec hz2 hdec
      have hB : ev (z ^ 2) (L1 t v w) = 0 := by rw [hBd, hs0]; ring
      rw [ev_L1, e134] at hB
      have hzz : (z - z ^ 2) ^ 2 = -3 := by linear_combination (z ^ 2 - 3 * z + 3) * hz
      have h3 : z - z ^ 2 ≠ 0 := by
        intro h
        rw [h] at hzz
        exact absurd (by linear_combination hzz) (by decide : (3 : ZMod 67) ≠ 0)
      have hprod : ((t : ZMod 67) + v) * (z - z ^ 2) = 0 := by linear_combination hAx - hB
      have htv := (mul_eq_zero.mp hprod).resolve_right h3
      exact hv (by linear_combination hAx - z * htv)
    have hG : ev z γ = 0 := by
      rcases mul_eq_zero.mp hAd0 with h | h
      · exact absurd h (mul_ne_zero hs hEz)
      · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
    have hNγ0 : znorm γ ≠ 0 := by
      intro h0
      have hγ := znorm_eq_zero h0
      have hL : L1 t v w = (0, 0) := by rw [hdec, hγ]; simp [zsmul, zmul, zcube]
      simp only [L1, Prod.mk.injEq] at hL
      apply hv
      have h1 := congrArg (Int.cast : ℤ → ZMod 67) hL.1
      push_cast at h1
      rw [e134] at h1
      linear_combination h1
    obtain ⟨g, N₁, w₁, hg, hgcd, hNe, hWe⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left w hNγ0)
    have hg0 : ((g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have hrel1 : (t - v - 134 * w) * (s ^ 2 * (znorm e * N₁ ^ 3)) =
        2228301565440 * w₁ ^ 3 := by
      have h1 : (t - v - 134 * w) * (s ^ 2 * (znorm e * (N₁ * g) ^ 3)) =
          2228301565440 * (w₁ * g) ^ 3 := by
        rw [← hNe, ← hWe]; exact hrel
      have h2 : ((g : ℤ) ^ 3) * ((t - v - 134 * w) * (s ^ 2 * (znorm e * N₁ ^ 3))) =
          ((g : ℤ) ^ 3) * (2228301565440 * w₁ ^ 3) := by linear_combination h1
      exact mul_left_cancel₀ (pow_ne_zero 3 hg0) h2
    have hcop : IsCoprime N₁ w₁ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    by_cases hN1 : (67 : ℤ) ∣ N₁
    · -- `67² ∣ κ w₁³` forces `67 ∣ w₁`
      have h3 : (67 : ℤ) ^ 2 ∣ 2228301565440 * w₁ ^ 3 := by
        rw [← hrel1]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
          (dvd_trans (pow_dvd_pow_of_dvd hN1 2) (pow_dvd_pow _ (by norm_num))) _) _) _
      have hw1 : (67 : ℤ) ∣ w₁ := by
        by_contra hw1
        have hc : IsCoprime ((67 : ℤ) ^ 2) (w₁ ^ 3) :=
          ((Prime.coprime_iff_not_dvd hp67).mpr hw1).pow
        exact hκ' (hc.dvd_of_dvd_mul_right h3)
      exact hp67.not_isUnit (hcop.isUnit_of_dvd' hN1 hw1)
    · -- `67` divides the right side but not the left side
      have hdiv : (67 : ℤ) ∣ (t - v - 134 * w) * (s ^ 2 * (znorm e * N₁ ^ 3)) := by
        rw [hrel1]; exact Dvd.dvd.mul_right hκ67 _
      rcases hp67.dvd_or_dvd hdiv with h | h
      · exact hL0 ((dvd67 _).mp h)
      rcases hp67.dvd_or_dvd h with h | h
      · exact hs ((dvd67 _).mp (hp67.dvd_of_dvd_pow h))
      rcases hp67.dvd_or_dvd h with h | h
      · exact he ((dvd67 _).mp h)
      · exact hN1 (hp67.dvd_of_dvd_pow h)

/-- Local condition at 67 for a unit `e`: `e(29)^22 = e(29²)^22`. -/
theorem dual_local_67 {t v w s : ℤ} {e γ : ℤ × ℤ}
    (hprim : ¬ ((67 : ℤ) ∣ t ∧ (67 : ℤ) ∣ v ∧ (67 : ℤ) ∣ w))
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul e (zcube γ)))
    (he : (znorm e : ZMod 67) ≠ 0) :
    ev (29 : ZMod 67) e ^ 22 = ev ((29 : ZMod 67) ^ 2) e ^ 22 := by
  have hz : (29 : ZMod 67) ^ 2 + 29 + 1 = 0 := by decide
  have hz2 := root_sq hz
  have hA := ne_zero_67 hz (by decide) hprim hH hdec he
  have hB := ne_zero_67 hz2 (by decide) hprim hH hdec he
  have hcurve : (t : ZMod 67) ^ 3 - (v : ZMod 67) ^ 3 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 67) hH
    push_cast at this
    rw [show (402 : ZMod 67) = 0 by decide, show (2228303971544 : ZMod 67) = 0 by decide] at this
    linear_combination this
  have e134 : (134 : ZMod 67) = 0 := by decide
  have hAe : ev (29 : ZMod 67) (L1 t v w) = 29 * ((t : ZMod 67) - 29 * v) := by
    rw [ev_L1, e134]; linear_combination (v : ZMod 67) * hz
  have hBe : ev ((29 : ZMod 67) ^ 2) (L1 t v w) = 29 ^ 2 * ((t : ZMod 67) - 29 ^ 2 * v) := by
    rw [ev_L1, e134]; linear_combination ((v : ZMod 67) * (29 ^ 2 - 29 + 1)) * hz
  have h1 : (t : ZMod 67) - 29 * v ≠ 0 := fun h => hA (by rw [hAe, h, mul_zero])
  have h2 : (t : ZMod 67) - 29 ^ 2 * v ≠ 0 := fun h => hB (by rw [hBe, h, mul_zero])
  have htv : (t : ZMod 67) = v := by
    have hfac : ((t : ZMod 67) - v) * (((t : ZMod 67) - 29 * v) * ((t : ZMod 67) - 29 ^ 2 * v))
        = 0 := by
      linear_combination hcurve +
        (((t : ZMod 67) - v) * (-(t : ZMod 67) * v + (29 - 1) * (v : ZMod 67) ^ 2)) * hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero h1 h2))
  have hABn : ev (29 : ZMod 67) (L1 t v w) = -ev ((29 : ZMod 67) ^ 2) (L1 t v w) := by
    rw [hAe, hBe, htv]; linear_combination (-(v : ZMod 67) * 29 * 28) * hz
  have hAd := ev_dec hz hdec
  have hBd := ev_dec hz2 hdec
  have hs : (s : ZMod 67) ≠ 0 := fun h => hA (by rw [hAd, h]; ring)
  have hG : ev (29 : ZMod 67) γ ≠ 0 := fun h => hA (by rw [hAd, h]; ring)
  have hG2 : ev ((29 : ZMod 67) ^ 2) γ ≠ 0 := fun h => hB (by rw [hBd, h]; ring)
  have hAB : ev (29 : ZMod 67) (L1 t v w) ^ 22 = ev ((29 : ZMod 67) ^ 2) (L1 t v w) ^ 22 := by
    rw [hABn, Even.neg_pow ⟨11, by norm_num⟩]
  have e1 : ev (29 : ZMod 67) (L1 t v w) ^ 22 =
      (s : ZMod 67) ^ 22 * ev (29 : ZMod 67) e ^ 22 * ev (29 : ZMod 67) γ ^ (67 - 1) := by
    rw [hAd, mul_pow, mul_pow, ← pow_mul]
  have e2 : ev ((29 : ZMod 67) ^ 2) (L1 t v w) ^ 22 =
      (s : ZMod 67) ^ 22 * ev ((29 : ZMod 67) ^ 2) e ^ 22 *
        ev ((29 : ZMod 67) ^ 2) γ ^ (67 - 1) := by
    rw [hBd, mul_pow, mul_pow, ← pow_mul]
  rw [e1, e2, ZMod.pow_card_sub_one_eq_one hG, ZMod.pow_card_sub_one_eq_one hG2, mul_one,
    mul_one] at hAB
  exact mul_left_cancel₀ (pow_ne_zero 22 hs) hAB

/-! ## The candidate classes -/

/-- `ζ^k`. -/
def zpowζ : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, -1)]

/-- Representatives `1, π, π², π̄, π̄²` of `π^a π̄^b` modulo rational integers and cubes. Their
classes modulo `ℚ*·ℚ(ζ)*³` are `0, 1, 2, 2, 1`. -/
def rep (π : ℤ × ℤ) : Fin 5 → ℤ × ℤ :=
  ![(1, 0), π, zmul π π, zconj π, zmul (zconj π) (zconj π)]

/-- `(√−3)^j`, `√−3 = 1 + 2ζ`. -/
def sqrt3pow (j : Fin 2) : ℤ × ℤ := (1, 2 * (j : ℕ))

/-- `ζ^k ρ₁₉ ρ₆₇ ρ₂₀₁₇ (√−3)^j` with `ρ_p = rep π_p`, `π₁₉ = 5 + 3ζ`, `π₆₇ = 9 + 7ζ`,
`π₂₀₁₇ = 48 + 41ζ`. -/
def eRep (k : Fin 3) (a c d : Fin 5) (j : Fin 2) : ℤ × ℤ :=
  zmul (zpowζ k) (zmul (rep (5, 3) a) (zmul (rep (9, 7) c) (zmul (rep (48, 41) d) (sqrt3pow j))))

/-- The conditions at 7, 61 and 151 leave `ζ^k (π₁₉ π₂₀₁₇)^k`-type classes, all units at 67;
the condition at 67 then leaves only `k = a = c = d = 0`. -/
theorem classify_dual : ∀ (k : Fin 3) (a c d : Fin 5) (j : Fin 2),
    (znorm (eRep k a c d j) : ZMod 7) ≠ 0 ∧ (znorm (eRep k a c d j) : ZMod 61) ≠ 0 ∧
    (znorm (eRep k a c d j) : ZMod 151) ≠ 0 ∧
    (ev (2 : ZMod 7) (eRep k a c d j) ^ 2 = ev ((2 : ZMod 7) ^ 2) (eRep k a c d j) ^ 2 →
      ev (13 : ZMod 61) (eRep k a c d j) ^ 20 = ev ((13 : ZMod 61) ^ 2) (eRep k a c d j) ^ 20 →
      ev (32 : ZMod 151) (eRep k a c d j) ^ 50 =
        ev ((32 : ZMod 151) ^ 2) (eRep k a c d j) ^ 50 →
      (znorm (eRep k a c d j) : ZMod 67) ≠ 0 ∧
      (ev (29 : ZMod 67) (eRep k a c d j) ^ 22 = ev ((29 : ZMod 67) ^ 2) (eRep k a c d j) ^ 22 →
        k = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0)) := by
  decide +kernel

/-- Primitive points of `H`. -/
def Primitive (t v w : ℤ) : Prop := ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ t ∧ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ w)

/-- A factorization `L₁ = s e γ³` of a primitive point of `H` over a candidate class `e` has
trivial class part. -/
theorem dual_trivial {t v w s : ℤ} {γ : ℤ × ℤ} {k : Fin 3} {a c d : Fin 5} {j : Fin 2}
    (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (eRep k a c d j) (zcube γ))) :
    k = 0 ∧ a = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨n7, n61, n151, h⟩ := classify_dual k a c d j
  have l7 := dual_local_nodal (p := 7) 2 (by norm_num) (z := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by exact_mod_cast hprim 7 (by norm_num)) hH hdec n7
  have l61 := dual_local_nodal (p := 61) 20 (by norm_num) (z := 13) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by exact_mod_cast hprim 61 (by norm_num))
    hH hdec n61
  have l151 := dual_local_nodal (p := 151) 50 (by norm_num) (z := 32) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by exact_mod_cast hprim 151 (by norm_num))
    hH hdec n151
  obtain ⟨n67, h67⟩ := h l7 l61 l151
  exact h67 (dual_local_67 (by exact_mod_cast hprim 67 (by norm_num)) hH hdec n67)

/-- The unique-factorization input: `L₁` of a primitive point of `H` with `w ≠ 0` is `s e γ³`
for a candidate `e`. It needs only `ℤ[ζ]` arithmetic: unique factorization, the units `±ζ^k`,
and that a prime dividing two of `L₀, L₁, L̄₁` divides `3κ`. Proved as
`RectangleQuotientRankFactorization.dualClass`. -/
def DualClass : Prop :=
  ∀ t v w : ℤ, Primitive t v w → t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3 →
    w ≠ 0 → ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (a c d : Fin 5) (j : Fin 2),
      L1 t v w = zsmul s (zmul (eRep k a c d j) (zcube γ))

/-- The φ-descent: `L₁ = s (√−3)^j γ³`, i.e. the point lies in `φ(E(ℚ))`. -/
def DualDescent : Prop :=
  ∀ t v w : ℤ, Primitive t v w → t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3 →
    w ≠ 0 → ∃ (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2),
      L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))

lemma eRep_zero (j : Fin 2) : eRep 0 0 0 0 j = sqrt3pow j := by
  fin_cases j <;> decide

theorem dualDescent_of_dualClass (h : DualClass) : DualDescent := by
  intro t v w hprim hH hw
  obtain ⟨s, γ, k, a, c, d, j, hdec⟩ := h t v w hprim hH hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dual_trivial hprim hH hdec
  exact ⟨s, γ, j, by rw [hdec, eRep_zero]⟩

end OMA.SemiMagicCubes.RectangleQuotientRankDual

#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.norm_L1
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.dual_local_nodal
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.dual_local_67
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.classify_dual
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.dual_trivial
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankDual.dualDescent_of_dualClass
