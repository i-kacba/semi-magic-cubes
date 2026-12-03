import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic
import ThueSiegelGate

/-! The Siegel gate after independent primitive reduction of each column.

A column `x < y < z` with gaps `d = y³ - x³`, `h = z³ - y³` satisfies
`h x³ - (d + h) y³ + d z³ = 0`. Two difference forms have positive solutions:
the upper pair `(y, z)` with value `h x³`, and the lower pair `(x, y)` with value `d z³`.

* The lower pair is never in the gate, for any single column and any normalization.
* For the upper pair, write the column as `t (ξ, υ Y, υ Z)` and put `δ = (υ Y)³ - ξ³`,
  `H = Z³ - Y³`, `γ = gcd δ (υ³ H)`. Siegel's hypothesis is scale-free and reads
  `314928 H⁸ ξ²⁴ ≤ δ (δ + υ³ H) γ⁶`. It forces `198 ξ¹² < υ³ Y`.
* If such a column is the larger of two columns on common gaps, then `48 ξ⁵ < t`. -/
namespace OMA.SemiMagicCubes.PrimitiveColumnGate

open OMA.SemiMagicCubes.ThueSiegelGate

/-- The lower pair `(x, y)` is never in the gate. Here `u` is any common factor of
    `x` and `y`, so `u ≤ x` and `x + u ≤ y`, and `g ≤ d` is any common divisor of the
    gaps. The gate would read `314928 d⁸ z²⁴ ≤ (d + h) h g⁶ u²⁴`. -/
theorem lower_pair_gate_closed (x y z d h g u : ℕ) (hu : 0 < u) (hux : u ≤ x)
    (hus : x + u ≤ y) (hg : g ≤ d) (hh : 0 < h)
    (h1 : y ^ 3 = x ^ 3 + d) (h2 : z ^ 3 = y ^ 3 + h) :
    (d + h) * h * g ^ 6 * u ^ 24 < 314928 * d ^ 8 * z ^ 24 := by
  have hy : (x + u) ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hus 3
  have e1 : (x + u) ^ 3 = x ^ 3 + 3 * (x ^ 2 * u) + 3 * (x * u ^ 2) + u ^ 3 := by ring
  rw [e1] at hy
  have hx2 : u ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hux 2
  have hx2u : u ^ 2 * u ≤ x ^ 2 * u := Nat.mul_le_mul_right u hx2
  have e2 : u ^ 2 * u = u ^ 3 := by ring
  rw [e2] at hx2u
  have hd3 : 3 * u ^ 3 ≤ d := by
    linarith [Nat.zero_le (x * u ^ 2), Nat.zero_le (u ^ 3)]
  have hd2 : 9 * u ^ 6 ≤ d ^ 2 := by
    have hsq := Nat.pow_le_pow_left hd3 2
    have e : (3 * u ^ 3) ^ 2 = 9 * u ^ 6 := by ring
    rw [e] at hsq
    exact hsq
  have hyz : y < z := by
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.pow_le_pow_left hcon 3
    linarith
  have hzu : u ≤ z := by omega
  have hz18 : u ^ 18 ≤ z ^ 18 := Nat.pow_le_pow_left hzu 18
  have hdh : d + h ≤ z ^ 3 := by linarith [Nat.zero_le (x ^ 3)]
  have hh' : h ≤ z ^ 3 := by linarith [Nat.zero_le (y ^ 3)]
  have hg6 : g ^ 6 ≤ d ^ 6 := Nat.pow_le_pow_left hg 6
  have step1 : (d + h) * h * g ^ 6 * u ^ 24 ≤ z ^ 3 * z ^ 3 * d ^ 6 * u ^ 24 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdh hh') hg6) (le_refl _)
  have key : 9 * u ^ 6 * u ^ 18 ≤ d ^ 2 * z ^ 18 := Nat.mul_le_mul hd2 hz18
  have step2 : z ^ 6 * d ^ 6 * (9 * u ^ 6 * u ^ 18) ≤ z ^ 6 * d ^ 6 * (d ^ 2 * z ^ 18) :=
    Nat.mul_le_mul_left _ key
  have e3 : z ^ 6 * d ^ 6 * (9 * u ^ 6 * u ^ 18) = 9 * (z ^ 3 * z ^ 3 * d ^ 6 * u ^ 24) := by
    ring
  have e4 : z ^ 6 * d ^ 6 * (d ^ 2 * z ^ 18) = d ^ 8 * z ^ 24 := by ring
  rw [e3, e4] at step2
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have hdpos : 0 < d := by linarith
  have hzpos : 0 < z := by omega
  have hBpos : 0 < d ^ 8 * z ^ 24 := Nat.mul_pos (pow_pos hdpos 8) (pow_pos hzpos 24)
  linarith

/-- The upper-pair gate is scale-free: left side. -/
theorem gate_scale_left (t υ δ H γ : ℕ) :
    (t ^ 3 * δ) * (t ^ 3 * δ + t ^ 3 * (υ ^ 3 * H)) * (t ^ 3 * γ) ^ 6 * (t * υ) ^ 24
      = t ^ 48 * υ ^ 24 * (δ * (δ + υ ^ 3 * H) * γ ^ 6) := by
  ring

/-- The upper-pair gate is scale-free: right side. -/
theorem gate_scale_right (t ξ υ H : ℕ) :
    314928 * (t ^ 3 * (υ ^ 3 * H)) ^ 8 * (t * ξ) ^ 24
      = t ^ 48 * υ ^ 24 * (314928 * H ^ 8 * ξ ^ 24) := by
  ring

/-- Common-scale gate for the column `t (ξ, υ Y, υ Z)` with `g = t³ γ` and
    `u = t υ` is the primitive gate. -/
theorem gate_scale_iff (t ξ υ δ H γ : ℕ) (ht : 0 < t) (hυ : 0 < υ) :
    314928 * (t ^ 3 * (υ ^ 3 * H)) ^ 8 * (t * ξ) ^ 24
        ≤ (t ^ 3 * δ) * (t ^ 3 * δ + t ^ 3 * (υ ^ 3 * H)) * (t ^ 3 * γ) ^ 6 * (t * υ) ^ 24
      ↔ 314928 * H ^ 8 * ξ ^ 24 ≤ δ * (δ + υ ^ 3 * H) * γ ^ 6 := by
  rw [gate_scale_left, gate_scale_right]
  have hpos : 0 < t ^ 48 * υ ^ 24 := Nat.mul_pos (pow_pos ht 48) (pow_pos hυ 24)
  constructor
  · intro hle
    exact Nat.le_of_mul_le_mul_left hle hpos
  · intro hle
    exact Nat.mul_le_mul_left _ hle

/-- The gcd of the gaps of `t (ξ, υ Y, υ Z)` is `t³` times the primitive gcd. -/
theorem gcd_scale (t υ δ H : ℕ) :
    Nat.gcd (t ^ 3 * δ) (t ^ 3 * (υ ^ 3 * H)) = t ^ 3 * Nat.gcd δ (υ ^ 3 * H) :=
  Nat.gcd_mul_left _ _ _

/-- For `gcd ξ υ = 1` the primitive gcd divides `H`. -/
theorem primitive_gamma_dvd (ξ υ Y δ H : ℕ) (hcop : Nat.Coprime ξ υ)
    (hδ : (υ * Y) ^ 3 = ξ ^ 3 + δ) : Nat.gcd δ (υ ^ 3 * H) ∣ H := by
  have h1 : Nat.gcd δ (υ ^ 3 * H) ∣ δ := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd δ (υ ^ 3 * H) ∣ υ ^ 3 * H := Nat.gcd_dvd_right _ _
  have hc : Nat.Coprime (Nat.gcd δ (υ ^ 3 * H)) υ := by
    have a1 : Nat.gcd (Nat.gcd δ (υ ^ 3 * H)) υ ∣ δ := dvd_trans (Nat.gcd_dvd_left _ _) h1
    have a2 : Nat.gcd (Nat.gcd δ (υ ^ 3 * H)) υ ∣ υ := Nat.gcd_dvd_right _ _
    have a3 : Nat.gcd (Nat.gcd δ (υ ^ 3 * H)) υ ∣ (υ * Y) ^ 3 :=
      dvd_trans a2 (Dvd.intro (υ ^ 2 * Y ^ 3) (by ring))
    rw [hδ] at a3
    have a4 : Nat.gcd (Nat.gcd δ (υ ^ 3 * H)) υ ∣ ξ ^ 3 := by
      have hsub : ξ ^ 3 = ξ ^ 3 + δ - δ := (Nat.add_sub_cancel (ξ ^ 3) δ).symm
      rw [hsub]
      exact Nat.dvd_sub a3 a1
    have a5 : Nat.gcd (Nat.gcd δ (υ ^ 3 * H)) υ ∣ Nat.gcd (ξ ^ 3) υ := Nat.dvd_gcd a4 a2
    have hc3 : Nat.gcd (ξ ^ 3) υ = 1 := Nat.Coprime.pow_left 3 hcop
    rw [hc3] at a5
    exact Nat.eq_one_of_dvd_one a5
  exact (Nat.Coprime.pow_right 3 hc).dvd_of_dvd_mul_left h2

/-- Elementary size comparison used for the steepness bound. -/
theorem mid_cube_le (Y Z H : ℕ) (hY : 0 < Y) (hHpos : 0 < H) (hH : Z ^ 3 = Y ^ 3 + H) :
    Y * Z ^ 3 ≤ 8 * H ^ 2 := by
  rcases Nat.le_total Z (2 * Y) with hZ | hZ
  · have hz3 : Z ^ 3 ≤ (2 * Y) ^ 3 := Nat.pow_le_pow_left hZ 3
    have e : (2 * Y) ^ 3 = 8 * Y ^ 3 := by ring
    rw [e] at hz3
    have hYltZ : Y < Z := by
      by_contra hcon
      rw [not_lt] at hcon
      have := Nat.pow_le_pow_left hcon 3
      linarith
    have hZ1 : (Y + 1) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hYltZ 3
    have e1 : (Y + 1) ^ 3 = Y ^ 3 + 3 * Y ^ 2 + 3 * Y + 1 := by ring
    rw [e1] at hZ1
    have hHY : Y ^ 2 ≤ H := by linarith [Nat.zero_le (Y ^ 2)]
    have hH2 : (Y ^ 2) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hHY 2
    have e2 : (Y ^ 2) ^ 2 = Y ^ 4 := by ring
    rw [e2] at hH2
    have hm : Y * Z ^ 3 ≤ Y * (8 * Y ^ 3) := Nat.mul_le_mul_left _ hz3
    have e3 : Y * (8 * Y ^ 3) = 8 * Y ^ 4 := by ring
    rw [e3] at hm
    linarith
  · have hy3 : (2 * Y) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
    have e : (2 * Y) ^ 3 = 8 * Y ^ 3 := by ring
    rw [e] at hy3
    have h7 : 7 * Z ^ 3 ≤ 8 * H := by linarith
    have hsq : (7 * Z ^ 3) ^ 2 ≤ (8 * H) ^ 2 := Nat.pow_le_pow_left h7 2
    have e4 : (7 * Z ^ 3) ^ 2 = 49 * Z ^ 6 := by ring
    have e5 : (8 * H) ^ 2 = 64 * H ^ 2 := by ring
    rw [e4, e5] at hsq
    have hZpos : 0 < Z := by omega
    have hYZ : Y ≤ Z := by omega
    have hm : Y * Z ^ 3 ≤ Z * Z ^ 3 := Nat.mul_le_mul_right _ hYZ
    have e6 : Z * Z ^ 3 = Z ^ 4 := by ring
    rw [e6] at hm
    have hZ46 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZpos (by norm_num)
    linarith [Nat.zero_le (H ^ 2)]

/-- A column in the primitive upper-pair gate is steep: `198 ξ¹² < υ³ Y`. -/
theorem gate_forces_steep (ξ υ Y Z δ H γ : ℕ) (hξ : 0 < ξ) (hY : 0 < Y)
    (hδ : (υ * Y) ^ 3 = ξ ^ 3 + δ) (hH : Z ^ 3 = Y ^ 3 + H) (hHpos : 0 < H) (hγ : γ ≤ H)
    (hgate : 314928 * H ^ 8 * ξ ^ 24 ≤ δ * (δ + υ ^ 3 * H) * γ ^ 6) :
    198 * ξ ^ 12 < υ ^ 3 * Y := by
  have hγ6 : γ ^ 6 ≤ H ^ 6 := Nat.pow_le_pow_left hγ 6
  have h1 : 314928 * H ^ 8 * ξ ^ 24 ≤ δ * (δ + υ ^ 3 * H) * H ^ 6 :=
    le_trans hgate (Nat.mul_le_mul_left _ hγ6)
  have e1 : 314928 * H ^ 8 * ξ ^ 24 = H ^ 6 * (314928 * H ^ 2 * ξ ^ 24) := by ring
  have e2 : δ * (δ + υ ^ 3 * H) * H ^ 6 = H ^ 6 * (δ * (δ + υ ^ 3 * H)) := by ring
  rw [e1, e2] at h1
  have h2 : 314928 * H ^ 2 * ξ ^ 24 ≤ δ * (δ + υ ^ 3 * H) :=
    Nat.le_of_mul_le_mul_left h1 (pow_pos hHpos 6)
  have e' : (υ * Y) ^ 3 = υ ^ 3 * Y ^ 3 := by ring
  rw [e'] at hδ
  have hδle : δ ≤ υ ^ 3 * Y ^ 3 := by linarith [Nat.zero_le (ξ ^ 3)]
  have e'' : υ ^ 3 * Z ^ 3 = υ ^ 3 * Y ^ 3 + υ ^ 3 * H := by rw [hH]; ring
  have hsum : δ + υ ^ 3 * H ≤ υ ^ 3 * Z ^ 3 := by linarith [Nat.zero_le (ξ ^ 3)]
  have h3 : 314928 * H ^ 2 * ξ ^ 24 ≤ υ ^ 3 * Y ^ 3 * (υ ^ 3 * Z ^ 3) :=
    le_trans h2 (Nat.mul_le_mul hδle hsum)
  have hYZ := mid_cube_le Y Z H hY hHpos hH
  have e7 : υ ^ 3 * Y ^ 3 * (υ ^ 3 * Z ^ 3) = (υ ^ 3 * Y) ^ 2 * (Y * Z ^ 3) := by ring
  rw [e7] at h3
  have h4 : 314928 * H ^ 2 * ξ ^ 24 ≤ (υ ^ 3 * Y) ^ 2 * (8 * H ^ 2) :=
    le_trans h3 (Nat.mul_le_mul_left _ hYZ)
  have e8 : 314928 * H ^ 2 * ξ ^ 24 = H ^ 2 * (314928 * ξ ^ 24) := by ring
  have e9 : (υ ^ 3 * Y) ^ 2 * (8 * H ^ 2) = H ^ 2 * (8 * (υ ^ 3 * Y) ^ 2) := by ring
  rw [e8, e9] at h4
  have h5 : 314928 * ξ ^ 24 ≤ 8 * (υ ^ 3 * Y) ^ 2 :=
    Nat.le_of_mul_le_mul_left h4 (pow_pos hHpos 2)
  by_contra hcon
  rw [not_lt] at hcon
  have hsq := Nat.pow_le_pow_left hcon 2
  have e10 : (198 * ξ ^ 12) ^ 2 = 39204 * ξ ^ 24 := by ring
  rw [e10] at hsq
  have hpos : 0 < ξ ^ 24 := pow_pos hξ 24
  linarith

/-- A steep column that is the larger of two columns on a common gap has a large
    common factor: if it is `t (ξ, η, ·)` with `125 ξ¹² < η³`, then `48 ξ⁵ < t`. -/
theorem steep_larger_column_content (x y x' y' d t ξ η : ℕ) (hx : 0 < x) (hxx : x < x')
    (hξ : 0 < ξ) (h1 : y ^ 3 = x ^ 3 + d) (h1' : y' ^ 3 = x' ^ 3 + d)
    (hx' : x' = t * ξ) (hy' : y' = t * η) (hsteep : 125 * ξ ^ 12 < η ^ 3) :
    48 * ξ ^ 5 < t := by
  have hη : 5 * ξ ^ 4 < η := by
    by_contra hcon
    rw [not_lt] at hcon
    have hc3 := Nat.pow_le_pow_left hcon 3
    have e : (5 * ξ ^ 4) ^ 3 = 125 * ξ ^ 12 := by ring
    rw [e] at hc3
    linarith
  have hA := column_spacing x y x' y' d hxx h1 h1'
  have hyy : y' < x' + y := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 := Nat.pow_le_pow_left hcon 3
    have e : (x' + y) ^ 3 = x' ^ 3 + 3 * (x' ^ 2 * y) + 3 * (x' * y ^ 2) + y ^ 3 := by ring
    rw [e] at h3
    have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ hx
    linarith [Nat.zero_le (x' ^ 2 * y), Nat.zero_le (x' * y ^ 2)]
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0] at hx'
      simp at hx'
      omega
    · exact h0
  have hξ4 : ξ ≤ ξ ^ 4 := Nat.le_self_pow (by norm_num) ξ
  have hw : ξ + (4 * ξ ^ 4 + 1) ≤ η := by linarith
  have hmul : t * (ξ + (4 * ξ ^ 4 + 1)) ≤ t * η := Nat.mul_le_mul_left _ hw
  have e0 : t * (ξ + (4 * ξ ^ 4 + 1)) = t * ξ + t * (4 * ξ ^ 4 + 1) := by ring
  rw [e0] at hmul
  rw [hx', hy'] at hyy
  have htw : t * (4 * ξ ^ 4 + 1) < y := by linarith
  have hsq : (t * (4 * ξ ^ 4 + 1)) ^ 2 < y ^ 2 := Nat.pow_lt_pow_left htw (by norm_num)
  have hx'3 : x' ^ 3 = t ^ 3 * ξ ^ 3 := by rw [hx']; ring
  rw [hx'3] at hA
  have h5 : 3 * (t * (4 * ξ ^ 4 + 1)) ^ 2 < t ^ 3 * ξ ^ 3 := by linarith
  have e2 : 3 * (t * (4 * ξ ^ 4 + 1)) ^ 2 = t ^ 2 * (48 * ξ ^ 8 + 24 * ξ ^ 4 + 3) := by ring
  have e3 : t ^ 3 * ξ ^ 3 = t ^ 2 * (t * ξ ^ 3) := by ring
  rw [e2, e3] at h5
  have h6 : 48 * ξ ^ 8 + 24 * ξ ^ 4 + 3 < t * ξ ^ 3 := Nat.lt_of_mul_lt_mul_left h5
  have e4 : 48 * ξ ^ 5 * ξ ^ 3 = 48 * ξ ^ 8 := by ring
  have h7 : 48 * ξ ^ 5 * ξ ^ 3 < t * ξ ^ 3 := by
    rw [e4]
    linarith [Nat.zero_le (ξ ^ 4)]
  exact Nat.lt_of_mul_lt_mul_right h7

/-- The larger of two columns on common gaps is in the primitive upper-pair gate only
    if its common factor exceeds `48 ξ⁵`. The column is `t (ξ, υ Y, υ Z)` with
    `gcd ξ υ = 1`, and the gate is stated with the exact primitive gcd. -/
theorem gated_larger_column_content (x y x' y' d t ξ υ Y Z δ H : ℕ) (hx : 0 < x)
    (hxx : x < x') (hξ : 0 < ξ) (hY : 0 < Y) (hcop : Nat.Coprime ξ υ)
    (h1 : y ^ 3 = x ^ 3 + d) (h1' : y' ^ 3 = x' ^ 3 + d)
    (hx' : x' = t * ξ) (hy' : y' = t * (υ * Y))
    (hδ : (υ * Y) ^ 3 = ξ ^ 3 + δ) (hH : Z ^ 3 = Y ^ 3 + H) (hHpos : 0 < H)
    (hgate : 314928 * H ^ 8 * ξ ^ 24
      ≤ δ * (δ + υ ^ 3 * H) * (Nat.gcd δ (υ ^ 3 * H)) ^ 6) :
    48 * ξ ^ 5 < t := by
  have hγdvd := primitive_gamma_dvd ξ υ Y δ H hcop hδ
  have hγ : Nat.gcd δ (υ ^ 3 * H) ≤ H := Nat.le_of_dvd hHpos hγdvd
  have hsteep := gate_forces_steep ξ υ Y Z δ H _ hξ hY hδ hH hHpos hγ hgate
  have hY3 : Y ≤ Y ^ 3 := Nat.le_self_pow (by norm_num) Y
  have hm : υ ^ 3 * Y ≤ υ ^ 3 * Y ^ 3 := Nat.mul_le_mul_left _ hY3
  have e : (υ * Y) ^ 3 = υ ^ 3 * Y ^ 3 := by ring
  have hst : 125 * ξ ^ 12 < (υ * Y) ^ 3 := by
    rw [e]
    linarith [Nat.zero_le (ξ ^ 12)]
  exact steep_larger_column_content x y x' y' d t ξ (υ * Y) hx hxx hξ h1 h1' hx' hy' hst

/-- The single-column gate is nonempty: `(ξ, υ, Y, Z) = (1, 15, 1, 2)` has `δ = 3374`,
    `H = 7`, primitive gcd `7`, and satisfies the hypothesis. -/
theorem primitive_gate_example :
    (15 * 1 : ℕ) ^ 3 = 1 ^ 3 + 3374 ∧ (2 : ℕ) ^ 3 = 1 ^ 3 + 7
      ∧ Nat.gcd 3374 (15 ^ 3 * 7) = 7
      ∧ (314928 : ℕ) * 7 ^ 8 * 1 ^ 24 ≤ 3374 * (3374 + 15 ^ 3 * 7) * 7 ^ 6 := by
  refine ⟨by norm_num, by norm_num, by decide, by norm_num⟩

end OMA.SemiMagicCubes.PrimitiveColumnGate

#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.lower_pair_gate_closed
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.gate_scale_iff
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.gcd_scale
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.primitive_gamma_dvd
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.mid_cube_le
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.gate_forces_steep
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.steep_larger_column_content
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.gated_larger_column_content
#print axioms OMA.SemiMagicCubes.PrimitiveColumnGate.primitive_gate_example
