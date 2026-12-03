import SlopeQuarticUnitDigit
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! # The 36 survivor disks are sharp over `ℚ₁₉`

For the scale-133 row (`u = 65624`, `v = 1147`, gaps `H = 152551 = 133v`,
`K = 8727992 = 133u`) the file `SlopeQuarticUnitDigit` keeps, in the layer `v₁₉(W) = 1`, 36
of the 108 noncentral lifts modulo 361. Here every 19-adic slope `m/n` on one of these 36 disks
is shown to be locally soluble at 19, with explicit row roots in `ℤ₁₉`.

* `roots_identity`: over any commutative ring, if `Y² = radicand u v m n` then
  `a = Y − 3(um² − vn²)`, `b = Y + 3um² − 6vmn + 3vn²`, `c = Y − 3um² + 6umn − 3vn²` satisfy
  `b³ − a³ = 108·R` and `c³ − a³ = 108·u·D·E·(A + Y)`, with `(b − a)n = (c − a)m`.
* `disk_solution`: on a surviving residue the admissible ordinate lifts (Hensel for `X² − rad`)
  and `R/C` is the cube of a unit (Hensel for `X³ − R/C`).
* `affine_rows`, `infinity_rows`: integral row roots `X₀, X₁, X₂ ∈ ℤ₁₉` with
  `X₁³ − X₀³ = 152551`, `X₂³ − X₀³ = 8727992`, slope `m/n` and `X₂ ≠ X₀`.
* `affine_sharp`, `infinity_sharp`: the `HasRow` equations over `ℚ₁₉` (positivity ignored), with
  `n ≠ 0` and `d ≠ 0`.
-/

namespace OMA.SemiMagicCubes.SlopeQuarticUnitDigitLocal

open SlopeQuarticIntegral SlopeQuarticRamification SlopeQuarticUnitDigit

section Identity

variable {R : Type*} [CommRing R]

/-- The three row roots, multiplied by `6w`. -/
def root0 (u v m n Y : R) : R := Y - 3*(u*m^2 - v*n^2)
def root1 (u v m n Y : R) : R := Y + 3*u*m^2 - 6*v*m*n + 3*v*n^2
def root2 (u v m n Y : R) : R := Y - 3*u*m^2 + 6*u*m*n - 3*v*n^2

theorem roots_identity {u v m n Y : R} (ys : Y^2 = radicand u v m n) :
    root1 u v m n Y^3 - root0 u v m n Y^3 = 108 * representative u v m n Y ∧
    root2 u v m n Y^3 - root0 u v m n Y^3 =
      108 * u * (direction m n * pole u v m n * (traceTerm u v m n + Y)) := by
  unfold radicand at ys
  constructor
  · unfold root0 root1 representative direction pole traceTerm
    linear_combination (18 * m * (u*m - v*n)) * ys
  · unfold root0 root2 direction pole traceTerm
    linear_combination (18 * n * (u*m - v*n)) * ys

theorem roots_slope (u v m n Y : R) :
    (root1 u v m n Y - root0 u v m n Y) * n = (root2 u v m n Y - root0 u v m n Y) * m := by
  unfold root0 root1 root2; ring

theorem roots_gap (u v m n Y : R) :
    root2 u v m n Y - root0 u v m n Y = 6 * n * pole u v m n := by
  unfold root0 root2 pole; ring

theorem sextic_scale (u v m n l : R) :
    sextic u v (m * l) (n * l) = l^6 * sextic u v m n := by
  unfold sextic direction pole SlopeQuarticIntegral.norm; ring

theorem radicand_scale (u v m n l : R) :
    radicand u v (m * l) (n * l) = l^4 * radicand u v m n := by
  unfold radicand; ring

theorem rep_scale (u v m n l Y : R) :
    representative u v (m * l) (n * l) (l^2 * Y) = l^6 * representative u v m n Y := by
  unfold representative direction pole traceTerm; ring

/-- Conversely, a row with slope `m/n` over any field of characteristic zero gives the ordinate
`Y = 6wx + 3(um² − vn²)` and `w = nE/d` with `Y² = radicand` and `R = w³·C`. -/
theorem data_of_row {F : Type*} [Field F] [CharZero F] {m n x d : F} (hd : d ≠ 0) (hn : n ≠ 0)
    (hE : pole 65624 1147 m n ≠ 0)
    (h1 : (x + (m / n) * d)^3 = x^3 + 152551) (h2 : (x + d)^3 = x^3 + 8727992) :
    (6 * (n * pole 65624 1147 m n / d) * x + 3 * (65624 * m^2 - 1147 * n^2))^2 =
        radicand 65624 1147 m n ∧
      representative 65624 1147 m n
          (6 * (n * pole 65624 1147 m n / d) * x + 3 * (65624 * m^2 - 1147 * n^2)) =
        (n * pole 65624 1147 m n / d)^3 * 305102 := by
  set E := pole 65624 1147 m n with hE_def
  set w := n * E / d with hw
  have e1 : 6 * w * (m / n * d) = 6 * m * E := by rw [hw]; field_simp
  have e2 : 6 * w * d = 6 * n * E := by rw [hw]; field_simp
  have h1' : (6 * w * x + 6 * m * E)^3 - (6 * w * x)^3 = 216 * w^3 * 152551 := by
    rw [← e1]; linear_combination (216 * w^3) * h1
  have h2' : (6 * w * x + 6 * n * E)^3 - (6 * w * x)^3 = 216 * w^3 * 8727992 := by
    rw [← e2]; linear_combination (216 * w^3) * h2
  have key : 18 * E^2 * ((6 * w * x + 3 * (65624 * m^2 - 1147 * n^2))^2 -
      radicand 65624 1147 m n) = 0 := by
    rw [hE_def] at h1' h2' ⊢
    unfold radicand pole at *
    linear_combination 65624 * h1' - 1147 * h2'
  have hY := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hE)))
  refine ⟨hY, ?_⟩
  rw [hE_def] at h1'
  unfold representative direction pole traceTerm radicand at *
  linear_combination (1/108 : F) * h1' - (m * (65624 * m - 1147 * n) / 6) * hY

end Identity

section Padic

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Reduction modulo `361`. -/
noncomputable abbrev red : ℤ_[19] →+* ZMod 361 := PadicInt.toZModPow 2

theorem dvd361_iff (x : ℤ_[19]) : (361 : ℤ_[19]) ∣ x ↔ red x = 0 := by
  have h : RingHom.ker red = Ideal.span {(19 : ℤ_[19])^2} := by
    simpa using PadicInt.ker_toZModPow (p := 19) 2
  rw [← RingHom.mem_ker, h, Ideal.mem_span_singleton]
  norm_num

theorem dvd19_iff (x : ℤ_[19]) : (19 : ℤ_[19]) ∣ x ↔ 19 * red x = 0 := by
  have n19 : (19 : ℤ_[19]) ≠ 0 := by
    intro h
    have := congrArg red h
    rw [map_zero, map_ofNat] at this
    exact absurd this (by decide)
  rw [← mul_dvd_mul_iff_left n19, show (19 : ℤ_[19]) * 19 = 361 by norm_num, dvd361_iff,
    map_mul, map_ofNat]

theorem unit_iff (x : ℤ_[19]) : IsUnit x ↔ ¬ (19 : ℤ_[19]) ∣ x := by
  rw [PadicInt.isUnit_iff]
  have h := PadicInt.norm_lt_one_iff_dvd x
  simp only [Nat.cast_ofNat] at h
  rw [← h]
  constructor
  · intro e; rw [e]; exact lt_irrefl 1
  · intro e; exact le_antisymm (PadicInt.norm_le_one x) (not_lt.mp e)

/-- Hensel's lemma for `X^k − c` at a unit approximate root, `k` a unit. -/
theorem root_lift (k : ℕ) (hk : IsUnit (k : ℤ_[19])) {c a : ℤ_[19]} (ha : IsUnit a)
    (h : (19 : ℤ_[19]) ∣ a^k - c) : ∃ z : ℤ_[19], z^k = c ∧ (19 : ℤ_[19]) ∣ z - a := by
  let F : Polynomial ℤ_[19] := Polynomial.X ^ k - Polynomial.C c
  have hF : ∀ x : ℤ_[19], Polynomial.aeval x F = x^k - c := by intro x; simp [F]
  have hF' : ∀ x : ℤ_[19], Polynomial.aeval x (Polynomial.derivative F) = k * x^(k-1) := by
    intro x
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simp
  have hu : ‖Polynomial.aeval a (Polynomial.derivative F)‖ = 1 := by
    rw [hF']; exact PadicInt.isUnit_iff.mp (hk.mul (ha.pow _))
  have h1 := (PadicInt.norm_lt_one_iff_dvd (a^k - c)).mpr (by simpa using h)
  have hnorm : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
    rw [hu, one_pow, hF]; exact h1
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
  refine ⟨z, by rw [hF] at hz; exact sub_eq_zero.mp hz, ?_⟩
  rw [hu] at hza
  simpa using (PadicInt.norm_lt_one_iff_dvd (z - a)).mp hza

private theorem unit_digit_lift : ∀ t w : ZMod 19, t = 16058 * w^3 →
    19 * (16058 * ((w.val : ℕ) : ZMod 361)^3 - ((t.val : ℕ) : ZMod 361)) = 0 := by
  decide

private theorem unit_lift : ∀ w : ZMod 19, w ≠ 0 → 19 * ((w.val : ℕ) : ZMod 361) ≠ 0 := by
  decide

theorem map_radicand (m n : ℤ_[19]) :
    red (radicand 65624 1147 m n) = radicand 65624 1147 (red m) (red n) := by
  simp only [radicand, map_sub, map_mul, map_pow, map_ofNat]

theorem map_rep (m n Y : ℤ_[19]) :
    red (representative 65624 1147 m n Y) = representative 65624 1147 (red m) (red n) (red Y) := by
  simp only [representative, direction, pole, traceTerm, map_sub, map_mul, map_add, map_pow,
    map_ofNat]

theorem map_sextic (m n : ℤ_[19]) :
    red (sextic 65624 1147 m n) = sextic 65624 1147 (red m) (red n) := by
  simp only [sextic, direction, pole, SlopeQuarticIntegral.norm, map_sub, map_mul, map_add,
    map_pow, map_ofNat]

private theorem unit_nat (k : ℕ) (h : 19 * (k : ZMod 361) ≠ 0) : IsUnit (k : ℤ_[19]) := by
  rw [unit_iff, dvd19_iff, map_natCast]; exact h

/-- Local solubility at 19 in integral form: an integral ordinate and a unit `w` with
`R = w³·C`. -/
def LocalData (m n : ℤ_[19]) : Prop :=
  ∃ Y w : ℤ_[19], IsUnit w ∧ Y^2 = radicand 65624 1147 m n ∧
    representative 65624 1147 m n Y = w^3 * 305102

/-- On a residue that passes the test, with unit radicand, the ordinate lifts and `R/C` is the
cube of a 19-adic unit. -/
theorem disk_solution {m n : ℤ_[19]} (hc : cand (red m) (red n))
    (hr : 19 * radicand 65624 1147 (red m) (red n) ≠ 0) :
    sextic 65624 1147 m n ≠ 0 ∧ ∃ Y w : ℤ_[19], IsUnit w ∧ Y^2 = radicand 65624 1147 m n ∧
      representative 65624 1147 m n Y = w^3 * 305102 := by
  obtain ⟨⟨hW, -⟩, Yt, hY, t, t0, ⟨w0, hw0⟩, hrep⟩ := hc
  refine ⟨fun h => hW (by rw [← map_sextic, h, map_zero]), ?_⟩
  -- the ordinate
  set a : ℤ_[19] := ((Yt.val : ℕ) : ℤ_[19]) with ha_def
  have ra : red a = Yt := by rw [ha_def, map_natCast, ZMod.natCast_zmod_val]
  have aU : IsUnit a := by
    rw [unit_iff, dvd19_iff, ra]
    intro h
    apply hr
    rw [← hY]
    linear_combination Yt * h
  have hd : (19 : ℤ_[19]) ∣ a^2 - radicand 65624 1147 m n := by
    rw [dvd19_iff, map_sub, map_pow, ra, map_radicand, hY, sub_self, mul_zero]
  obtain ⟨z, hz, hza⟩ := root_lift 2 (unit_nat 2 (by decide)) aU hd
  have two : IsUnit (2 : ℤ_[19]) := by simpa using unit_nat 2 (by decide)
  have zU : IsUnit (z + a) := by
    rw [unit_iff]
    intro h
    have e : (z + a) - (z - a) = 2 * a := by ring
    have := dvd_sub h hza
    rw [e] at this
    exact (unit_iff _).mp (two.mul aU) this
  have hza361 : (361 : ℤ_[19]) ∣ z - a := by
    have : (361 : ℤ_[19]) ∣ (z - a) * (z + a) := by
      rw [dvd361_iff, show (z - a) * (z + a) = z^2 - a^2 by ring, map_sub, hz, map_pow,
        map_radicand, ra, hY, sub_self]
    exact zU.dvd_mul_right.mp this
  have rz : red z = Yt := by
    have := (dvd361_iff _).mp hza361
    rwa [map_sub, ra, sub_eq_zero] at this
  -- the unit digit of the representative
  set tt : ℤ_[19] := ((t.val : ℕ) : ℤ_[19]) with htt
  have rtt : red tt = ((t.val : ℕ) : ZMod 361) := by rw [htt, map_natCast]
  have d361 : (361 : ℤ_[19]) ∣ representative 65624 1147 m n z - 19 * tt := by
    rw [dvd361_iff, map_sub, map_mul, map_rep, rz, hrep, rtt, map_ofNat, sub_self]
  obtain ⟨s, hs⟩ := d361
  have hRR : representative 65624 1147 m n z = 19 * (tt + 19 * s) := by
    linear_combination hs
  -- the cube root
  have u16 : IsUnit (16058 : ℤ_[19]) := by simpa using unit_nat 16058 (by decide)
  set c : ℤ_[19] := ↑u16.unit⁻¹ * (tt + 19 * s) with hc_def
  have hcR : 16058 * c = tt + 19 * s := by
    rw [hc_def, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  set b0 : ℤ_[19] := ((w0.val : ℕ) : ℤ_[19]) with hb0
  have w00 : w0 ≠ 0 := by
    rintro rfl
    apply t0
    rw [hw0]
    ring
  have b0U : IsUnit b0 := by
    rw [unit_iff, dvd19_iff, hb0, map_natCast]
    exact unit_lift w0 w00
  have hcube : (19 : ℤ_[19]) ∣ b0^3 - c := by
    have h16 : (19 : ℤ_[19]) ∣ 16058 * (b0^3 - c) := by
      rw [mul_sub, hcR, dvd19_iff]
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, hb0, rtt, map_natCast]
      have key := unit_digit_lift t w0 hw0
      have h361 : (361 : ZMod 361) = 0 := by decide
      linear_combination key - red s * h361
    exact u16.dvd_mul_left.mp h16
  obtain ⟨w, hw, hwb⟩ := root_lift 3 (unit_nat 3 (by decide)) b0U hcube
  have wU : IsUnit w := by
    rw [unit_iff]
    intro h
    have := dvd_sub h hwb
    rw [show w - (w - b0) = b0 by ring] at this
    exact (unit_iff _).mp b0U this
  refine ⟨z, w, wU, hz, ?_⟩
  rw [hRR, ← hcR, ← hw]
  ring

/-- Integral row roots from an integral ordinate and a unit cube root. -/
theorem rows_of_solution {m n Y w : ℤ_[19]} (hW : sextic 65624 1147 m n ≠ 0) (wU : IsUnit w)
    (hY : Y^2 = radicand 65624 1147 m n)
    (hrep : representative 65624 1147 m n Y = w^3 * 305102) :
    ∃ X0 X1 X2 : ℤ_[19], X1^3 - X0^3 = 152551 ∧ X2^3 - X0^3 = 8727992 ∧
      (X1 - X0) * n = (X2 - X0) * m ∧ X2 - X0 ≠ 0 := by
  have six : IsUnit (6 : ℤ_[19]) := by simpa using unit_nat 6 (by decide)
  have u6w := six.mul wU
  set s : ℤ_[19] := ↑u6w.unit⁻¹ with hs_def
  have hs : s * (6 * w) = 1 := by rw [hs_def, IsUnit.val_inv_mul]
  obtain ⟨i1, i2⟩ := roots_identity hY
  have hP : direction m n * pole 65624 1147 m n * (traceTerm 65624 1147 m n + Y) = 266 * w^3 := by
    apply mul_left_cancel₀ (show (1147 : ℤ_[19]) ≠ 0 by
      intro h; have := congrArg red h; rw [map_zero, map_ofNat] at this; exact absurd this (by decide))
    have : representative 65624 1147 m n Y =
        1147 * (direction m n * pole 65624 1147 m n * (traceTerm 65624 1147 m n + Y)) := by
      unfold representative; ring
    rw [← this, hrep]
    ring
  have hW' := hW
  simp only [sextic, direction] at hW'
  obtain ⟨hDE, -⟩ := mul_ne_zero_iff.mp hW'
  obtain ⟨hD, hE⟩ := mul_ne_zero_iff.mp hDE
  obtain ⟨hmn, -⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨-, hn⟩ := mul_ne_zero_iff.mp hmn
  refine ⟨s * root0 65624 1147 m n Y, s * root1 65624 1147 m n Y, s * root2 65624 1147 m n Y,
    ?_, ?_, ?_, ?_⟩
  · linear_combination s^3 * i1 + 108 * s^3 * hrep +
      152551 * ((s * (6 * w))^2 + s * (6 * w) + 1) * hs
  · linear_combination s^3 * i2 + 108 * 65624 * s^3 * hP +
      8727992 * ((s * (6 * w))^2 + s * (6 * w) + 1) * hs
  · linear_combination s * roots_slope (65624 : ℤ_[19]) 1147 m n Y
  · rw [← mul_sub, roots_gap]
    have s0 : s ≠ 0 := (u6w.unit⁻¹).ne_zero
    exact mul_ne_zero s0 (mul_ne_zero (mul_ne_zero (by
      intro h; have := congrArg red h; rw [map_zero, map_ofNat] at this; exact absurd this (by decide))
      hn) hE)

private theorem rad_affine : ∀ i ∈ affineSurvivors,
    19 * radicand 65624 1147 ((i : ℕ) : ZMod 361) 1 ≠ 0 := by
  decide +kernel

private theorem rad_infinity : ∀ j ∈ infinitySurvivors,
    19 * radicand 65624 1147 1 ((19 * j : ℕ) : ZMod 361) ≠ 0 := by
  decide +kernel

/-- Every primitive 19-adic slope `(m : n)`, `n` a unit, on a surviving affine disk is
locally soluble in integral form. -/
theorem affine_data {m n : ℤ_[19]} (hn : IsUnit n) {i : ℕ} (hi : i ∈ affineSurvivors)
    (hm : red m = (i : ZMod 361) * red n) :
    sextic 65624 1147 m n ≠ 0 ∧ LocalData m n := by
  set ni : ℤ_[19] := ↑hn.unit⁻¹ with hni_def
  have hni : n * ni = 1 := by rw [hni_def, IsUnit.mul_val_inv]
  set m1 := m * ni with hm1_def
  have hm1 : red m1 = (i : ZMod 361) := by
    have e : red n * red ni = 1 := by rw [← map_mul, hni, map_one]
    rw [hm1_def, map_mul, hm]
    linear_combination (i : ZMod 361) * e
  have hi' := hi
  rw [← affine_table, List.mem_filter] at hi'
  have hc : cand (red m1) (red 1) := by rw [hm1, map_one]; exact of_decide_eq_true hi'.2
  have hr : 19 * radicand 65624 1147 (red m1) (red 1) ≠ 0 := by
    rw [hm1, map_one]; exact rad_affine i hi
  obtain ⟨W0, Y, w, wU, hY, hrep⟩ := disk_solution hc hr
  have hmm : m = m1 * n := by rw [hm1_def, mul_assoc, mul_comm ni, hni, mul_one]
  have hnn : n = 1 * n := (one_mul n).symm
  have e1 : sextic 65624 1147 m n = n^6 * sextic 65624 1147 m1 1 := by
    rw [← sextic_scale, one_mul, ← hmm]
  have e2 : radicand 65624 1147 m n = n^4 * radicand 65624 1147 m1 1 := by
    rw [← radicand_scale, one_mul, ← hmm]
  have e3 : representative 65624 1147 m n (n^2 * Y) = n^6 * representative 65624 1147 m1 1 Y := by
    rw [← rep_scale, one_mul, ← hmm]
  refine ⟨by rw [e1]; exact mul_ne_zero (pow_ne_zero _ hn.ne_zero) W0,
    n^2 * Y, n^2 * w, (hn.pow 2).mul wU, by rw [e2, ← hY]; ring, by rw [e3, hrep]; ring⟩

/-- Integral row roots on the surviving affine disks. -/
theorem affine_rows {m n : ℤ_[19]} (hn : IsUnit n) {i : ℕ} (hi : i ∈ affineSurvivors)
    (hm : red m = (i : ZMod 361) * red n) :
    ∃ X0 X1 X2 : ℤ_[19], X1^3 - X0^3 = 152551 ∧ X2^3 - X0^3 = 8727992 ∧
      (X1 - X0) * n = (X2 - X0) * m ∧ X2 - X0 ≠ 0 := by
  obtain ⟨W0, Y, w, wU, hY, hrep⟩ := affine_data hn hi hm
  exact rows_of_solution W0 wU hY hrep

/-- The chart at infinity: `m` a unit and `n ≡ 19j·m (mod 361)` on a surviving disk. -/
theorem infinity_data {m n : ℤ_[19]} (hm : IsUnit m) {j : ℕ} (hj : j ∈ infinitySurvivors)
    (hn : red n = ((19 * j : ℕ) : ZMod 361) * red m) :
    sextic 65624 1147 m n ≠ 0 ∧ LocalData m n := by
  set mi : ℤ_[19] := ↑hm.unit⁻¹ with hmi_def
  have hmi : m * mi = 1 := by rw [hmi_def, IsUnit.mul_val_inv]
  set n1 := n * mi with hn1_def
  have hn1 : red n1 = ((19 * j : ℕ) : ZMod 361) := by
    have e : red m * red mi = 1 := by rw [← map_mul, hmi, map_one]
    rw [hn1_def, map_mul, hn]
    linear_combination ((19 * j : ℕ) : ZMod 361) * e
  have hj' := hj
  rw [← infinity_table, List.mem_filter] at hj'
  have hc : cand (red 1) (red n1) := by rw [hn1, map_one]; exact of_decide_eq_true hj'.2
  have hr : 19 * radicand 65624 1147 (red 1) (red n1) ≠ 0 := by
    rw [hn1, map_one]; exact rad_infinity j hj
  obtain ⟨W0, Y, w, wU, hY, hrep⟩ := disk_solution hc hr
  have hnn : n = n1 * m := by rw [hn1_def, mul_assoc, mul_comm mi, hmi, mul_one]
  have hmm : m = 1 * m := (one_mul m).symm
  have e1 : sextic 65624 1147 m n = m^6 * sextic 65624 1147 1 n1 := by
    rw [← sextic_scale, one_mul, ← hnn]
  have e2 : radicand 65624 1147 m n = m^4 * radicand 65624 1147 1 n1 := by
    rw [← radicand_scale, one_mul, ← hnn]
  have e3 : representative 65624 1147 m n (m^2 * Y) = m^6 * representative 65624 1147 1 n1 Y := by
    rw [← rep_scale, one_mul, ← hnn]
  refine ⟨by rw [e1]; exact mul_ne_zero (pow_ne_zero _ hm.ne_zero) W0,
    m^2 * Y, m^2 * w, (hm.pow 2).mul wU, by rw [e2, ← hY]; ring, by rw [e3, hrep]; ring⟩

/-- Integral row roots on the surviving disks of the chart at infinity. -/
theorem infinity_rows {m n : ℤ_[19]} (hm : IsUnit m) {j : ℕ} (hj : j ∈ infinitySurvivors)
    (hn : red n = ((19 * j : ℕ) : ZMod 361) * red m) :
    ∃ X0 X1 X2 : ℤ_[19], X1^3 - X0^3 = 152551 ∧ X2^3 - X0^3 = 8727992 ∧
      (X1 - X0) * n = (X2 - X0) * m ∧ X2 - X0 ≠ 0 := by
  obtain ⟨W0, Y, w, wU, hY, hrep⟩ := infinity_data hm hj hn
  exact rows_of_solution W0 wU hY hrep

/-- The `HasRow` equations over `ℚ₁₉` (positivity ignored) from integral row roots. -/
theorem padic_row {m n : ℤ_[19]}
    (h : ∃ X0 X1 X2 : ℤ_[19], X1^3 - X0^3 = 152551 ∧ X2^3 - X0^3 = 8727992 ∧
      (X1 - X0) * n = (X2 - X0) * m ∧ X2 - X0 ≠ 0) (hn : n ≠ 0) :
    ∃ x d : ℚ_[19], d ≠ 0 ∧ (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551 ∧
      (x + d)^3 = x^3 + 8727992 := by
  obtain ⟨X0, X1, X2, h1, h2, hs, hd⟩ := h
  let ι := PadicInt.Coe.ringHom (p := 19)
  have nq : (n : ℚ_[19]) ≠ 0 := PadicInt.coe_ne_zero.mpr hn
  have dq : (X2 : ℚ_[19]) - X0 ≠ 0 := PadicInt.coe_ne_zero.mpr hd
  have h1q : ((X1 : ℚ_[19]))^3 - (X0 : ℚ_[19])^3 = 152551 := by
    have := congrArg ι h1
    simp only [map_sub, map_pow, map_ofNat] at this
    exact this
  have h2q : ((X2 : ℚ_[19]))^3 - (X0 : ℚ_[19])^3 = 8727992 := by
    have := congrArg ι h2
    simp only [map_sub, map_pow, map_ofNat] at this
    exact this
  have hsq : ((X1 : ℚ_[19]) - X0) * n = ((X2 : ℚ_[19]) - X0) * m := by
    have := congrArg ι hs
    simp only [map_sub, map_mul] at this
    exact this
  refine ⟨X0, X2 - X0, dq, ?_, ?_⟩
  · have e : ((m : ℚ_[19]) / n) * ((X2 : ℚ_[19]) - X0) = X1 - X0 := by
      field_simp
      linear_combination -hsq
    rw [e]
    linear_combination h1q
  · linear_combination h2q

/-- **Sharpness, affine charts.** Every 19-adic slope `m/n` with `n` a unit whose residue
`m·n⁻¹ mod 361` is one of the 30 affine survivors is locally soluble at 19. -/
theorem affine_sharp {m n : ℤ_[19]} (hn : IsUnit n) {i : ℕ} (hi : i ∈ affineSurvivors)
    (hm : red m = (i : ZMod 361) * red n) :
    ∃ x d : ℚ_[19], d ≠ 0 ∧ (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551 ∧
      (x + d)^3 = x^3 + 8727992 :=
  padic_row (affine_rows hn hi hm) hn.ne_zero

/-- **Sharpness, chart `n ≡ 0 (mod 19)`.** The denominator is automatically nonzero. -/
theorem infinity_sharp {m n : ℤ_[19]} (hm : IsUnit m) {j : ℕ} (hj : j ∈ infinitySurvivors)
    (hn : red n = ((19 * j : ℕ) : ZMod 361) * red m) :
    n ≠ 0 ∧ ∃ x d : ℚ_[19], d ≠ 0 ∧ (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551 ∧
      (x + d)^3 = x^3 + 8727992 := by
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    have hj' : j ∈ [2, 3, 5, 14, 16, 17] := hj
    have mU : red m * red ↑hm.unit⁻¹ = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have := congrArg (· * red ↑hm.unit⁻¹) hn
    simp only [zero_mul, mul_assoc, mU, mul_one] at this
    fin_cases hj' <;> exact absurd this (by decide)
  exact ⟨n0, padic_row (infinity_rows hm hj hn) n0⟩

/- ## The converse: the shallow locus is exactly the union of the 36 disks -/

theorem dvd19_iff_toZMod (x : ℤ_[19]) : (19 : ℤ_[19]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  simp

theorem pow_dvd_iff_val {x : ℤ_[19]} (hx : x ≠ 0) (k : ℕ) :
    (19 : ℤ_[19])^k ∣ x ↔ k ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]
  simp

private theorem val_zero {x : ℤ_[19]} (hx : x ≠ 0) (h : ¬ (19 : ℤ_[19]) ∣ x) : x.valuation = 0 := by
  have := (pow_dvd_iff_val hx 1).not.mp (by simpa using h)
  omega

private theorem val_one {x : ℤ_[19]} (hx : x ≠ 0) (h1 : (19 : ℤ_[19]) ∣ x)
    (h2 : ¬ (361 : ℤ_[19]) ∣ x) : x.valuation = 1 := by
  have a := (pow_dvd_iff_val hx 1).mp (by simpa using h1)
  have b := (pow_dvd_iff_val hx 2).not.mp (by norm_num; exact h2)
  omega

private theorem goodR_cube : ∀ r : ZMod 361, 19 * r ≠ 0 → goodR (r^3 * 305102) := by
  decide +kernel

/-- **Necessity over `ℤ₁₉`.** Any integral ordinate and nonzero `w ∈ ℤ₁₉` with `R = w³·C` at a
direction with `v₁₉(W) = 1` force `w` to be a unit and the residue to pass the test. -/
theorem necessity {m n Y w : ℤ_[19]} (hw : w ≠ 0)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y = w^3 * 305102)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    IsUnit w ∧ cand (red m) (red n) := by
  have hW : sextic 65624 1147 m n =
      direction m n * pole 65624 1147 m n * SlopeQuarticIntegral.norm m n := rfl
  have hR : representative 65624 1147 m n Y =
      1147 * direction m n * pole 65624 1147 m n * (traceTerm 65624 1147 m n + Y) := rfl
  have prod := norm_identity ys
  have W0 : sextic 65624 1147 m n ≠ 0 := fun h => h361 (h ▸ dvd_zero _)
  have W0' := W0
  rw [hW] at W0'
  obtain ⟨DE0, N0⟩ := mul_ne_zero_iff.mp W0'
  obtain ⟨D0, E0⟩ := mul_ne_zero_iff.mp DE0
  have c4 : (4 : ℤ_[19]) ≠ 0 := by simp
  have c1147 : (1147 : ℤ_[19]) ≠ 0 := by simp
  have cC : (305102 : ℤ_[19]) ≠ 0 := by simp
  have P0 : (traceTerm 65624 1147 m n + Y) * (traceTerm 65624 1147 m n - Y) ≠ 0 := by
    rw [prod]; exact mul_ne_zero (mul_ne_zero c4 (pow_ne_zero _ E0)) N0
  obtain ⟨Ap0, Am0⟩ := mul_ne_zero_iff.mp P0
  have R0 : representative 65624 1147 m n Y ≠ 0 := by
    rw [hR]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero c1147 D0) E0) Ap0
  -- disjointness of the two factors, through the residue field
  have prim : PadicInt.toZMod m ≠ 0 ∨ PadicInt.toZMod n ≠ 0 := by
    by_contra! h
    rw [← dvd19_iff_toZMod, ← dvd19_iff_toZMod] at h
    apply h361
    rw [hW, direction]
    have : (361 : ℤ_[19]) ∣ m * n := by
      have := mul_dvd_mul h.1 h.2
      norm_num at this
      exact this
    exact ((this.mul_right _).mul_right _).mul_right _
  have good : goodShape (PadicInt.toZMod (65624 : ℤ_[19])) (PadicInt.toZMod (1147 : ℤ_[19])) := by
    rw [map_ofNat, map_ofNat]
    unfold goodShape SlopeQuarticIntegral.norm
    decide
  have zys : (PadicInt.toZMod Y)^2 = radicand (PadicInt.toZMod (65624 : ℤ_[19]))
      (PadicInt.toZMod (1147 : ℤ_[19])) (PadicInt.toZMod m) (PadicInt.toZMod n) := by
    rw [← map_pow, ys]
    simp only [radicand, map_sub, map_mul, map_pow, map_ofNat]
  have split : ¬ (19 : ℤ_[19]) ∣ (traceTerm 65624 1147 m n + Y) ∨
      ¬ (19 : ℤ_[19]) ∣ (traceTerm 65624 1147 m n - Y) := by
    rw [dvd19_iff_toZMod, dvd19_iff_toZMod]
    simpa only [traceTerm, map_add, map_sub, map_mul, map_pow, map_ofNat] using
      factors_disjoint good prim zys
  -- valuations
  have vW := val_one W0 h19 h361
  rw [hW, PadicInt.valuation_mul DE0 N0, PadicInt.valuation_mul D0 E0] at vW
  have v1147 := val_zero c1147 (by rw [dvd19_iff, map_ofNat]; decide)
  have v4 := val_zero c4 (by rw [dvd19_iff, map_ofNat]; decide)
  have vC := val_one cC ⟨16058, by norm_num⟩ (by rw [dvd361_iff, map_ofNat]; decide)
  have vR : (representative 65624 1147 m n Y).valuation =
      (direction m n).valuation + (pole 65624 1147 m n).valuation +
        (traceTerm 65624 1147 m n + Y).valuation := by
    rw [hR, PadicInt.valuation_mul (mul_ne_zero (mul_ne_zero c1147 D0) E0) Ap0,
      PadicInt.valuation_mul (mul_ne_zero c1147 D0) E0, PadicInt.valuation_mul c1147 D0, v1147]
    ring
  have vP : (traceTerm 65624 1147 m n + Y).valuation + (traceTerm 65624 1147 m n - Y).valuation =
      2 * (pole 65624 1147 m n).valuation + (SlopeQuarticIntegral.norm m n).valuation := by
    have e := congrArg PadicInt.valuation prod
    rw [PadicInt.valuation_mul Ap0 Am0,
      PadicInt.valuation_mul (mul_ne_zero c4 (pow_ne_zero _ E0)) N0,
      PadicInt.valuation_mul c4 (pow_ne_zero _ E0), v4, PadicInt.valuation_pow] at e
    rw [e]; ring
  have vS : (traceTerm 65624 1147 m n + Y).valuation = 0 ∨
      (traceTerm 65624 1147 m n - Y).valuation = 0 :=
    split.imp (val_zero Ap0) (val_zero Am0)
  have vc : (representative 65624 1147 m n Y).valuation = 3 * w.valuation + 1 := by
    rw [hc, PadicInt.valuation_mul (pow_ne_zero _ hw) cC, PadicInt.valuation_pow, vC]
  have vw : w.valuation = 0 := by omega
  have wU : IsUnit w := by
    rw [unit_iff]
    intro h
    have := (pow_dvd_iff_val hw 1).mp (by simpa using h)
    omega
  refine ⟨wU, ⟨?_, ?_⟩, red Y, ?_, ?_⟩
  · rw [← map_sextic]
    exact fun h => h361 ((dvd361_iff _).mpr h)
  · rw [← map_sextic]; exact (dvd19_iff _).mp h19
  · rw [← map_pow, ys, map_radicand]
  · rw [← map_rep, hc, map_mul, map_pow, map_ofNat]
    exact goodR_cube (red w) ((dvd19_iff w).not.mp ((unit_iff w).mp wU))

private theorem scale_data {m n Y w l : ℤ_[19]} (hl : IsUnit l) (hw : w ≠ 0)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y = w^3 * 305102)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    cand (red (m * l)) (red (n * l)) := by
  refine (necessity (Y := l^2 * Y) (w := l^2 * w) (mul_ne_zero (pow_ne_zero _ hl.ne_zero) hw)
    ?_ ?_ ?_ ?_).2
  · rw [radicand_scale, ← ys]; ring
  · rw [rep_scale, hc]; ring
  · rw [sextic_scale]; exact h19.mul_left _
  · rw [sextic_scale]
    exact fun d => h361 ((hl.pow 6).dvd_mul_left.mp d)

private theorem infinity_residue : ∀ r : ZMod 361,
    19 * r = ((19 * (r.val % 19) : ℕ) : ZMod 361) := by
  decide +kernel

/-- **The shallow locus, affine charts.** For a primitive direction with `n` a unit and
`v₁₉(W) = 1`, local solubility in integral form holds iff the residue is one of the 30
affine survivors. -/
theorem affine_iff {m n : ℤ_[19]} (hn : IsUnit n)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    (∃ Y w : ℤ_[19], w ≠ 0 ∧ Y^2 = radicand 65624 1147 m n ∧
      representative 65624 1147 m n Y = w^3 * 305102) ↔
      ∃ i ∈ affineSurvivors, red m = (i : ZMod 361) * red n := by
  constructor
  · rintro ⟨Y, w, hw, ys, hc⟩
    set ni : ℤ_[19] := ↑hn.unit⁻¹ with hni_def
    have hni : n * ni = 1 := by rw [hni_def, IsUnit.mul_val_inv]
    have niU : IsUnit ni := (hn.unit⁻¹).isUnit
    have c := scale_data niU hw ys hc h19 h361
    rw [hni, map_one] at c
    have mem : (red (m * ni)).val ∈ affineSurvivors := by
      rw [← affine_table, List.mem_filter, List.mem_range]
      exact ⟨ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; exact decide_eq_true c⟩
    refine ⟨_, mem, ?_⟩
    rw [ZMod.natCast_zmod_val, map_mul, mul_assoc, ← map_mul, mul_comm ni, hni, map_one, mul_one]
  · rintro ⟨i, hi, hm⟩
    obtain ⟨-, Y, w, wU, hY, hrep⟩ := affine_data hn hi hm
    exact ⟨Y, w, wU.ne_zero, hY, hrep⟩

/-- **The shallow locus, chart `n ≡ 0 (mod 19)`.** -/
theorem infinity_iff {m n : ℤ_[19]} (hm : IsUnit m) (hn : (19 : ℤ_[19]) ∣ n)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    (∃ Y w : ℤ_[19], w ≠ 0 ∧ Y^2 = radicand 65624 1147 m n ∧
      representative 65624 1147 m n Y = w^3 * 305102) ↔
      ∃ j ∈ infinitySurvivors, red n = ((19 * j : ℕ) : ZMod 361) * red m := by
  constructor
  · rintro ⟨Y, w, hw, ys, hc⟩
    set mi : ℤ_[19] := ↑hm.unit⁻¹ with hmi_def
    have hmi : m * mi = 1 := by rw [hmi_def, IsUnit.mul_val_inv]
    have miU : IsUnit mi := (hm.unit⁻¹).isUnit
    have c := scale_data miU hw ys hc h19 h361
    rw [hmi, map_one] at c
    obtain ⟨k, hk⟩ := hn
    have e : red (n * mi) = ((19 * ((red (k * mi)).val % 19) : ℕ) : ZMod 361) := by
      rw [hk, mul_assoc, map_mul, map_ofNat, infinity_residue]
    rw [e] at c
    have mem : (red (k * mi)).val % 19 ∈ infinitySurvivors := by
      rw [← infinity_table, List.mem_filter, List.mem_range]
      exact ⟨Nat.mod_lt _ (by norm_num), decide_eq_true c⟩
    refine ⟨_, mem, ?_⟩
    rw [← e, map_mul, mul_assoc, ← map_mul, mul_comm mi, hmi, map_one, mul_one]
  · rintro ⟨j, hj, hn'⟩
    obtain ⟨-, Y, w, wU, hY, hrep⟩ := infinity_data hm hj hn'
    exact ⟨Y, w, wU.ne_zero, hY, hrep⟩

/-- A `ℚ₁₉` row at a direction with `W ≠ 0` gives integral data. -/
theorem row_data {m n : ℤ_[19]} (hW : sextic 65624 1147 m n ≠ 0) {x d : ℚ_[19]} (hd : d ≠ 0)
    (h1 : (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551) (h2 : (x + d)^3 = x^3 + 8727992) :
    ∃ Y w : ℤ_[19], w ≠ 0 ∧ Y^2 = radicand 65624 1147 m n ∧
      representative 65624 1147 m n Y = w^3 * 305102 := by
  let ι := PadicInt.Coe.ringHom (p := 19)
  have hW' := hW
  simp only [sextic, direction] at hW'
  obtain ⟨hDE, -⟩ := mul_ne_zero_iff.mp hW'
  obtain ⟨hD, hE⟩ := mul_ne_zero_iff.mp hDE
  obtain ⟨hmn, -⟩ := mul_ne_zero_iff.mp hD
  obtain ⟨-, hn⟩ := mul_ne_zero_iff.mp hmn
  have nq : ι n ≠ 0 := PadicInt.coe_ne_zero.mpr hn
  have mapE : ι (pole 65624 1147 m n) = pole 65624 1147 (ι m) (ι n) := by
    simp only [pole, map_sub, map_mul, map_ofNat]
  have Eq : pole 65624 1147 (ι m) (ι n) ≠ 0 := by
    rw [← mapE]; exact PadicInt.coe_ne_zero.mpr hE
  obtain ⟨hY, hR⟩ := data_of_row (m := ι m) (n := ι n) hd nq Eq h1 h2
  set Yq := 6 * (ι n * pole 65624 1147 (ι m) (ι n) / d) * x +
    3 * (65624 * ι m^2 - 1147 * ι n^2) with hYq
  set wq := ι n * pole 65624 1147 (ι m) (ι n) / d with hwq
  have mapRad : ι (radicand 65624 1147 m n) = radicand 65624 1147 (ι m) (ι n) := by
    simp only [radicand, map_sub, map_mul, map_pow, map_ofNat]
  have mapRep : ∀ Y : ℤ_[19], ι (representative 65624 1147 m n Y) =
      representative 65624 1147 (ι m) (ι n) (ι Y) := by
    intro Y
    simp only [representative, direction, pole, traceTerm, map_sub, map_mul, map_add, map_pow,
      map_ofNat]
  -- the ordinate is integral
  have Ynorm : ‖Yq‖ ≤ 1 := by
    have e : ‖Yq‖^2 = ‖ι (radicand 65624 1147 m n)‖ := by rw [← norm_pow, hY, mapRad]
    have le : ‖ι (radicand 65624 1147 m n)‖ ≤ 1 := PadicInt.norm_le_one _
    nlinarith [norm_nonneg Yq]
  set Y : ℤ_[19] := ⟨Yq, Ynorm⟩
  have hιY : ι Y = Yq := rfl
  -- the cube root is integral
  have w0 : wq ≠ 0 := div_ne_zero (mul_ne_zero nq Eq) hd
  have Rint : representative 65624 1147 (ι m) (ι n) Yq = ι (representative 65624 1147 m n Y) := by
    rw [mapRep, hιY]
  have C0 : (305102 : ℚ_[19]) ≠ 0 := by norm_num
  have vC : (305102 : ℚ_[19]).valuation = 1 := by
    have e : ((305102 : ℤ_[19]) : ℚ_[19]) = 305102 := by
      simpa using PadicInt.coe_natCast (p := 19) 305102
    rw [← e, PadicInt.valuation_coe, val_one (by simp) ⟨16058, by norm_num⟩
      (by rw [dvd361_iff, map_ofNat]; decide)]
    rfl
  have vR : 0 ≤ (wq^3 * 305102).valuation := by
    rw [← hR, Rint]
    exact PadicInt.valuation_coe_nonneg
  rw [Padic.valuation_mul (pow_ne_zero 3 w0) C0, Padic.valuation_pow, vC] at vR
  have wnn : 0 ≤ wq.valuation := by omega
  have wnorm : ‖wq‖ ≤ 1 := (Padic.norm_le_one_iff_val_nonneg wq).mpr wnn
  set w : ℤ_[19] := ⟨wq, wnorm⟩
  have hιw : ι w = wq := rfl
  refine ⟨Y, w, fun h => w0 (by rw [← hιw, h, map_zero]), ?_, ?_⟩
  · apply Subtype.ext
    change ι (Y^2) = ι (radicand 65624 1147 m n)
    rw [map_pow, hιY, mapRad, hY]
  · apply Subtype.ext
    change ι (representative 65624 1147 m n Y) = ι (w^3 * 305102)
    rw [← Rint, hR, map_mul, map_pow, hιw, map_ofNat]

/-- **The shallow locus at 19, affine charts.** For a primitive direction with `n` a unit and
`v₁₉(W) = 1`, the slope `m/n` has a row over `ℚ₁₉` (positivity ignored) iff its residue is one
of the 30 affine survivors. -/
theorem affine_row_iff {m n : ℤ_[19]} (hn : IsUnit n)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    (∃ x d : ℚ_[19], d ≠ 0 ∧ (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551 ∧
      (x + d)^3 = x^3 + 8727992) ↔ ∃ i ∈ affineSurvivors, red m = (i : ZMod 361) * red n := by
  constructor
  · rintro ⟨x, d, hd, h1, h2⟩
    exact (affine_iff hn h19 h361).mp (row_data (fun h => h361 (h ▸ dvd_zero _)) hd h1 h2)
  · rintro ⟨i, hi, hm⟩
    exact affine_sharp hn hi hm

/-- **The shallow locus at 19, chart `n ≡ 0 (mod 19)`.** -/
theorem infinity_row_iff {m n : ℤ_[19]} (hm : IsUnit m) (hn : (19 : ℤ_[19]) ∣ n)
    (h19 : (19 : ℤ_[19]) ∣ sextic 65624 1147 m n)
    (h361 : ¬ (361 : ℤ_[19]) ∣ sextic 65624 1147 m n) :
    (∃ x d : ℚ_[19], d ≠ 0 ∧ (x + ((m : ℚ_[19]) / n) * d)^3 = x^3 + 152551 ∧
      (x + d)^3 = x^3 + 8727992) ↔
      ∃ j ∈ infinitySurvivors, red n = ((19 * j : ℕ) : ZMod 361) * red m := by
  constructor
  · rintro ⟨x, d, hd, h1, h2⟩
    exact (infinity_iff hm hn h19 h361).mp (row_data (fun h => h361 (h ▸ dvd_zero _)) hd h1 h2)
  · rintro ⟨j, hj, hn'⟩
    exact (infinity_sharp hm hj hn').2

end Padic

section Bad

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- The other odd primes dividing `C = 2·7·19·31·37` are bad for this shape
(`u ≡ v (mod 7)`, `31 ∣ v`, `37 ∣ v`), so 19 is the only good prime at which the class of `C`
is ramified; the valuation and unit-digit tests of `goodShape` type have no analogue there. -/
theorem other_primes_bad :
    ¬ goodShape (65624 : ZMod 7) 1147 ∧ ¬ goodShape (65624 : ZMod 31) 1147 ∧
      ¬ goodShape (65624 : ZMod 37) 1147 ∧ goodShape (65624 : ZMod 19) 1147 := by
  unfold goodShape SlopeQuarticIntegral.norm
  decide

end Bad


#print axioms roots_identity
#print axioms disk_solution
#print axioms rows_of_solution
#print axioms affine_rows
#print axioms infinity_rows
#print axioms affine_sharp
#print axioms infinity_sharp
#print axioms necessity
#print axioms affine_iff
#print axioms infinity_iff
#print axioms data_of_row
#print axioms row_data
#print axioms affine_row_iff
#print axioms infinity_row_iff
#print axioms other_primes_bad

end OMA.SemiMagicCubes.SlopeQuarticUnitDigitLocal
