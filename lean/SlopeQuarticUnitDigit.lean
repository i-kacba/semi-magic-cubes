import SlopeQuarticScale133Lift

/-! # The first 19-adic unit digit at `v₁₉(W) = 1` for scale 133

For the scale-133 row `HasRow 152551 8727992 q 1` write `q = m/n` in lowest terms and
`W = mn(n−m)(65624m − 1147n)(m² − mn + n²)` (`rowSextic`). `row_valuation` gives
`v₁₉(W) ≡ 1 (mod 3)`. This file treats the first layer `v₁₉(W) = 1`, where `(m : n)` lies
on one of the 18 noncentral lifts modulo `361` of one of the six charts
`n = 0, m = 0, n = m, E = 0` and the two roots of `N = 0`.

* `local_digit`: the integral representative `R = 1147·D·E·(A + Y)` of the cube class of
  `C = 2·152551 = 19·16058` has `v₁₉(R) = 1` exactly, and its unit digit `R/19 mod 19` lies
  in the cubic residue class of `16058`. Only valuations of `D, E, N, A ± Y`, the identity
  `(A + Y)(A − Y) = 4E²N` and `factors_disjoint` are used; the admissible sign of `Y` in
  each chart is a consequence, not an input.
* `affine_table`, `infinity_table`: kernel enumerations of all residues modulo `361`
  (normalized to `n = 1`, or to `m = 1` on the chart `19 ∣ n`) and of every square root of
  the radicand modulo `361`.
* `unit_digit`: every actual row with `¬ 361 ∣ W` has `(m : n) mod 361` among 36 explicit
  lifts, 6 of the 18 noncentral lifts in each of the six charts.
-/

namespace OMA.SemiMagicCubes.SlopeQuarticUnitDigit

open RowSlopeSquare SlopeQuarticFibers SlopeQuarticIntegral SlopeQuarticLocalClasses
open SlopeQuarticRamification SlopeQuarticScale133Lift

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/- ## The finite residue test -/

/-- `r` is `19` times a unit of the cubic residue class of `16058 ≡ C/19` modulo `19`. -/
def goodR (r : ZMod 361) : Prop :=
  ∃ t : ZMod 19, t ≠ 0 ∧ (∃ w : ZMod 19, t = 16058 * w^3) ∧ r = 19 * (t.val : ZMod 361)

instance : DecidablePred goodR := fun r => by unfold goodR; infer_instance

/-- Some square root of the radicand modulo `361` gives an admissible unit digit. -/
def allowed (m n : ZMod 361) : Prop :=
  ∃ Y : ZMod 361, Y^2 = radicand 65624 1147 m n ∧ goodR (representative 65624 1147 m n Y)

instance (m n : ZMod 361) : Decidable (allowed m n) := by unfold allowed; infer_instance

/-- `19 ∣ W` but `361 ∤ W`: a noncentral lift. -/
def noncentral (m n : ZMod 361) : Prop :=
  sextic 65624 1147 m n ≠ 0 ∧ 19 * sextic 65624 1147 m n = 0

instance (m n : ZMod 361) : Decidable (noncentral m n) := by unfold noncentral; infer_instance

def cand (m n : ZMod 361) : Prop := noncentral m n ∧ allowed m n

instance (m n : ZMod 361) : Decidable (cand m n) := by unfold cand; infer_instance

/-- Surviving lifts `(i : 1)`, sorted. By chart: `0`: 19, 133, 152, 209, 228, 342;
`1`: 77, 115, 172, 191, 248, 286; `6` (pole): 82, 120, 234, 253, 310, 329;
`8` (norm): 65, 84, 141, 160, 274, 312; `12` (norm): 145, 183, 240, 259, 316, 354. -/
def affineSurvivors : List ℕ :=
  [19, 65, 77, 82, 84, 115, 120, 133, 141, 145, 152, 160, 172, 183, 191, 209, 228, 234, 240,
    248, 253, 259, 274, 286, 310, 312, 316, 329, 342, 354]

/-- Surviving lifts `(1 : 19j)` of the chart `n ≡ 0 (mod 19)`. -/
def infinitySurvivors : List ℕ := [2, 3, 5, 14, 16, 17]

/-- All residues `(i : 1)`: the noncentral ones that pass the unit-digit test. -/
theorem affine_table :
    (List.range 361).filter (fun i : ℕ => decide (cand (i : ZMod 361) 1)) = affineSurvivors := by
  decide +kernel

/-- All residues `(1 : 19j)` of the chart at infinity. -/
theorem infinity_table :
    (List.range 19).filter (fun j : ℕ => decide (cand 1 ((19 * j : ℕ) : ZMod 361))) =
      infinitySurvivors := by
  decide +kernel

/-- Each of the five affine charts has 18 noncentral lifts, 6 of which survive; together they
are all 90 noncentral affine lifts. -/
theorem affine_counts :
    ((List.range 361).filter (fun i : ℕ => decide (noncentral (i : ZMod 361) 1))).length = 90 ∧
    ∀ c ∈ ([0, 1, 6, 8, 12] : List ℕ),
      ((List.range 361).filter (fun i : ℕ => decide (i % 19 = c ∧ noncentral (i : ZMod 361) 1))).length
        = 18 ∧ (affineSurvivors.filter (fun i : ℕ => decide (i % 19 = c))).length = 6 := by
  decide +kernel

/-- The chart at infinity has 18 noncentral lifts, 6 of which survive. -/
theorem infinity_counts :
    ((List.range 19).filter (fun j : ℕ => decide (noncentral 1 ((19 * j : ℕ) : ZMod 361)))).length = 18 ∧
      infinitySurvivors.length = 6 := by
  decide +kernel

/- ## The unit digit of the representative -/

private theorem prime19 : Prime (19 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)

private theorem coprime_of_not_dvd {x : ℤ} (h : ¬ (19 : ℤ) ∣ x) : IsCoprime x 361 := by
  have c : IsCoprime (19 : ℤ) x := (prime19.irreducible.isCoprime_or_dvd x).resolve_right h
  simpa using (c.symm.pow_right (n := 2))

/-- A rational cube relation puts `R'` modulo 19 in the cubic residue class of `16058`. -/
theorem class_digit {R' a b : ℤ} (hb : b ≠ 0) (h : R' * b^3 = a^3 * 16058) : ∃ w : ZMod 19, (R' : ZMod 19) = 16058 * w^3 := by
  set t : ℚ := (a : ℚ) / b
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have dq : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have hint : t.num * b = a * (t.den : ℤ) := by
    have e : (t.num : ℚ) / t.den = (a : ℚ) / b := Rat.num_div_den t
    rw [div_eq_div_iff dq bq] at e
    exact_mod_cast e
  have key : R' * (t.den : ℤ)^3 = t.num^3 * 16058 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hb)
    calc R' * (t.den : ℤ)^3 * b^3 = (R' * b^3) * (t.den : ℤ)^3 := by ring
      _ = (a * t.den)^3 * 16058 := by rw [h]; ring
      _ = (t.num * b)^3 * 16058 := by rw [hint]
      _ = t.num^3 * 16058 * b^3 := by ring
  have nd : ¬ (19 : ℤ) ∣ (t.den : ℤ) := by
    intro hd
    have h3 : (19 : ℤ) ∣ t.num^3 * 16058 := key ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    have hn : (19 : ℤ) ∣ t.num := by
      rcases prime19.dvd_or_dvd h3 with h3 | h3
      · exact prime19.dvd_of_dvd_pow h3
      · exact absurd h3 (by decide)
    have hn' : 19 ∣ t.num.natAbs := Int.ofNat_dvd_left.mp hn
    have hd' : 19 ∣ t.den := Int.natCast_dvd_natCast.mp hd
    have := Nat.dvd_gcd hn' hd'
    rw [t.reduced.gcd_eq_one] at this
    exact absurd this (by decide)
  have d0 : ((t.den : ℤ) : ZMod 19) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast nd
  refine ⟨(t.num : ZMod 19) * ((t.den : ℤ) : ZMod 19)⁻¹, ?_⟩
  have kz := congrArg (Int.cast : ℤ → ZMod 19) key
  push_cast at kz d0 ⊢
  field_simp
  linear_combination kz

private theorem val_one {x : ℤ} (hx : x ≠ 0) :
    padicValInt 19 x = 1 ↔ (19 : ℤ) ∣ x ∧ ¬ (361 : ℤ) ∣ x := by
  have h1 := padicValInt_dvd_iff (p := 19) 1 x
  have h2 := padicValInt_dvd_iff (p := 19) 2 x
  simp only [Nat.cast_ofNat, pow_one, hx, false_or] at h1 h2
  norm_num at h2
  rw [h1, h2]
  omega

private theorem val_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt 19 (x * y) = padicValInt 19 x + padicValInt 19 y := padicValInt.mul hx hy

private theorem val_unit {x : ℤ} (h : ¬ (19 : ℤ) ∣ x) : padicValInt 19 x = 0 :=
  padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)

private theorem val_cube {x : ℤ} (hx : x ≠ 0) : padicValInt 19 (x^3) = 3 * padicValInt 19 x := by
  rw [pow_three, val_mul hx (mul_ne_zero hx hx), val_mul hx hx]
  ring

/-- The valuations of the factors of `W` and of `R` at a row with `v₁₉(W) = 1`. -/
private theorem val_facts {m n Y a b : ℤ} (hb : b ≠ 0)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y * b^3 = a^3 * 305102)
    (h19 : (19 : ℤ) ∣ sextic 65624 1147 m n) (h361 : ¬ (361 : ℤ) ∣ sextic 65624 1147 m n) :
    direction m n ≠ 0 ∧ pole 65624 1147 m n ≠ 0 ∧ SlopeQuarticIntegral.norm m n ≠ 0 ∧
    traceTerm 65624 1147 m n + Y ≠ 0 ∧ traceTerm 65624 1147 m n - Y ≠ 0 ∧
    representative 65624 1147 m n Y ≠ 0 ∧
    padicValInt 19 (direction m n) + padicValInt 19 (pole 65624 1147 m n) +
      padicValInt 19 (SlopeQuarticIntegral.norm m n) = 1 ∧
    padicValInt 19 (representative 65624 1147 m n Y) =
      padicValInt 19 (direction m n) + padicValInt 19 (pole 65624 1147 m n) +
        padicValInt 19 (traceTerm 65624 1147 m n + Y) ∧
    padicValInt 19 (traceTerm 65624 1147 m n + Y) + padicValInt 19 (traceTerm 65624 1147 m n - Y) =
      2 * padicValInt 19 (pole 65624 1147 m n) + padicValInt 19 (SlopeQuarticIntegral.norm m n) ∧
    (padicValInt 19 (traceTerm 65624 1147 m n + Y) = 0 ∨
      padicValInt 19 (traceTerm 65624 1147 m n - Y) = 0) ∧
    padicValInt 19 (representative 65624 1147 m n Y) % 3 = 1 := by
  have hW : sextic 65624 1147 m n =
      direction m n * pole 65624 1147 m n * SlopeQuarticIntegral.norm m n := rfl
  have hR : representative 65624 1147 m n Y =
      1147 * direction m n * pole 65624 1147 m n * (traceTerm 65624 1147 m n + Y) := rfl
  have prod := norm_identity ys
  have W0 : sextic 65624 1147 m n ≠ 0 := fun h => h361 (h ▸ dvd_zero _)
  rw [hW] at W0
  obtain ⟨DE0, N0⟩ := mul_ne_zero_iff.mp W0
  obtain ⟨D0, E0⟩ := mul_ne_zero_iff.mp DE0
  have P0 : (traceTerm 65624 1147 m n + Y) * (traceTerm 65624 1147 m n - Y) ≠ 0 := by
    rw [prod]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ E0)) N0
  obtain ⟨Ap0, Am0⟩ := mul_ne_zero_iff.mp P0
  have R0 : representative 65624 1147 m n Y ≠ 0 := by
    rw [hR]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) D0) E0) Ap0
  have a0 : a ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_eq_zero, pow_eq_zero_iff, hb, or_false] at hc
    exact R0 hc
  -- the direction is primitive modulo 19
  have prim : ((m : ℤ) : ZMod 19) ≠ 0 ∨ ((n : ℤ) : ZMod 19) ≠ 0 := by
    by_contra! h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    apply h361
    rw [hW, direction]
    have : (361 : ℤ) ∣ m * n := by
      simpa using mul_dvd_mul (by exact_mod_cast h.1 : (19 : ℤ) ∣ m) (by exact_mod_cast h.2 : (19 : ℤ) ∣ n)
    exact ((this.mul_right _).mul_right _).mul_right _
  have good : goodShape ((65624 : ℤ) : ZMod 19) ((1147 : ℤ) : ZMod 19) := by
    unfold goodShape SlopeQuarticIntegral.norm; decide
  have zys : ((Y : ℤ) : ZMod 19)^2 = radicand ((65624 : ℤ) : ZMod 19) ((1147 : ℤ) : ZMod 19) m n := by
    have e := congrArg (Int.cast : ℤ → ZMod 19) ys
    unfold radicand at e ⊢
    push_cast at e ⊢
    linear_combination e
  have disj := factors_disjoint good prim zys
  have split : ¬ (19 : ℤ) ∣ (traceTerm 65624 1147 m n + Y) ∨
      ¬ (19 : ℤ) ∣ (traceTerm 65624 1147 m n - Y) := by
    rcases disj with h | h
    · left
      intro d
      apply h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (traceTerm 65624 1147 m n + Y) 19).mpr
        (by exact_mod_cast d)
      rw [← this]
      unfold traceTerm
      push_cast
      ring
    · right
      intro d
      apply h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (traceTerm 65624 1147 m n - Y) 19).mpr
        (by exact_mod_cast d)
      rw [← this]
      unfold traceTerm
      push_cast
      ring
  -- valuations
  have vW := (val_one (hW ▸ W0)).mpr ⟨h19, h361⟩
  rw [hW, val_mul DE0 N0, val_mul D0 E0] at vW
  have vR : padicValInt 19 (representative 65624 1147 m n Y) =
      padicValInt 19 (direction m n) + padicValInt 19 (pole 65624 1147 m n) +
        padicValInt 19 (traceTerm 65624 1147 m n + Y) := by
    rw [hR, val_mul (mul_ne_zero (mul_ne_zero (by norm_num) D0) E0) Ap0,
      val_mul (mul_ne_zero (by norm_num) D0) E0, val_mul (by norm_num) D0,
      val_unit (by decide : ¬ (19 : ℤ) ∣ 1147)]
    ring
  have vP : padicValInt 19 (traceTerm 65624 1147 m n + Y) +
      padicValInt 19 (traceTerm 65624 1147 m n - Y) =
        2 * padicValInt 19 (pole 65624 1147 m n) + padicValInt 19 (SlopeQuarticIntegral.norm m n) := by
    have e := congrArg (padicValInt 19) prod
    rw [val_mul Ap0 Am0, val_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ E0)) N0,
      val_mul (by norm_num) (pow_ne_zero _ E0), val_unit (by decide : ¬ (19 : ℤ) ∣ 4), sq,
      val_mul E0 E0] at e
    rw [e]; ring
  have vS : padicValInt 19 (traceTerm 65624 1147 m n + Y) = 0 ∨
      padicValInt 19 (traceTerm 65624 1147 m n - Y) = 0 := split.imp val_unit val_unit
  have vC : padicValInt 19 (representative 65624 1147 m n Y) + 3 * padicValInt 19 b =
      3 * padicValInt 19 a + 1 := by
    have e := congrArg (padicValInt 19) hc
    rw [val_mul R0 (pow_ne_zero 3 hb), val_mul (pow_ne_zero 3 a0) (by norm_num), val_cube hb,
      val_cube a0, (val_one (x := 305102) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩] at e
    exact e
  exact ⟨D0, E0, N0, Ap0, Am0, R0, vW, vR, vP, vS, by omega⟩

private theorem dvd_iff_val {x : ℤ} (hx : x ≠ 0) : (19 : ℤ) ∣ x ↔ 1 ≤ padicValInt 19 x := by
  have h := padicValInt_dvd_iff (p := 19) 1 x
  simp only [Nat.cast_ofNat, pow_one, hx, false_or] at h
  exact h

/-- The admissible sign of the integral ordinate in each chart, forced by `v₁₉(R) ≡ 1`:
on `D ≡ 0` both `A ± Y` are units; on `E ≡ 0` the factor `A + Y` is a unit; on `N ≡ 0` the
factor `A − Y` is a unit and `19 ∣ A + Y`. -/
theorem sign_rule {m n Y a b : ℤ} (hb : b ≠ 0)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y * b^3 = a^3 * 305102)
    (h19 : (19 : ℤ) ∣ sextic 65624 1147 m n) (h361 : ¬ (361 : ℤ) ∣ sextic 65624 1147 m n) :
    ((19 : ℤ) ∣ direction m n →
      ¬ (19 : ℤ) ∣ traceTerm 65624 1147 m n + Y ∧ ¬ (19 : ℤ) ∣ traceTerm 65624 1147 m n - Y) ∧
    ((19 : ℤ) ∣ pole 65624 1147 m n → ¬ (19 : ℤ) ∣ traceTerm 65624 1147 m n + Y) ∧
    ((19 : ℤ) ∣ SlopeQuarticIntegral.norm m n →
      (19 : ℤ) ∣ traceTerm 65624 1147 m n + Y ∧ ¬ (19 : ℤ) ∣ traceTerm 65624 1147 m n - Y) := by
  obtain ⟨D0, E0, N0, Ap0, Am0, -, vW, vR, vP, vS, vC⟩ := val_facts hb ys hc h19 h361
  rw [dvd_iff_val D0, dvd_iff_val E0, dvd_iff_val N0, dvd_iff_val Ap0, dvd_iff_val Am0]
  omega

/-- At `v₁₉(W) = 1` the representative has `v₁₉(R) = 1` and its unit digit lies in the
cubic residue class of `C/19 = 16058`. -/
theorem local_digit {m n Y a b : ℤ} (hb : b ≠ 0)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y * b^3 = a^3 * 305102)
    (h19 : (19 : ℤ) ∣ sextic 65624 1147 m n) (h361 : ¬ (361 : ℤ) ∣ sextic 65624 1147 m n) :
    goodR ((representative 65624 1147 m n Y : ℤ) : ZMod 361) := by
  obtain ⟨-, -, -, -, -, R0, vW, vR, vP, vS, vC⟩ := val_facts hb ys hc h19 h361
  have v1 : padicValInt 19 (representative 65624 1147 m n Y) = 1 := by omega
  -- the unit digit
  obtain ⟨⟨R', hR'⟩, h2⟩ := (val_one R0).mp v1
  have nR' : ¬ (19 : ℤ) ∣ R' := fun ⟨k, hk⟩ => h2 ⟨k, by rw [hR', hk]; ring⟩
  have cls : R' * b^3 = a^3 * 16058 := by
    apply mul_left_cancel₀ (by norm_num : (19 : ℤ) ≠ 0)
    calc 19 * (R' * b^3) = representative 65624 1147 m n Y * b^3 := by rw [hR']; ring
      _ = 19 * (a^3 * 16058) := by rw [hc]; ring
  obtain ⟨w, hw⟩ := class_digit hb cls
  refine ⟨(R' : ZMod 19), fun h => nR' ((ZMod.intCast_zmod_eq_zero_iff_dvd R' 19).mp h), ⟨w, hw⟩, ?_⟩
  have hv : (((R' : ZMod 19).val : ℕ) : ℤ) = R' % 19 := ZMod.val_intCast R'
  have sp : representative 65624 1147 m n Y = 361 * (R' / 19) + 19 * (R' % 19) := by
    rw [hR']
    have := Int.emod_def R' 19
    linear_combination -19 * this
  have e : ((R' % 19 : ℤ) : ZMod 361) = (((R' : ZMod 19).val : ℕ) : ZMod 361) := by
    rw [← hv, Int.cast_natCast]
  rw [sp, Int.cast_add, Int.cast_mul, Int.cast_mul, e,
    show ((361 : ℤ) : ZMod 361) = 0 from rfl, zero_mul, zero_add]
  rfl

/- ## Normalization and the rows -/

private theorem radicand_scale (l m n : ℤ) :
    radicand 65624 1147 (l * m) (l * n) = l^4 * radicand 65624 1147 m n := by
  unfold radicand; ring

private theorem rep_scale (l m n Y : ℤ) :
    representative 65624 1147 (l * m) (l * n) (l^2 * Y) =
      l^6 * representative 65624 1147 m n Y := by
  unfold representative direction pole traceTerm; ring

private theorem sextic_scale (l m n : ℤ) :
    sextic 65624 1147 (l * m) (l * n) = l^6 * sextic 65624 1147 m n := by
  unfold sextic direction pole SlopeQuarticIntegral.norm; ring

/-- The residue test holds after any scaling by a unit modulo 19. -/
theorem scaled_cand {m n Y a b l : ℤ} (hb : b ≠ 0) (hl : IsCoprime l 361)
    (ys : Y^2 = radicand 65624 1147 m n)
    (hc : representative 65624 1147 m n Y * b^3 = a^3 * 305102)
    (h19 : (19 : ℤ) ∣ sextic 65624 1147 m n) (h361 : ¬ (361 : ℤ) ∣ sextic 65624 1147 m n) :
    cand ((l * m : ℤ) : ZMod 361) ((l * n : ℤ) : ZMod 361) := by
  have ys' : (l^2 * Y)^2 = radicand 65624 1147 (l * m) (l * n) := by
    rw [radicand_scale, ← ys]; ring
  have hc' : representative 65624 1147 (l * m) (l * n) (l^2 * Y) * b^3 = (l^2 * a)^3 * 305102 := by
    rw [rep_scale, mul_assoc, hc]; ring
  have h19' : (19 : ℤ) ∣ sextic 65624 1147 (l * m) (l * n) := by
    rw [sextic_scale]; exact h19.mul_left _
  have h361' : ¬ (361 : ℤ) ∣ sextic 65624 1147 (l * m) (l * n) := by
    rw [sextic_scale]
    exact fun d => h361 ((hl.pow_left (m := 6)).symm.dvd_of_dvd_mul_left d)
  have g := local_digit hb ys' hc' h19' h361'
  have cW : ((sextic 65624 1147 (l * m) (l * n) : ℤ) : ZMod 361) =
      sextic 65624 1147 ((l * m : ℤ) : ZMod 361) ((l * n : ℤ) : ZMod 361) := by
    simp only [sextic, direction, pole, SlopeQuarticIntegral.norm]; push_cast; ring
  have cR : ((representative 65624 1147 (l * m) (l * n) (l^2 * Y) : ℤ) : ZMod 361) =
      representative 65624 1147 ((l * m : ℤ) : ZMod 361) ((l * n : ℤ) : ZMod 361)
        ((l^2 * Y : ℤ) : ZMod 361) := by
    simp only [representative, direction, pole, traceTerm]; push_cast; ring
  have cY : ((l^2 * Y : ℤ) : ZMod 361)^2 =
      radicand 65624 1147 ((l * m : ℤ) : ZMod 361) ((l * n : ℤ) : ZMod 361) := by
    have e := congrArg (Int.cast : ℤ → ZMod 361) ys'
    simp only [radicand] at e ⊢
    push_cast at e ⊢
    exact e
  refine ⟨⟨?_, ?_⟩, ⟨_, cY, cR ▸ g⟩⟩
  · rw [← cW, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h361'
  · obtain ⟨k, hk⟩ := h19'
    rw [← cW, hk]
    push_cast
    rw [← mul_assoc, show (19 * 19 : ZMod 361) = 0 from rfl, zero_mul]

/-- **First unit digit.** Every scale-133 row with `v₁₉(W) = 1` has its slope `m/n`, modulo
361, on one of the 36 surviving lifts: `m ≡ i·n` with `i` in `affineSurvivors` when
`19 ∤ n`, and `n ≡ 19j·m` with `j` in `infinitySurvivors` when `19 ∣ n`. -/
theorem unit_digit {q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow 152551 8727992 q 1)
    (h1 : ¬ (361 : ℤ) ∣ rowSextic q) :
    (¬ (19 : ℤ) ∣ q.den ∧ ∃ i ∈ affineSurvivors,
        ((q.num : ℤ) : ZMod 361) = (i : ZMod 361) * ((q.den : ℤ) : ZMod 361)) ∨
    ((19 : ℤ) ∣ q.den ∧ ∃ j ∈ infinitySurvivors,
        ((q.den : ℤ) : ZMod 361) = ((19 * j : ℕ) : ZMod 361) * ((q.num : ℤ) : ZMod 361)) := by
  -- the class and the integral ordinate
  let k : ℚ := 65624 / 1147
  have row' : HasRow 152551 (152551 * k) q 1 := by norm_num [k]; exact row
  have pt := (slopes_double_gap (by norm_num : (0 : ℚ) < 152551) qp q1).mpr row'
  have qq : ((q.num : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) = q := by
    simp only [Int.cast_natCast, Rat.num_div_den]
  rw [← qq, show k = ((65624 : ℤ) : ℚ) / ((1147 : ℤ) : ℚ) by norm_num [k]] at pt
  obtain ⟨y, d, ob, dp, dc⟩ := pt
  obtain ⟨Y, -, ys, er⟩ := clear_denominators (by norm_num : (1147 : ℤ) ≠ 0)
    (by exact_mod_cast q.den_nz : (q.den : ℤ) ≠ 0) ob.2.2.2.2.2.1
  have hb : d.num ≠ 0 := Rat.num_ne_zero.mpr dp.ne'
  have hc : representative 65624 1147 q.num q.den Y * d.num^3 =
      (1147 * (q.den : ℤ)^2 * d.den)^3 * 305102 := by
    have dd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_nz
    have e : (d.num : ℚ) = d * d.den := (Rat.mul_den_eq_num d).symm
    have : ((representative 65624 1147 q.num q.den Y * d.num^3 : ℤ) : ℚ) =
        (((1147 * (q.den : ℤ)^2 * d.den)^3 * 305102 : ℤ) : ℚ) := by
      rw [Int.cast_mul, er, Int.cast_pow, e]
      push_cast at dc ⊢
      linear_combination (1147 * (q.den : ℚ)^2 * d.den)^3 * dc
    exact_mod_cast this
  have W0 : rowSextic q ≠ 0 := fun h => h1 (h ▸ dvd_zero _)
  have h19 : (19 : ℤ) ∣ rowSextic q := by
    by_contra nd
    have v := row_valuation qp q1 row
    simp only [intChar, charAt, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (by exact_mod_cast nd : ¬ ((19 : ℕ) : ℤ) ∣ rowSextic q)] at v
    exact absurd v (by decide)
  have hW : rowSextic q = sextic 65624 1147 q.num q.den := rfl
  rw [hW] at h19 h1
  by_cases hn : (19 : ℤ) ∣ q.den
  · -- the chart n ≡ 0: normalize m to 1
    have hm : ¬ (19 : ℤ) ∣ q.num := by
      intro hm
      apply h1
      have : (361 : ℤ) ∣ q.num * q.den := by simpa using mul_dvd_mul hm hn
      simp only [sextic, direction]
      exact ((this.mul_right _).mul_right _).mul_right _
    obtain ⟨l, μ, hl⟩ := coprime_of_not_dvd hm
    have lc : IsCoprime l 361 := ⟨q.num, μ, by linarith⟩
    have c := scaled_cand hb lc ys hc h19 h1
    have one : ((l * q.num : ℤ) : ZMod 361) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod 361) hl
      push_cast at this ⊢
      rw [show (361 : ZMod 361) = 0 from rfl] at this
      linear_combination this
    rw [one] at c
    set z : ZMod 361 := ((l * q.den : ℤ) : ZMod 361) with hz
    have z19 : z.val % 19 = 0 := by
      have hv : ((z.val : ℕ) : ℤ) = (l * q.den) % 361 := ZMod.val_intCast _
      have : (19 : ℤ) ∣ (l * q.den) % 361 := by
        rw [Int.emod_def]
        exact (hn.mul_left l).sub ((by norm_num : (19 : ℤ) ∣ 361).mul_right _)
      rw [← hv] at this
      omega
    have zv : z = ((19 * (z.val / 19) : ℕ) : ZMod 361) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero z19), ZMod.natCast_zmod_val]
    have jlt : z.val / 19 < 19 := by have := z.val_lt; omega
    have mem : z.val / 19 ∈ infinitySurvivors := by
      rw [← infinity_table, List.mem_filter, List.mem_range]
      exact ⟨jlt, by rw [← zv]; exact decide_eq_true c⟩
    refine Or.inr ⟨hn, z.val / 19, mem, ?_⟩
    rw [← zv, hz]
    push_cast at one ⊢
    linear_combination -((q.den : ZMod 361)) * one
  · -- the affine charts: normalize n to 1
    obtain ⟨l, μ, hl⟩ := coprime_of_not_dvd hn
    have lc : IsCoprime l 361 := ⟨q.den, μ, by linarith⟩
    have c := scaled_cand hb lc ys hc h19 h1
    have one : ((l * q.den : ℤ) : ZMod 361) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod 361) hl
      push_cast at this ⊢
      rw [show (361 : ZMod 361) = 0 from rfl] at this
      linear_combination this
    rw [one] at c
    set z : ZMod 361 := ((l * q.num : ℤ) : ZMod 361) with hz
    have mem : z.val ∈ affineSurvivors := by
      rw [← affine_table, List.mem_filter, List.mem_range]
      exact ⟨z.val_lt, by rw [ZMod.natCast_zmod_val]; exact decide_eq_true c⟩
    refine Or.inl ⟨hn, z.val, mem, ?_⟩
    rw [ZMod.natCast_zmod_val, hz]
    push_cast at one ⊢
    linear_combination -((q.num : ZMod 361)) * one

/- ## Controls -/

/-- The two known rows of scale 133 have `v₁₉(W) = 1` and lie on surviving lifts
(141 in the norm chart 8, 316 in the norm chart 12). -/
theorem known_rows :
    ¬ (361 : ℤ) ∣ rowSextic (31/182) ∧ (19 : ℤ) ∣ rowSextic (31/182) ∧
      ((31 : ℤ) : ZMod 361) = (141 : ℕ) * ((182 : ℤ) : ZMod 361) ∧ 141 ∈ affineSurvivors ∧
    ¬ (361 : ℤ) ∣ rowSextic (1/8) ∧ (19 : ℤ) ∣ rowSextic (1/8) ∧
      ((1 : ℤ) : ZMod 361) = (316 : ℕ) * ((8 : ℤ) : ZMod 361) ∧ 316 ∈ affineSurvivors := by
  decide +kernel

/-- The slope `1/12` has `v₁₉(W) = 1` on the norm chart 8, so it passes the valuation and
deeper-disk tests, but its lift `331` fails the unit digit. -/
theorem excludes_one_over_twelve : ¬ HasRow 152551 8727992 (1/12) 1 := by
  intro row
  have h1 : ¬ (361 : ℤ) ∣ rowSextic (1/12) := by decide +kernel
  rcases unit_digit (by norm_num) (by norm_num) row h1 with ⟨_, i, hi, he⟩ | ⟨hn, _⟩
  · have key : ∀ i ∈ affineSurvivors,
        (((1/12 : ℚ).num : ℤ) : ZMod 361) ≠ (i : ZMod 361) * (((1/12 : ℚ).den : ℤ) : ZMod 361) := by
      decide +kernel
    exact key i hi he
  · exact absurd hn (by decide +kernel)

#print axioms affine_table
#print axioms infinity_table
#print axioms affine_counts
#print axioms infinity_counts
#print axioms class_digit
#print axioms local_digit
#print axioms sign_rule
#print axioms scaled_cand
#print axioms unit_digit
#print axioms known_rows
#print axioms excludes_one_over_twelve

end OMA.SemiMagicCubes.SlopeQuarticUnitDigit
