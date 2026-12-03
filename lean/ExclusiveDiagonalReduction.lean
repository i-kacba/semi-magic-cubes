import ExclusiveDiagonalMW

/-! # Reduction of `y² = x³ + D` at a good prime is a homomorphism

For a prime `ℓ` and a rational `D` with `ℓ ∤ den D`, `(2 : 𝔽_ℓ) ≠ 0`, `(3 : 𝔽_ℓ) ≠ 0` and
`D mod ℓ ≠ 0`, the map `E_D(ℚ) → E_D(𝔽_ℓ)` sending `(x, y)` to `(x mod ℓ, y mod ℓ)` when `x` is
`ℓ`-integral, and every other point to `0`, is an additive homomorphism (`redHom`).

The proof is elementary and handles every case of the chord-tangent law:

* both points `ℓ`-integral with residues not opposite (`sum_good`): the rational slope is
  `ℓ`-integral and reduces to the slope over `𝔽_ℓ`. For equal residues the uniform form
  `(x₁² + x₁x₂ + x₂²)/(y₁ + y₂)` of the slope is used.
* integral points with opposite residues (`sum_opposite`): `1/slope ≡ 0`, so the sum is `0` or
  has non-integral `x`.
* one point with non-integral `x` (`sum_mixed`): with `s = x₁/y₁ ≡ 0` and `X = 1 − D/y₁² ≡ 1`
  one has `x₁ = X/s²`, `y₁ = X/s³`, and `x₃ − x₂ = s·Kₓ/U²`, `y₃ − y₂ = s·K_y/U³` with
  `U = X − x₂s² ≡ 1`.
* two points with non-integral `x`: reduced to the previous case through `P = (P + Q) − Q`.

`reductionHom` gives `ExclusiveDiagonalMW.ReductionHom ℓ` for `y² = x³ + 784` at every prime
`ℓ ∉ {2, 3, 7}`, in particular at 5, 11, 13, 17, 23, 43, 71 and 163.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalReduction

open WeierstrassCurve ExclusiveDiagonalMW

/- ## `ℓ`-integral rationals and their residues -/

section Integral

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

variable (ℓ) in
/-- `q` is `ℓ`-integral. -/
def Intg (q : ℚ) : Prop := (q.den : ZMod ℓ) ≠ 0

instance : DecidablePred (Intg ℓ) := fun q => inferInstanceAs (Decidable ((q.den : ZMod ℓ) ≠ 0))

variable {a b : ℚ}

theorem intg_iff : Intg ℓ a ↔ ¬ ℓ ∣ a.den := by
  rw [Intg, Ne, ZMod.natCast_eq_zero_iff]

theorem intg_add (ha : Intg ℓ a) (hb : Intg ℓ b) : Intg ℓ (a + b) := by
  rw [intg_iff] at *
  intro h
  rcases (Nat.Prime.dvd_mul hℓ.out).mp (h.trans (Rat.add_den_dvd a b)) with h | h <;>
    contradiction

theorem intg_mul (ha : Intg ℓ a) (hb : Intg ℓ b) : Intg ℓ (a * b) := by
  rw [intg_iff] at *
  intro h
  rcases (Nat.Prime.dvd_mul hℓ.out).mp (h.trans (Rat.mul_den_dvd a b)) with h | h <;>
    contradiction

theorem intg_neg (ha : Intg ℓ a) : Intg ℓ (-a) := by
  simpa [Intg] using ha

theorem intg_sub (ha : Intg ℓ a) (hb : Intg ℓ b) : Intg ℓ (a - b) := by
  rw [sub_eq_add_neg]; exact intg_add ha (intg_neg hb)

theorem intg_nat (n : ℕ) : Intg ℓ (n : ℚ) := by simp [Intg]

theorem intg_ofNat (n : ℕ) [n.AtLeastTwo] : Intg ℓ (OfNat.ofNat n : ℚ) := by
  have h := intg_nat (ℓ := ℓ) (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h

theorem intg_zero : Intg ℓ 0 := by simp [Intg]

theorem intg_one : Intg ℓ 1 := by simp [Intg]

theorem intg_pow (ha : Intg ℓ a) : ∀ k : ℕ, Intg ℓ (a ^ k)
  | 0 => by simp [Intg]
  | k + 1 => by rw [pow_succ]; exact intg_mul (intg_pow ha k) ha

/-- Integrality of polynomial expressions in integral atoms. -/
syntax "intg_tac" : tactic
macro_rules
  | `(tactic| intg_tac) => `(tactic| first
      | assumption
      | exact intg_one
      | exact intg_zero
      | exact intg_ofNat _
      | (apply intg_add <;> intg_tac)
      | (apply intg_sub <;> intg_tac)
      | (apply intg_mul <;> intg_tac)
      | (apply intg_neg; intg_tac)
      | (apply intg_pow; intg_tac))

theorem cast_add (ha : Intg ℓ a) (hb : Intg ℓ b) : ((a + b : ℚ) : ZMod ℓ) = a + b :=
  Rat.cast_add_of_ne_zero ha hb

theorem cast_mul (ha : Intg ℓ a) (hb : Intg ℓ b) : ((a * b : ℚ) : ZMod ℓ) = a * b :=
  Rat.cast_mul_of_ne_zero ha hb

theorem cast_sub (ha : Intg ℓ a) (hb : Intg ℓ b) : ((a - b : ℚ) : ZMod ℓ) = a - b :=
  Rat.cast_sub_of_ne_zero ha hb

theorem cast_pow (ha : Intg ℓ a) : ∀ k : ℕ, ((a ^ k : ℚ) : ZMod ℓ) = (a : ZMod ℓ) ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, cast_mul (intg_pow ha k) ha, cast_pow ha k, pow_succ]

/- Valuations. -/

theorem val_nonneg (ha : Intg ℓ a) : 0 ≤ padicValRat ℓ a := by
  rw [intg_iff] at ha
  have : padicValNat ℓ a.den = 0 := padicValNat.eq_zero_of_not_dvd ha
  rw [padicValRat_def, this, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

theorem intg_of_val (h : 0 ≤ padicValRat ℓ a) : Intg ℓ a := by
  rw [intg_iff]
  intro hd
  have hn : ¬ (ℓ : ℤ) ∣ a.num := by
    intro hn
    have h1 : ℓ ∣ a.num.natAbs := Int.ofNat_dvd_left.mp hn
    have := Nat.dvd_gcd h1 hd
    rw [a.reduced.gcd_eq_one] at this
    exact hℓ.out.one_lt.ne' (Nat.dvd_one.mp this)
  have h0 : padicValInt ℓ a.num = 0 := padicValInt.eq_zero_of_not_dvd hn
  have h1 : 1 ≤ padicValNat ℓ a.den := one_le_padicValNat_of_dvd a.den_nz hd
  rw [padicValRat_def, h0, Nat.cast_zero, zero_sub] at h
  omega

theorem num_cast (ha : Intg ℓ a) : (a : ZMod ℓ) = 0 ↔ (a.num : ZMod ℓ) = 0 := by
  have ha' : (a.den : ZMod ℓ) ≠ 0 := ha
  rw [Rat.cast_def, div_eq_zero_iff]
  simp only [ha', or_false]

theorem zero_of_val (h : 0 < padicValRat ℓ a) : Intg ℓ a ∧ (a : ZMod ℓ) = 0 := by
  have ha := intg_of_val h.le
  refine ⟨ha, (num_cast ha).mpr ?_⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_contra hn
  have h0 : padicValInt ℓ a.num = 0 := padicValInt.eq_zero_of_not_dvd hn
  have h1 : padicValNat ℓ a.den = 0 := padicValNat.eq_zero_of_not_dvd (intg_iff.mp ha)
  rw [padicValRat_def, h0, h1, Nat.cast_zero, sub_zero] at h
  exact lt_irrefl _ h

theorem val_zero (ha : Intg ℓ a) (hc : (a : ZMod ℓ) ≠ 0) : padicValRat ℓ a = 0 := by
  have hn : ¬ (ℓ : ℤ) ∣ a.num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← num_cast ha]; exact hc
  have h0 : padicValInt ℓ a.num = 0 := padicValInt.eq_zero_of_not_dvd hn
  have h1 : padicValNat ℓ a.den = 0 := padicValNat.eq_zero_of_not_dvd (intg_iff.mp ha)
  rw [padicValRat_def, h0, h1, Nat.cast_zero, sub_zero]

theorem val_pos (ha0 : a ≠ 0) (ha : Intg ℓ a) (hc : (a : ZMod ℓ) = 0) : 0 < padicValRat ℓ a := by
  have hn : (ℓ : ℤ) ∣ a.num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← num_cast ha]; exact hc
  have hn0 : a.num ≠ 0 := Rat.num_ne_zero.mpr ha0
  have h1 : 1 ≤ padicValInt ℓ a.num := by
    have := (padicValInt_dvd_iff (p := ℓ) 1 a.num).mp (by simpa using hn)
    rcases this with h | h
    · exact absurd h hn0
    · exact h
  have h0 : padicValNat ℓ a.den = 0 := padicValNat.eq_zero_of_not_dvd (intg_iff.mp ha)
  rw [padicValRat_def, h0, Nat.cast_zero, sub_zero]
  omega

/-- Division by a residue unit. -/
theorem intg_div (ha : Intg ℓ a) (hb : Intg ℓ b) (hb0 : (b : ZMod ℓ) ≠ 0) :
    Intg ℓ (a / b) ∧ ((a / b : ℚ) : ZMod ℓ) = a / b := by
  have bn : b ≠ 0 := by rintro rfl; simp at hb0
  refine ⟨?_, Rat.cast_div_of_ne_zero ha ?_⟩
  · by_cases a0 : a = 0
    · simp [a0, intg_zero]
    · apply intg_of_val
      rw [padicValRat.div a0 bn, val_zero hb hb0]
      simpa using val_nonneg ha
  · intro h; exact hb0 ((num_cast hb).mpr h)

/-- A residue unit divided by a residue zero is not integral. -/
theorem not_intg_div (ha : Intg ℓ a) (ha0 : (a : ZMod ℓ) ≠ 0) (hb : Intg ℓ b) (hb0 : (b : ZMod ℓ) = 0)
    (bn : b ≠ 0) : ¬ Intg ℓ (a / b) := by
  intro h
  apply ha0
  rw [show a = a / b * b by field_simp, cast_mul h hb, hb0, mul_zero]

end Integral

/- ## The curve `y² = x³ + D` -/

section Curve

variable {R : Type*} [CommRing R]

theorem negY_c (D x y : R) : (curve D).toAffine.negY x y = -y := by
  simp [Affine.negY, curve]

theorem addX_c (D x₁ x₂ L : R) : (curve D).toAffine.addX x₁ x₂ L = L ^ 2 - x₁ - x₂ := by
  simp [Affine.addX, curve]

theorem addY_c (D x₁ x₂ y₁ L : R) :
    (curve D).toAffine.addY x₁ x₂ y₁ L = -(L * (L ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, curve]

theorem eqn_c {D x y : R} (h : (curve D).toAffine.Equation x y) : y ^ 2 = x ^ 3 + D := by
  rw [Affine.equation_iff] at h
  simpa [curve] using h

theorem equation_c {D x y : R} (h : y ^ 2 = x ^ 3 + D) : (curve D).toAffine.Equation x y := by
  rw [Affine.equation_iff]
  simpa [curve] using h

end Curve

section Reduce

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {D : ℚ} {Dℓ : ZMod ℓ}

/-- The hypotheses of good reduction for `y² = x³ + D` at `ℓ`. -/
structure Good (ℓ : ℕ) [Fact ℓ.Prime] (D : ℚ) (Dℓ : ZMod ℓ) : Prop where
  intD : Intg ℓ D
  castD : (D : ZMod ℓ) = Dℓ
  two : (2 : ZMod ℓ) ≠ 0
  three : (3 : ZMod ℓ) ≠ 0
  nonzero : Dℓ ≠ 0

theorem Good.Δ (g : Good ℓ D Dℓ) : (curve Dℓ).Δ ≠ 0 := by
  have e : (curve Dℓ).Δ = -(2 ^ 4 * 3 ^ 3) * Dℓ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
    ring
  rw [e]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ g.two) (pow_ne_zero _ g.three)))
    (pow_ne_zero _ g.nonzero)

/-- An integral `x` forces an integral `y`. -/
theorem intg_y (g : Good ℓ D Dℓ) {x y : ℚ} (hx : Intg ℓ x) (h : y ^ 2 = x ^ 3 + D) : Intg ℓ y := by
  have h2 : Intg ℓ (y ^ 2) := h ▸ intg_add (intg_pow hx 3) g.intD
  rw [Intg, Rat.den_pow, Nat.cast_pow] at h2
  exact fun e => h2 (by rw [e, zero_pow two_ne_zero])

theorem cast_eqn (g : Good ℓ D Dℓ) {x y : ℚ} (hx : Intg ℓ x) (hy : Intg ℓ y)
    (h : y ^ 2 = x ^ 3 + D) : (y : ZMod ℓ) ^ 2 = (x : ZMod ℓ) ^ 3 + Dℓ := by
  have e := congrArg (fun q : ℚ => (q : ZMod ℓ)) h
  rw [cast_pow hy, cast_add (intg_pow hx 3) g.intD, cast_pow hx, g.castD] at e
  exact e

theorem red_nonsingular (g : Good ℓ D Dℓ) {x y : ℚ} (hx : Intg ℓ x)
    (h : (curve D).toAffine.Nonsingular x y) :
    (curve Dℓ).toAffine.Nonsingular (x : ZMod ℓ) (y : ZMod ℓ) := by
  have e := eqn_c h.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero g.Δ).mp
    (equation_c (cast_eqn g hx (intg_y g hx e) e))

/-- The reduction of a single point. -/
noncomputable def redP (g : Good ℓ D Dℓ) : (curve D).toAffine.Point → (curve Dℓ).toAffine.Point
  | .zero => 0
  | .some x y h => if hx : Intg ℓ x then .some _ _ (red_nonsingular g hx h) else 0

theorem redP_some_int (g : Good ℓ D Dℓ) {x y : ℚ} (h : (curve D).toAffine.Nonsingular x y)
    (hx : Intg ℓ x) : redP g (.some x y h) = .some _ _ (red_nonsingular g hx h) := by
  simp [redP, hx]

theorem redP_some_inf (g : Good ℓ D Dℓ) {x y : ℚ} (h : (curve D).toAffine.Nonsingular x y)
    (hx : ¬ Intg ℓ x) : redP g (.some x y h) = 0 := by
  simp [redP, hx]

theorem some_eq {W : WeierstrassCurve (ZMod ℓ)} {x y x' y' : ZMod ℓ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx hy; rfl

/- ### Integral points whose residues are not opposite -/

/-- The slope of two integral points whose residues are not opposite is integral and reduces to
the slope over `𝔽_ℓ`. -/
theorem slope_good (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (e₁ : y₁ ^ 2 = x₁ ^ 3 + D)
    (e₂ : y₂ ^ 2 = x₂ ^ 3 + D) (i₁ : Intg ℓ x₁) (i₂ : Intg ℓ x₂)
    (hne : ¬ ((x₁ : ZMod ℓ) = x₂ ∧ (y₁ : ZMod ℓ) = -(y₂ : ZMod ℓ))) :
    Intg ℓ ((curve D).toAffine.slope x₁ x₂ y₁ y₂) ∧
      (((curve D).toAffine.slope x₁ x₂ y₁ y₂ : ℚ) : ZMod ℓ) =
        (curve Dℓ).toAffine.slope (x₁ : ZMod ℓ) x₂ y₁ y₂ := by
  have j₁ := intg_y g i₁ e₁
  have j₂ := intg_y g i₂ e₂
  have c₁ := cast_eqn g i₁ j₁ e₁
  have c₂ := cast_eqn g i₂ j₂ e₂
  by_cases hx : (x₁ : ZMod ℓ) = x₂
  · -- equal residues: the uniform slope
    have hy : (y₁ : ZMod ℓ) ≠ -(y₂ : ZMod ℓ) := fun h => hne ⟨hx, h⟩
    have hyy : (y₁ : ZMod ℓ) = y₂ := by
      have : ((y₁ : ZMod ℓ) - y₂) * (y₁ + y₂) = 0 := by rw [hx] at c₁; linear_combination c₁ - c₂
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd (eq_neg_of_add_eq_zero_left h) hy
    have hs : ((y₁ + y₂ : ℚ) : ZMod ℓ) ≠ 0 := by
      rw [cast_add j₁ j₂, hyy]
      intro h
      apply hy
      rw [hyy]
      linear_combination h
    have qs : y₁ + y₂ ≠ 0 := by rintro h; rw [h] at hs; simp at hs
    -- the rational slope equals the uniform form
    have uni : (curve D).toAffine.slope x₁ x₂ y₁ y₂ = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) / (y₁ + y₂) := by
      by_cases hq : x₁ = x₂
      · subst hq
        have hyq : y₁ = y₂ := by
          have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right qs)
        subst hyq
        rw [Affine.slope_of_Y_ne rfl (by rw [negY_c]; intro h; apply qs; linear_combination h)]
        simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
        field_simp
        ring
      · rw [Affine.slope_of_X_ne hq, div_eq_div_iff (sub_ne_zero.mpr hq) qs]
        linear_combination e₁ - e₂
    rw [uni]
    obtain ⟨iL, cL⟩ := intg_div (intg_add (intg_add (intg_pow i₁ 2) (intg_mul i₁ i₂))
      (intg_pow i₂ 2)) (intg_add j₁ j₂) hs
    refine ⟨iL, ?_⟩
    rw [cL, cast_add (intg_add (intg_pow i₁ 2) (intg_mul i₁ i₂)) (intg_pow i₂ 2),
      cast_add (intg_pow i₁ 2) (intg_mul i₁ i₂), cast_pow i₁, cast_mul i₁ i₂, cast_pow i₂,
      cast_add j₁ j₂, Affine.slope_of_Y_ne hx (by rw [negY_c]; exact hy)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    rw [← hx, ← hyy]
    have h2y : (2 : ZMod ℓ) * y₁ ≠ 0 := by
      rw [cast_add j₁ j₂, hyy] at hs
      rw [← hyy] at hs
      intro h; apply hs; linear_combination h
    field_simp
    ring
  · have hq : x₁ ≠ x₂ := fun h => hx (by rw [h])
    rw [Affine.slope_of_X_ne hq, Affine.slope_of_X_ne hx]
    have hd : ((x₁ - x₂ : ℚ) : ZMod ℓ) ≠ 0 := by
      rw [cast_sub i₁ i₂]; exact sub_ne_zero.mpr hx
    obtain ⟨iL, cL⟩ := intg_div (intg_sub j₁ j₂) (intg_sub i₁ i₂) hd
    exact ⟨iL, by rw [cL, cast_sub j₁ j₂, cast_sub i₁ i₂]⟩

/-- The sum of two integral points with non-opposite residues reduces to the sum of residues. -/
theorem sum_good (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (e₁ : y₁ ^ 2 = x₁ ^ 3 + D)
    (e₂ : y₂ ^ 2 = x₂ ^ 3 + D) (i₁ : Intg ℓ x₁) (i₂ : Intg ℓ x₂)
    (hne : ¬ ((x₁ : ZMod ℓ) = x₂ ∧ (y₁ : ZMod ℓ) = -(y₂ : ZMod ℓ))) :
    let L := (curve D).toAffine.slope x₁ x₂ y₁ y₂
    let Lℓ := (curve Dℓ).toAffine.slope (x₁ : ZMod ℓ) x₂ y₁ y₂
    Intg ℓ ((curve D).toAffine.addX x₁ x₂ L) ∧
      (((curve D).toAffine.addX x₁ x₂ L : ℚ) : ZMod ℓ) = (curve Dℓ).toAffine.addX (x₁ : ZMod ℓ) x₂ Lℓ ∧
      (((curve D).toAffine.addY x₁ x₂ y₁ L : ℚ) : ZMod ℓ) =
        (curve Dℓ).toAffine.addY (x₁ : ZMod ℓ) x₂ y₁ Lℓ := by
  intro L Lℓ
  obtain ⟨iL, cL⟩ := slope_good g e₁ e₂ i₁ i₂ hne
  have j₁ := intg_y g i₁ e₁
  rw [addX_c, addX_c, addY_c, addY_c]
  have iX : Intg ℓ (L ^ 2 - x₁ - x₂) := intg_sub (intg_sub (intg_pow iL 2) i₁) i₂
  have cX : ((L ^ 2 - x₁ - x₂ : ℚ) : ZMod ℓ) = (L : ZMod ℓ) ^ 2 - x₁ - x₂ := by
    rw [cast_sub (intg_sub (intg_pow iL 2) i₁) i₂, cast_sub (intg_pow iL 2) i₁, cast_pow iL]
  refine ⟨iX, by rw [cX, cL], ?_⟩
  have iX1 : Intg ℓ (L ^ 2 - x₁ - x₂ - x₁) := intg_sub iX i₁
  rw [Rat.cast_neg, cast_add (intg_mul iL iX1) j₁, cast_mul iL iX1, cast_sub iX i₁, cX, cL]

/- ### Integral points with opposite residues -/

/-- If the residues are opposite but the points are not, the sum has non-integral `x`. -/
theorem sum_opposite (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (e₁ : y₁ ^ 2 = x₁ ^ 3 + D)
    (e₂ : y₂ ^ 2 = x₂ ^ 3 + D) (i₁ : Intg ℓ x₁) (i₂ : Intg ℓ x₂)
    (hne : ¬ (x₁ = x₂ ∧ y₁ = -y₂))
    (hx : (x₁ : ZMod ℓ) = x₂) (hy : (y₁ : ZMod ℓ) = -(y₂ : ZMod ℓ)) :
    ¬ Intg ℓ ((curve D).toAffine.addX x₁ x₂ ((curve D).toAffine.slope x₁ x₂ y₁ y₂)) := by
  have j₁ := intg_y g i₁ e₁
  have j₂ := intg_y g i₂ e₂
  have c₁ := cast_eqn g i₁ j₁ e₁
  -- an integral `μ ≡ 0` with `slope = 1/μ`
  obtain ⟨μ, iμ, cμ, μ0, hμ⟩ : ∃ μ : ℚ, Intg ℓ μ ∧ (μ : ZMod ℓ) = 0 ∧ μ ≠ 0 ∧
      (curve D).toAffine.slope x₁ x₂ y₁ y₂ = 1 / μ := by
    have hx0 : (x₁ : ZMod ℓ) ≠ 0 ∨ (y₁ : ZMod ℓ) ≠ 0 := by
      by_contra! h
      rw [h.1, h.2] at c₁
      apply g.nonzero
      linear_combination -c₁
    by_cases hq : x₁ = x₂
    · subst hq
      have hyq : y₁ = y₂ := by
        have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd ⟨rfl, eq_neg_of_add_eq_zero_left h⟩ hne
      subst hyq
      have y0 : y₁ ≠ 0 := by rintro rfl; exact hne ⟨rfl, by simp⟩
      have cy : (y₁ : ZMod ℓ) = 0 := by
        have : (2 : ZMod ℓ) * y₁ = 0 := by linear_combination hy
        exact (mul_eq_zero.mp this).resolve_left g.two
      have cx : (x₁ : ZMod ℓ) ≠ 0 := hx0.resolve_right (not_not.mpr cy)
      have x0 : x₁ ≠ 0 := by rintro rfl; simp at cx
      have hd : ((3 * x₁ ^ 2 : ℚ) : ZMod ℓ) ≠ 0 := by
        rw [cast_mul (intg_ofNat 3) (intg_pow i₁ 2), cast_pow i₁]
        push_cast
        exact mul_ne_zero g.three (pow_ne_zero _ cx)
      obtain ⟨iμ, cμ⟩ := intg_div (intg_mul (intg_ofNat 2) j₁) (intg_mul (intg_ofNat 3) (intg_pow i₁ 2)) hd
      refine ⟨2 * y₁ / (3 * x₁ ^ 2), iμ, ?_, by positivity, ?_⟩
      · rw [cμ, cast_mul (intg_ofNat 2) j₁, cy, mul_zero, zero_div]
      · rw [Affine.slope_of_Y_ne rfl (by rw [negY_c]; intro h; apply y0; linear_combination h / 2)]
        simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
        field_simp
        ring
    · have qs : y₁ + y₂ ≠ 0 := by
        intro h
        apply hq
        have : x₁ ^ 3 = x₂ ^ 3 := by
          have : y₁ = -y₂ := eq_neg_of_add_eq_zero_left h
          rw [this] at e₁; linear_combination e₂ - e₁
        exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective this
      have hsl : (curve D).toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
        Affine.slope_of_X_ne hq
      by_cases cy : (y₁ : ZMod ℓ) = 0
      · -- use the uniform slope `(x₁² + x₁x₂ + x₂²)/(y₁ + y₂)`
        have cx : (x₁ : ZMod ℓ) ≠ 0 := hx0.resolve_right (not_not.mpr cy)
        have iN := intg_add (intg_add (intg_pow i₁ 2) (intg_mul i₁ i₂)) (intg_pow i₂ 2)
        have hd : ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 : ℚ) : ZMod ℓ) ≠ 0 := by
          rw [cast_add (intg_add (intg_pow i₁ 2) (intg_mul i₁ i₂)) (intg_pow i₂ 2),
            cast_add (intg_pow i₁ 2) (intg_mul i₁ i₂), cast_pow i₁, cast_mul i₁ i₂, cast_pow i₂, ← hx]
          intro h
          apply mul_ne_zero g.three (pow_ne_zero 2 cx)
          linear_combination h
        obtain ⟨iμ, cμ⟩ := intg_div (intg_add j₁ j₂) iN hd
        have N0 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 ≠ 0 := by rintro h; rw [h] at hd; simp at hd
        refine ⟨(y₁ + y₂) / (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2), iμ, ?_, div_ne_zero qs N0, ?_⟩
        · rw [cμ, cast_add j₁ j₂, cy]
          have : (y₂ : ZMod ℓ) = 0 := by rw [cy] at hy; linear_combination hy
          rw [this, add_zero, zero_div]
        · rw [hsl, one_div_div, div_eq_div_iff (sub_ne_zero.mpr hq) qs]
          linear_combination e₁ - e₂
      · have hd : ((y₁ - y₂ : ℚ) : ZMod ℓ) ≠ 0 := by
          rw [cast_sub j₁ j₂, hy]
          intro h
          apply cy
          have : (2 : ZMod ℓ) * y₁ = 0 := by rw [hy]; linear_combination h
          exact (mul_eq_zero.mp this).resolve_left g.two
        obtain ⟨iμ, cμ⟩ := intg_div (intg_sub i₁ i₂) (intg_sub j₁ j₂) hd
        have yd : y₁ - y₂ ≠ 0 := by rintro h; rw [h] at hd; simp at hd
        refine ⟨(x₁ - x₂) / (y₁ - y₂), iμ, ?_, div_ne_zero (sub_ne_zero.mpr hq) yd, ?_⟩
        · rw [cμ, cast_sub i₁ i₂, hx, sub_self, zero_div]
        · rw [hsl, one_div_div]
  -- the sum has `x = (1 − (x₁ + x₂)μ²)/μ²`
  rw [hμ, addX_c]
  have e : (1 / μ) ^ 2 - x₁ - x₂ = (1 - (x₁ + x₂) * μ ^ 2) / μ ^ 2 := by field_simp; ring
  rw [e]
  have iN : Intg ℓ (1 - (x₁ + x₂) * μ ^ 2) :=
    intg_sub (by simpa using intg_nat (ℓ := ℓ) 1) (intg_mul (intg_add i₁ i₂) (intg_pow iμ 2))
  apply not_intg_div iN _ (intg_pow iμ 2) (by rw [cast_pow iμ, cμ]; simp) (pow_ne_zero 2 μ0)
  rw [cast_sub (by simpa using intg_nat (ℓ := ℓ) 1) (intg_mul (intg_add i₁ i₂) (intg_pow iμ 2)),
    cast_mul (intg_add i₁ i₂) (intg_pow iμ 2), cast_pow iμ, cμ]
  simp

/- ### A point with non-integral `x` plus an integral point -/

theorem inf_coords (g : Good ℓ D Dℓ) {x y : ℚ} (e : y ^ 2 = x ^ 3 + D) (hx : ¬ Intg ℓ x) :
    x ≠ 0 ∧ y ≠ 0 ∧ Intg ℓ (x / y) ∧ ((x / y : ℚ) : ZMod ℓ) = 0 ∧
      Intg ℓ (D / y ^ 2) ∧ ((D / y ^ 2 : ℚ) : ZMod ℓ) = 0 := by
  have x0 : x ≠ 0 := by rintro rfl; exact hx intg_zero
  have vx : padicValRat ℓ x < 0 := by
    by_contra h; exact hx (intg_of_val (not_lt.mp h))
  have D0 : D ≠ 0 := by
    rintro rfl
    apply g.nonzero
    rw [← g.castD]; simp
  have vD := val_nonneg g.intD
  have x3 : x ^ 3 ≠ 0 := pow_ne_zero 3 x0
  have v3 : padicValRat ℓ (x ^ 3) = 3 * padicValRat ℓ x := by rw [padicValRat.pow]; push_cast; ring
  have sum0 : x ^ 3 + D ≠ 0 := by
    intro h
    have : padicValRat ℓ (x ^ 3) = padicValRat ℓ D := by
      rw [show x ^ 3 = -D by linear_combination h, padicValRat.neg]
    omega
  have vsum : padicValRat ℓ (x ^ 3 + D) = 3 * padicValRat ℓ x := by
    rw [padicValRat.add_eq_min sum0 x3 D0 (by omega), v3]
    omega
  have y0 : y ≠ 0 := by rintro rfl; exact sum0 (by rw [← e]; ring)
  have vy : 2 * padicValRat ℓ y = 3 * padicValRat ℓ x := by
    rw [← vsum, ← e, padicValRat.pow]; push_cast; ring
  obtain ⟨a, b⟩ := zero_of_val (ℓ := ℓ) (a := x / y) (by rw [padicValRat.div x0 y0]; omega)
  obtain ⟨c, d⟩ := zero_of_val (ℓ := ℓ) (a := D / y ^ 2)
    (by rw [padicValRat.div D0 (pow_ne_zero 2 y0), padicValRat.pow]; push_cast; omega)
  exact ⟨x0, y0, a, b, c, d⟩

/-- **Mixed sum.** A point with non-integral `x` plus an integral point reduces to the integral
point. -/
theorem sum_mixed (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (e₁ : y₁ ^ 2 = x₁ ^ 3 + D)
    (e₂ : y₂ ^ 2 = x₂ ^ 3 + D) (h₁ : ¬ Intg ℓ x₁) (i₂ : Intg ℓ x₂) :
    x₁ ≠ x₂ ∧
      let L := (curve D).toAffine.slope x₁ x₂ y₁ y₂
      Intg ℓ ((curve D).toAffine.addX x₁ x₂ L) ∧
        (((curve D).toAffine.addX x₁ x₂ L : ℚ) : ZMod ℓ) = x₂ ∧
        (((curve D).toAffine.addY x₁ x₂ y₁ L : ℚ) : ZMod ℓ) = y₂ := by
  have hq : x₁ ≠ x₂ := fun h => h₁ (h ▸ i₂)
  refine ⟨hq, ?_⟩
  intro L
  have j₂ := intg_y g i₂ e₂
  have iD0 := g.intD
  obtain ⟨x0, y0, is, cs, iD, cD⟩ := inf_coords g e₁ h₁
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = x₁ / y₁ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℚ, X = 1 - D / y₁ ^ 2 := ⟨_, rfl⟩
  rw [← hs] at is cs
  have iX : Intg ℓ X := by rw [hX]; exact intg_sub intg_one iD
  have cX : (X : ZMod ℓ) = 1 := by
    rw [hX, cast_sub intg_one iD, cD]; simp
  have s0 : s ≠ 0 := by rw [hs]; exact div_ne_zero x0 y0
  have hXc : X = x₁ ^ 3 / y₁ ^ 2 := by
    rw [hX]; field_simp; linear_combination e₁
  have hx1 : x₁ = X / s ^ 2 := by rw [hXc, hs]; field_simp
  have hy1 : y₁ = X / s ^ 3 := by rw [hXc, hs]; field_simp
  have R1 : X ^ 2 = X ^ 3 + D * s ^ 6 := by
    have h := e₁
    rw [hx1, hy1] at h
    field_simp at h
    linear_combination h
  obtain ⟨U, hU⟩ : ∃ U : ℚ, U = X - x₂ * s ^ 2 := ⟨_, rfl⟩
  have iU : Intg ℓ U := by rw [hU]; exact intg_sub iX (intg_mul i₂ (intg_pow is 2))
  have cU : (U : ZMod ℓ) = 1 := by
    rw [hU, cast_sub iX (intg_mul i₂ (intg_pow is 2)), cast_mul i₂ (intg_pow is 2), cast_pow is,
      cX, cs]; simp
  have U0 : U ≠ 0 := by rintro h; rw [h] at cU; simp at cU
  have hL : L = (X - y₂ * s ^ 3) / (s * U) := by
    simp only [L]
    rw [Affine.slope_of_X_ne hq, hx1, hy1, hU]
    rw [hU] at U0
    field_simp
  -- `x₃ − x₂ = s·Kₓ/U²`
  obtain ⟨Kx, hKx⟩ : ∃ K : ℚ,
      K = -2 * X * y₂ + 3 * s * X * x₂ ^ 2 + 2 * s ^ 3 * D - s ^ 3 * x₂ ^ 3 := ⟨_, rfl⟩
  have ex : (curve D).toAffine.addX x₁ x₂ L = x₂ + s * Kx / U ^ 2 := by
    have hB : (X - y₂ * s ^ 3) ^ 2 - (X + 2 * x₂ * s ^ 2) * U ^ 2 = s ^ 3 * Kx := by
      rw [hU, hKx]; linear_combination R1 + s ^ 6 * e₂
    have h1 : (curve D).toAffine.addX x₁ x₂ L - x₂ =
        ((X - y₂ * s ^ 3) ^ 2 - (X + 2 * x₂ * s ^ 2) * U ^ 2) / (s ^ 2 * U ^ 2) := by
      rw [addX_c, hL, hx1]; field_simp; ring
    rw [hB] at h1
    rw [← sub_eq_iff_eq_add', h1]
    field_simp
  -- `y₃ − y₂ = s·K_y/U³`
  obtain ⟨Ky, hKy⟩ : ∃ K : ℚ, K = -3 * X ^ 2 * x₂ ^ 2 + 6 * s * X ^ 2 * x₂ * y₂ - 4 * s ^ 2 * X * D -
      s ^ 2 * X * x₂ ^ 3 - 3 * s ^ 3 * X * x₂ ^ 2 * y₂ + 4 * s ^ 5 * y₂ * D +
      s ^ 5 * x₂ ^ 3 * y₂ := ⟨_, rfl⟩
  have ey : (curve D).toAffine.addY x₁ x₂ y₁ L = y₂ + s * Ky / U ^ 3 := by
    have hB : (X - y₂ * s ^ 3) * U ^ 2 * (2 * X + x₂ * s ^ 2) - (X - y₂ * s ^ 3) ^ 3 -
        (X + y₂ * s ^ 3) * U ^ 3 = s ^ 4 * Ky := by
      rw [hU, hKy]
      linear_combination (-X + 3 * s ^ 3 * y₂) * R1 + (-3 * s ^ 6 * X + s ^ 9 * y₂) * e₂
    have h1 : (curve D).toAffine.addY x₁ x₂ y₁ L - y₂ =
        ((X - y₂ * s ^ 3) * U ^ 2 * (2 * X + x₂ * s ^ 2) - (X - y₂ * s ^ 3) ^ 3 -
          (X + y₂ * s ^ 3) * U ^ 3) / (s ^ 3 * U ^ 3) := by
      rw [addY_c, hL, hx1, hy1]; field_simp; ring
    rw [hB] at h1
    rw [← sub_eq_iff_eq_add', h1]
    field_simp
  have iKx : Intg ℓ Kx := by rw [hKx]; intg_tac
  have iKy : Intg ℓ Ky := by rw [hKy]; intg_tac
  have hU2 : ((U ^ 2 : ℚ) : ZMod ℓ) ≠ 0 := by rw [cast_pow iU, cU]; simp
  have hU3 : ((U ^ 3 : ℚ) : ZMod ℓ) ≠ 0 := by rw [cast_pow iU, cU]; simp
  obtain ⟨ia, ca⟩ := intg_div (intg_mul is iKx) (intg_pow iU 2) hU2
  obtain ⟨ib, cb⟩ := intg_div (intg_mul is iKy) (intg_pow iU 3) hU3
  refine ⟨by rw [ex]; exact intg_add i₂ ia, ?_, ?_⟩
  · rw [ex, cast_add i₂ ia, ca, cast_mul is iKx, cs]; simp
  · rw [ey, cast_add j₂ ib, cb, cast_mul is iKy, cs]; simp

/- ### The homomorphism -/

theorem red_int_int (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curve D).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve D).toAffine.Nonsingular x₂ y₂) (i₁ : Intg ℓ x₁) (i₂ : Intg ℓ x₂) :
    redP g (.some _ _ h₁ + .some _ _ h₂) = redP g (.some _ _ h₁) + redP g (.some _ _ h₂) := by
  have e₁ := eqn_c h₁.1
  have e₂ := eqn_c h₂.1
  rw [redP_some_int g h₁ i₁, redP_some_int g h₂ i₂]
  by_cases hq : x₁ = x₂ ∧ y₁ = (curve D).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hq.1 hq.2, Affine.Point.add_of_Y_eq (by rw [hq.1])
      (by rw [hq.2, negY_c, negY_c, Rat.cast_neg])]
    rfl
  · rw [Affine.Point.add_some hq]
    by_cases hr : (x₁ : ZMod ℓ) = x₂ ∧ (y₁ : ZMod ℓ) = -(y₂ : ZMod ℓ)
    · rw [Affine.Point.add_of_Y_eq hr.1 (by rw [negY_c]; exact hr.2)]
      apply redP_some_inf
      exact sum_opposite g e₁ e₂ i₁ i₂ (by rwa [negY_c] at hq) hr.1 hr.2
    · obtain ⟨iX, cX, cY⟩ := sum_good g e₁ e₂ i₁ i₂ hr
      rw [redP_some_int g _ iX, Affine.Point.add_some (by rwa [negY_c])]
      exact some_eq cX cY

theorem red_inf_int (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curve D).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve D).toAffine.Nonsingular x₂ y₂) (hx₁ : ¬ Intg ℓ x₁) (i₂ : Intg ℓ x₂) :
    redP g (.some _ _ h₁ + .some _ _ h₂) = redP g (.some _ _ h₁) + redP g (.some _ _ h₂) := by
  have e₁ := eqn_c h₁.1
  have e₂ := eqn_c h₂.1
  rw [redP_some_inf g h₁ hx₁, zero_add, redP_some_int g h₂ i₂]
  obtain ⟨hq, iX, cX, cY⟩ := sum_mixed g e₁ e₂ hx₁ i₂
  rw [Affine.Point.add_some (fun h => hq h.1), redP_some_int g _ iX]
  exact some_eq cX cY

theorem red_int_inf (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curve D).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve D).toAffine.Nonsingular x₂ y₂) (i₁ : Intg ℓ x₁) (hx₂ : ¬ Intg ℓ x₂) :
    redP g (.some _ _ h₁ + .some _ _ h₂) = redP g (.some _ _ h₁) + redP g (.some _ _ h₂) := by
  rw [add_comm, red_inf_int g h₂ h₁ hx₂ i₁, add_comm]

theorem red_inf_inf (g : Good ℓ D Dℓ) {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (curve D).toAffine.Nonsingular x₁ y₁)
    (h₂ : (curve D).toAffine.Nonsingular x₂ y₂) (hx₁ : ¬ Intg ℓ x₁) (hx₂ : ¬ Intg ℓ x₂) :
    redP g (.some _ _ h₁ + .some _ _ h₂) = redP g (.some _ _ h₁) + redP g (.some _ _ h₂) := by
  rw [redP_some_inf g h₁ hx₁, redP_some_inf g h₂ hx₂, add_zero]
  rcases hS : (Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ : (curve D).toAffine.Point) with
    _ | ⟨x₃, y₃, h₃⟩
  · rfl
  · by_cases i₃ : Intg ℓ x₃
    · exfalso
      have hP : Affine.Point.some _ _ h₁ =
          Affine.Point.some _ _ h₃ + (-(Affine.Point.some _ _ h₂ : (curve D).toAffine.Point)) := by
        rw [← hS]; abel
      rw [Affine.Point.neg_some] at hP
      have key := red_int_inf g h₃ ((Affine.nonsingular_neg ..).mpr h₂) i₃ hx₂
      rw [← hP, redP_some_inf g h₁ hx₁, redP_some_inf g _ hx₂, add_zero,
        redP_some_int g h₃ i₃] at key
      exact Affine.Point.some_ne_zero _ key.symm
    · exact redP_some_inf g h₃ i₃

theorem redP_add (g : Good ℓ D Dℓ) (P Q : (curve D).toAffine.Point) :
    redP g (P + Q) = redP g P + redP g Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Affine.Point.zero_def, zero_add]; exact (zero_add _).symm
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Affine.Point.zero_def, add_zero]; exact (add_zero _).symm
  by_cases i₁ : Intg ℓ x₁ <;> by_cases i₂ : Intg ℓ x₂
  · exact red_int_int g h₁ h₂ i₁ i₂
  · exact red_int_inf g h₁ h₂ i₁ i₂
  · exact red_inf_int g h₁ h₂ i₁ i₂
  · exact red_inf_inf g h₁ h₂ i₁ i₂

/-- **Reduction at a good prime as an additive homomorphism.** -/
noncomputable def redHom (g : Good ℓ D Dℓ) :
    (curve D).toAffine.Point →+ (curve Dℓ).toAffine.Point :=
  AddMonoidHom.mk' (redP g) (redP_add g)

end Reduce

/- ## `y² = x³ + 784` -/

/-- `ReductionHom ℓ` at every prime `ℓ` with `2, 3, 784` units modulo `ℓ`. -/
theorem reductionHom (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod ℓ) ≠ 0) (h3 : (3 : ZMod ℓ) ≠ 0)
    (h784 : (784 : ZMod ℓ) ≠ 0) : ReductionHom ℓ := by
  let g : Good ℓ (784 : ℚ) (784 : ZMod ℓ) :=
    ⟨intg_ofNat 784, by simp, h2, h3, h784⟩
  refine ⟨redHom g, fun x y h hx => ⟨red_nonsingular g hx h, redP_some_int g h hx⟩,
    fun x y h hx => redP_some_inf g h (fun h' => h' hx)⟩

section Primes

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩

theorem red5 : ReductionHom 5 := reductionHom 5 (by decide) (by decide) (by decide)
theorem red11 : ReductionHom 11 := reductionHom 11 (by decide) (by decide) (by decide)
theorem red13 : ReductionHom 13 := reductionHom 13 (by decide) (by decide) (by decide)
theorem red17 : ReductionHom 17 := reductionHom 17 (by decide) (by decide) (by decide)
theorem red23 : ReductionHom 23 := reductionHom 23 (by decide) (by decide) (by decide)
theorem red43 : ReductionHom 43 := reductionHom 43 (by decide) (by decide) (by decide)
theorem red71 : ReductionHom 71 := reductionHom 71 (by decide) (by decide) (by decide)
theorem red163 : ReductionHom 163 := reductionHom 163 (by decide) (by decide) (by decide)

end Primes

#print axioms redHom
#print axioms reductionHom
#print axioms red5
#print axioms red11
#print axioms red13
#print axioms red17
#print axioms red23
#print axioms red43
#print axioms red71
#print axioms red163

end OMA.SemiMagicCubes.ExclusiveDiagonalReduction
