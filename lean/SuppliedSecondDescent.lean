import SuppliedSecondDescentAlpha
import SuppliedSecondDescentFactorization
import RectangleQuotientRankTermination

/-!
# The second supplied table is not realizable

The table `H = 3, 228, 231`, `V = 60, 70, 130` (`ShapeTranslate.secondOffsets`) is excluded at
every positive rational scale and base. `SuppliedShapeExclusion.second_excluded` reduces this to
the absence of a marked point at ratio `19/5`, which this file proves unconditionally by the
3-isogeny descent of `E₂ : Y² = X³ + (15X + 7220)²`, closed by the 3-adic measure of
`RectangleQuotientRankTermination`.

* `E_point`: division by `φ`; a factorization `L₁ = s(√−3)^j γ³` of a point of
  `H₂ : t³ − v³ − 30tvw = 14440 w³` gives a rational point of `E₂`.
* `three_dvd`: every integer point of `H₂` has `3 ∣ w` and `t ≡ v (mod 3)`.
* `trip_val`: `Φ = φ ∘ φ̂` raises `v₃(w)` of a primitive point by exactly one.
* `descent_step`: the two descents (`SuppliedSecondDescentFactorization.dualDescent`,
  `SuppliedSecondDescentAlpha.alpha_class`) give `Φ(P'') = κ·P'` or `κ·ι(P')`, so `v₃(w)` drops.
* `hesseOnlyPoint`: `H₂(ℚ) = {(1 : 1 : 0)}`.
* `x_eq_zero`, `not_positivePoint`, `no_mark`, and `second_not_realizable`.
-/

namespace OMA.SemiMagicCubes.SuppliedSecondDescent

open RectangleQuotientRankDual (zmul zcube zsmul znorm sqrt3pow Primitive)
open RectangleQuotientRankDescent (dualF dualG exists_primitive)
open RectangleQuotientRankTermination (nrm cz0 cz1 smul3 iota iota_smul3 iota_iota smul3_smul3
  val_zero val_three val_one)
open SuppliedSecondDescentDual (L1 norm_L1)
open RectangleQuotientRank (num_den_mul)

/-! ## Division by `φ` -/

/-- The cubic model `D₁` of `E₂`, homogeneous in `(F, G, M)`. -/
def D1 (F G M : ℤ) : ℤ :=
  (3 * F ^ 2 * G - 3 * F * G ^ 2 - 2 * (F ^ 3 + G ^ 3 - 3 * F * G ^ 2)) -
    30 * (F ^ 2 - F * G + G ^ 2) * M - 13440 * M ^ 3

/-- `D₁(F, G, w) = H₂(t, v, w)` for the point attached to `L₁ = s (√−3)^j γ³`. -/
theorem D1_eq {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    D1 (dualF s γ j) (dualG s γ j) w = t ^ 3 - v ^ 3 - 30 * t * v * w - 14440 * w ^ 3 := by
  have h1 : v - 10 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 10 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      10 * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · simp only [D1, dualF, dualG, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
  · simp only [D1, dualF, dualG, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
  · omega

/-- `ℓ₂ = F − 2G + 10M` at the attached `D₁`-point. -/
def ell (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℤ := dualF s γ j - 2 * dualG s γ j + 10 * w

def EX (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℚ :=
  -14440 * (w : ℚ) / (ell s γ j w : ℚ)

def EY (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) (w : ℤ) : ℚ :=
  -21660 * (dualF s γ j : ℚ) / (ell s γ j w : ℚ)

/-- Division by `φ`: `(EX, EY)` is a rational point of `E₂`. -/
theorem E_point {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ)))
    (hℓ : ell s γ j w ≠ 0) :
    EY s γ j w ^ 2 = EX s γ j w ^ 3 + (15 * EX s γ j w + 7220) ^ 2 := by
  have hD : D1 (dualF s γ j) (dualG s γ j) w = 0 := by rw [D1_eq hdec]; linarith
  have hℓq : (ell s γ j w : ℚ) ≠ 0 := by exact_mod_cast hℓ
  have hX : (ell s γ j w : ℚ) * EX s γ j w = -14440 * w := by
    unfold EX; field_simp
  have hY : (ell s γ j w : ℚ) * EY s γ j w = -21660 * dualF s γ j := by
    unfold EY; field_simp
  have hDq : (D1 (dualF s γ j) (dualG s γ j) w : ℚ) = 0 := by exact_mod_cast hD
  simp only [D1] at hDq
  push_cast at hDq
  have hell : (ell s γ j w : ℚ) = dualF s γ j - 2 * dualG s γ j + 10 * w := by
    unfold ell; push_cast; ring
  have h1 : (ell s γ j w : ℚ) ^ 3 *
      (EY s γ j w ^ 2 - EX s γ j w ^ 3 - (15 * EX s γ j w + 7220) ^ 2) = 0 := by
    have e : (ell s γ j w : ℚ) ^ 3 *
        (EY s γ j w ^ 2 - EX s γ j w ^ 3 - (15 * EX s γ j w + 7220) ^ 2) =
        (ell s γ j w : ℚ) * ((ell s γ j w : ℚ) * EY s γ j w) ^ 2 -
          ((ell s γ j w : ℚ) * EX s γ j w) ^ 3 -
          (ell s γ j w : ℚ) * (15 * ((ell s γ j w : ℚ) * EX s γ j w) +
            7220 * (ell s γ j w : ℚ)) ^ 2 := by ring
    rw [e, hX, hY, hell]
    linear_combination (-4 * (7220 : ℚ) ^ 2) * hDq
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hℓq)
  linear_combination h2

/-- `ℓ₂ ≠ 0`: on `D₁`, `ℓ₂ = 0` forces `M = 0`. -/
lemma ell_ne_zero {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) (hw : w ≠ 0) :
    ell s γ j w ≠ 0 := by
  intro h0
  have hD : D1 (dualF s γ j) (dualG s γ j) w = 0 := by rw [D1_eq hdec]; linarith
  have hid : ell s γ j w * (9 * 7220 ^ 2 * dualF s γ j ^ 2) + 8 * 7220 ^ 3 * w ^ 3 -
      ell s γ j w * (7220 ^ 2 * (-30 * w + ell s γ j w) ^ 2) =
      -4 * 7220 ^ 2 * D1 (dualF s γ j) (dualG s γ j) w := by
    simp only [ell, D1]; ring
  rw [h0, hD] at hid
  have h8 : (8 * 7220 ^ 3 : ℤ) * w ^ 3 = 0 := by linear_combination hid
  exact hw (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num)))

/-! ## The maps `φ` and `Φ = φ ∘ φ̂` on `H₂` -/

section Maps

variable {R : Type*} [CommRing R]

/-- `φ : D₁ → H₂`: `(c₁ − c₀ − 10w : c₀ + 10w : w)`, `c₀ + c₁ζ = (F + Gζ)³`, `w = N(F + Gζ) M`. -/
def phi (F G M : R) : R × R × R :=
  (cz1 F G - cz0 F G - 10 * (nrm F G * M), cz0 F G + 10 * (nrm F G * M), nrm F G * M)

/-- `Φ = φ ∘ φ̂ : H₂ → H₂`, with `φ̂(t : v : w) = (t³ + v³ : t³ + 2b w³ : 3tvw)`. -/
def trip (t v w : R) : R × R × R :=
  phi (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3) (3 * t * v * w)

lemma phi_congr {F G M F' G' M' : R} (h1 : F = F') (h2 : G = G') (h3 : M = M') :
    phi F G M = phi F' G' M' := by
  rw [h1, h2, h3]

lemma phi_smul (μ F G M : R) : phi (μ * F) (μ * G) (μ * M) = smul3 (μ ^ 3) (phi F G M) := by
  simp only [phi, smul3, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma phi_swap (F G M : R) : phi G F M = iota (phi F G M) := by
  simp only [phi, iota, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma phi_neg (F G M : R) : phi (-F) (G - F) M = iota (phi F G M) := by
  simp only [phi, iota, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma trip_smul (k t v w : R) : trip (k * t) (k * v) (k * w) = smul3 (k ^ 9) (trip t v w) := by
  simp only [trip, phi, smul3, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma trip_cast {S : Type*} [CommRing S] (t v w : ℤ) :
    (((trip t v w).2.1 : ℤ) : S) = (trip (t : S) (v : S) (w : S)).2.1 ∧
      (((trip t v w).2.2 : ℤ) : S) = (trip (t : S) (v : S) (w : S)).2.2 := by
  simp only [trip, phi, nrm, cz0, cz1]
  constructor <;> push_cast <;> ring

end Maps

/-! ## 3-adic structure of `H₂` -/

/-- Every integer point of `H₂` has `3 ∣ w` and `3 ∣ t − v`. -/
lemma three_dvd {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) :
    (3 : ℤ) ∣ w ∧ (3 : ℤ) ∣ t - v := by
  have key : ∀ a b d : ZMod 9, a ^ 3 - b ^ 3 - 30 * a * b * d = 14440 * d ^ 3 →
      3 * d = 0 ∧ 3 * (a - b) = 0 := by decide +kernel
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) hH
  push_cast at h9
  obtain ⟨h1, h2⟩ := key _ _ _ h9
  have e1 : ((3 * w : ℤ) : ZMod 9) = 0 := by push_cast; exact h1
  have e2 : ((3 * (t - v) : ℤ) : ZMod 9) = 0 := by push_cast; exact h2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e1 e2
  push_cast at e1 e2
  constructor <;> omega

/-- A primitive point of `H₂` has `3 ∤ v` and `3 ∤ t`. -/
lemma not_three_dvd {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) :
    ¬ (3 : ℤ) ∣ v ∧ ¬ (3 : ℤ) ∣ t := by
  obtain ⟨hw, htv⟩ := three_dvd hH
  have hv : ¬ (3 : ℤ) ∣ v := fun hv => hprim 3 Nat.prime_three (by
    push_cast
    exact ⟨by simpa using dvd_add htv hv, hv, hw⟩)
  exact ⟨hv, fun ht => hv (by simpa using dvd_sub ht htv)⟩

/-- The residues mod 9 behind the gain. -/
lemma trip_mod9 {t v w : ℤ} (hw : (3 : ℤ) ∣ w) (htv : (3 : ℤ) ∣ t - v) (hv : ¬ (3 : ℤ) ∣ v) :
    ((3 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3) ∧
      ¬ (9 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3)) ∧
    ((3 : ℤ) ∣ (trip t v w).2.1 ∧ ¬ (9 : ℤ) ∣ (trip t v w).2.1) := by
  have key : ∀ a b d : ZMod 9, 3 * d = 0 → 3 * (a - b) = 0 → 3 * b ≠ 0 →
      (3 * nrm (a ^ 3 + b ^ 3) (a ^ 3 + 14440 * d ^ 3) = 0 ∧
        nrm (a ^ 3 + b ^ 3) (a ^ 3 + 14440 * d ^ 3) ≠ 0) ∧
      (3 * (trip a b d).2.1 = 0 ∧ (trip a b d).2.1 ≠ 0) := by decide +kernel
  have cast9 : ∀ n : ℤ, (9 : ℤ) ∣ n ↔ (n : ZMod 9) = 0 := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  have d3 : ∀ n : ℤ, (3 : ℤ) ∣ n ↔ 3 * (n : ZMod 9) = 0 := fun n => by
    rw [show (3 : ZMod 9) * (n : ZMod 9) = ((3 * n : ℤ) : ZMod 9) by push_cast; ring, ← cast9]
    omega
  have hw9 := (d3 w).mp hw
  have htv9 : 3 * ((t : ZMod 9) - v) = 0 := by
    have := (d3 (t - v)).mp htv; push_cast at this; exact this
  have hv9 : 3 * (v : ZMod 9) ≠ 0 := fun h => hv ((d3 v).mpr h)
  obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ := key (t : ZMod 9) (v : ZMod 9) (w : ZMod 9) hw9 htv9 hv9
  have eN : ((nrm (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3) : ℤ) : ZMod 9) =
      nrm ((t : ZMod 9) ^ 3 + (v : ZMod 9) ^ 3) ((t : ZMod 9) ^ 3 + 14440 * (w : ZMod 9) ^ 3) := by
    simp only [nrm]; push_cast; ring
  have eV := (trip_cast (S := ZMod 9) t v w).1
  refine ⟨⟨(d3 _).mpr (by rw [eN]; exact n1), fun h => n2 (by rw [← eN]; exact (cast9 _).mp h)⟩,
    ⟨(d3 _).mpr (by rw [eV]; exact m1), fun h => m2 (by rw [← eV]; exact (cast9 _).mp h)⟩⟩

/-- **Gain.** For a primitive point of `H₂` with `w ≠ 0`, `v₃(v(ΦP)) = 1` and
`v₃(w(ΦP)) = v₃(w) + 2`. -/
lemma trip_val {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0) :
    (trip t v w).2.1 ≠ 0 ∧ padicValInt 3 (trip t v w).2.1 = 1 ∧ (trip t v w).2.2 ≠ 0 ∧
      padicValInt 3 (trip t v w).2.2 = padicValInt 3 w + 2 := by
  obtain ⟨h3w, htv⟩ := three_dvd hH
  obtain ⟨hv, ht⟩ := not_three_dvd hprim hH
  obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ := trip_mod9 h3w htv hv
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero 3)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero 3)
  have hN0 : nrm (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3) ≠ 0 := by
    intro h; exact n2 (by rw [h]; exact dvd_zero 9)
  have hV0 : (trip t v w).2.1 ≠ 0 := by
    intro h; exact m2 (by rw [h]; exact dvd_zero 9)
  have hW : (trip t v w).2.2 = nrm (t ^ 3 + v ^ 3) (t ^ 3 + 14440 * w ^ 3) * (3 * t * v * w) := rfl
  have h3t : (3 : ℤ) * t ≠ 0 := mul_ne_zero (by norm_num) ht0
  have h3tv : (3 : ℤ) * t * v ≠ 0 := mul_ne_zero h3t hv0
  have h3tvw : (3 : ℤ) * t * v * w ≠ 0 := mul_ne_zero h3tv hw
  refine ⟨hV0, val_one m1 m2, by rw [hW]; exact mul_ne_zero hN0 h3tvw, ?_⟩
  rw [hW, padicValInt.mul hN0 h3tvw, val_one n1 n2, padicValInt.mul h3tv hw,
    padicValInt.mul h3t hv0, padicValInt.mul (by norm_num) ht0, val_three, val_zero ht,
    val_zero hv]
  ring

/-- The measure `v₃(w)` drops along `Φ`. -/
lemma measure_drop {t v w t₀ v₀ w₀ : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0)
    (hprim₀ : Primitive t₀ v₀ w₀)
    (hH₀ : t₀ ^ 3 - v₀ ^ 3 - 30 * t₀ * v₀ * w₀ = 14440 * w₀ ^ 3) (hw₀ : w₀ ≠ 0)
    (hrel : (trip t₀ v₀ w₀).2.1 * w = (trip t₀ v₀ w₀).2.2 * v ∨
      (trip t₀ v₀ w₀).2.1 * w = -((trip t₀ v₀ w₀).2.2 * t)) :
    padicValInt 3 w₀ < padicValInt 3 w := by
  obtain ⟨hV0, hV, hW0, hW⟩ := trip_val hprim₀ hH₀ hw₀
  obtain ⟨hv, ht⟩ := not_three_dvd hprim hH
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero 3)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero 3)
  have lhs : padicValInt 3 ((trip t₀ v₀ w₀).2.1 * w) = 1 + padicValInt 3 w := by
    rw [padicValInt.mul hV0 hw, hV]
  rcases hrel with h | h
  · have rhs : padicValInt 3 ((trip t₀ v₀ w₀).2.2 * v) = padicValInt 3 w₀ + 2 := by
      rw [padicValInt.mul hW0 hv0, hW, val_zero hv, add_zero]
    rw [h, rhs] at lhs
    omega
  · have rhs : padicValInt 3 (-((trip t₀ v₀ w₀).2.2 * t)) = padicValInt 3 w₀ + 2 := by
      have hneg : padicValInt 3 (-((trip t₀ v₀ w₀).2.2 * t)) =
          padicValInt 3 ((trip t₀ v₀ w₀).2.2 * t) := by simp [padicValInt]
      rw [hneg, padicValInt.mul hW0 ht0, hW, val_zero ht, add_zero]
    rw [h, rhs] at lhs
    omega

/-! ## From rational points to primitive integer points -/

lemma int_of_rat {a b d : ℚ} (hd : d ≠ 0)
    (hH : a ^ 3 - b ^ 3 - 30 * a * b * d = 14440 * d ^ 3) :
    ∃ (t v w : ℤ) (k : ℚ), Primitive t v w ∧
      t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3 ∧ w ≠ 0 ∧
      (t : ℚ) = k * a ∧ (v : ℚ) = k * b ∧ (w : ℚ) = k * d := by
  have hN : ((a.den : ℚ) * b.den * d.den) ≠ 0 := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (A : ℚ) = ((a.den : ℚ) * b.den * d.den) * a :=
    ⟨_, num_den_mul a b.den d.den⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (B : ℚ) = ((a.den : ℚ) * b.den * d.den) * b :=
    ⟨b.num * a.den * d.den, by rw [num_den_mul]; ring⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (D : ℚ) = ((a.den : ℚ) * b.den * d.den) * d :=
    ⟨d.num * a.den * b.den, by rw [num_den_mul]; ring⟩
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Int.cast_zero] at hD; exact mul_ne_zero hN hd hD.symm
  have hint : A ^ 3 - B ^ 3 - 30 * A * B * D = 14440 * D ^ 3 := by
    have : ((A ^ 3 - B ^ 3 - 30 * A * B * D : ℤ) : ℚ) = ((14440 * D ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB, hD]
      linear_combination ((a.den : ℚ) * b.den * d.den) ^ 3 * hH
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ := exists_primitive A B D hD0
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast at hA hB hD
  refine ⟨t, v, w, ((a.den : ℚ) * b.den * d.den) / g, hprim, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 30 * t * v * w) = g ^ 3 * (14440 * w ^ 3) := by
      linear_combination hint
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · rintro rfl; exact hD0 (by ring)
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hA
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hB
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hD

/-- A rational point `P''` of `H₂` with `Φ(P'') = κ·P'` or `κ·ι(P')` gives a primitive integer
point with smaller `v₃(w)`. -/
lemma step_of_rat {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0)
    {a b d κ : ℚ} (hd : d ≠ 0) (hHq : a ^ 3 - b ^ 3 - 30 * a * b * d = 14440 * d ^ 3)
    (hrel : trip a b d = smul3 κ ((t : ℚ), (v : ℚ), (w : ℚ)) ∨
      trip a b d = smul3 κ (iota ((t : ℚ), (v : ℚ), (w : ℚ)))) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 30 * t' * v' * w' = 14440 * w' ^ 3 ∧ w' ≠ 0 ∧
      padicValInt 3 w' < padicValInt 3 w := by
  obtain ⟨t₀, v₀, w₀, k, hprim₀, hH₀, hw₀, ht, hv, hw'⟩ := int_of_rat hd hHq
  refine ⟨t₀, v₀, w₀, hprim₀, hH₀, hw₀, measure_drop hprim hH hw hprim₀ hH₀ hw₀ ?_⟩
  have htrip : trip (t₀ : ℚ) (v₀ : ℚ) (w₀ : ℚ) = smul3 (k ^ 9) (trip a b d) := by
    rw [ht, hv, hw', trip_smul]
  obtain ⟨eV, eW⟩ := trip_cast (S := ℚ) t₀ v₀ w₀
  rcases hrel with h | h
  · left
    have : (((trip t₀ v₀ w₀).2.1 * w : ℤ) : ℚ) = (((trip t₀ v₀ w₀).2.2 * v : ℤ) : ℚ) := by
      push_cast
      rw [eV, eW, htrip, h]
      simp only [smul3]
      ring
    exact_mod_cast this
  · right
    have : (((trip t₀ v₀ w₀).2.1 * w : ℤ) : ℚ) = ((-((trip t₀ v₀ w₀).2.2 * t) : ℤ) : ℚ) := by
      push_cast
      rw [eV, eW, htrip, h]
      simp only [smul3, iota]
      ring
    exact_mod_cast this

/-! ## The link -/

/-- `φ` of the `D₁`-point attached to `L₁ = s(√−3)^j γ³` is `3^j s² N(γ)³·(t, v, w)`. -/
lemma phi_dual {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    phi ((dualF s γ j : ℤ) : ℚ) (dualG s γ j : ℚ) (w : ℚ) =
      smul3 ((3 ^ (j : ℕ) * s ^ 2 * znorm γ ^ 3 : ℤ) : ℚ) ((t : ℚ), (v : ℚ), (w : ℚ)) := by
  have h1 : v - 10 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 10 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      10 * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · simp only [phi, smul3, nrm, cz0, cz1, dualF, dualG, zmul, zcube, sqrt3pow, znorm,
      Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
  · simp only [phi, smul3, nrm, cz0, cz1, dualF, dualG, zmul, zcube, sqrt3pow, znorm,
      Prod.mk.injEq]
    push_cast
    refine ⟨by ring, by ring, by ring⟩
  · omega

/-- Class `1`: `U = r³` gives `P'' = (r : X/r : 1)` with `φ̂(P'') = (X, Y)`. -/
lemma class_one {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) (hX : X ≠ 0)
    (hr : Y + 15 * X + 7220 = r ^ 3) :
    ∃ b : ℚ, r ^ 3 - b ^ 3 - 30 * r * b * 1 = 14440 * 1 ^ 3 ∧
      trip r b 1 = phi (2 * Y) (Y + 15 * X + 3 * 7220) (3 * X) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 15 * X - 7220) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨b, rfl⟩ : ∃ b, X = b * r := ⟨X / r, (div_mul_cancel₀ X hr0).symm⟩
  have hHb : r ^ 3 - b ^ 3 - 30 * r * b * 1 = 14440 * 1 ^ 3 := by
    have key : r ^ 3 * (r ^ 3 - b ^ 3 - 30 * r * b * 1 - 14440 * 1 ^ 3) = 0 := by
      linear_combination h - (Y + r ^ 3 - 15 * (b * r) - 7220) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hr0
    · linear_combination h0
  exact ⟨b, hHb, phi_congr (by linear_combination -2 * hr - hHb) (by linear_combination -hr)
    (by ring)⟩

/-- Class `2b`: `U = 2b·r³` gives `P'' = (r : 1 : X/(2br))`; `φ̂(P'')` is the swap of the
`D₁`-coordinates of `(X, Y)`. -/
lemma class_two {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) (hX : X ≠ 0)
    (hr : Y + 15 * X + 7220 = 14440 * r ^ 3) :
    ∃ d : ℚ, d ≠ 0 ∧ r ^ 3 - 1 ^ 3 - 30 * r * 1 * d = 14440 * d ^ 3 ∧
      trip r 1 d = smul3 ((1 / 14440) ^ 3)
        (iota (phi (2 * Y) (Y + 15 * X + 3 * 7220) (3 * X))) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 15 * X - 7220) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hD : (14440 : ℚ) * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  obtain ⟨d, rfl⟩ : ∃ d, X = 14440 * r * d := ⟨X / (14440 * r), by rw [mul_div_cancel₀ X hD]⟩
  have hd : d ≠ 0 := by rintro rfl; exact hX (by ring)
  have hHd : r ^ 3 - 1 ^ 3 - 30 * r * 1 * d = 14440 * d ^ 3 := by
    have key : (14440 : ℚ) ^ 2 * r ^ 3 * (r ^ 3 - 1 ^ 3 - 30 * r * 1 * d - 14440 * d ^ 3) = 0 := by
      linear_combination h - (14440 * r ^ 3 + (Y + 15 * (14440 * r * d) + 7220) - 14440 -
        30 * (14440 * r * d)) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0))
    · linear_combination h0
  refine ⟨d, hd, hHd, ?_⟩
  rw [← phi_swap, ← phi_smul]
  exact phi_congr (by linear_combination (-1 / 14440 : ℚ) * hr)
    (by linear_combination (-1 / 7220 : ℚ) * hr - hHd) (by ring)

/-- Class `(2b)²`: the class `2b` construction for `(X, −Y)`; `φ` commutes with negation. -/
lemma class_three {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) (hX : X ≠ 0)
    (hr : Y + 15 * X + 7220 = 14440 ^ 2 * r ^ 3) :
    ∃ r' d : ℚ, d ≠ 0 ∧ r' ^ 3 - 1 ^ 3 - 30 * r' * 1 * d = 14440 * d ^ 3 ∧
      trip r' 1 d = smul3 ((1 / 14440) ^ 3) (phi (2 * Y) (Y + 15 * X + 3 * 7220) (3 * X)) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 15 * X - 7220) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hDr : (14440 : ℚ) ^ 2 * r ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0)
  have key : (14440 ^ 2 * r ^ 3) * (-Y + 15 * X + 7220) = -X ^ 3 := by
    linear_combination (Y - 15 * X - 7220) * hr - h
  have hr' : -Y + 15 * X + 7220 = 14440 * (-X / (14440 * r)) ^ 3 := by
    have e : (14440 : ℚ) * (-X / (14440 * r)) ^ 3 = -X ^ 3 / (14440 ^ 2 * r ^ 3) := by
      field_simp
    rw [e, eq_div_iff hDr]
    linear_combination key
  obtain ⟨d, hd, hHd, htrip⟩ := class_two (Y := -Y) (by rw [neg_sq]; exact h) hX hr'
  refine ⟨_, d, hd, hHd, ?_⟩
  rw [htrip]
  have e : phi (2 * -Y) (-Y + 15 * X + 3 * 7220) (3 * X) =
      iota (phi (2 * Y) (Y + 15 * X + 3 * 7220) (3 * X)) := by
    rw [← phi_neg]
    exact phi_congr (by ring) (by ring) rfl
  rw [e, iota_iota]

/-- **One descent step.** Every primitive point of `H₂` with `w ≠ 0` yields one with smaller
`v₃(w)`. -/
theorem descent_step {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3) (hw : w ≠ 0) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 30 * t' * v' * w' = 14440 * w' ^ 3 ∧ w' ≠ 0 ∧
      padicValInt 3 w' < padicValInt 3 w := by
  obtain ⟨s, γ, j, hdec⟩ := SuppliedSecondDescentFactorization.dualDescent t v w hprim hH hw
  have hℓ := ell_ne_zero hH hdec hw
  have hℓq : (ell s γ j w : ℚ) ≠ 0 := by exact_mod_cast hℓ
  have hE := E_point hH hdec hℓ
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hX : EX s γ j w ≠ 0 := by
    rw [EX]
    exact div_ne_zero (mul_ne_zero (by norm_num) hwq) hℓq
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, μ = -43320 / (ell s γ j w : ℚ) := ⟨_, rfl⟩
  have hμℓ : μ * ((dualF s γ j : ℚ) - 2 * dualG s γ j + 10 * w) = -43320 := by
    have hell : (ell s γ j w : ℚ) = (dualF s γ j : ℚ) - 2 * dualG s γ j + 10 * w := by
      simp only [ell]; push_cast; ring
    rw [← hell, hμ]
    field_simp
  have hF : 2 * EY s γ j w = μ * (dualF s γ j : ℚ) := by rw [EY, hμ]; ring
  have hM : 3 * EX s γ j w = μ * (w : ℚ) := by rw [EX, hμ]; ring
  have hG : EY s γ j w + 15 * EX s γ j w + 3 * 7220 = μ * (dualG s γ j : ℚ) := by
    linear_combination (1 / 2 : ℚ) * hF + 5 * hM + (1 / 2 : ℚ) * hμℓ
  have hQ : phi (2 * EY s γ j w) (EY s γ j w + 15 * EX s γ j w + 3 * 7220) (3 * EX s γ j w) =
      smul3 (μ ^ 3 * ((3 ^ (j : ℕ) * s ^ 2 * znorm γ ^ 3 : ℤ) : ℚ))
        ((t : ℚ), (v : ℚ), (w : ℚ)) := by
    rw [hF, hG, hM, phi_smul, phi_dual hdec, smul3_smul3]
  obtain ⟨r, hr | hr | hr⟩ := SuppliedSecondDescentAlpha.alpha_class hE hX
  · obtain ⟨b, hHb, htrip⟩ := class_one hE hX hr
    exact step_of_rat hprim hH hw one_ne_zero hHb (Or.inl (by rw [htrip, hQ]))
  · obtain ⟨d, hd, hHd, htrip⟩ := class_two hE hX hr
    exact step_of_rat hprim hH hw hd hHd
      (Or.inr (by rw [htrip, hQ, iota_smul3, smul3_smul3]))
  · obtain ⟨r', d, hd, hHd, htrip⟩ := class_three hE hX hr
    exact step_of_rat hprim hH hw hd hHd (Or.inl (by rw [htrip, hQ, smul3_smul3]))

/-! ## Termination and the exclusion -/

/-- `H₂ : t³ − v³ − 30tvw = 14440 w³` has only the rational point `(1 : 1 : 0)`. -/
def HesseOnlyPoint : Prop :=
  ∀ t v w : ℤ, t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3 → w = 0

/-- **`HesseOnlyPoint` for 19/5**, by infinite descent on `v₃(w)`. -/
theorem hesseOnlyPoint : HesseOnlyPoint := by
  have key : ∀ n : ℕ, ∀ t v w : ℤ, Primitive t v w →
      t ^ 3 - v ^ 3 - 30 * t * v * w = 14440 * w ^ 3 → w ≠ 0 → padicValInt 3 w ≠ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t v w hprim hH hw hn
      obtain ⟨t', v', w', hprim', hH', hw', hlt⟩ := descent_step hprim hH hw
      exact ih (padicValInt 3 w') (hn ▸ hlt) t' v' w' hprim' hH' hw' rfl
  intro t v w hH
  by_contra hw
  obtain ⟨g, t₀, v₀, w₀, hg, rfl, rfl, rfl, hprim⟩ := exists_primitive t v w hw
  have hw₀ : w₀ ≠ 0 := by rintro rfl; exact hw (by ring)
  have hH₀ : t₀ ^ 3 - v₀ ^ 3 - 30 * t₀ * v₀ * w₀ = 14440 * w₀ ^ 3 := by
    have h3 : g ^ 3 * (t₀ ^ 3 - v₀ ^ 3 - 30 * t₀ * v₀ * w₀) = g ^ 3 * (14440 * w₀ ^ 3) := by
      linear_combination hH
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  exact key _ t₀ v₀ w₀ hprim hH₀ hw₀ rfl

/-- Every rational point of `Y² = X³ + (15X + 7220)²` has `X = 0`. -/
theorem x_eq_zero (X Y : ℚ) (h : Y ^ 2 = X ^ 3 + (15 * X + 7220) ^ 2) : X = 0 := by
  by_contra hX
  have hno : ∀ a b d : ℚ, d ≠ 0 → a ^ 3 - b ^ 3 - 30 * a * b * d = 14440 * d ^ 3 → False := by
    intro a b d hd hHq
    obtain ⟨t, v, w, k, -, hH, hw, -⟩ := int_of_rat hd hHq
    exact hw (hesseOnlyPoint t v w hH)
  obtain ⟨r, hr | hr | hr⟩ := SuppliedSecondDescentAlpha.alpha_class h hX
  · obtain ⟨b, hHb, -⟩ := class_one h hX hr
    exact hno r b 1 one_ne_zero hHb
  · obtain ⟨d, hd, hHd, -⟩ := class_two h hX hr
    exact hno r 1 d hd hHd
  · obtain ⟨r', d, hd, hHd, -⟩ := class_three h hX hr
    exact hno r' 1 d hd hHd

/-- `¬ PositivePoint 19 5`. -/
theorem not_positivePoint : ¬ RectangleQuotient.PositivePoint 19 5 := by
  rintro ⟨X, Y, hX, hY⟩
  exact hX.ne' (x_eq_zero X Y (by linear_combination hY))

/-- No marked point at ratio 19/5. -/
theorem no_mark (r : ℚ) : ¬ RectangleQuotient.IsMark 19 5 r := fun hr =>
  not_positivePoint (SuppliedShapeExclusion.mark_point (by norm_num) hr)

/-- **The second supplied table is not realizable** at any positive rational scale and base. -/
theorem second_not_realizable : ¬ ShapeTranslate.Realizable ShapeTranslate.secondOffsets :=
  SuppliedShapeExclusion.second_excluded (Or.inl no_mark)

end OMA.SemiMagicCubes.SuppliedSecondDescent

#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.E_point
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.three_dvd
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.trip_val
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.descent_step
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.hesseOnlyPoint
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.x_eq_zero
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.not_positivePoint
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.no_mark
#print axioms OMA.SemiMagicCubes.SuppliedSecondDescent.second_not_realizable
