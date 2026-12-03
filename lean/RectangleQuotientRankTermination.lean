import RectangleQuotientRankFactorization
import RectangleQuotientRankDescent
import RectangleQuotientRankScale

/-!
# `HesseOnlyPoint` by 3-adic termination

The 3-isogeny descent for `H : t³ − v³ − 402tvw = 2c w³` (`2c = 2228303971544`) closes without
heights and without a group law.

* `three_dvd`: every integer point of `H` has `3 ∣ w` and `t ≡ v (mod 3)`, by reduction mod 9.
  So every rational point is 3-adically close to the origin `(1 : 1 : 0)`.
* `trip`: an explicit map `Φ = φ ∘ φ̂ : H → H`.
  - `φ̂(t : v : w) = (t³ + v³ : t³ + 2cw³ : 3tvw)` in the coordinates
    `(F, G, M) = (2Y, Y + 201X + 3c, 3X)` of the cubic model `D₁` of `E`.
  - `φ(F : G : M) = (c₁ − c₀ − 134w : c₀ + 134w : w)` with `c₀ + c₁ζ = (F + Gζ)³` and
    `w = N(F + Gζ)·M`.
* `trip_val` (**gain**): for a primitive point, `v₃(w(ΦP)) = v₃(w) + 2` and `v₃(v(ΦP)) = 1`.
  After removing the common factor 3, the valuation of `w` rises by exactly one.
* `descent_step` (**link**): the φ-descent (`dualDescent`, unconditional) and the α-descent
  (`int_class`) give, for every primitive point `P'` with `w ≠ 0`, a rational point `P''` with
  `Φ(P'') = κ·P'` or `κ·ι(P')`, where `ι(t : v : w) = (−v : −t : w)`. The three `α` classes
  enter through `phi_swap` and `phi_neg`, which are translation by the 3-torsion on the `D₁` side.
  Hence `v₃(w(P'')) = v₃(w(P')) − 1`.
* `hesseOnlyPoint : HesseOnlyPoint` follows by infinite descent on `v₃(w)`. The corollaries are
  the unconditional versions of the `RectangleQuotientRank` and `RectangleQuotientRankScale`
  results.
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRankTermination

open RectangleQuotientRankDual RectangleQuotientRank RectangleQuotientRankDescent

/-! ## The maps `φ`, `φ̂` and `Φ` -/

section Maps

variable {R : Type*} [CommRing R]

/-- `N(F + Gζ)`. -/
def nrm (F G : R) : R := F ^ 2 - F * G + G ^ 2

/-- `(F + Gζ)³ = cz0 + cz1·ζ`. -/
def cz0 (F G : R) : R := F ^ 3 + G ^ 3 - 3 * F * G ^ 2

def cz1 (F G : R) : R := 3 * F ^ 2 * G - 3 * F * G ^ 2

/-- `φ : D₁ → H`. -/
def phi (F G M : R) : R × R × R :=
  (cz1 F G - cz0 F G - 134 * (nrm F G * M), cz0 F G + 134 * (nrm F G * M), nrm F G * M)

/-- `Φ = φ ∘ φ̂ : H → H`. -/
def trip (t v w : R) : R × R × R :=
  phi (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3) (3 * t * v * w)

def smul3 (μ : R) (p : R × R × R) : R × R × R := (μ * p.1, μ * p.2.1, μ * p.2.2)

/-- `ι(t : v : w) = (−v : −t : w)`, the negation of `H`. -/
def iota (p : R × R × R) : R × R × R := (-p.2.1, -p.1, p.2.2)

lemma phi_congr {F G M F' G' M' : R} (h1 : F = F') (h2 : G = G') (h3 : M = M') :
    phi F G M = phi F' G' M' := by
  rw [h1, h2, h3]

lemma phi_smul (μ F G M : R) : phi (μ * F) (μ * G) (μ * M) = smul3 (μ ^ 3) (phi F G M) := by
  simp only [phi, smul3, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `F + Gζ ↦ G + Fζ = ζ·conj(F + Gζ)` conjugates `(F + Gζ)³`. -/
lemma phi_swap (F G M : R) : phi G F M = iota (phi F G M) := by
  simp only [phi, iota, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- Negation on `E`: `F + Gζ ↦ ζ²·conj(F + Gζ)`. -/
lemma phi_neg (F G M : R) : phi (-F) (G - F) M = iota (phi F G M) := by
  simp only [phi, iota, nrm, cz0, cz1, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma iota_smul3 (μ : R) (p : R × R × R) : iota (smul3 μ p) = smul3 μ (iota p) := by
  obtain ⟨a, b, c⟩ := p
  simp [iota, smul3]

lemma iota_iota (p : R × R × R) : iota (iota p) = p := by
  obtain ⟨a, b, c⟩ := p
  simp [iota]

lemma smul3_smul3 (a b : R) (p : R × R × R) : smul3 a (smul3 b p) = smul3 (a * b) p := by
  obtain ⟨x, y, z⟩ := p
  simp only [smul3, Prod.mk.injEq]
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

/-! ## 3-adic structure -/

/-- Every integer point of `H` has `3 ∣ w` and `3 ∣ t − v`. -/
lemma three_dvd {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) :
    (3 : ℤ) ∣ w ∧ (3 : ℤ) ∣ t - v := by
  have key : ∀ a b d : ZMod 9, a ^ 3 - b ^ 3 - 402 * a * b * d = 2228303971544 * d ^ 3 →
      3 * d = 0 ∧ 3 * (a - b) = 0 := by decide +kernel
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) hH
  push_cast at h9
  obtain ⟨h1, h2⟩ := key _ _ _ h9
  have e1 : ((3 * w : ℤ) : ZMod 9) = 0 := by push_cast; exact h1
  have e2 : ((3 * (t - v) : ℤ) : ZMod 9) = 0 := by push_cast; exact h2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e1 e2
  push_cast at e1 e2
  constructor <;> omega

/-- A primitive point of `H` has `3 ∤ v` and `3 ∤ t`. -/
lemma not_three_dvd {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) :
    ¬ (3 : ℤ) ∣ v ∧ ¬ (3 : ℤ) ∣ t := by
  obtain ⟨hw, htv⟩ := three_dvd hH
  have hv : ¬ (3 : ℤ) ∣ v := fun hv => hprim 3 Nat.prime_three (by
    push_cast
    exact ⟨by simpa using dvd_add htv hv, hv, hw⟩)
  exact ⟨hv, fun ht => hv (by simpa using dvd_sub ht htv)⟩

lemma val_zero {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : padicValInt 3 n = 0 :=
  padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)

lemma val_three : padicValInt 3 (3 : ℤ) = 1 := by
  have := padicValInt.self (p := 3) (by norm_num)
  exact_mod_cast this

lemma val_one {n : ℤ} (h3 : (3 : ℤ) ∣ n) (h9 : ¬ (9 : ℤ) ∣ n) : padicValInt 3 n = 1 := by
  obtain ⟨m, rfl⟩ := h3
  have hm : ¬ (3 : ℤ) ∣ m := fun ⟨k, hk⟩ => h9 ⟨k, by rw [hk]; ring⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 3)
  rw [padicValInt.mul (by norm_num) hm0, val_zero hm, add_zero, val_three]

/-- The residues mod 9 behind the gain. -/
lemma trip_mod9 {t v w : ℤ} (hw : (3 : ℤ) ∣ w) (htv : (3 : ℤ) ∣ t - v) (hv : ¬ (3 : ℤ) ∣ v) :
    ((3 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3) ∧
      ¬ (9 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3)) ∧
    ((3 : ℤ) ∣ (trip t v w).2.1 ∧ ¬ (9 : ℤ) ∣ (trip t v w).2.1) := by
  have key : ∀ a b d : ZMod 9, 3 * d = 0 → 3 * (a - b) = 0 → 3 * b ≠ 0 →
      (3 * nrm (a ^ 3 + b ^ 3) (a ^ 3 + 2228303971544 * d ^ 3) = 0 ∧
        nrm (a ^ 3 + b ^ 3) (a ^ 3 + 2228303971544 * d ^ 3) ≠ 0) ∧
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
  have eN : ((nrm (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3) : ℤ) : ZMod 9) =
      nrm ((t : ZMod 9) ^ 3 + (v : ZMod 9) ^ 3)
        ((t : ZMod 9) ^ 3 + 2228303971544 * (w : ZMod 9) ^ 3) := by
    simp only [nrm]; push_cast; ring
  have eV := (trip_cast (S := ZMod 9) t v w).1
  refine ⟨⟨(d3 _).mpr (by rw [eN]; exact n1), fun h => n2 (by rw [← eN]; exact (cast9 _).mp h)⟩,
    ⟨(d3 _).mpr (by rw [eV]; exact m1), fun h => m2 (by rw [← eV]; exact (cast9 _).mp h)⟩⟩

/-- **Gain.** For a primitive point of `H` with `w ≠ 0`, `v₃(v(ΦP)) = 1` and
`v₃(w(ΦP)) = v₃(w) + 2`. -/
lemma trip_val {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0) :
    (trip t v w).2.1 ≠ 0 ∧ padicValInt 3 (trip t v w).2.1 = 1 ∧ (trip t v w).2.2 ≠ 0 ∧
      padicValInt 3 (trip t v w).2.2 = padicValInt 3 w + 2 := by
  obtain ⟨h3w, htv⟩ := three_dvd hH
  obtain ⟨hv, ht⟩ := not_three_dvd hprim hH
  obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ := trip_mod9 h3w htv hv
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero 3)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero 3)
  have hN0 : nrm (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3) ≠ 0 := by
    intro h; exact n2 (by rw [h]; exact dvd_zero 9)
  have hV0 : (trip t v w).2.1 ≠ 0 := by
    intro h; exact m2 (by rw [h]; exact dvd_zero 9)
  have hW : (trip t v w).2.2 = nrm (t ^ 3 + v ^ 3) (t ^ 3 + 2228303971544 * w ^ 3) *
      (3 * t * v * w) := rfl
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
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0)
    (hprim₀ : Primitive t₀ v₀ w₀)
    (hH₀ : t₀ ^ 3 - v₀ ^ 3 - 402 * t₀ * v₀ * w₀ = 2228303971544 * w₀ ^ 3) (hw₀ : w₀ ≠ 0)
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
    (hH : a ^ 3 - b ^ 3 - 402 * a * b * d = 2228303971544 * d ^ 3) :
    ∃ (t v w : ℤ) (k : ℚ), Primitive t v w ∧
      t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3 ∧ w ≠ 0 ∧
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
  have hint : A ^ 3 - B ^ 3 - 402 * A * B * D = 2228303971544 * D ^ 3 := by
    have : ((A ^ 3 - B ^ 3 - 402 * A * B * D : ℤ) : ℚ) = ((2228303971544 * D ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB, hD]
      linear_combination ((a.den : ℚ) * b.den * d.den) ^ 3 * hH
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ := exists_primitive A B D hD0
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast at hA hB hD
  refine ⟨t, v, w, ((a.den : ℚ) * b.den * d.den) / g, hprim, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 402 * t * v * w) = g ^ 3 * (2228303971544 * w ^ 3) := by
      linear_combination hint
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · rintro rfl; exact hD0 (by ring)
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hA
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hB
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hD

/-- A rational point `P''` of `H` with `Φ(P'') = κ·P'` or `κ·ι(P')` gives a primitive integer
point with smaller `v₃(w)`. -/
lemma step_of_rat {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0)
    {a b d κ : ℚ} (hd : d ≠ 0) (hHq : a ^ 3 - b ^ 3 - 402 * a * b * d = 2228303971544 * d ^ 3)
    (hrel : trip a b d = smul3 κ ((t : ℚ), (v : ℚ), (w : ℚ)) ∨
      trip a b d = smul3 κ (iota ((t : ℚ), (v : ℚ), (w : ℚ)))) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 402 * t' * v' * w' = 2228303971544 * w' ^ 3 ∧ w' ≠ 0 ∧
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

/-! ## The link: `Φ(P'') = κ·P'` or `κ·ι(P')` -/

/-- `φ` of the `D₁`-point attached to `L₁ = s(√−3)^j γ³` is `3^j s² N(γ)³·(t, v, w)`. -/
lemma phi_dual {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    phi ((dualF s γ j : ℤ) : ℚ) (dualG s γ j : ℚ) (w : ℚ) =
      smul3 ((3 ^ (j : ℕ) * s ^ 2 * znorm γ ^ 3 : ℤ) : ℚ) ((t : ℚ), (v : ℚ), (w : ℚ)) := by
  have h1 : v - 134 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 134 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      134 * w := by linarith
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

/-- `ℓ₂ ≠ 0`: on `D₁`, `ℓ₂ = 0` forces `M = 0`. -/
lemma ell_ne_zero {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3)
    (hdec : L1 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) (hw : w ≠ 0) :
    ell s γ j w ≠ 0 := by
  intro h0
  have hD : D1 (dualF s γ j) (dualG s γ j) w = 0 := by rw [D1_eq hdec]; linarith
  have hid : ell s γ j w * (9 * 1114151985772 ^ 2 * dualF s γ j ^ 2) +
      8 * 1114151985772 ^ 3 * w ^ 3 -
      ell s γ j w * (1114151985772 ^ 2 * (-402 * w + ell s γ j w) ^ 2) =
      -4 * 1114151985772 ^ 2 * D1 (dualF s γ j) (dualG s γ j) w := by
    simp only [ell, D1]; ring
  rw [h0, hD] at hid
  have h8 : (8 * 1114151985772 ^ 3 : ℤ) * w ^ 3 = 0 := by linear_combination hid
  exact hw (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp h8).resolve_left (by norm_num)))

/-- The `α`-class of an affine point of `E` is `1`, `2c` or `(2c)²` (`int_class`). -/
lemma alpha_class {X Y : ℚ} (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0) :
    ∃ r : ℚ, Y + 201 * X + 1114151985772 = r ^ 3 ∨
      Y + 201 * X + 1114151985772 = 2228303971544 * r ^ 3 ∨
      Y + 201 * X + 1114151985772 = 2228303971544 ^ 2 * r ^ 3 := by
  obtain ⟨x, y, z, hz, hxz, hXx, hYy⟩ := integral_model h
  have hz0 : z ≠ 0 := hz.ne'
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hX
    rw [hXx]
    simp
  have hE := int_eq hzq hXx hYy h
  have hU : Y + 201 * X + 1114151985772 =
      ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) / (z : ℚ) ^ 3 := by
    rw [hXx, hYy, eq_div_iff (pow_ne_zero 3 hzq)]
    push_cast
    field_simp
    ring
  obtain ⟨R, hR | hR | hR⟩ := int_class hx0 hxz hE
  · refine ⟨(R : ℚ) / z, Or.inl ?_⟩
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) = (R : ℚ) ^ 3 := by
      exact_mod_cast hR
    rw [hU, hRq, div_pow]
  · refine ⟨(R : ℚ) / (2 * 278537996443 * z), Or.inr (Or.inl ?_)⟩
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) * 278537996443 ^ 2 =
        (R : ℚ) ^ 3 := by exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (8 * 278537996443 * (z : ℚ) ^ 3) * hRq
  · refine ⟨(R : ℚ) / (4 * 67 * 278537996443 * z), Or.inr (Or.inr ?_)⟩
    have hRq : ((y + z * (201 * x + 1114151985772 * z ^ 2) : ℤ) : ℚ) * 289437253 ^ 2 =
        (R : ℚ) ^ 3 := by exact_mod_cast hR
    rw [hU, div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 3 hzq)
      (pow_ne_zero 3 (mul_ne_zero (by norm_num) hzq))]
    linear_combination (64 * 278537996443 ^ 2 * (z : ℚ) ^ 3) * hRq

/-- Class `1`: `U = r³` gives `P'' = (r : X/r : 1)` with `φ̂(P'') = (X, Y)`. -/
lemma class_one {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = r ^ 3) :
    ∃ b : ℚ, r ^ 3 - b ^ 3 - 402 * r * b * 1 = 2228303971544 * 1 ^ 3 ∧
      trip r b 1 = phi (2 * Y) (Y + 201 * X + 3 * 1114151985772) (3 * X) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨b, rfl⟩ : ∃ b, X = b * r := ⟨X / r, (div_mul_cancel₀ X hr0).symm⟩
  have hHb : r ^ 3 - b ^ 3 - 402 * r * b * 1 = 2228303971544 * 1 ^ 3 := by
    have key : r ^ 3 * (r ^ 3 - b ^ 3 - 402 * r * b * 1 - 2228303971544 * 1 ^ 3) = 0 := by
      linear_combination h - (Y + r ^ 3 - 201 * (b * r) - 1114151985772) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hr0
    · linear_combination h0
  exact ⟨b, hHb, phi_congr (by linear_combination -2 * hr - hHb) (by linear_combination -hr)
    (by ring)⟩

/-- Class `2c`: `U = 2c·r³` gives `P'' = (r : 1 : X/(2cr))`, and `φ̂(P'')` is the swap of the
`D₁`-coordinates of `(X, Y)`. -/
lemma class_two {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = 2228303971544 * r ^ 3) :
    ∃ d : ℚ, d ≠ 0 ∧ r ^ 3 - 1 ^ 3 - 402 * r * 1 * d = 2228303971544 * d ^ 3 ∧
      trip r 1 d = smul3 ((1 / 2228303971544) ^ 3)
        (iota (phi (2 * Y) (Y + 201 * X + 3 * 1114151985772) (3 * X))) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hD : (2228303971544 : ℚ) * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  obtain ⟨d, rfl⟩ : ∃ d, X = 2228303971544 * r * d :=
    ⟨X / (2228303971544 * r), by rw [mul_div_cancel₀ X hD]⟩
  have hd : d ≠ 0 := by rintro rfl; exact hX (by ring)
  have hHd : r ^ 3 - 1 ^ 3 - 402 * r * 1 * d = 2228303971544 * d ^ 3 := by
    have key : (2228303971544 : ℚ) ^ 2 * r ^ 3 *
        (r ^ 3 - 1 ^ 3 - 402 * r * 1 * d - 2228303971544 * d ^ 3) = 0 := by
      linear_combination h - (2228303971544 * r ^ 3 +
        (Y + 201 * (2228303971544 * r * d) + 1114151985772) - 2228303971544 -
        402 * (2228303971544 * r * d)) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0))
    · linear_combination h0
  refine ⟨d, hd, hHd, ?_⟩
  rw [← phi_swap, ← phi_smul]
  exact phi_congr (by linear_combination (-1 / 2228303971544 : ℚ) * hr)
    (by linear_combination (-1 / 1114151985772 : ℚ) * hr - hHd) (by ring)

/-- Class `(2c)²`: the class `2c` construction for `(X, −Y)`, and `φ` commutes with negation. -/
lemma class_three {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) (hX : X ≠ 0)
    (hr : Y + 201 * X + 1114151985772 = 2228303971544 ^ 2 * r ^ 3) :
    ∃ r' d : ℚ, d ≠ 0 ∧ r' ^ 3 - 1 ^ 3 - 402 * r' * 1 * d = 2228303971544 * d ^ 3 ∧
      trip r' 1 d = smul3 ((1 / 2228303971544) ^ 3)
        (phi (2 * Y) (Y + 201 * X + 3 * 1114151985772) (3 * X)) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 201 * X - 1114151985772) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hDr : (2228303971544 : ℚ) ^ 2 * r ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0)
  have key : (2228303971544 ^ 2 * r ^ 3) * (-Y + 201 * X + 1114151985772) = -X ^ 3 := by
    linear_combination (Y - 201 * X - 1114151985772) * hr - h
  have hr' : -Y + 201 * X + 1114151985772 =
      2228303971544 * (-X / (2228303971544 * r)) ^ 3 := by
    have e : (2228303971544 : ℚ) * (-X / (2228303971544 * r)) ^ 3 =
        -X ^ 3 / (2228303971544 ^ 2 * r ^ 3) := by
      field_simp
    rw [e, eq_div_iff hDr]
    linear_combination key
  obtain ⟨d, hd, hHd, htrip⟩ := class_two (Y := -Y) (by rw [neg_sq]; exact h) hX hr'
  refine ⟨_, d, hd, hHd, ?_⟩
  rw [htrip]
  have e : phi (2 * -Y) (-Y + 201 * X + 3 * 1114151985772) (3 * X) =
      iota (phi (2 * Y) (Y + 201 * X + 3 * 1114151985772) (3 * X)) := by
    rw [← phi_neg]
    exact phi_congr (by ring) (by ring) rfl
  rw [e, iota_iota]

/-- **One descent step.** Every primitive point of `H` with `w ≠ 0` yields one with smaller
`v₃(w)`. -/
theorem descent_step {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3) (hw : w ≠ 0) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 402 * t' * v' * w' = 2228303971544 * w' ^ 3 ∧ w' ≠ 0 ∧
      padicValInt 3 w' < padicValInt 3 w := by
  obtain ⟨s, γ, j, hdec⟩ := RectangleQuotientRankFactorization.dualDescent t v w hprim hH hw
  have hℓ := ell_ne_zero hH hdec hw
  have hℓq : (ell s γ j w : ℚ) ≠ 0 := by exact_mod_cast hℓ
  have hE := E_point hH hdec hℓ
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hX : EX s γ j w ≠ 0 := by
    rw [EX]
    exact div_ne_zero (mul_ne_zero (by norm_num) hwq) hℓq
  -- the `D₁`-coordinates of the image point are `μ·(F, G, w)`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, μ = -6 * 1114151985772 / (ell s γ j w : ℚ) := ⟨_, rfl⟩
  have hμℓ : μ * ((dualF s γ j : ℚ) - 2 * dualG s γ j + 134 * w) = -6 * 1114151985772 := by
    have hell : (ell s γ j w : ℚ) = (dualF s γ j : ℚ) - 2 * dualG s γ j + 134 * w := by
      simp only [ell]; push_cast; ring
    rw [← hell, hμ]
    field_simp
  have hF : 2 * EY s γ j w = μ * (dualF s γ j : ℚ) := by rw [EY, hμ]; ring
  have hM : 3 * EX s γ j w = μ * (w : ℚ) := by rw [EX, hμ]; ring
  have hG : EY s γ j w + 201 * EX s γ j w + 3 * 1114151985772 = μ * (dualG s γ j : ℚ) := by
    linear_combination (1 / 2 : ℚ) * hF + 67 * hM + (1 / 2 : ℚ) * hμℓ
  have hQ : phi (2 * EY s γ j w) (EY s γ j w + 201 * EX s γ j w + 3 * 1114151985772)
      (3 * EX s γ j w) =
      smul3 (μ ^ 3 * ((3 ^ (j : ℕ) * s ^ 2 * znorm γ ^ 3 : ℤ) : ℚ))
        ((t : ℚ), (v : ℚ), (w : ℚ)) := by
    rw [hF, hG, hM, phi_smul, phi_dual hdec, smul3_smul3]
  obtain ⟨r, hr | hr | hr⟩ := alpha_class hE hX
  · obtain ⟨b, hHb, htrip⟩ := class_one hE hX hr
    exact step_of_rat hprim hH hw one_ne_zero hHb (Or.inl (by rw [htrip, hQ]))
  · obtain ⟨d, hd, hHd, htrip⟩ := class_two hE hX hr
    exact step_of_rat hprim hH hw hd hHd
      (Or.inr (by rw [htrip, hQ, iota_smul3, smul3_smul3]))
  · obtain ⟨r', d, hd, hHd, htrip⟩ := class_three hE hX hr
    exact step_of_rat hprim hH hw hd hHd (Or.inl (by rw [htrip, hQ, smul3_smul3]))

/-! ## Termination and the unconditional results -/

/-- **`HesseOnlyPoint` holds**: `E'(ℚ) = {O'}`, by infinite descent on `v₃(w)`. -/
theorem hesseOnlyPoint : HesseOnlyPoint := by
  have key : ∀ n : ℕ, ∀ t v w : ℤ, Primitive t v w →
      t ^ 3 - v ^ 3 - 402 * t * v * w = 2228303971544 * w ^ 3 → w ≠ 0 →
      padicValInt 3 w ≠ n := by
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
  have hH₀ : t₀ ^ 3 - v₀ ^ 3 - 402 * t₀ * v₀ * w₀ = 2228303971544 * w₀ ^ 3 := by
    have h3 : g ^ 3 * (t₀ ^ 3 - v₀ ^ 3 - 402 * t₀ * v₀ * w₀) =
        g ^ 3 * (2228303971544 * w₀ ^ 3) := by linear_combination hH
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  exact key _ t₀ v₀ w₀ hprim hH₀ hw₀ rfl

/-- Every rational point of `Y² = X³ + (201X + 1114151985772)²` has `X = 0`. -/
theorem x_eq_zero (X Y : ℚ) (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) : X = 0 :=
  x_eq_zero_of_hesse hesseOnlyPoint X Y h

/-- No rational point has `X > 0`. -/
theorem not_pos (X Y : ℚ) (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) : ¬ 0 < X :=
  not_pos_of_hesse hesseOnlyPoint X Y h

/-- The affine rational points are exactly `(0, ±c)`. -/
theorem points (X Y : ℚ) (h : Y ^ 2 = X ^ 3 + (201 * X + 1114151985772) ^ 2) :
    X = 0 ∧ (Y = 1114151985772 ∨ Y = -1114151985772) :=
  points_of_hesse hesseOnlyPoint X Y h

/-- `¬ PositivePoint 64477 67`. -/
theorem not_positivePoint : ¬ RectangleQuotient.PositivePoint 64477 67 :=
  RectangleQuotientRankScale.not_positivePoint hesseOnlyPoint

/-- The rectangle of `RectangleQuotient.eight_ratio_point` exists at no positive common scale. -/
theorem eight_scale_excluded {x : Fin 3 → Fin 3 → ℚ} {L : ℚ} (hL : 0 < L) (ha : 0 < x 1 0)
    (hb : x 1 1 ^ 3 = x 1 0 ^ 3 + 240597 * L)
    (hc : x 2 0 ^ 3 = x 1 0 ^ 3 + 231536907 * L)
    (hd : x 2 1 ^ 3 = x 1 0 ^ 3 + 231536907 * L + 240597 * L) : False :=
  RectangleQuotientRankScale.eight_scale_excluded hesseOnlyPoint hL ha hb hc hd

/-- The published eight-cube offsets are not realizable at any positive common scale. -/
theorem eight_not_realizable :
    ¬ ShapeTranslate.Realizable RectangleQuotientRankScale.eightOffsets :=
  RectangleQuotientRankScale.eight_not_realizable hesseOnlyPoint

end OMA.SemiMagicCubes.RectangleQuotientRankTermination

#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.three_dvd
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.trip_val
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.descent_step
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.hesseOnlyPoint
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.x_eq_zero
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.not_positivePoint
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.eight_scale_excluded
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankTermination.eight_not_realizable
