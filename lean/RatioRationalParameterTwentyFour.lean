import RatioRationalParameter

/-!
# Ratio 24: the opposite quotient `E(1, 24)` has no positive point

`RatioRationalParameter.grid_24_of` reduces the exclusion of ratio 24 to
`¬ PositivePoint 1 24`.
* That is the quotient `Y² = X³ + (72X + 96)²`.
* `(X, Y) ↦ (X/4, Y/8)` maps it to `E : y² = x³ + (36x + 12)²`, the curve `Wab (3n) b` with
  `n = b = 12`.

`E` lies outside the 3-adic family, since `v₃(b/9) = −1`. So, as for 19/5
(`SuppliedSecondDescent`), we close the descent by infinite descent on `v₃(w)` over the cover
`H : t³ − v³ − 72tvw = 24w³`.
* **(S1)** `alpha_class`: `Y + 36X + 12 ∈ {1, 24, 24²}·ℚ*³` on every point with `X ≠ 0`.
  This is `delta_val_crit` at every `p ≠ 3`, plus `rat_cube`.
* **(S2)** `dualDescent`: `L₁ = s(√−3)^j γ³` on primitive points of `H`.
  * `κ = 2b − 8n³ = −13800 = −2³·3·5²·23` has no prime `≡ 1 (mod 3)`, so `class_inert` applies.
  * `local3` needs `3 ∤ n`, which fails here. It is replaced by a new 3-adic argument:
    * `nine_dvd`: every primitive point has `9 ∣ t − v` and `3 ∣ w`, so `L₁ ≡ v√−3 (mod 9)`;
    * `local_three`: a kernel table over all residues mod 9 then forces `ζ^0`.
* **Termination** `trip_val`, `measure_drop` and `descent_step`, with `Φ = φ ∘ φ̂` on `H`.
  These are the 19/5 lemmas with `(2n, 2b) = (24, 24)`, and the mod-9 gain table is re-decided.
* `hesseOnlyPoint`, then `x_eq_zero` and `not_positivePoint_1_24`.
* `grid_24`: ratios 24 and 1/24 are impossible in every sorted rational cube grid.
* `minimal_0_1_24`: `0, 1, 24, 25` is a minimal non-realizable offset set.

The other orientation `E(24, 1)` does have a positive point
(`RatioRationalParameter.positivePoint_24_1`). One orientation without a point is enough.
-/

namespace OMA.SemiMagicCubes.RatioRationalParameterTwentyFour

open RectangleQuotientRankDual (zmul zcube zsmul znorm sqrt3pow Primitive)
open RectangleQuotientRankTermination (nrm cz0 cz1 smul3 iota iota_smul3 iota_iota smul3_smul3
  val_zero val_three val_one)
open RatioDescentFamily (f OnH D1 E_point ell_ne_zero class_inert delta_val_crit)
open RatioSplitFamily (cast9 pmul pcube cast9_zmul cast9_zcube three_mul_ne split_of_factors
  cast9_zero)
open RatioThreeDescent (F54 G54 e54 e54_zero' exists_primitive rat_cube)
open RectangleQuotientRank (num_den_mul)

/-! ## (S1) -/

lemma vp_three_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    padicValRat p (3 : ℚ) = 0 := by
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  have hnd : ¬ p ∣ 3 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)
  rw [padicValNat.eq_zero_of_not_dvd hnd]; rfl

/-- **(S1).** On every point of `E` with `X ≠ 0`, `Y + 36X + 12` lies in `{1, 24, 24²}·ℚ*³`. -/
theorem alpha_class {X Y : ℚ} (h : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2) (hX : X ≠ 0) :
    ∃ r : ℚ, Y + 36 * X + 12 = r ^ 3 ∨ Y + 36 * X + 12 = 24 * r ^ 3 ∨
      Y + 36 * X + 12 = 24 ^ 2 * r ^ 3 := by
  have heq : (-Y) ^ 2 = f (3 * 12) 12 X := by simp only [f]; linear_combination h
  have hAB : ((-Y) - 3 * 12 * X - 12) * ((-Y) + 3 * 12 * X + 12) = X ^ 3 := by
    linear_combination h
  have hA : (-Y) - 3 * 12 * X - 12 ≠ 0 := by
    intro h0; apply pow_ne_zero 3 hX; rw [← hAB, h0, zero_mul]
  obtain ⟨i, U, hi, hU⟩ := rat_cube hA fun p hp hp3 => by
    have := Fact.mk hp
    have hr : (12 : ℚ) / (3 * 12) = 1 / 3 := by norm_num
    have h6 : (6 : ℚ) * 12 = 2 ^ 3 * 3 ^ 2 := by norm_num
    have v13 : padicValRat p (1 / 3 : ℚ) = 0 := by
      rw [padicValRat.div (by norm_num) (by norm_num), vp_three_eq_zero hp3]; simp
    have v72 : padicValRat p (2 ^ 3 * 3 ^ 2 : ℚ) = 3 * padicValRat p 2 := by
      rw [padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, padicValRat.pow,
        vp_three_eq_zero hp3]
      push_cast; ring
    have v2 : padicValRat p (2 : ℚ) = 0 ∨ padicValRat p (2 : ℚ) = 1 := by
      by_cases hp2 : p = 2
      · subst hp2; right; exact RatioRationalParameter.v2_two
      · left; exact RatioRationalParameter.vp_two_eq_zero hp2
    refine delta_val_crit (n := 12) (b := 12) (by norm_num) (by norm_num) heq hX ?_ ?_ <;>
      rw [hr, h6, v13, v72] <;> omega
  interval_cases i
  · exact ⟨-U, Or.inl (by linear_combination -hU)⟩
  · exact ⟨-U / 2, Or.inr (Or.inl (by linear_combination -hU))⟩
  · exact ⟨-U / 4, Or.inr (Or.inr (by linear_combination -hU))⟩

/-! ## (S2) -/

/-- Every integer point of `H` has `3 ∣ w` and `3 ∣ t − v`. -/
lemma three_dvd {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) :
    (3 : ℤ) ∣ w ∧ (3 : ℤ) ∣ t - v := by
  have key : ∀ a b d : ZMod 9, a ^ 3 - b ^ 3 - 72 * a * b * d = 24 * d ^ 3 →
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
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) :
    ¬ (3 : ℤ) ∣ v ∧ ¬ (3 : ℤ) ∣ t := by
  obtain ⟨hw, htv⟩ := three_dvd hH
  have hv : ¬ (3 : ℤ) ∣ v := fun hv => hprim 3 Nat.prime_three (by
    push_cast
    exact ⟨by simpa using dvd_add htv hv, hv, hw⟩)
  exact ⟨hv, fun ht => hv (by simpa using dvd_sub ht htv)⟩

/-- One more 3-adic digit: a point of `H` with `3 ∤ v` has `9 ∣ t − v`. -/
lemma nine_dvd {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3)
    (hv : ¬ (3 : ℤ) ∣ v) : (9 : ℤ) ∣ t - v := by
  have key : ∀ T V W : ZMod 27, T ^ 3 - V ^ 3 - 72 * T * V * W = 24 * W ^ 3 → 9 * V ≠ 0 →
      3 * (T - V) = 0 := by decide +kernel
  have h27 := congrArg (Int.cast : ℤ → ZMod 27) hH
  push_cast at h27
  have hv27 : 9 * (v : ZMod 27) ≠ 0 := by
    intro h0
    apply hv
    have e : ((9 * v : ℤ) : ZMod 27) = 0 := by push_cast; exact h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    push_cast at e
    omega
  have e := key _ _ _ h27 hv27
  have e' : ((3 * (t - v) : ℤ) : ZMod 27) = 0 := by push_cast; exact e
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e'
  push_cast at e'
  omega

/-- **The 3-adic table.** If `s·ζ^i(√−3)^j γ³ ≡ v(1 + 2ζ) (mod 9)` with `3 ∤ v`, then `i = 0`. -/
lemma local_three : ∀ (i : Fin 3) (j : Fin 2) (S A B : ZMod 9),
    3 * (S * (pmul (cast9 (e54 i j)) (pcube (A, B))).1) ≠ 0 →
    S * (pmul (cast9 (e54 i j)) (pcube (A, B))).2 =
      2 * (S * (pmul (cast9 (e54 i j)) (pcube (A, B))).1) → i = 0 := by
  decide +kernel

/-- **(S2).** Every primitive point of `H` with `w ≠ 0` has `L₁ = s(√−3)^j γ³`. -/
theorem dualDescent {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2),
      RatioDescentFamily.L1 12 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ)) := by
  have hH' : OnH 12 12 t v w := by unfold OnH; linear_combination hH
  have hκ0 : 2 * (12 : ℤ) - 8 * 12 ^ 3 ≠ 0 := by norm_num
  have hin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * (12 : ℤ) - 8 * 12 ^ 3 → p = 3 ∨ p % 3 = 2 := by
    intro p hp hd
    rcases split_of_factors (q := 3) [2, 2, 2, 3, 5, 5, 23]
      (by intro r hr; fin_cases hr <;> norm_num) (by norm_num) hp hd with h | h
    · right; exact h
    · left; exact_mod_cast h
  obtain ⟨s, γ, i, j, hdec⟩ := class_inert hprim hH' hw hκ0 hin
  obtain ⟨⟨w', hw'⟩, -⟩ := three_dvd hH
  obtain ⟨hv, -⟩ := not_three_dvd hprim hH
  have h9 := nine_dvd hH hv
  have h1 : v - 2 * 12 * w = s * (zmul (e54 i j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (e54 i j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hc : cast9 (zmul (e54 i j) (zcube γ)) =
      pmul (cast9 (e54 i j)) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9))) := by
    rw [cast9_zmul, cast9_zcube]; rfl
  have hc1 : (((zmul (e54 i j) (zcube γ)).1 : ℤ) : ZMod 9) =
      (pmul (cast9 (e54 i j)) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).1 := congrArg Prod.fst hc
  have hc2 : (((zmul (e54 i j) (zcube γ)).2 : ℤ) : ZMod 9) =
      (pmul (cast9 (e54 i j)) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).2 := congrArg Prod.snd hc
  have k1 : ((v - 2 * 12 * w : ℤ) : ZMod 9) = (s : ZMod 9) *
      (pmul (cast9 (e54 i j)) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).1 := by
    rw [h1]; push_cast; rw [hc1]
  have k2 : ((t + v : ℤ) : ZMod 9) = (s : ZMod 9) *
      (pmul (cast9 (e54 i j)) (pcube ((γ.1 : ZMod 9), (γ.2 : ZMod 9)))).2 := by
    rw [h2]; push_cast; rw [hc2]
  have k1' : ((v - 2 * 12 * w : ℤ) : ZMod 9) = (v : ZMod 9) := by
    have e : ((v - 2 * 12 * w - v : ℤ) : ZMod 9) = 0 := cast9_zero ⟨-8 * w', by rw [hw']; ring⟩
    push_cast at e ⊢
    linear_combination e
  have k2' : ((t + v : ℤ) : ZMod 9) = 2 * (v : ZMod 9) := by
    have e : ((t + v - 2 * v : ℤ) : ZMod 9) = 0 := cast9_zero (by
      obtain ⟨c, hc9⟩ := h9; exact ⟨c, by linarith⟩)
    push_cast at e ⊢
    linear_combination e
  have hi := local_three i j (s : ZMod 9) (γ.1 : ZMod 9) (γ.2 : ZMod 9)
    (by rw [← k1, k1']; exact three_mul_ne hv) (by rw [← k2, ← k1, k1', k2'])
  subst hi
  rw [e54_zero'] at hdec
  exact ⟨s, γ, j, hdec⟩

/-! ## The maps `φ` and `Φ = φ ∘ φ̂` on `H` -/

section Maps

variable {R : Type*} [CommRing R]

/-- `φ : D₁ → H`, `(c₁ − c₀ − 2nN M : c₀ + 2nN M : N M)` with `2n = 24`. -/
def phi (F G M : R) : R × R × R :=
  (cz1 F G - cz0 F G - 24 * (nrm F G * M), cz0 F G + 24 * (nrm F G * M), nrm F G * M)

/-- `Φ = φ ∘ φ̂`, with `φ̂(t : v : w) = (t³ + v³ : t³ + 2b w³ : 3tvw)` and `2b = 24`. -/
def trip (t v w : R) : R × R × R :=
  phi (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3) (3 * t * v * w)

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

/-- `φ` of the `D₁`-point `(F, G, w)` with `(F + Gζ)³ = N(F, G)·L₁` is `N(F, G)·(t, v, w)`. -/
lemma phi_of_cube {t v w F G : ℤ}
    (hcube : zcube (F, G) = zsmul (znorm (F, G)) (RatioDescentFamily.L1 12 t v w)) :
    phi (F : ℚ) (G : ℚ) (w : ℚ) = smul3 ((znorm (F, G) : ℤ) : ℚ) ((t : ℚ), (v : ℚ), (w : ℚ)) := by
  have c1 := congrArg Prod.fst hcube
  have c2 := congrArg Prod.snd hcube
  simp only [zcube, zmul, zsmul, znorm, RatioDescentFamily.L1] at c1 c2
  have q1 := congrArg (Int.cast : ℤ → ℚ) c1
  have q2 := congrArg (Int.cast : ℤ → ℚ) c2
  push_cast at q1 q2
  simp only [phi, smul3, nrm, cz0, cz1, znorm, Prod.mk.injEq]
  push_cast
  refine ⟨by linear_combination q2 - q1, by linear_combination q1, by ring⟩

/-! ## The 3-adic gain of `Φ` -/

/-- The residues mod 9 behind the gain. -/
lemma trip_mod9 {t v w : ℤ} (hw : (3 : ℤ) ∣ w) (htv : (3 : ℤ) ∣ t - v) (hv : ¬ (3 : ℤ) ∣ v) :
    ((3 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3) ∧
      ¬ (9 : ℤ) ∣ nrm (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3)) ∧
    ((3 : ℤ) ∣ (trip t v w).2.1 ∧ ¬ (9 : ℤ) ∣ (trip t v w).2.1) := by
  have key : ∀ a b d : ZMod 9, 3 * d = 0 → 3 * (a - b) = 0 → 3 * b ≠ 0 →
      (3 * nrm (a ^ 3 + b ^ 3) (a ^ 3 + 24 * d ^ 3) = 0 ∧
        nrm (a ^ 3 + b ^ 3) (a ^ 3 + 24 * d ^ 3) ≠ 0) ∧
      (3 * (trip a b d).2.1 = 0 ∧ (trip a b d).2.1 ≠ 0) := by decide +kernel
  have c9 : ∀ n : ℤ, (9 : ℤ) ∣ n ↔ (n : ZMod 9) = 0 := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
  have d3 : ∀ n : ℤ, (3 : ℤ) ∣ n ↔ 3 * (n : ZMod 9) = 0 := fun n => by
    rw [show (3 : ZMod 9) * (n : ZMod 9) = ((3 * n : ℤ) : ZMod 9) by push_cast; ring, ← c9]
    omega
  have hw9 := (d3 w).mp hw
  have htv9 : 3 * ((t : ZMod 9) - v) = 0 := by
    have := (d3 (t - v)).mp htv; push_cast at this; exact this
  have hv9 : 3 * (v : ZMod 9) ≠ 0 := fun h => hv ((d3 v).mpr h)
  obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ := key (t : ZMod 9) (v : ZMod 9) (w : ZMod 9) hw9 htv9 hv9
  have eN : ((nrm (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3) : ℤ) : ZMod 9) =
      nrm ((t : ZMod 9) ^ 3 + (v : ZMod 9) ^ 3) ((t : ZMod 9) ^ 3 + 24 * (w : ZMod 9) ^ 3) := by
    simp only [nrm]; push_cast; ring
  have eV := (trip_cast (S := ZMod 9) t v w).1
  refine ⟨⟨(d3 _).mpr (by rw [eN]; exact n1), fun h => n2 (by rw [← eN]; exact (c9 _).mp h)⟩,
    ⟨(d3 _).mpr (by rw [eV]; exact m1), fun h => m2 (by rw [← eV]; exact (c9 _).mp h)⟩⟩

/-- **Gain.** For a primitive point of `H` with `w ≠ 0`, `v₃(v(ΦP)) = 1` and
`v₃(w(ΦP)) = v₃(w) + 2`. -/
lemma trip_val {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) (hw : w ≠ 0) :
    (trip t v w).2.1 ≠ 0 ∧ padicValInt 3 (trip t v w).2.1 = 1 ∧ (trip t v w).2.2 ≠ 0 ∧
      padicValInt 3 (trip t v w).2.2 = padicValInt 3 w + 2 := by
  obtain ⟨h3w, htv⟩ := three_dvd hH
  obtain ⟨hv, ht⟩ := not_three_dvd hprim hH
  obtain ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ := trip_mod9 h3w htv hv
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (dvd_zero 3)
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero 3)
  have hN0 : nrm (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3) ≠ 0 := by
    intro h; exact n2 (by rw [h]; exact dvd_zero 9)
  have hV0 : (trip t v w).2.1 ≠ 0 := by
    intro h; exact m2 (by rw [h]; exact dvd_zero 9)
  have hW : (trip t v w).2.2 = nrm (t ^ 3 + v ^ 3) (t ^ 3 + 24 * w ^ 3) * (3 * t * v * w) := rfl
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
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) (hw : w ≠ 0)
    (hprim₀ : Primitive t₀ v₀ w₀)
    (hH₀ : t₀ ^ 3 - v₀ ^ 3 - 72 * t₀ * v₀ * w₀ = 24 * w₀ ^ 3) (hw₀ : w₀ ≠ 0)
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
    (hH : a ^ 3 - b ^ 3 - 72 * a * b * d = 24 * d ^ 3) :
    ∃ (t v w : ℤ) (k : ℚ), Primitive t v w ∧
      t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3 ∧ w ≠ 0 ∧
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
  have hint : A ^ 3 - B ^ 3 - 72 * A * B * D = 24 * D ^ 3 := by
    have : ((A ^ 3 - B ^ 3 - 72 * A * B * D : ℤ) : ℚ) = ((24 * D ^ 3 : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB, hD]
      linear_combination ((a.den : ℚ) * b.den * d.den) ^ 3 * hH
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ := exists_primitive A B D hD0
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast at hA hB hD
  refine ⟨t, v, w, ((a.den : ℚ) * b.den * d.den) / g, hprim, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 72 * t * v * w) = g ^ 3 * (24 * w ^ 3) := by
      linear_combination hint
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · rintro rfl; exact hD0 (by ring)
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hA
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hB
  · rw [div_mul_eq_mul_div, eq_div_iff hg0]; linear_combination hD

/-- A rational point `P''` of `H` with `Φ(P'') = κ·P'` or `κ·ι(P')` gives a primitive integer
point with smaller `v₃(w)`. -/
lemma step_of_rat {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) (hw : w ≠ 0)
    {a b d κ : ℚ} (hd : d ≠ 0) (hHq : a ^ 3 - b ^ 3 - 72 * a * b * d = 24 * d ^ 3)
    (hrel : trip a b d = smul3 κ ((t : ℚ), (v : ℚ), (w : ℚ)) ∨
      trip a b d = smul3 κ (iota ((t : ℚ), (v : ℚ), (w : ℚ)))) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 72 * t' * v' * w' = 24 * w' ^ 3 ∧ w' ≠ 0 ∧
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

/-! ## The three `φ̂`-classes -/

/-- Class `1`: `U = r³` gives `P'' = (r : X/r : 1)`. -/
lemma class_one {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2) (hX : X ≠ 0)
    (hr : Y + 36 * X + 12 = r ^ 3) :
    ∃ b : ℚ, r ^ 3 - b ^ 3 - 72 * r * b * 1 = 24 * 1 ^ 3 ∧
      trip r b 1 = phi (2 * Y) (Y + 36 * X + 3 * 12) (3 * X) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 36 * X - 12) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  obtain ⟨b, rfl⟩ : ∃ b, X = b * r := ⟨X / r, (div_mul_cancel₀ X hr0).symm⟩
  have hHb : r ^ 3 - b ^ 3 - 72 * r * b * 1 = 24 * 1 ^ 3 := by
    have key : r ^ 3 * (r ^ 3 - b ^ 3 - 72 * r * b * 1 - 24 * 1 ^ 3) = 0 := by
      linear_combination h - (Y + r ^ 3 - 36 * (b * r) - 12) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h0) hr0
    · linear_combination h0
  exact ⟨b, hHb, phi_congr (by linear_combination -2 * hr - hHb) (by linear_combination -hr)
    (by ring)⟩

/-- Class `2b = 24`: `U = 24r³` gives `P'' = (r : 1 : X/(24r))`. -/
lemma class_two {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2) (hX : X ≠ 0)
    (hr : Y + 36 * X + 12 = 24 * r ^ 3) :
    ∃ d : ℚ, d ≠ 0 ∧ r ^ 3 - 1 ^ 3 - 72 * r * 1 * d = 24 * d ^ 3 ∧
      trip r 1 d = smul3 ((1 / 24) ^ 3)
        (iota (phi (2 * Y) (Y + 36 * X + 3 * 12) (3 * X))) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 36 * X - 12) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hD : (24 : ℚ) * r ≠ 0 := mul_ne_zero (by norm_num) hr0
  obtain ⟨d, rfl⟩ : ∃ d, X = 24 * r * d := ⟨X / (24 * r), by rw [mul_div_cancel₀ X hD]⟩
  have hd : d ≠ 0 := by rintro rfl; exact hX (by ring)
  have hHd : r ^ 3 - 1 ^ 3 - 72 * r * 1 * d = 24 * d ^ 3 := by
    have key : (24 : ℚ) ^ 2 * r ^ 3 * (r ^ 3 - 1 ^ 3 - 72 * r * 1 * d - 24 * d ^ 3) = 0 := by
      linear_combination h - (24 * r ^ 3 + (Y + 36 * (24 * r * d) + 12) - 24 -
        72 * (24 * r * d)) * hr
    rcases mul_eq_zero.mp key with h0 | h0
    · exact absurd h0 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0))
    · linear_combination h0
  refine ⟨d, hd, hHd, ?_⟩
  rw [← phi_swap, ← phi_smul]
  exact phi_congr (by linear_combination (-1 / 24 : ℚ) * hr)
    (by linear_combination (-1 / 12 : ℚ) * hr - hHd) (by ring)

/-- Class `(2b)² = 24²`: the class-`24` construction for `(X, −Y)`. -/
lemma class_three {X Y r : ℚ} (h : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2) (hX : X ≠ 0)
    (hr : Y + 36 * X + 12 = 24 ^ 2 * r ^ 3) :
    ∃ r' d : ℚ, d ≠ 0 ∧ r' ^ 3 - 1 ^ 3 - 72 * r' * 1 * d = 24 * d ^ 3 ∧
      trip r' 1 d = smul3 ((1 / 24) ^ 3) (phi (2 * Y) (Y + 36 * X + 3 * 12) (3 * X)) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hX
    have : X ^ 3 = 0 := by linear_combination (Y - 36 * X - 12) * hr - h
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hDr : (24 : ℚ) ^ 2 * r ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero 3 hr0)
  have key : (24 ^ 2 * r ^ 3) * (-Y + 36 * X + 12) = -X ^ 3 := by
    linear_combination (Y - 36 * X - 12) * hr - h
  have hr' : -Y + 36 * X + 12 = 24 * (-X / (24 * r)) ^ 3 := by
    have e : (24 : ℚ) * (-X / (24 * r)) ^ 3 = -X ^ 3 / (24 ^ 2 * r ^ 3) := by
      field_simp
    rw [e, eq_div_iff hDr]
    linear_combination key
  obtain ⟨d, hd, hHd, htrip⟩ := class_two (Y := -Y) (by rw [neg_sq]; exact h) hX hr'
  refine ⟨_, d, hd, hHd, ?_⟩
  rw [htrip]
  have e : phi (2 * -Y) (-Y + 36 * X + 3 * 12) (3 * X) =
      iota (phi (2 * Y) (Y + 36 * X + 3 * 12) (3 * X)) := by
    rw [← phi_neg]
    exact phi_congr (by ring) (by ring) rfl
  rw [e, iota_iota]

/-! ## The descent -/

/-- **One descent step.** Every primitive point of `H` with `w ≠ 0` yields one with smaller
`v₃(w)`. -/
theorem descent_step {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3) (hw : w ≠ 0) :
    ∃ t' v' w' : ℤ, Primitive t' v' w' ∧
      t' ^ 3 - v' ^ 3 - 72 * t' * v' * w' = 24 * w' ^ 3 ∧ w' ≠ 0 ∧
      padicValInt 3 w' < padicValInt 3 w := by
  obtain ⟨s, γ, j, hdec⟩ := dualDescent hprim hH hw
  obtain ⟨hD, hcube⟩ := RatioDescentFamily.D1_eq (b := 12) hdec
  generalize F54 s γ j = F at hD hcube
  generalize G54 s γ j = G at hD hcube
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hDq : D1 12 12 (F : ℚ) (G : ℚ) (w : ℚ) = 0 := by
    have h0 : (t : ℚ) ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3 := by exact_mod_cast hH
    push_cast at hD
    rw [hD]
    linear_combination h0
  have hl := ell_ne_zero (b := (12 : ℚ)) (by norm_num) hDq hwq
  have hE0 := E_point hDq hl
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℚ, ℓ = (F : ℚ) - 2 * G + 2 * 12 * w := ⟨_, rfl⟩
  rw [← hℓdef] at hl hE0
  obtain ⟨X, hXd⟩ : ∃ X : ℚ, X = -2 * 12 * (w : ℚ) / ℓ := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℚ, Y = -3 * 12 * (F : ℚ) / ℓ := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at hE0
  have hE : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2 := by
    simp only [f] at hE0; linear_combination hE0
  have hX : X ≠ 0 := by
    rw [hXd]; exact div_ne_zero (mul_ne_zero (by norm_num) hwq) hl
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, μ = -72 / ℓ := ⟨_, rfl⟩
  have hμℓ : μ * ((F : ℚ) - 2 * G + 2 * 12 * w) = -72 := by
    rw [← hℓdef, hμ]; field_simp
  have hF : 2 * Y = μ * (F : ℚ) := by rw [hYd, hμ]; ring
  have hM : 3 * X = μ * (w : ℚ) := by rw [hXd, hμ]; ring
  have hG : Y + 36 * X + 3 * 12 = μ * (G : ℚ) := by
    linear_combination (1 / 2 : ℚ) * hF + 12 * hM + (1 / 2 : ℚ) * hμℓ
  have hQ : phi (2 * Y) (Y + 36 * X + 3 * 12) (3 * X) =
      smul3 (μ ^ 3 * ((znorm (F, G) : ℤ) : ℚ)) ((t : ℚ), (v : ℚ), (w : ℚ)) := by
    rw [hF, hG, hM, phi_smul, phi_of_cube hcube, smul3_smul3]
  obtain ⟨r, hr | hr | hr⟩ := alpha_class hE hX
  · obtain ⟨b, hHb, htrip⟩ := class_one hE hX hr
    exact step_of_rat hprim hH hw one_ne_zero hHb (Or.inl (by rw [htrip, hQ]))
  · obtain ⟨d, hd, hHd, htrip⟩ := class_two hE hX hr
    exact step_of_rat hprim hH hw hd hHd
      (Or.inr (by rw [htrip, hQ, iota_smul3, smul3_smul3]))
  · obtain ⟨r', d, hd, hHd, htrip⟩ := class_three hE hX hr
    exact step_of_rat hprim hH hw hd hHd (Or.inl (by rw [htrip, hQ, smul3_smul3]))

/-- `H : t³ − v³ − 72tvw = 24w³` has no integer point with `w ≠ 0`. -/
def HesseOnlyPoint : Prop :=
  ∀ t v w : ℤ, t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3 → w = 0

/-- **`HesseOnlyPoint` for ratio 24**, by infinite descent on `v₃(w)`. -/
theorem hesseOnlyPoint : HesseOnlyPoint := by
  have key : ∀ n : ℕ, ∀ t v w : ℤ, Primitive t v w →
      t ^ 3 - v ^ 3 - 72 * t * v * w = 24 * w ^ 3 → w ≠ 0 → padicValInt 3 w ≠ n := by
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
  have hH₀ : t₀ ^ 3 - v₀ ^ 3 - 72 * t₀ * v₀ * w₀ = 24 * w₀ ^ 3 := by
    have h3 : g ^ 3 * (t₀ ^ 3 - v₀ ^ 3 - 72 * t₀ * v₀ * w₀) = g ^ 3 * (24 * w₀ ^ 3) := by
      linear_combination hH
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  exact key _ t₀ v₀ w₀ hprim hH₀ hw₀ rfl

/-- Every rational point of `Y² = X³ + (36X + 12)²` has `X = 0`. -/
theorem x_eq_zero (X Y : ℚ) (h : Y ^ 2 = X ^ 3 + (36 * X + 12) ^ 2) : X = 0 := by
  by_contra hX
  have hno : ∀ a b d : ℚ, d ≠ 0 → a ^ 3 - b ^ 3 - 72 * a * b * d = 24 * d ^ 3 → False := by
    intro a b d hd hHq
    obtain ⟨t, v, w, k, -, hH, hw, -⟩ := int_of_rat hd hHq
    exact hw (hesseOnlyPoint t v w hH)
  obtain ⟨r, hr | hr | hr⟩ := alpha_class h hX
  · obtain ⟨b, hHb, -⟩ := class_one h hX hr
    exact hno r b 1 one_ne_zero hHb
  · obtain ⟨d, hd, hHd, -⟩ := class_two h hX hr
    exact hno r 1 d hd hHd
  · obtain ⟨r', d, hd, hHd, -⟩ := class_three h hX hr
    exact hno r' 1 d hd hHd

/-! ## Ratio 24 -/

/-- **`E(1, 24)` has no positive point.** -/
theorem not_positivePoint_1_24 : ¬ RectangleQuotient.PositivePoint 1 24 := by
  rintro ⟨X, Y, hX, hY⟩
  have h := x_eq_zero (X / 4) (Y / 8) (by linear_combination hY / 64)
  have hX4 : X / 4 ≠ 0 := by positivity
  exact hX4 h

/-- **Ratio 24 is excluded.** The perpendicular gap ratios `24` and `1/24` are impossible at every
rectangle of every sorted rational cube grid. -/
theorem grid_24 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 1 / 24 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 24 / 1 :=
  RatioRationalParameter.grid_24_of not_positivePoint_1_24 hx hik hjl

/-- `0, 1, 24, 25` is a minimal non-realizable offset set. -/
theorem minimal_0_1_24 :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 1 24) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 1 24, ShapeTranslate.Realizable s := by
  have h := RectangleProperSubsets.minimal (o := 0) (m := 1) (n := 24) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl not_positivePoint_1_24)
  simpa using h

end OMA.SemiMagicCubes.RatioRationalParameterTwentyFour

#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.alpha_class
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.three_dvd
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.nine_dvd
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.local_three
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.dualDescent
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.phi_of_cube
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.trip_mod9
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.trip_val
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.descent_step
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.hesseOnlyPoint
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.x_eq_zero
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.not_positivePoint_1_24
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.grid_24
#print axioms OMA.SemiMagicCubes.RatioRationalParameterTwentyFour.minimal_0_1_24
