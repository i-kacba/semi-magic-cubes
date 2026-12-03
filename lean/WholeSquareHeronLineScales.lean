import WholeSquareHeronGlobalMenu

/-! A common scale for two lines of paired root products in a physical grid. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronLineScales

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (pair trace corner)
open WholeSquareHeronGlobalMenu (Square raw raw_ne_zero)

/-- The common Heron form on a triple of paired root products. -/
def F (a : I → ℕ) : ℤ :=
  ((a 0 : ℤ)^3 + (a 1 : ℤ)^3 - (a 2 : ℤ)^3)^2 - 4 * (a 0 : ℤ)^3 * (a 1 : ℤ)^3

private theorem raw_eq_scaled (g : Square) (r : I) {c : ℕ} {a : I → ℕ}
    (h : ∀ j, g.val (first r) j * g.val (second r) j = (c : ℤ) * (a j : ℤ)) :
    raw g.val = (c : ℤ)^6 * F a := by
  obtain ⟨S, grid⟩ := g.property.2
  let m := fun i j => g.val i j ^ 3
  have cell (j : I) : pair m r j = ((c : ℤ) * (a j : ℤ))^3 := by
    rw [← h j, mul_pow]
    rfl
  have he : trace m r 0 ^ 2 - raw g.val = 4 * corner m r 0 :=
    WholeSquareHeronSexticMenu.common_D m S grid.rows grid.cols r 0
  simp only [trace, corner, cell] at he
  change (((c : ℤ) * (a 0 : ℤ))^3 + ((c : ℤ) * (a 1 : ℤ))^3 -
    ((c : ℤ) * (a 2 : ℤ))^3)^2 - raw g.val =
      4 * (((c : ℤ) * (a 0 : ℤ))^3 * ((c : ℤ) * (a 1 : ℤ))^3) at he
  unfold F
  linear_combination -he

private theorem scale_data (g : Square) {c₁ c₂ : ℕ} {a b : I → ℕ}
    (hc₁ : 0 < c₁)
    (ha : ∀ j, g.val 0 j * g.val 1 j = (c₁ : ℤ) * (a j : ℤ))
    (hb : ∀ j, g.val 0 j * g.val 2 j = (c₂ : ℤ) * (b j : ℤ)) :
    let d := c₁.gcd c₂
    0 < (F a).natAbs ∧ 0 < (F b).natAbs ∧
      (c₁ / d)^6 ∣ (F b).natAbs ∧ (c₂ / d)^6 ∣ (F a).natAbs := by
  let d := c₁.gcd c₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hc₁
  have ea := raw_eq_scaled g 0 ha
  have eb := raw_eq_scaled g 1 hb
  have hn {c : ℕ} {v : I → ℕ} (e : raw g.val = (c : ℤ)^6 * F v) :
      0 < (F v).natAbs := by
    apply Nat.pos_of_ne_zero
    apply Int.natAbs_ne_zero.mpr
    intro h
    exact raw_ne_zero g (by simpa [h] using e)
  have eq : c₁^6 * (F a).natAbs = c₂^6 * (F b).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      congrArg Int.natAbs (ea.symm.trans eb)
  have eg₁ : d * (c₁ / d) = c₁ := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left c₁ c₂)]
  have eg₂ : d * (c₂ / d) = c₂ := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right c₁ c₂)]
  have reduced : (c₁ / d)^6 * (F a).natAbs = (c₂ / d)^6 * (F b).natAbs := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hd.ne')
    simpa only [← mul_assoc, ← mul_pow, eg₁, eg₂] using eq
  have cop := ((Nat.coprime_div_gcd_div_gcd hd).pow_left 6).pow_right 6
  exact ⟨hn ea, hn eb, cop.dvd_of_dvd_mul_left ⟨_, reduced.symm⟩,
    cop.symm.dvd_of_dvd_mul_left ⟨_, reduced⟩⟩

/-- The sixth power of each reduced content divides the opposite Heron form. -/
theorem physical_scale_dvd (g : Square) {c₁ c₂ : ℕ} {a b : I → ℕ}
    (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (ha : ∀ j, g.val 0 j * g.val 1 j = (c₁ : ℤ) * (a j : ℤ))
    (hb : ∀ j, g.val 0 j * g.val 2 j = (c₂ : ℤ) * (b j : ℤ)) :
    let d := c₁.gcd c₂
    (c₁ / d)^6 ∣ (F b).natAbs ∧ (c₂ / d)^6 ∣ (F a).natAbs :=
  (scale_data g hc₁ ha hb).2.2

private theorem form_bound {a : I → ℕ} {H : ℕ} (h : ∀ j, a j ≤ H) :
    (F a).natAbs ≤ 3 * H^6 := by
  have le (j : I) : (a j : ℤ)^3 ≤ (H : ℤ)^3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h j) 3
  have hi : |F a| ≤ 3 * (H : ℤ)^6 := by
    unfold F
    rw [show (H : ℤ)^6 = ((H : ℤ)^3)^2 by ring, abs_le]
    have xL := le 0
    have yL := le 1
    have zL := le 2
    have a₀ (j : I) : 0 ≤ (a j : ℤ)^3 := by positivity
    have x₀ := a₀ 0
    have y₀ := a₀ 1
    have z₀ := a₀ 2
    generalize (H : ℤ)^3 = L at xL yL zL ⊢
    generalize (a 0 : ℤ)^3 = x at xL x₀ ⊢
    generalize (a 1 : ℤ)^3 = y at yL y₀ ⊢
    generalize (a 2 : ℤ)^3 = z at zL z₀ ⊢
    have L₀ := x₀.trans xL
    constructor
    · nlinarith only [sq_nonneg (x-y),
        mul_nonneg (sub_nonneg.mpr zL) (show 0 ≤ 3*L-z by linarith),
        mul_nonneg z₀ (show 0 ≤ 2*L-x-y by linarith)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr xL) (add_nonneg L₀ x₀),
        mul_nonneg (sub_nonneg.mpr yL) (add_nonneg L₀ y₀),
        mul_nonneg (sub_nonneg.mpr zL) (add_nonneg L₀ z₀),
        mul_nonneg x₀ y₀, mul_nonneg x₀ z₀, mul_nonneg y₀ z₀]
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

private theorem normalized_line (g : Square) (r : I) {c d H K : ℕ} {a : I → ℕ}
    (hdc : d ∣ c) (hs : 0 < c / d) (hsH : (c / d)^6 ≤ 3 * K^6)
    (h : ∀ j, g.val 0 j * g.val r j = (c : ℤ) * (a j : ℤ)) (hH : ∀ j, a j ≤ H) :
    ∀ j, g.val 0 j * g.val r j = (d : ℤ) * (((c / d) * a j : ℕ) : ℤ) ∧
      0 < (c / d) * a j ∧ ((c / d) * a j)^6 ≤ 3 * (H * K)^6 := by
  obtain ⟨_, grid⟩ := g.property.2
  intro j
  have hp := mul_pos (grid.pos 0 j) (grid.pos r j)
  have ha : 0 < a j := by
    by_contra! hzero
    have hz : a j = 0 := Nat.eq_zero_of_le_zero hzero
    simp [h j, hz] at hp
  have he : d * (c / d) = c := by rw [mul_comm, Nat.div_mul_cancel hdc]
  refine ⟨?_, Nat.mul_pos hs ha, ?_⟩
  · calc
      _ = (c : ℤ) * (a j : ℤ) := h j
      _ = ((d * (c / d) : ℕ) : ℤ) * (a j : ℤ) := by rw [he]
      _ = _ := by push_cast; ring
  · calc
      ((c / d) * a j)^6 = (c / d)^6 * (a j)^6 := mul_pow ..
      _ ≤ (3 * K^6) * H^6 := Nat.mul_le_mul hsH (pow_le_pow_left₀ (Nat.zero_le _) (hH j) 6)
      _ = _ := by ring

/-- In the original order, row zero is shared by the two pairs. The
representatives need not be primitive or assumed positive separately. -/
theorem physical_common_scale (g : Square) {c₁ c₂ H₁ H₂ : ℕ} {a b : I → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ha : ∀ j, g.val 0 j * g.val 1 j = (c₁ : ℤ) * (a j : ℤ))
    (hb : ∀ j, g.val 0 j * g.val 2 j = (c₂ : ℤ) * (b j : ℤ))
    (haH : ∀ j, a j ≤ H₁) (hbH : ∀ j, b j ≤ H₂) :
    let d := c₁.gcd c₂
    let A j := (c₁ / d) * a j
    let B j := (c₂ / d) * b j
    0 < d ∧
      (∀ j, g.val 0 j * g.val 1 j = (d : ℤ) * (A j : ℤ) ∧
        0 < A j ∧ A j ^ 6 ≤ 3 * (H₁ * H₂) ^ 6) ∧
      (∀ j, g.val 0 j * g.val 2 j = (d : ℤ) * (B j : ℤ) ∧
        0 < B j ∧ B j ^ 6 ≤ 3 * (H₁ * H₂) ^ 6) := by
  obtain ⟨apos, bpos, da, db⟩ := scale_data g hc₁ ha hb
  refine ⟨Nat.gcd_pos_of_pos_left _ hc₁, ?_, ?_⟩
  · exact normalized_line g 1 (Nat.gcd_dvd_left c₁ c₂) (Nat.div_gcd_pos_of_pos_left _ hc₁)
      ((Nat.le_of_dvd bpos da).trans (form_bound hbH)) ha haH
  · simpa only [Nat.mul_comm H₂ H₁] using
      normalized_line g 2 (Nat.gcd_dvd_right c₁ c₂) (Nat.div_gcd_pos_of_pos_right _ hc₂)
        ((Nat.le_of_dvd apos db).trans (form_bound haH)) hb hbH

/-- The six actual integer quotients are positive and obey the same bound. -/
theorem physical_divided_products (g : Square) {c₁ c₂ H₁ H₂ : ℕ} {a b : I → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ha : ∀ j, g.val 0 j * g.val 1 j = (c₁ : ℤ) * (a j : ℤ))
    (hb : ∀ j, g.val 0 j * g.val 2 j = (c₂ : ℤ) * (b j : ℤ))
    (haH : ∀ j, a j ≤ H₁) (hbH : ∀ j, b j ≤ H₂) :
    let d := (c₁.gcd c₂ : ℤ)
    let A j := g.val 0 j * g.val 1 j / d
    let B j := g.val 0 j * g.val 2 j / d
    (∀ j, 0 < A j ∧ A j ^ 6 ≤ 3 * ((H₁ : ℤ) * (H₂ : ℤ)) ^ 6) ∧
      (∀ j, 0 < B j ∧ B j ^ 6 ≤ 3 * ((H₁ : ℤ) * (H₂ : ℤ)) ^ 6) := by
  obtain ⟨hd, hA, hB⟩ := physical_common_scale g hc₁ hc₂ ha hb haH hbH
  have hn : (c₁.gcd c₂ : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have transfer {x : ℤ} {n : ℕ}
      (h : x = (c₁.gcd c₂ : ℤ) * (n : ℤ) ∧ 0 < n ∧ n^6 ≤ 3 * (H₁ * H₂)^6) :
      0 < x / (c₁.gcd c₂ : ℤ) ∧
        (x / (c₁.gcd c₂ : ℤ))^6 ≤ 3 * ((H₁ : ℤ) * (H₂ : ℤ))^6 := by
    rw [h.1, Int.mul_ediv_cancel_left _ hn]
    exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩
  exact ⟨fun j => transfer (hA j), fun j => transfer (hB j)⟩

#print axioms physical_scale_dvd
#print axioms physical_common_scale
#print axioms physical_divided_products

end OMA.SemiMagicCubes.WholeSquareHeronLineScales
