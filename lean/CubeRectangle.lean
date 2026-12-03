import Mathlib

namespace OMA.SemiMagicCubes

/-- The mixed difference of the roots is divisible by six in any additive
rectangle of integer cubes, with either sign and in any ordering. -/
theorem six_dvd_mixed_difference (a b c d : ℤ)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : 6 ∣ b + c - a - d := by
  have cube : ∀ z : ZMod 6, z ^ 3 = z := by decide
  have eq := congrArg (fun z : ℤ => (z : ZMod 6)) h
  push_cast at eq
  simp only [cube] at eq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  push_cast
  linear_combination -eq

/-- In a positive sorted rectangle the mixed difference is strictly positive. -/
theorem mixed_difference_pos (a b c d : ℤ) (ha : 0 < a) (hb : a < b) (hc : a < c)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : 0 < b + c - a - d := by
  have strict : 0 < 3 * (b - a) * (c - a) * (b + c) := by
    have : 0 < b + c := by omega
    exact mul_pos (mul_pos (mul_pos (by decide) (by omega)) (by omega)) this
  by_contra! hn
  have hd : b + c - a ≤ d := by omega
  have hp : (b + c - a) ^ 3 ≤ d ^ 3 := by gcongr; omega
  linarith only [hp, show (b + c - a)^3 - d^3 = 3*(b-a)*(c-a)*(b+c) by
                          linear_combination -h, strict]

/-- The four edge increments of a cube rectangle satisfy a quartic relation. -/
theorem edge_product_identity (a b c d : ℤ)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    (b + c - a - d) ^ 4 + 3 * (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2) ^ 2 =
      12 * ((b - a) * (c - a) * (d - b) * (d - c)) := by
  linear_combination -4 * (b + c - a - d) * h

/-- The mixed difference of the squares is positive as well. -/
theorem mixed_square_difference_pos (a b c d : ℤ)
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) : 0 < b^2 + c^2 - a^2 - d^2 := by
  have weight : 0 < (a+b)*(d^2+d*c+c^2) - (c+d)*(b^2+b*a+a^2) := by
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 < u ∧ b = a + u := ⟨b-a, by omega, by omega⟩
    obtain ⟨v, hv, rfl⟩ : ∃ v : ℤ, 0 ≤ v ∧ c = a + u + v := ⟨c-(a+u), by omega, by omega⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w : ℤ, 0 < w ∧ d = a + u + v + w :=
      ⟨d-(a+u+v), by omega, by omega⟩
    ring_nf
    positivity
  have key : (b^2+c^2-a^2-d^2)*(d^2+d*c+c^2) =
      (b-a)*((a+b)*(d^2+d*c+c^2) - (c+d)*(b^2+b*a+a^2)) := by
    linear_combination -(c+d)*h
  have posprod := mul_pos (sub_pos.mpr hab) weight
  rw [← key] at posprod
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  exact pos_of_mul_pos_left posprod (by positivity)

/-- Coordinates of the rational point forced on a quartic twist. -/
theorem edge_product_curve (m n P : ℤ) (h : m^4 + 3*n^2 = 12*P) :
    (9*m*n)^2 = (-3*m^2)^3 - 108*P*(-3*m^2) := by
  linear_combination 27*m^2*h

/-- Integral coordinates in the norm form of the edge product. -/
theorem edge_product_norm (a b c d : ℤ) (h : a^3 + d^3 = b^3 + c^3) :
    ∃ u v : ℤ, b+c-a-d = 6*u ∧ b^2+c^2-a^2-d^2 = 2*v ∧
      (b-a)*(c-a)*(d-b)*(d-c) = v^2 + 108*u^4 := by
  obtain ⟨u, hu⟩ := six_dvd_mixed_difference a b c d h
  have even_n : (2 : ℤ) ∣ b^2+c^2-a^2-d^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have eq := congrArg (fun z : ℤ => (z : ZMod 2)) hu
    push_cast at eq ⊢
    have sq : ∀ z : ZMod 2, z ^ 2 = z := by decide
    simp only [sq]
    have zero : (6 : ZMod 2) = 0 := by decide
    simpa only [zero, zero_mul] using eq
  obtain ⟨v, hv⟩ := even_n
  refine ⟨u, v, hu, hv, ?_⟩
  have he := edge_product_identity a b c d h
  rw [hu, hv] at he
  linarith only [he]

/-- Row or column pair number 0, 1, or 2 in increasing index order. -/
def indexPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

def horizontalStep (g : Fin 3 → Fin 3 → ℤ) (row cols : Fin 3) : ℤ :=
  g row (indexPair cols).2 - g row (indexPair cols).1

def verticalStep (g : Fin 3 → Fin 3 → ℤ) (rows col : Fin 3) : ℤ :=
  g (indexPair rows).2 col - g (indexPair rows).1 col

def rectangleProduct (g : Fin 3 → Fin 3 → ℤ) (rows cols : Fin 3) : ℤ :=
  horizontalStep g (indexPair rows).1 cols * horizontalStep g (indexPair rows).2 cols *
    verticalStep g rows (indexPair cols).1 * verticalStep g rows (indexPair cols).2

/-- Each of the eighteen edges belongs to exactly two of the nine rectangles. -/
theorem product_nine_rectangles (g : Fin 3 → Fin 3 → ℤ) :
    (∏ i, ∏ j, rectangleProduct g i j) =
    ((∏ i, ∏ j, horizontalStep g i j) * (∏ i, ∏ j, verticalStep g i j)) ^ 2 := by
  simp only [Fin.prod_univ_three, rectangleProduct, pow_two]
  dsimp [indexPair]
  ac_rfl

/-- For a primitive pair at 3, the cyclotomic factor of the cube difference
has valuation one for equal leading residues and zero for unequal residues. -/
theorem primitive_pair_residue_three :
    ∀ x y : ZMod 9,
      let red := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
      (red x ≠ 0 ∨ red y ≠ 0) →
        (if red x = red y then x^2 + x*y + y^2 = 3
         else red (x^2 + x*y + y^2) = 1) := by
  decide

/-- Shape of the class-27 cells under the displayed nine product hypotheses.
The proof is ThreeAdicTree.restrictedRectangleShape in EdgeProductThreeTree.lean. -/
def RestrictedRectangleShape : Prop :=
  ∀ (g : Fin 3 → Fin 3 → ℤ), g.Injective2 → (∀ i j, 0 < g i j) →
    (∀ i, StrictMono (g i)) → (∀ j, StrictMono (fun i => g i j)) →
    (∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3) →
    (∀ i j, ∃ t : ℤ, 0 < t ∧
      (rectangleProduct g i j = 9*t^4 ∨ rectangleProduct g i j = 27*t^4)) →
    let marked := fun i j => ∃ t : ℤ, 0 < t ∧ rectangleProduct g i j = 27*t^4
    (∀ i j, ¬ marked i j) ∨
    (∃ r c, ∀ i j, marked i j ↔ i ≠ r ∧ j ≠ c) ∨
    (∃ r, ∀ i j, marked i j ↔ i ≠ r) ∨
    (∃ c, ∀ i j, marked i j ↔ j ≠ c) ∨
    (∃ r c, ∀ i j, marked i j ↔ i ≠ r ∨ j ≠ c)

#print axioms six_dvd_mixed_difference
#print axioms mixed_difference_pos
#print axioms edge_product_identity
#print axioms mixed_square_difference_pos
#print axioms edge_product_curve
#print axioms edge_product_norm
#print axioms product_nine_rectangles
#print axioms primitive_pair_residue_three

end OMA.SemiMagicCubes
