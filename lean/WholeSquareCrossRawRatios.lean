import WholeSquareRelativeContentIncidence

/-! Heights of four actual cell ratios on an arbitrary row and column. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossRawRatios

open ResearchClaims PrimitiveRoots WholeSquareArrangementCross WholeSquarePhysicalScale
open WholeSquareRelativeContentHeight (numerator)

abbrev I := Fin 3

/-- The numerators of the two ratios of the largest root to an earlier one on the line. -/
def first (w : I → ℕ) := numerator (w 2) (w 0)
def second (w : I → ℕ) := numerator (w 2) (w 1)
def overlap (w : I → ℕ) := (first w).gcd (second w)

theorem endpoint_lcm (w : I → ℕ) :
    (first w).lcm (second w) = w 2 / lineContent w := by
  unfold first second numerator lineContent
  rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)]
  congr 1
  calc
    _ = (w 0).gcd ((w 1).gcd ((w 2).gcd (w 2))) := by ac_rfl
    _ = _ := by rw [Nat.gcd_self]

theorem line_product (w : I → ℕ) :
    (w 2 / lineContent w) * overlap w = first w * second w := by
  rw [← endpoint_lcm, overlap, mul_comm, Nat.gcd_mul_lcm]

/-- Every common prime power in a line's two raw numerators counts only once. -/
theorem weighted_cross {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    (g 2 2).natAbs * crossGcd g i j * (overlap (row g i) * overlap (col g j)) ≤
      (first (row g i) * second (row g i)) * (first (col g j) * second (col g j)) := by
  rw [← line_product, ← line_product]
  calc
    _ ≤ (rowHeight g i * colHeight g j) * (overlap (row g i) * overlap (col g j)) :=
      Nat.mul_le_mul_right _ (crossed_height hg prim i j)
    _ = _ := by unfold rowHeight rowRoot colHeight colRoot; ring

/-- At the largest root the lcm of four raw numerators recovers the scale exactly. -/
theorem corner_exact {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (g 2 2).natAbs = ((first (row g 2)).lcm (second (row g 2))).lcm
      ((first (col g 2)).lcm (second (col g 2))) := by
  rw [endpoint_lcm, endpoint_lcm]
  exact height_eq_lcm hg prim

theorem reduced_cube (a b : ℕ) : numerator (a^3) (b^3) = (numerator a b)^3 := by
  unfold numerator
  rw [Nat.pow_gcd_pow, Nat.div_pow (Nat.gcd_dvd_left a b)]

private theorem positive_numerator {a b : ℕ} (a0 : 0 < a) : 0 < numerator a b :=
  Nat.div_pos (Nat.gcd_le_left _ a0) (Nat.gcd_pos_of_pos_left _ a0)

theorem four_value_ratios {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) {R : ℕ}
    (r₀ : numerator ((row g i 2)^3) ((row g i 0)^3) ≤ R)
    (r₁ : numerator ((row g i 2)^3) ((row g i 1)^3) ≤ R)
    (c₀ : numerator ((col g j 2)^3) ((col g j 0)^3) ≤ R)
    (c₁ : numerator ((col g j 2)^3) ((col g j 1)^3) ≤ R) :
    ((g 2 2).natAbs * crossGcd g i j * (overlap (row g i) * overlap (col g j)))^3 ≤ R^4 := by
  rw [reduced_cube] at r₀ r₁ c₀ c₁
  calc
    _ ≤ ((first (row g i) * second (row g i)) * (first (col g j) * second (col g j)))^3 :=
      Nat.pow_le_pow_left (weighted_cross hg prim i j) 3
    _ ≤ (R*R)*(R*R) := by
      simp only [mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul r₀ r₁) (Nat.mul_le_mul c₀ c₁)
    _ = _ := by ring

/-- Positivity of every cancelled factor gives an immediately searchable root bound. -/
theorem height_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) {R : ℕ}
    (r₀ : numerator ((row g i 2)^3) ((row g i 0)^3) ≤ R)
    (r₁ : numerator ((row g i 2)^3) ((row g i 1)^3) ≤ R)
    (c₀ : numerator ((col g j 2)^3) ((col g j 0)^3) ≤ R)
    (c₁ : numerator ((col g j 2)^3) ((col g j 1)^3) ≤ R) :
    (g 2 2).natAbs^3 ≤ R^4 := by
  have pr : 0 < first (row g i) :=
    positive_numerator (Int.natAbs_pos.mpr (hg.2.1 i 2).ne')
  have pc : 0 < first (col g j) :=
    positive_numerator (Int.natAbs_pos.mpr (hg.2.1 2 j).ne')
  have hr : 0 < overlap (row g i) := Nat.gcd_pos_of_pos_left _ pr
  have hc : 0 < overlap (col g j) := Nat.gcd_pos_of_pos_left _ pc
  have hcell := Int.natAbs_pos.mpr (hg.2.1 i j).ne'
  rw [cell_factors hg prim] at hcell
  have core : 0 < crossGcd g i j := by
    by_contra! h
    have zero : crossGcd g i j = 0 := by omega
    simp [zero] at hcell
  exact (Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right _ core).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hc))) 3).trans
    (four_value_ratios hg prim i j r₀ r₁ c₀ c₁)

#print axioms endpoint_lcm
#print axioms line_product
#print axioms weighted_cross
#print axioms corner_exact
#print axioms reduced_cube
#print axioms four_value_ratios
#print axioms height_cutoff

end OMA.SemiMagicCubes.WholeSquareCrossRawRatios
