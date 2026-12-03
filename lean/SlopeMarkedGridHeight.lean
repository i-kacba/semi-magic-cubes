import ResearchClaims
import SlopeDenominatorTrillion

/-! Root diameter and outer cube gap for integral grids at the marked scale class. -/

namespace OMA.SemiMagicCubes.SlopeMarkedGridHeight

open ResearchClaims RowSlopeSquare SlopeScaleRecognition SlopeDenominatorSieve

def gap (g : Grid ℤ) (j : Fin 3) : ℤ := g 0 j ^ 3 - g 0 0 ^ 3

def slope (g : Grid ℤ) (i : Fin 3) : ℚ :=
  Rat.divInt (g i 1 - g i 0) (g i 2 - g i 0)

/-- Three distinct integral rows at a recognized scale force a root separation
above a trillion and a common outer cube gap above 10^36. -/
theorem recognized_grid_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (ratio : (gap g 1 : ℚ) / gap g 2 = 1147/65624)
    (hit : MeetsGrid (gap g 1) (gap g 2)) :
    (∃ i : Fin 3, 10^12 < (slope g i).den ∧ 10^12 < g i 2 - g i 0) ∧
      10^12 < g 2 2 ∧ 10^36 < gap g 2 := by
  obtain ⟨_,pos,rows,cols,add⟩ := hg
  let z (i j : Fin 3) : ℚ := g i j
  have zp (i j : Fin 3) : 0 < z i j := by dsimp [z]; exact_mod_cast pos i j
  have inc (i : Fin 3) {j k : Fin 3} (h : j < k) : z i j < z i k := by dsimp [z]; exact_mod_cast rows i h
  have diff (i j : Fin 3) : z i j ^ 3 - z i 0 ^ 3 = gap g j := by
    dsimp [z,gap]
    exact_mod_cast (show g i j ^ 3 - g i 0 ^ 3 = g 0 j ^ 3 - g 0 0 ^ 3 by linarith only [add i j])
  have outer (i : Fin 3) : 0 < z i 2 - z i 0 := sub_pos.mpr (inc i (by decide))
  have kg : (0:ℚ) < gap g 2 := by
    rw [← diff 0 2]
    exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (inc 0 (by decide)))
  have sl (i : Fin 3) : slope g i = (z i 1-z i 0)/(z i 2-z i 0) := by
    simp [slope,z,Rat.divInt_eq_div]
  have row (i : Fin 3) : HasRow (gap g 1) (gap g 2) (slope g i) 1 := by
    refine ⟨z i 0,z i 2-z i 0,zp i 0,outer i,?_,?_⟩
    · rw [sl,div_mul_cancel₀ _ (outer i).ne',add_sub_cancel]
      linarith only [diff i 1]
    · rw [one_mul,add_sub_cancel]
      linarith only [diff i 2]
  have inj : Function.Injective (slope g) := by
    intro i j e
    rw [sl i,sl j] at e
    have equal := root_slope_injective (zp i 0) (inc i (by decide : (0:Fin 3)<1))
      (inc i (by decide : (1:Fin 3)<2)) (zp j 0) (inc j (by decide : (0:Fin 3)<1))
      (inc j (by decide : (1:Fin 3)<2)) ((diff i 1).trans (diff j 1).symm)
      ((diff i 2).trans (diff j 2).symm) e
    have same := equal.1
    dsimp [z] at same
    exact (cols 0).injective (by exact_mod_cast same)
  have large : ∃ i : Fin 3, 10^12 < (slope g i).den := by
    by_contra! bounded
    have known (i : Fin 3) := (recognized_den_iff kg ratio hit (row i)).mp (bounded i)
    have ne01 := inj.ne (by decide : (0:Fin 3)≠1)
    have ne02 := inj.ne (by decide : (0:Fin 3)≠2)
    have ne12 := inj.ne (by decide : (1:Fin 3)≠2)
    rcases known 0 with h|h <;> rcases known 1 with j|j <;> rcases known 2 with k|k <;> grind
  obtain ⟨i,hi⟩ := large
  let a := g i 0
  let w := g i 2 - a
  have wa : 0 < w := sub_pos.mpr (rows i (by decide))
  have den_le : ((slope g i).den : ℤ) ≤ w :=
    Int.le_of_dvd wa (Rat.den_dvd _ _)
  have wide : (10:ℤ)^12 < w := lt_of_lt_of_le (by exact_mod_cast hi) den_le
  have ap : 0 < a := pos i 0
  have last : g i 2 ≤ g 2 2 := (cols 2).monotone (Fin.le_last i)
  have eq : gap g 2 = (a+w)^3-a^3 := by
    dsimp [a,w,gap]
    linarith only [add i 2]
  refine ⟨⟨i,hi,wide⟩,by dsimp [w,a] at wide; dsimp [a] at ap; omega,?_⟩
  have cube : (10:ℤ)^36 < w^3 := by
    have h := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) wide
    change ((10:ℤ)^12)^3 < w^3 at h
    rw [← pow_mul] at h
    exact h
  rw [eq]
  nlinarith only [cube, mul_pos (sq_pos_of_pos ap) wa, mul_pos ap (sq_pos_of_pos wa)]

#print axioms recognized_grid_height

/-- For integral gaps, the recognized scale is the cube of an integer.
Its root is at least 4,856,930,476 for any full sorted grid. -/
theorem recognized_scale {g : Grid ℤ} (hg : SortedRootGrid g)
    (ratio : (gap g 1 : ℚ) / gap g 2 = 1147/65624)
    (hit : MeetsGrid (gap g 1) (gap g 2)) :
    ∃ c : ℤ, 4856930476 ≤ c ∧ gap g 1 = c^3*152551 ∧ gap g 2 = c^3*8727992 := by
  have large := (recognized_grid_height hg ratio hit).2.2
  have pos : (0:ℚ) < gap g 2 := by exact_mod_cast (show 0 < gap g 2 by omega)
  obtain ⟨r,_,h,k⟩ := (grid_recognizes pos ratio).mp hit
  have repr : (gap g 1 : ℚ)/152551 = r^3 := by rw [h]; ring
  have dv := Rat.den_dvd (gap g 1) (152551:ℤ)
  rw [Rat.divInt_eq_div] at dv
  norm_num only [Int.cast_ofNat] at dv
  rw [repr,Rat.den_pow] at dv
  have divs : r.den^3 ∣ 152551 := by exact_mod_cast dv
  have cap := Nat.le_of_dvd (by decide : 0 < 152551) divs
  have small : r.den < 54 := by
    by_contra! lo
    have grow := Nat.pow_le_pow_left lo 3
    omega
  have check : ∀ n : Fin 54, n.val^3 ∣ 152551 → n.val = 1 := by decide +kernel
  have one := check ⟨r.den,small⟩ divs
  have int_r := Rat.coe_int_num_of_den_eq_one one
  rw [←int_r] at h k
  have eq : gap g 2 = r.num^3*8727992 := by exact_mod_cast k
  refine ⟨r.num,?_,by exact_mod_cast h,eq⟩
  by_contra! lo
  have le : r.num ≤ 4856930475 := by omega
  have bound : r.num^3 ≤ (4856930475:ℤ)^3 :=
    (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone le
  omega

#print axioms recognized_scale

end OMA.SemiMagicCubes.SlopeMarkedGridHeight

