import WholeSquareConnectedDenominators
import WholeSquareCrossedTaxicab

/-! A bound on the two nonpivot denominators of one far line suffices
conditional on rational-point finiteness of the fixed genus-ten curves. -/
namespace OMA.SemiMagicCubes.WholeSquareDenominatorTwoEdges

open ResearchClaims PrimitiveRoots WholeSquareConnectedDenominators
open WholeSquareCrossedTaxicab

theorem height_of_one_far_line (F : ShiftFiniteness) (M : ℕ) :
    ∃ B : ℕ, ∀ {g : Grid ℤ}, SortedRootGrid g → Primitive g →
      (den g (0,2)).lcm (den g (1,2)) ≤ M → g 2 2 ≤ (M:ℤ)*B := by
  obtain ⟨B,hB⟩ := other_denominator_bound F M
  refine ⟨B,?_⟩
  intro g hg prim cap
  let Z := g 2 2
  let ratio (i j : Fin 3) : ℚ := (g i j : ℚ)/(Z:ℚ)
  let x (i : Fin 3) := ratio i 2
  let y (j : Fin 3) := ratio 2 j
  have zp : (0:ℚ)<Z := by exact_mod_cast hg.2.1 2 2
  have pos (i j : Fin 3) : 0<ratio i j := div_pos (by exact_mod_cast hg.2.1 i j) zp
  have xord : x 0 < x 1 := (div_lt_div_iff_of_pos_right zp).mpr
    (by exact_mod_cast hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide))
  have xtop : x 1 < 1 := (div_lt_one zp).mpr
    (by exact_mod_cast hg.2.2.2.1 2 (show (1:Fin 3)<2 by decide))
  have c (j : Fin 3) : Completes (x 0) (x 1) (y j) := by
    refine ⟨pos 2 j,ratio 0 j,ratio 1 j,pos 0 j,pos 1 j,?_,?_⟩
    · have h := AxialSearch.rectangle hg 0 2 j 2
      have hq : (g 0 j:ℚ)^3+(g 2 2:ℚ)^3=(g 2 j:ℚ)^3+(g 0 2:ℚ)^3 := by exact_mod_cast h
      dsimp [x,y,ratio,Z]
      rw [div_pow,div_pow,div_pow]
      field_simp [show (g 2 2:ℚ) ≠ 0 from zp.ne']
      linarith only [hq]
    · have h := AxialSearch.rectangle hg 1 2 j 2
      have hq : (g 1 j:ℚ)^3+(g 2 2:ℚ)^3=(g 2 j:ℚ)^3+(g 1 2:ℚ)^3 := by exact_mod_cast h
      dsimp [x,y,ratio,Z]
      rw [div_pow,div_pow,div_pow]
      field_simp [show (g 2 2:ℚ) ≠ 0 from zp.ne']
      linarith only [hq]
  let X := (x 0).den.lcm (x 1).den
  let Y := (y 0).den.lcm (y 1).den
  have xcap : X≤M := cap
  have ycap : Y≤B := hB _ _ _ _ (pos 0 2) xord xtop xcap (c 0) (c 1)
  have pivot : den g (2,2)=1 := by
    change (((Z : ℚ)/(Z:ℚ)).den)=1
    rw [div_self zp.ne']
    rfl
  have hx (i : Fin 3) : den g (i,2)∣X := by
    fin_cases i
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
    · change den g (2,2)∣X
      rw [pivot]
      exact one_dvd _
  have hy (j : Fin 3) : den g (2,j)∣Y := by
    fin_cases j
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
    · change den g (2,2)∣Y
      rw [pivot]
      exact one_dvd _
  have conn : Connects (Finset.univ.filter (fun a => den g a ∣ X*Y)) := by
    intro r s h i j
    apply cross_connects 2 2 r s _ i j
    intro a ha
    rcases a with ⟨k,l⟩
    have h' : k=2 ∨ l=2 := (Finset.mem_filter.mp ha).2
    apply h (k,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    rcases h' with rfl|rfl
    · exact (hy l).trans (dvd_mul_left _ _)
    · exact (hx k).trans (dvd_mul_right _ _)
  have d := height_dvd_of_connected hg prim (X*Y) conn
  have xp : 0<X := Nat.lcm_pos (x 0).den_pos (x 1).den_pos
  have yp : 0<Y := Nat.lcm_pos (y 0).den_pos (y 1).den_pos
  have le := Int.le_of_dvd (by exact_mod_cast Nat.mul_pos xp yp) d
  exact le.trans (by exact_mod_cast Nat.mul_le_mul xcap ycap)

#print axioms height_of_one_far_line

end OMA.SemiMagicCubes.WholeSquareDenominatorTwoEdges
