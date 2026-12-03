import ResidualRowThree
import ResidualMultiplierClasses

/-! Joint necessary conditions on a scale-133 row from the primes 3, 7 and 19. -/

namespace OMA.SemiMagicCubes.ResidualMultiplierThree

open RowLabelDenominators ResidualMultiplierClasses

def atThree (divisible : Bool) : List (ℕ × ℕ × ℕ × ℕ) :=
  joint.filter fun t => if divisible then t.1%3 != 0 && ResidualRowThree.threeClasses.contains t.2
    else t.1%3 == 0

theorem divisible_list : atThree true =
    [(1,1,151,26),(7,1,7,8),(133,1147,64477,65624)] := by decide

theorem unit_list : atThree false =
    [(3,1,151,26),(3,7,1,8),(21,1,7,8),(3,31,151,182),(3,37,1,38),(3,4921,1,8),
      (399,1147,64477,65624)] := by decide

/-- Three candidate pairs when 3 divides w and seven otherwise. -/
theorem row_cases (r : Row) (hH : r.H=152551) (hK : r.K=8727992) :
    ∃ e : ℕ, e∣399 ∧ 3*r.differences.h=e*(r.w/∏ i : Fin 4,r.rootDen i)^3 ∧
      (e,r.differences.twist 0,r.differences.twist 1,r.differences.twist 2) ∈ atThree (decide (3∣r.w)) := by
  obtain ⟨e,ed,he,mem⟩ := residual_classes r hH hK
  have sel := ResidualRowNorms.three_dvd_multiplier_iff r r.differences he (by rw [hH,hK]; decide)
  refine ⟨e,ed,he,List.mem_filter.mpr ⟨mem,?_⟩⟩
  by_cases hw : 3∣r.w
  · have ne : e%3≠0 := fun h => sel.mp (Nat.dvd_of_mod_eq_zero h) hw
    have t := ResidualRowThree.row_classes r hH hK hw
    simp [hw,ne,t]
  · have z : e%3=0 := Nat.mod_eq_zero_of_dvd (sel.mpr hw)
    simp [hw,z]

#print axioms divisible_list
#print axioms unit_list
#print axioms row_cases

end OMA.SemiMagicCubes.ResidualMultiplierThree
