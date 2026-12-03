import ExclusiveDiagonalSieveRow
import ExclusiveDiagonalTranslation

/-! # The class `(7,1,8)` for actual rows, from `Weak2`

Applies `ExclusiveDiagonalTranslation.not_781_of_weak2` to the exclusive decomposition of a
scale-133 row (`RowDifferenceLabelHeight`). The remaining global inputs are explicit:
the 2-Selmer statement `Weak2` and `ReductionHom` at 11, 17, 23 and 71. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoRow

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalKummer

/-- **No scale-133 row has exclusive decomposition `(7,1,8)`**, given `Weak2` and the reduction
homomorphisms at 11, 17, 23, 71 (`Weak3` is proved). -/
theorem row_not_781_of_weak2 (hW2 : Weak2) (h11 : ReductionHom 11)
    (h17 : ReductionHom 17) (h23 : ReductionHom 23) (h71 : ReductionHom 71) (r : Row)
    (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (7, 1, 8) := by
  intro htw
  simp only [Prod.mk.injEq] at htw
  obtain ⟨t0, t1, t2⟩ := htw
  set s := r.differences
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have q0 : s.q = s.twist 0 * r.rootDen 0 ^ 3 := s.step_eq_twist 0
  have q1 : s.t = s.twist 1 * r.rootDen 1 ^ 3 := s.step_eq_twist 1
  have q2 : s.v = s.twist 2 * r.rootDen 2 ^ 3 := s.step_eq_twist 2
  rw [t0] at q0
  rw [t1] at q1
  rw [t2] at q2
  have e0 : r.b - r.a = s.h * (7 * r.rootDen 0 ^ 3) := by
    rw [← q0, s.b_eq, Nat.add_sub_cancel_left, mul_comm]
  have e1 : r.c - r.b = s.h * (1 * r.rootDen 1 ^ 3) := by
    rw [← q1, s.c_eq, Nat.add_sub_cancel_left, mul_comm]
  have e2 : r.c - r.a = s.h * (8 * r.rootDen 2 ^ 3) := by
    rw [← q2, s.c_eq_a, Nat.add_sub_cancel_left, mul_comm]
  have c02 : Nat.Coprime (7 * r.rootDen 0 ^ 3) (8 * r.rootDen 2 ^ 3) := by
    rw [← q0, ← q2]; exact Nat.coprime_self_add_right.mpr s.cop
  have c12 : Nat.Coprime (1 * r.rootDen 1 ^ 3) (8 * r.rootDen 2 ^ 3) := by
    rw [← q1, ← q2]; exact Nat.coprime_add_self_right.mpr s.cop.symm
  exact ExclusiveDiagonalTranslation.not_781_of_weak2 hW2 h11 h17 h23 h71 r.ab r.bc r.cop hb hc s.hp (r.rootDen_pos 2)
    e0 e1 e2 c02 c12


end OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalWeakTwoRow.row_not_781_of_weak2
