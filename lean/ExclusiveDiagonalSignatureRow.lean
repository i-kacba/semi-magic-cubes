import ExclusiveDiagonalSieveRow
import ExclusiveDiagonalSignature

/-! # Every scale-133 row lies in one of the seven classes

Combines `ExclusiveDiagonalSieveRow.row_classes` (44 classes) with the local signatures at 7, 19
and 67 of `ExclusiveDiagonalSignature`. The exclusive decomposition of the steps is
`b-a = h·twist 0·rootDen 0³`, `c-b = h·twist 1·rootDen 1³` and `c-a = h·twist 2·rootDen 2³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSignatureRow

open RowLabelDenominators ExclusiveDiagonalSignature

theorem row_seven (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ seven := by
  have hcl := ExclusiveDiagonalSieveRow.row_classes r hH hK
  set s := r.differences
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have q0 : s.q = s.twist 0 * r.rootDen 0 ^ 3 := s.step_eq_twist 0
  have q1 : s.t = s.twist 1 * r.rootDen 1 ^ 3 := s.step_eq_twist 1
  have q2 : s.v = s.twist 2 * r.rootDen 2 ^ 3 := s.step_eq_twist 2
  have e0 : r.b - r.a = s.h * (s.twist 0 * r.rootDen 0 ^ 3) := by
    rw [← q0, s.b_eq, Nat.add_sub_cancel_left, mul_comm]
  have e1 : r.c - r.b = s.h * (s.twist 1 * r.rootDen 1 ^ 3) := by
    rw [← q1, s.c_eq, Nat.add_sub_cancel_left, mul_comm]
  have e2 : r.c - r.a = s.h * (s.twist 2 * r.rootDen 2 ^ 3) := by
    rw [← q2, s.c_eq_a, Nat.add_sub_cancel_left, mul_comm]
  exact seven_of_data hcl r.ab r.bc r.hw r.cop hb hc s.hp (r.rootDen_pos 0) (r.rootDen_pos 1)
    (r.rootDen_pos 2) e0 e1 e2

end OMA.SemiMagicCubes.ExclusiveDiagonalSignatureRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSignatureRow.row_seven
