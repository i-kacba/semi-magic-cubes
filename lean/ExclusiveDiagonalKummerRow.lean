import ExclusiveDiagonalSieveRow
import ExclusiveDiagonalKummer

/-! # The class `(7,1,8)` for actual rows, from the Kummer map

Applies `ExclusiveDiagonalKummer.not_781_of_weak` and `not_781_of_finiteIndex'` to the exclusive
decomposition of a scale-133 row (`RowDifferenceLabelHeight`). The global inputs are explicit:
either the 2- and 3-Selmer statements `Weak2`, `Weak3`, or the rank bound `FiniteIndex`; the
torsion premise and the reduction at 13 are gone. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalKummerRow

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalTorsion ExclusiveDiagonalKummer

/-- No scale-133 row has exclusive decomposition `(7,1,8)`, given `Weak2`, `Weak3` and the
reduction homomorphisms at 11, 17, 23, 71. -/
theorem row_not_781_of_weak (hW2 : Weak2) (hW3 : Weak3) (h11 : ReductionHom 11)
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
  exact not_781_of_weak hW2 hW3 h11 h17 h23 h71 r.ab r.bc r.cop hb hc s.hp (r.rootDen_pos 2)
    e0 e1 e2 c02 c12


/-- The same from `FiniteIndex` and the reduction homomorphisms at 5, 11, 17, 23, 71. -/
theorem row_not_781 (hFI : FiniteIndex) (h5 : ReductionHom 5) (h11 : ReductionHom 11)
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
  exact not_781_of_finiteIndex' hFI h5 h11 h17 h23 h71 r.ab r.bc r.cop hb hc s.hp (r.rootDen_pos 2)
    e0 e1 e2 c02 c12

end OMA.SemiMagicCubes.ExclusiveDiagonalKummerRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummerRow.row_not_781_of_weak
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummerRow.row_not_781
