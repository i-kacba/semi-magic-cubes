import ExclusiveDiagonal1406Sieve
import ExclusiveDiagonal1406Bridge
import ExclusiveDiagonal1406TranslationWeak
import RowDifferenceLabelHeight

/-! # The class `(37,1,38)` for actual rows

The exclusion of `(37,1,38)` for scale-133 rows (`H = 152551`, `K = 8727992`), from three
successively weaker global hypotheses:

* `row_not_37_1_38` from `FiniteIndex1406` (rank at most two). The sieve is
  `ExclusiveDiagonal1406Sieve.sieve_point` and the bridge is `ExclusiveDiagonal1406Bridge.R_mem`.
  The row ratios at 5, 157, 193 and 11 are `rowU5`, `rowU157`, `rowU193` and
  `ExclusiveDiagonalTorsion.rowU`.
* `row_not_37_1_38_of_weak3` from `Weak3_1406`, through the height descent
  `ExclusiveDiagonal1406Height.finiteIndex_of_weak3`.
* `row_not_37_1_38_of_descent` from the two halves of the 3-isogeny descent,
  `RationalSide1406` and `DualClasses1406`. This goes through
  `ExclusiveDiagonal1406TranslationWeak.weak3_of_descent`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Row

open RowLabelDenominators ExclusiveDiagonal1406Curve ExclusiveDiagonal1406Sieve
  ExclusiveDiagonal1406Bridge
open ExclusiveDiagonalMW (row_u)

/-- **Exclusion of `(37,1,38)` from rank at most two.** -/
theorem not_37_1_38 (hFI : FiniteIndex1406) {a b c w h A B C : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (hC : 0 < C)
    (e0 : b - a = h * (37 * A ^ 3)) (e1 : c - b = h * (1 * B ^ 3))
    (e2 : c - a = h * (38 * C ^ 3)) (c02 : Nat.Coprime (37 * A ^ 3) (38 * C ^ 3))
    (c12 : Nat.Coprime (1 * B ^ 3) (38 * C ^ 3)) : False := by
  have hsum : h * (37 * A ^ 3) + h * (1 * B ^ 3) = h * (38 * C ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  have heq : 37 * A ^ 3 + B ^ 3 = 38 * C ^ 3 := by
    rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  have cC : ∀ {k : ℕ}, Nat.Coprime k (38 * C ^ 3) → Nat.Coprime k C := fun hk =>
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self C three_ne_zero) 38) hk
  have cA : Nat.Coprime A C := Nat.Coprime.coprime_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self A three_ne_zero) 37) (cC c02)
  have cB : Nat.Coprime B C := Nat.Coprime.coprime_dvd_left
    (by rw [one_mul]; exact dvd_pow_self B three_ne_zero) (cC c12)
  have u5 := row_u (ℓ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ExclusiveDiagonalMW.rowU5 hab hbc cop hb hc hh e0 e2 c02
  have u157 := row_u (ℓ := 157) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rowU157 hab hbc cop hb hc hh e0 e2 c02
  have u193 := row_u (ℓ := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rowU193 hab hbc cop hb hc hh e0 e2 c02
  have u11 := row_u (ℓ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ExclusiveDiagonalTorsion.rowU.1 hab hbc cop hb hc hh e0 e2 c02
  exact sieve_point hFI _
    ⟨R_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) g5 hC heq cA cB u5,
      R_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) g157 hC heq cA cB u157,
      R_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) g193 hC heq cA cB u193,
      R_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) g11 hC heq cA cB u11⟩

/-- **No scale-133 row has exclusive decomposition `(37,1,38)`, given `FiniteIndex1406`.** -/
theorem row_not_37_1_38 (hFI : FiniteIndex1406) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (37, 1, 38) := by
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
  have e0 : r.b - r.a = s.h * (37 * r.rootDen 0 ^ 3) := by
    rw [← q0, s.b_eq, Nat.add_sub_cancel_left, mul_comm]
  have e1 : r.c - r.b = s.h * (1 * r.rootDen 1 ^ 3) := by
    rw [← q1, s.c_eq, Nat.add_sub_cancel_left, mul_comm]
  have e2 : r.c - r.a = s.h * (38 * r.rootDen 2 ^ 3) := by
    rw [← q2, s.c_eq_a, Nat.add_sub_cancel_left, mul_comm]
  have c02 : Nat.Coprime (37 * r.rootDen 0 ^ 3) (38 * r.rootDen 2 ^ 3) := by
    rw [← q0, ← q2]; exact Nat.coprime_self_add_right.mpr s.cop
  have c12 : Nat.Coprime (1 * r.rootDen 1 ^ 3) (38 * r.rootDen 2 ^ 3) := by
    rw [← q1, ← q2]; exact Nat.coprime_add_self_right.mpr s.cop.symm
  exact not_37_1_38 hFI r.ab r.bc r.cop hb hc s.hp (r.rootDen_pos 2) e0 e1 e2 c02 c12

/-- **The same, given only weak 3-generation `Weak3_1406`.** -/
theorem row_not_37_1_38_of_weak3 (hW : ExclusiveDiagonal1406Height.Weak3_1406) (r : Row)
    (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (37, 1, 38) :=
  row_not_37_1_38 (ExclusiveDiagonal1406Height.finiteIndex_of_weak3 hW) r hH hK

/-- **The same, given the rational and dual halves of the 3-isogeny descent.** -/
theorem row_not_37_1_38_of_descent
    (hR : ExclusiveDiagonal1406TranslationWeak.RationalSide1406)
    (hD : ExclusiveDiagonal1406TranslationWeak.DualClasses1406) (r : Row)
    (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (37, 1, 38) :=
  row_not_37_1_38 (ExclusiveDiagonal1406TranslationWeak.finiteIndex_of_descent hR hD) r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Row

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Row.not_37_1_38
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Row.row_not_37_1_38
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Row.row_not_37_1_38_of_weak3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Row.row_not_37_1_38_of_descent
