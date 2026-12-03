import ThirdRowOnePartSieve
import ExclusiveDiagonalSieveRow
import RowSlopePositive
import ThirdRowExclusivePatterns

/-! Scale-133 rows as inputs to the one-factor sieve. -/

namespace OMA.SemiMagicCubes.ThirdRowOnePart

open RowLabelDenominators Row.Differences ThirdRowDenominator

theorem step_window (r : Row) (s : r.Differences) (hH : r.H=152551) (hK : r.K=8727992) :
    2*s.q < s.v ∧ s.v < 58*s.q := by
  have b : (r.b:ℚ)=r.a+(s.q:ℚ)*s.h := by exact_mod_cast s.b_eq
  have c : (r.c:ℚ)=r.a+(s.v:ℚ)*s.h := by exact_mod_cast s.c_eq_a
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have hb' : (r.b:ℚ)^3 = r.a^3 + 152551*(r.w:ℚ)^3 := by exact_mod_cast hb
  have hc' : (r.c:ℚ)^3 = r.a^3 + 8727992*(r.w:ℚ)^3 := by exact_mod_cast hc
  have qv : s.q<s.v := Nat.lt_add_of_pos_right s.tp
  obtain ⟨hl,hu⟩ := RowSlopeSquare.slope_window
    (by exact_mod_cast s.qp : (0:ℚ)<s.q) (by exact_mod_cast qv : (s.q:ℚ)<s.v)
    (by exact_mod_cast r.ha : (0:ℚ)<r.a) (by exact_mod_cast s.hp : (0:ℚ)<s.h)
    (b ▸ hb') (c ▸ hc')
  have wp : 0 < (r.w:ℚ)^3 := pow_pos (by exact_mod_cast r.hw) _
  have low : (152551:ℚ)*s.v<8727992*s.q := by
    apply lt_of_mul_lt_mul_right (a := (r.w:ℚ)^3) _ wp.le
    linarith only [hl]
  have high : (8727992:ℚ)*s.q^3<152551*s.v^3 := by
    apply lt_of_mul_lt_mul_right (a := (r.w:ℚ)^3) _ wp.le
    linarith only [hu]
  constructor
  · have q3 : (0:ℚ) ≤ (s.q:ℚ)^3 := by positivity
    have hh : (2*(s.q:ℚ))^3 < (s.v:ℚ)^3 := by linarith only [high,q3]
    exact_mod_cast (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hh
  · exact_mod_cast (show (s.v:ℚ)<58*s.q by linarith only [low, (show (0:ℚ) ≤ s.q by positivity)])

theorem row_large_of_check {limit : ℕ} (checked : allClear limit = true)
    (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (lo : ∀ i, 1 < r.rootDen i) :
    limit < r.rootDen 0 ∧ limit < r.rootDen 1 ∧ limit < r.rootDen 2 := by
  let s := r.differences
  have e0 : s.q = s.twist 0 * r.rootDen 0^3 := s.step_eq_twist 0
  have e1 : s.t = s.twist 1 * r.rootDen 1^3 := s.step_eq_twist 1
  have e2 : s.v = s.twist 2 * r.rootDen 2^3 := s.step_eq_twist 2
  have twistPos (i : Fin 3) : 0 < s.twist i := Nat.gcd_pos_of_pos_left _ (s.step_pos i)
  have res (i : Fin 4) : r.rootDen i % 6 = 1 := by
    obtain ⟨a,b⟩ := ExclusiveDiagonalSieveRow.rootDen_mod r i
    omega
  have win := step_window r s hH hK
  apply large_of_check checked (ExclusiveDiagonalSieveRow.row_classes r hH hK)
    (twistPos 0) (twistPos 1) (twistPos 2) (lo 0) (lo 1) (lo 2) (res 0) (res 1) (res 2)
  · rw [←e0,←e1,←e2]; rfl
  · rw [←e0,←e1]; exact s.cop
  · rw [←e0,←e2]; exact win.1
  · rw [←e0,←e2]; exact win.2

#print axioms step_window
#print axioms row_large_of_check

end OMA.SemiMagicCubes.ThirdRowOnePart
