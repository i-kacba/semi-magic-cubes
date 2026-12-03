import WholeSquareWideArithmetic

/-! The integral five-cube arms need the remaining northwest cube
conditions for any forcing statement at the critical gap scale. -/
namespace OMA.SemiMagicCubes.WholeSquareWideArithmetic

open WholeSquareFarArmStepsControl

/-- All six axial gap ratios escape in the existing five-cube control.
The northwest largest value stays at most quadratic in the height.
The signed contrast and the surplus escape their respective windows. -/
theorem five_cube_critical_escape {t : ℤ} (ht : 40 ≤ t) :
    ∃ Z : ℤ, 4*t < Z ∧ 2*Z < 9*t ∧ A t+B t < D t Z ∧ D t Z < 15*Z^2 ∧
      t^2*Z^4 < (A t)^3 ∧ A t < B t ∧
      B t < Z^3-(3*t)^3 ∧ B t < Z^3-(4*t)^3 ∧
      80*t^2 < |4*(A t-B t)| ∧
      t^2*Z^4 < (3*((3*t)^2+(4*t)^2-Z^2))^3 ∧
      (∀ d s : ℤ, 0 ≤ d → 0 ≤ s → d^3 = D t Z → A t ≤ 3*s*d^2 → t^2 ≤ 171*s^3) := by
  obtain ⟨Z,hZ,_,_,_,_,_,_,_,_,_,_,abD,dB,_,_,gu,gv⟩ := disjoint_relaxation ht
  have tp : 0 < t := by omega
  have zp : 0 < Z := by omega
  have cube : StrictMono (fun x : ℤ => x^3) :=
    Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have a : 20*t^2 ≤ A t := by
    unfold A
    nlinarith only [mul_nonneg tp.le (show 0 ≤ 7*t-9 by omega)]
  have ab : A t < B t := by
    unfold A B
    nlinarith only [mul_pos tp (show 0 < 21*t-3 by omega)]
  have contrast : 80*t^2 < |4*(A t-B t)| := by
    rw [abs_of_neg (mul_neg_of_pos_of_neg (by decide) (sub_neg.mpr ab))]
    unfold A B
    nlinarith only [mul_pos tp (show 0 < 4*t-12 by omega)]
  have small : D t Z < 15*Z^2 := by
    have zlo := pow_le_pow_left₀ (show 0 ≤ 4*t by positivity) hZ.le 2
    nlinarith only [dB,zlo,sq_nonneg t]
  have zup : 2*Z < 9*t := by
    apply cube.lt_iff_lt.mp
    have dp : 0 < D t Z := by nlinarith only [a,ab,abD,sq_nonneg t]
    unfold D at dp
    nlinarith only [dp,pow_pos tp 3]
  have z4 : Z^4 ≤ (5*t)^4 :=
    pow_le_pow_left₀ zp.le (show Z ≤ 5*t by omega) 4
  have large {W : ℤ} (hw : 14*t^2 ≤ W) : t^2*Z^4 < W^3 := by
    have zt := mul_le_mul_of_nonneg_left z4 (sq_nonneg t)
    have W3 := cube.monotone hw
    nlinarith only [zt,W3,pow_pos tp 6]
  have surplus : 14*t^2 ≤ 3*((3*t)^2+(4*t)^2-Z^2) := by
    have sq := pow_le_pow_left₀ (show 0 ≤ 2*Z by positivity) zup.le 2
    nlinarith only [sq,sq_nonneg t]
  refine ⟨Z,hZ,zup,abD,small,large (by nlinarith only [a,sq_nonneg t]),ab,gu,gv,contrast,
    large surplus,?_⟩
  intro d s dp sp eq chord
  have left := cube.monotone (a.trans chord)
  have ds := pow_le_pow_left₀ (pow_nonneg dp 3)
    (show d^3 ≤ 225*t^2 by linarith only [eq,dB]) 2
  have us := mul_le_mul_of_nonneg_left ds (show 0 ≤ 27*s^3 by positivity)
  have bound : 8000*t^6 ≤ (27*225^2)*s^3*t^4 := by
    nlinarith only [left,us]
  have reduced : 8000*t^2 ≤ (27*225^2)*s^3 := le_of_mul_le_mul_right
    (show (8000*t^2)*t^4 ≤ ((27*225^2)*s^3)*t^4 by nlinarith only [bound])
    (pow_pos tp 4)
  nlinarith only [reduced,pow_nonneg sp 3]

#print axioms five_cube_critical_escape

end OMA.SemiMagicCubes.WholeSquareWideArithmetic
