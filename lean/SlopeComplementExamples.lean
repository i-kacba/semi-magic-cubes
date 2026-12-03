import SlopeComplementFactors

/-! The integer complementary numerator and realized branches of the prime deficit. -/

namespace OMA.SemiMagicCubes.SlopeComplementExamples

open RowSlopeSquare

/-- If b=A/B is positive and less than one, 1−b is reduced with numerator B−A. -/
theorem complement_numerator {b : ℚ} (bp : 0<b) (b1 : b<1) :
    (1-b).num.natAbs+b.num.natAbs=b.den := by
  have n₁ := Int.natAbs_of_nonneg (Rat.num_pos.mpr bp).le
  have n₂ := Int.natAbs_of_nonneg (Rat.num_pos.mpr (sub_pos.mpr b1)).le
  have eq := (1-b).mul_den_eq_num
  rw [Rat.ofNat_sub_den,sub_mul,one_mul,b.mul_den_eq_num] at eq
  have e : (1-b).num+b.num=(b.den:ℤ) := by exact_mod_cast (show ((1-b).num:ℚ)+b.num=b.den by linarith)
  omega

/-- The roots 1,t,t² realize this gap ratio at every rational t>1. -/
theorem geometric_row {t : ℚ} (ht : 1<t) :
    HasRow (t^3-1) (t^6-1) (1/(t+1)) 1 ∧ (t^3-1)/(t^6-1)=1/(t^3+1) := by
  have pos : 0<t := by linarith
  have nt : t+1≠0 := by positivity
  have td : 1<t^2 := by nlinarith only [sq_nonneg (t-1),ht]
  have tc : 1<t^3 := by simpa using (pow_lt_pow_left₀ ht (by norm_num) (by decide : 3≠0))
  have tv : t^6-1≠0 := by rw [show t^6=(t^3)^2 by ring]; nlinarith
  refine ⟨⟨1,t^2-1,by norm_num,by linarith,?_,?_⟩,?_⟩
  · have e : 1+1/(t+1)*(t^2-1)=t := by field_simp; ring
    rw [e]; ring
  · ring
  · field_simp; ring

/-- The complementary numerator in a row on the denominator grid can be a split
prime, a pure inert cube, or a pure power of 3, with the displayed actual gaps. -/
theorem deficit_controls :
    (HasRow 7 26 (1/2) 1 ∧ (1/2:ℚ).den ∣ (7/26:ℚ).den ∧ (1-7/26:ℚ).num.natAbs=19) ∧
    (HasRow 7 63 (1/3) 1 ∧ (1/3:ℚ).den ∣ (7/63:ℚ).den ∧ (1-7/63:ℚ).num.natAbs=8) ∧
    (HasRow 26 728 (1/4) 1 ∧ (1/4:ℚ).den ∣ (26/728:ℚ).den ∧ (1-26/728:ℚ).num.natAbs=27) := by
  refine ⟨⟨⟨1,2,by norm_num,by norm_num,by norm_num,by norm_num⟩,by decide +kernel⟩,
    ⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
  · convert (geometric_row (t:=2) (by norm_num)).1 using 1 <;> norm_num
  · convert (geometric_row (t:=3) (by norm_num)).1 using 1 <;> norm_num

#print axioms complement_numerator
#print axioms geometric_row
#print axioms deficit_controls

end OMA.SemiMagicCubes.SlopeComplementExamples
