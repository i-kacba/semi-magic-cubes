import SlopeQuarticEffectiveBalance

/-! The three projective boundary values use pairwise coprime integers. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

open SlopeQuarticReverse

theorem relabel {k s y : ℚ} (ks : k≠0) (sn : s≠0) (km : k-1≠0) (h : y^2=D k s) :
    (y/(k*s^2))^2=D (1/k) (1/s) ∧ (y/(k-1))^2=D (k/(k-1)) (1-s) := by
  constructor <;> rw [div_pow,h] <;> unfold D <;> field_simp [ks,sn,km] <;> ring

theorem all_slopes_decrease {s t : ℚ} (sp : 0<s) (st : s<t) :
    beta t<beta s := by
  have tp := sp.trans st
  let a := 1/s
  let b := 1/t
  have ba : b<a := one_div_lt_one_div_of_lt sp st
  have polynomial (z : ℚ) (zn : z≠0) : beta z=6*(2*(1/z)^3-3*(1/z)^2+2*(1/z)) := by
    unfold beta
    field_simp
  have signs : 0<(a-b)*((a-b)^2+3*(a+b-1)^2+1) :=
    mul_pos (sub_pos.mpr ba) (by nlinarith only [sq_nonneg (a-b),sq_nonneg (a+b-1)])
  rw [polynomial s sp.ne',polynomial t tp.ne']
  change 6*(2*b^3-3*b^2+2*b)<6*(2*a^3-3*a^2+2*a)
  linarith only [signs,show 6*(2*a^3-3*a^2+2*a)-6*(2*b^3-3*b^2+2*b)=
      3*((a-b)*((a-b)^2+3*(a+b-1)^2+1)) by ring]

theorem minus_one_den {K L B : ℝ} (lk : L<K) (bound : L≤(B-1)*(K-L)) :
    L≤B*(K-L) := by linarith only [lk,bound,show (B-1)*(K-L)=B*(K-L)-(K-L) by ring]

theorem coprime_boundaries {K L : ℤ} (h : IsCoprime K L) :
    IsCoprime K (K-L) ∧ IsCoprime L (K-L) := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨⟨a+b,-b,by linear_combination e⟩,⟨a+b,a,by linear_combination e⟩⟩

#print axioms relabel
#print axioms all_slopes_decrease
#print axioms minus_one_den
#print axioms coprime_boundaries
end OMA.SemiMagicCubes.SlopeQuarticEffective

