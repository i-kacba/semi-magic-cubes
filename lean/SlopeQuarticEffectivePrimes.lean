import SlopeQuarticEffectiveTriple

/-! Prime and prime-power separation of the two branches, including the
orientation of the triple Runge factors. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

theorem signs_at_pole {F : Type*} [Field F] {K u v : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hk : K≠0)
    (hu : u^2= -3*K^2) (hv : v^2= -3*K^2) :
    (u=v ∧ u+v≠0) ∨ (u= -v ∧ u-v≠0) := by
  have vn : v≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at hv
    exact (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero _ hk)) hv.symm
  have prod : (u-v)*(u+v)=0 := by linear_combination hu-hv
  rcases mul_eq_zero.mp prod with a|a
  · have eq := sub_eq_zero.mp a
    refine Or.inl ⟨eq,?_⟩
    rw [eq,←two_mul]
    exact mul_ne_zero h2 vn
  · have eq : u= -v := eq_neg_of_add_eq_zero_left a
    refine Or.inr ⟨eq,?_⟩
    rw [eq,show -v-v= -(2*v) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2 vn)

theorem power_separation {t u v B C E F K L : ℤ} (tl : t∣L)
    (hu : u^2=form B C K L) (hv : v^2=form E F K L)
    (unit : IsCoprime t (u-v)) : t∣u+v := by
  apply unit.dvd_of_dvd_mul_left
  have product : (u-v)*(u+v)=L*((B-E)*K+(C-F)*L) := by
    unfold form at hu hv
    linear_combination hu-hv
  rw [product]
  exact dvd_mul_of_dvd_left tl _

theorem leading_factors {F : Type*} [Field F] {K u v : F}
    (hv : v^2= -3*K^2) :
    (u=v → 72*K^2-24*u*v=144*K^2 ∧ 72*K^2+24*u*v=0) ∧
    (u= -v → 72*K^2+24*u*v=144*K^2 ∧ 72*K^2-24*u*v=0) := by
  constructor <;> intro eq <;> rw [eq] <;> constructor <;> first | linear_combination 24*hv | linear_combination -24*hv

#print axioms signs_at_pole
#print axioms power_separation
#print axioms leading_factors
end OMA.SemiMagicCubes.SlopeQuarticEffective

