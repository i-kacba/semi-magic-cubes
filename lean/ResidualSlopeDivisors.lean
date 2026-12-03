import ResidualRowDenominator
import RowDifferenceLabelHeightNorm

/-! Divisors of the primitive slope that recover the cubed denominator and the sum of the three roots. -/

namespace OMA.SemiMagicCubes.ResidualSlopeDivisors

open RowLabelDenominators

noncomputable def residual (r : Row) := r.w / ∏ i : Fin 4, r.rootDen i
noncomputable def reducedSum (r : Row) := (r.a+r.b+r.c)/(r.rootDen 3)^3
noncomputable def coeff {r : Row} (s : r.Differences) := s.twist 0*s.twist 1*s.twist 2

private theorem sum_eq (r : Row) : reducedSum r*(r.rootDen 3)^3=r.a+r.b+r.c :=
  Nat.div_mul_cancel (r.root_cube_dvd_form 3)

private theorem den_eq (r : Row) : residual r*(r.rootDen 0*r.rootDen 1*r.rootDen 2*r.rootDen 3)=r.w := by
  simpa only [residual, Fin.prod_univ_four] using Nat.div_mul_cancel r.product_dvd

private theorem steps_eq (r : Row) (s : r.Differences) :
    s.q*s.t*s.v=coeff s*(r.rootDen 0*r.rootDen 1*r.rootDen 2)^3 := by
  have q : s.q=_ := s.step_eq_twist 0
  have t : s.t=_ := s.step_eq_twist 1
  have v : s.v=_ := s.step_eq_twist 2
  change s.q=s.twist 0*r.rootDen 0^3 at q
  change s.t=s.twist 1*r.rootDen 1^3 at t
  change s.v=s.twist 2*r.rootDen 2^3 at v
  rw [q,t,v]; unfold coeff; ring

/-- The two cube-gap equations after eliminating their common base. -/
theorem slope_identity (r : Row) (s : r.Differences) :
    s.E*r.w^3=s.q*s.t*s.v*s.h^2*(r.a+r.b+r.c) := by
  have hb := r.hb
  have hc := r.hc
  have ee := s.E_eq
  rw [s.b_eq] at hb ⊢
  rw [s.c_eq_a] at hc ⊢
  simp only [Row.Differences.v] at hc ee ⊢
  zify at hb hc ee ⊢
  linear_combination -(s.q:ℤ)*hc + ((s.q:ℤ)+s.t)*hb + (r.w:ℤ)^3*ee

/-- Removing the four exclusive cubes leaves one exact product in the slope numerator E. -/
theorem reduced_sum_identity (r : Row) (s : r.Differences) {e : ℕ}
    (he : 3*s.h = e*(residual r)^3) :
    9*s.E = e^2*(residual r)^3*coeff s*reducedSum r := by
  let U := r.rootDen 0*r.rootDen 1*r.rootDen 2
  have wd : residual r*(U*r.rootDen 3)=r.w := den_eq r
  apply Nat.eq_of_mul_eq_mul_right (pow_pos r.hw 3)
  calc (9*s.E)*r.w^3 = 9*(s.E*r.w^3) := by ring
    _ = (3*s.h)^2*(coeff s*U^3)*(reducedSum r*(r.rootDen 3)^3) := by
      rw [slope_identity,steps_eq,sum_eq]; dsimp only [U]; ring
    _ = (e^2*(residual r)^3*coeff s*reducedSum r)*r.w^3 := by rw [he,←wd]; ring

/-- A primitive slope supplies the entire denominator cube as a divisor of a known integer. -/
theorem denominator_cube_dvd (r : Row) (s : r.Differences) {e : ℕ}
    (he : 3*s.h = e*(residual r)^3) :
    e^2*(coeff s)^2*r.w^3 ∣ 9*s.E*(s.q*s.t*s.v)*s.norm := by
  obtain ⟨k,hk⟩ := s.fourth_cube_dvd_norm
  refine ⟨reducedSum r*k,?_⟩
  rw [reduced_sum_identity r s he,steps_eq,hk,←den_eq r]; ring

/-- The test integer depends only on the two gaps and the two primitive adjacent steps. -/
def slopeMultiple (H K q t : ℕ) :=
  9*(K*q-H*(q+t))*(q*t*(q+t))*(q^2+q*t+t^2)

theorem cube_dvd_slopeMultiple (r : Row) (s : r.Differences) :
    r.w^3 ∣ slopeMultiple r.H r.K s.q s.t := by
  obtain ⟨e,_,he⟩ := ResidualRowDenominator.residual_multiplier r s
  exact dvd_trans (dvd_mul_left _ _) (denominator_cube_dvd r s he)

def candidateDenominators (H K q t : ℕ) : Finset ℕ :=
  let M := slopeMultiple H K q t
  M.divisors.filter fun w => w^3 ∣ M

/-- Every primitive row with the given direction has its denominator in this finite set. -/
theorem mem_candidateDenominators (r : Row) (s : r.Differences) :
    r.w ∈ candidateDenominators r.H r.K s.q s.t := by
  have d := cube_dvd_slopeMultiple r s
  have e := s.E_pos
  have q := s.qp
  have t := s.tp
  have v := s.vp
  have pos : 0 < slopeMultiple r.H r.K s.q s.t := by
    change 0 < 9*s.E*(s.q*s.t*s.v)*(s.q^2+s.q*s.t+s.t^2)
    positivity
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) d,pos.ne'⟩, d⟩

private theorem residual_dvd_h (r : Row) (s : r.Differences) : residual r∣s.h := by
  obtain ⟨e,_,he⟩ := ResidualRowDenominator.residual_multiplier r s
  change 3*s.h=e*(residual r)^3 at he
  have dvd3 : 3∣e*(residual r)^3 := he ▸ dvd_mul_right ..
  rcases Nat.prime_three.dvd_mul.mp dvd3 with d|d
  · obtain ⟨k,hk⟩ := d
    refine ⟨k*(residual r)^2,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) ?_⟩
    rw [he,hk]; ring
  · obtain ⟨k,hk⟩ := Nat.prime_three.dvd_of_dvd_pow d
    refine ⟨3*e*k^2,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) ?_⟩
    rw [he,hk]; ring

/-- The residual denominator shares with the reduced root sum exactly its gcd with three. -/
theorem reduced_sum_gcd (r : Row) (s : r.Differences) :
    (reducedSum r).gcd (residual r) = (3:ℕ).gcd (residual r) := by
  obtain ⟨k,hk⟩ := residual_dvd_h r s
  have rd : residual r ∣ r.w := Nat.div_dvd_of_dvd r.product_dvd
  have cop := r.cop.coprime_dvd_right rd
  have prod := (ResidualRowDenominator.coprime_product r s).coprime_dvd_left (residual_dvd_h r s)
  have part := prod.coprime_dvd_right (Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ (3:Fin 4)))
  have eq : r.a+r.b+r.c = 3*r.a+((s.q+s.v)*k)*residual r := by
    rw [s.b_eq,s.c_eq_a,hk]; ring
  calc (reducedSum r).gcd (residual r) = (reducedSum r*(r.rootDen 3)^3).gcd (residual r) :=
        ((part.symm.pow_left 3).gcd_mul_right_cancel _).symm
    _ = (3*r.a).gcd (residual r) := by rw [sum_eq,eq,Nat.gcd_add_mul_right_left]
    _ = _ := cop.gcd_mul_right_cancel 3

#print axioms slope_identity
#print axioms reduced_sum_identity
#print axioms denominator_cube_dvd
#print axioms cube_dvd_slopeMultiple
#print axioms mem_candidateDenominators
#print axioms reduced_sum_gcd

end OMA.SemiMagicCubes.ResidualSlopeDivisors
