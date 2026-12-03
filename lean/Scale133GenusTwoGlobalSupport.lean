import Scale133GenusTwoGlobalHalves
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The cubic Kummer representatives have square valuation away from the nine
rational bad primes. Values are written multiplicatively. -/

namespace OMA.SemiMagicCubes.Scale133Global

noncomputable section

open Polynomial Scale133Local

abbrev bad : ℕ := 2*3*7*13*31*37*61*151*631
abbrev κ := ι (k F)
abbrev deriv := 3*θ^2+18*θ-6*κ

theorem bad_primes : bad.primeFactors={2,3,7,13,31,37,61,151,631} := by
  unfold bad
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  decide +kernel

theorem reduced_k : κ=257908/1147 ∧ κ+4=262496/1147 := by
  have h : k F=257908/1147 := by norm_num [k,N,D]
  unfold κ
  rw [h,map_div₀,map_ofNat,map_ofNat]
  refine ⟨rfl,?_⟩
  simpa only [map_add,map_div₀,map_ofNat] using
    congrArg ι (by norm_num : (257908:F)/1147+4=262496/1147)

/-- Resultant identity for the derivative at the chosen root. -/
theorem derivative_identity :
    deriv^2*(81+24*κ-18*θ-3*θ^2)= -27*κ^3*(κ+4) := by
  dsimp only [deriv]
  linear_combination (-27*θ^3-243*θ^2+162*κ*θ+27*κ^2+972*κ+2916)*theta_equation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem divisor_unit {d n : ℕ} (dv : d∣n) (unit : v (n:L)=1) : v (d:L)=1 := by
  obtain ⟨a,rfl⟩ := dv
  rw [Nat.cast_mul,map_mul] at unit
  exact le_antisymm ((d:v.valuationSubring).2) <| calc
    1 = v (d:L)*v (a:L) := unit.symm
    _ ≤ v (d:L)*1 := mul_le_mul_of_nonneg_left (show v (a:L)≤1 from (a:v.valuationSubring).2) zero_le
    _ = _ := mul_one _

theorem good_units (away : v (bad:L)=1) : v (3:L)=1 ∧ v κ=1 ∧ v (κ+4)=1 := by
  have poweq : v ((bad^5:ℕ):L)=1 := by rw [Nat.cast_pow,map_pow,away,one_pow]
  have den := divisor_unit v (by decide : 1147∣bad^5) poweq
  have num := divisor_unit v (by decide : 257908∣bad^5) poweq
  have shift := divisor_unit v (by decide : 262496∣bad^5) poweq
  norm_cast at den num shift
  exact ⟨divisor_unit v (by decide : 3∣bad) away,by rw [reduced_k.1,map_div₀,num,den,div_one],
    by rw [reduced_k.2,map_div₀,shift,den,div_one]⟩

theorem good_theta (hk : v κ≤1) : v θ≤1 := by
  let O := v.valuationSubring
  let c : O := ⟨κ,hk⟩
  let f : O[X] := X^3+C 9*X^2-C (6*c)*X+C (c^2)
  have mon : f.Monic := by dsimp [f]; monicity!
  have int : IsIntegral O θ := ⟨f,mon,by
    change aeval θ f=0
    have co : algebraMap O L c=κ := rfl
    simpa only [f,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_ofNat,co] using theta_equation⟩
  obtain ⟨t,ht⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed O) int
  rw [←ht]; exact t.2

theorem good_derivative (away : v (bad:L)=1) : v deriv=1 := by
  obtain ⟨h3,hk,hs⟩ := good_units v away
  let O := v.valuationSubring
  let t : O := ⟨θ,good_theta v hk.le⟩
  let c : O := ⟨κ,hk.le⟩
  have hd : v deriv≤1 := (3*t^2+18*t-6*c).2
  have hb : v (81+24*κ-18*θ-3*θ^2)≤1 := (81+24*c-18*t-3*t^2).2
  have e := congrArg v derivative_identity
  have h27 : v (27:L)=1 := by rw [show (27:L)=3^3 by norm_num,map_pow,h3,one_pow]
  simp only [map_mul,map_pow,v.map_neg,h27,hk,hs,one_pow,one_mul] at e
  apply le_antisymm hd
  calc 1 = v deriv*(v deriv*v (81+24*κ-18*θ-3*θ^2)) := by simpa [pow_two,mul_assoc] using e.symm
       _ ≤ v deriv*1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hd zero_le hb) zero_le
       _ = _ := mul_one _

/-- At every valuation away from bad, the value of the Kummer representative
is a square. For discrete normalized valuations this is even exponent at every
prime of L outside the stated set. -/
theorem delta_good_square (away : v (bad:L)=1) (P : G) : ∃ t : Γ, v (delta P)=t^2 := by
  cases P with
  | zero => exact ⟨1,by simp [delta]⟩
  | some x y h =>
    let d := ι x-θ
    let a := 3*θ+9
    let q := d^2+a*d+deriv
    have eq : (ι y)^2=d*q := by
      have on := congrArg ι (ordinate_eq h)
      simp only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat] at on
      dsimp only [d,a,q,deriv]
      linear_combination on+theta_equation
    have val := congrArg v eq
    simp only [map_pow,map_mul] at val
    have hd := good_derivative v away
    have ht := good_theta v (good_units v away).2.1.le
    let t : v.valuationSubring := ⟨θ,ht⟩
    have ha : v a≤1 := (3*t+9).2
    change ∃ t : Γ, v d=t^2
    rcases lt_trichotomy (v d) 1 with small|one|big
    · have ad : v (a*d)<1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ha zero_le small
      have d2 : v (d^2)<1 := by rw [map_pow,pow_two]; exact mul_lt_one_of_nonneg_of_lt_one_right small.le zero_le small
      have top : v q=1 := (v.map_add_eq_of_lt_right <| (v.map_add_lt d2 ad).trans_eq hd.symm).trans hd
      exact ⟨v (ι y),by simpa only [top,mul_one] using val.symm⟩
    · exact ⟨1,by rw [one,one_pow]⟩
    · have grow : v d < v d^2 := lt_self_pow₀ big (by decide)
      have ad : v (a*d)<v d^2 := by rw [map_mul]; exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (by simpa using grow)
      have dq : v (d^2+a*d)=v d^2 := by rw [v.map_add_eq_of_lt_left (by simpa only [map_pow] using ad),map_pow]
      have top : v q=v d^2 := (v.map_add_eq_of_lt_left (by rw [hd,dq]; exact big.trans grow)).trans dq
      refine ⟨v (ι y)/v d,?_⟩
      rw [div_pow,eq_div_iff (pow_ne_zero _ (zero_lt_one.trans big).ne')]
      simpa only [top] using val.symm

#print axioms bad_primes
#print axioms reduced_k
#print axioms derivative_identity
#print axioms divisor_unit
#print axioms good_units
#print axioms good_theta
#print axioms good_derivative
#print axioms delta_good_square

end
end OMA.SemiMagicCubes.Scale133Global
