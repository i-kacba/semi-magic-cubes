module

public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import all Mathlib.NumberTheory.FLT.Three

/-! Complete the pinned Mathlib exponent-three Eisenstein descent over the
cyclotomic field. The library treats the first case over the integers and
contains the Eisenstein descent for the second case. -/
namespace OMA.SemiMagicCubes.WholeSquareEisensteinFermatThree

open NumberField IsCyclotomicExtension.Rat.Three

section Cyclotomic

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "eta3" => hζ.toInteger
local notation3 "lambda3" => hζ.toInteger - 1

private theorem lambda_four_not_dvd_three : ¬ lambda3^4 ∣ (3:𝓞 K) := by
  intro h
  have sq : lambda3^2=(-3:𝓞 K)*eta3 := by
    have root : hζ.toInteger^2+hζ.toInteger+1=0 := eta_sq_add_eta_add_one hζ
    linear_combination root
  have lift : (3:𝓞 K) ∣ lambda3^2 := ⟨-eta3,by rw [sq]; ring⟩
  have e : lambda3^2 * lambda3^2∣lambda3^2*1 := by
    simpa only [←pow_add,mul_one] using h.trans lift
  have t := (mul_dvd_mul_iff_left (pow_ne_zero 2 hζ.zeta_sub_one_prime'.ne_zero)).mp e
  exact hζ.zeta_sub_one_prime'.not_isUnit
    (isUnit_of_dvd_one ((dvd_pow_self lambda3 (by decide : 2≠0)).trans t))

private theorem cube_residue (a : 𝓞 K) (an : ¬ lambda3 ∣ a) :
    ∃ r : 𝓞 K, (r=1 ∨ r= -1) ∧ lambda3^4 ∣ a^3-r := by
  rcases lambda_pow_four_dvd_cube_sub_one_or_add_one_of_lambda_not_dvd hζ an with h | h
  · exact ⟨1,Or.inl rfl,h⟩
  · exact ⟨-1,Or.inr rfl,by simpa only [sub_neg_eq_add] using h⟩

private theorem no_all_units (a b c : 𝓞 K) (an : ¬ lambda3 ∣ a) (bn : ¬ lambda3 ∣ b)
    (cn : ¬ lambda3 ∣ c) (h : a^3+b^3+c^3=0) : False := by
  obtain ⟨r,rr,rd⟩ := cube_residue hζ a an
  obtain ⟨s,sr,sd⟩ := cube_residue hζ b bn
  obtain ⟨t,tr,td⟩ := cube_residue hζ c cn
  have diff : (a^3-r)+(b^3-s)+(c^3-t)=-(r+s+t) := by linear_combination h
  have div : lambda3^4 ∣ r+s+t := by
    have aux := dvd_add (dvd_add rd sd) td
    rw [diff] at aux
    exact dvd_neg.mp aux
  have small : r+s+t=(3:𝓞 K) ∨ r+s+t=1 ∨ r+s+t= -1 ∨ r+s+t= -3 := by
    rcases rr with rfl | rfl <;> rcases sr with rfl | rfl <;> rcases tr with rfl | rfl <;> norm_num
  have to_three : (r+s+t) ∣ (3:𝓞 K) := by
    rcases small with hh | hh | hh | hh
    · exact hh.symm ▸ (dvd_rfl : (3:𝓞 K)∣3)
    · exact hh.symm ▸ (one_dvd (3:𝓞 K))
    · exact hh.symm ▸ (show (-1:𝓞 K)∣3 from ⟨-3,by ring⟩)
    · exact hh.symm ▸ (show (-3:𝓞 K)∣3 from ⟨-1,by ring⟩)
  exact lambda_four_not_dvd_three hζ (div.trans to_three)

private theorem not_dvd_coprime {a b : 𝓞 K} (co : IsCoprime a b) (ha : lambda3 ∣ a) :
    ¬ lambda3 ∣ b := by
  intro hb
  obtain ⟨u,v,eq⟩ := co
  have hd := dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
  rw [eq] at hd
  exact hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one hd)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
private theorem coprime_third {a b c : 𝓞 K} (cop : IsCoprime a b)
    (eq : a^3+b^3+c^3=0) : IsCoprime a c := by
  apply (IsCoprime.pow_right_iff (by decide : 0<3)).mp
  have read : c^3= -(b^3+a*a^2) := by linear_combination eq
  rw [read]
  exact ((cop.pow_right (n:=3)).add_mul_left_right (a^2)).neg_right

/-- The nonexistence of a starting point for the library's Eisenstein descent. -/
private theorem no_case_two (a b c : 𝓞 K) (cn : c≠0) (ha : ¬ lambda3 ∣ a)
    (hb : ¬ lambda3 ∣ b) (hc : lambda3 ∣ c) (cop : IsCoprime a b) (eq : a^3+b^3+c^3=0) :
    False := by
  have H : a^3+b^3=(1:(𝓞 K)ˣ)*(-c)^3 := by
    simp only [Units.val_one,one_mul]
    linear_combination eq
  let S' : FermatLastTheoremForThreeGen.Solution' hζ := {
    a := a
    b := b
    c := -c
    u := 1
    ha := ha
    hb := hb
    hc := neg_ne_zero.mpr cn
    coprime := cop
    hcdvd := dvd_neg.mpr hc
    H := H }
  obtain ⟨S, -⟩ := FermatLastTheoremForThreeGen.exists_Solution_of_Solution' S'
  obtain ⟨Smin, min⟩ := S.exists_minimal
  obtain ⟨Sfin, smaller⟩ := Smin.exists_Solution_multiplicity_lt
  exact (not_lt_of_ge (min Sfin)) smaller

include hζ in
private theorem no_coprime_solution (a b c : 𝓞 K)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (cop : IsCoprime a b)
    (eq : a^3+b^3+c^3=0) : False := by
  have ac := coprime_third cop eq
  have bc := coprime_third cop.symm (show b^3+a^3+c^3=0 by linear_combination eq)
  by_cases ha : lambda3∣a
  · exact no_case_two hζ b c a an (not_dvd_coprime hζ cop ha)
      (not_dvd_coprime hζ ac ha) ha bc (by linear_combination eq)
  by_cases hb : lambda3∣b
  · exact no_case_two hζ a c b bn ha (not_dvd_coprime hζ bc hb)
      hb ac (by linear_combination eq)
  by_cases hc : lambda3∣c
  · exact no_case_two hζ a b c cn ha hb hc cop eq
  · exact no_all_units hζ a b c ha hb hc eq

include hζ in
/-- Fermat at exponent three for the Eisenstein integers, with no primitivity
assumption on the triple. -/
public theorem integer_cube_sum_ne_zero (a b c : 𝓞 K)
    (an : a≠0) (bn : b≠0) (cn : c≠0) : a^3+b^3+c^3≠0 := by
  classical
  intro eq
  let _ : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  let _ := IsBezout.toGCDDomain (𝓞 K)
  let g := gcd a b
  obtain ⟨a',b',ea,eb,cop⟩ := extract_gcd a b
  change a=g*a' at ea
  change b=g*b' at eb
  have gn : g≠0 := fun h => an (by rw [ea,h,zero_mul])
  have cd : g∣c := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3≠0)).mp
    refine ⟨-(a'^3+b'^3),?_⟩
    rw [ea,eb] at eq
    linear_combination eq
  obtain ⟨c',ec⟩ := cd
  have reduced : a'^3+b'^3+c'^3=0 := by
    have factored : g^3*(a'^3+b'^3+c'^3)=0 := by
      rw [ea,eb,ec] at eq
      linear_combination eq
    exact (mul_eq_zero.mp factored).resolve_left (pow_ne_zero _ gn)
  exact no_coprime_solution hζ a' b' c'
    (fun h => an (by rw [ea,h,mul_zero]))
    (fun h => bn (by rw [eb,h,mul_zero]))
    (fun h => cn (by rw [ec,h,mul_zero])) ((gcd_isUnit_iff _ _).mp cop) reduced

include hζ in
/-- Fermat at exponent three over the cyclotomic field itself. -/
public theorem field_cube_sum_ne_zero (x y z : K) (xn : x≠0) (yn : y≠0) (zn : z≠0) :
    x^3+y^3+z^3≠0 := by
  intro eq
  let v : Fin 3 → K := ![x,y,z]
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K)) Finset.univ v
  obtain ⟨a,ha⟩ := hq 0 (Finset.mem_univ _)
  obtain ⟨b,hb⟩ := hq 1 (Finset.mem_univ _)
  obtain ⟨c,hc⟩ := hq 2 (Finset.mem_univ _)
  let f := algebraMap (𝓞 K) K
  change f a=f q*x at ha
  change f b=f q*y at hb
  change f c=f q*z at hc
  have inj := IsFractionRing.injective (𝓞 K) K
  have qn : f q≠0 := (map_ne_zero_iff f inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp q.property)
  have nonzero (u : 𝓞 K) {w : K} (wn : w≠0) (h : f u=f q*w) : u≠0 := by
    intro e
    rw [e,map_zero] at h
    exact (mul_ne_zero qn wn) h.symm
  apply integer_cube_sum_ne_zero hζ a b c (nonzero a xn ha) (nonzero b yn hb) (nonzero c zn hc)
  apply inj
  simp only [f,map_add,map_pow,map_zero] at ha hb hc ⊢
  rw [ha,hb,hc]
  linear_combination ((algebraMap (𝓞 K) K) q)^3*eq

end Cyclotomic

set_option backward.isDefEq.respectTransparency false in
public theorem eisenstein_cube_sum_ne_zero (x y z : CyclotomicField 3 ℚ)
    (xn : x≠0) (yn : y≠0) (zn : z≠0) : x^3+y^3+z^3≠0 := by
  let K := CyclotomicField 3 ℚ
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  exact field_cube_sum_ne_zero hζ x y z xn yn zn

#print axioms integer_cube_sum_ne_zero
#print axioms field_cube_sum_ne_zero
#print axioms eisenstein_cube_sum_ne_zero

end OMA.SemiMagicCubes.WholeSquareEisensteinFermatThree
