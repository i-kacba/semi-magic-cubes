import Mathlib
import CubeProgressions

/-! Local Kummer signatures and the support threshold on positive cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticIsogenySupport

/-- The nonarchimedean rule for the valuation of a difference. All values
are normalized in the same local field. -/
structure Difference (a b d : ℤ) : Prop where
  bound : min a b ≤ d
  exact_of_ne : a ≠ b → d = min a b

private theorem eq_if_neg {a b d : ℤ} (v : Difference a b d)
    (dn : 0≤d) (an : a<0) : a=b := by
  by_contra e
  have he := v.exact_of_ne e
  have l := min_le_left a b
  omega

private theorem right_nonneg {a b d : ℤ} (v : Difference a b d)
    (dn : 0≤d) (an : 0≤a) : 0≤b := by
  by_contra! h
  have he := v.exact_of_ne (by omega)
  have l := min_le_right a b
  omega

private theorem one_zero {a b d : ℤ} (v : Difference a b d) (dn : d=0)
    (an : 0≤a) (bn : 0≤b) : a=0 ∨ b=0 := by
  have h := v.bound
  omega

/-- Valuations of the three shifted starts of a closed point. The cubic
cover supplies the last divisibility. The gaps are integral at this place. -/
structure Profile (a b c H K D : ℤ) : Prop where
  H_nonneg : 0≤H
  K_nonneg : 0≤K
  D_nonneg : 0≤D
  ab : Difference a b H
  ac : Difference a c K
  bc : Difference b c D
  cube : 3 ∣ a+b-c

private theorem pole {a b c H K D : ℤ} (P : Profile a b c H K D)
    (an : a<0) : (3:ℤ) ∣ a ∧ (3:ℤ) ∣ b ∧ (3:ℤ) ∣ c := by
  have ab := eq_if_neg P.ab P.H_nonneg an
  have ac := eq_if_neg P.ac P.K_nonneg an
  have e := P.cube
  rw [←ab,←ac,add_sub_cancel_right] at e
  exact ⟨e,ab ▸ e,ac ▸ e⟩

theorem no_collision {a b c H K D : ℤ} (P : Profile a b c H K D)
    (h : H=0) (k : K=0) (d : D=0) : (3:ℤ)∣a ∧ (3:ℤ)∣b := by
  by_cases an : a<0
  · exact ⟨(pole P an).1,(pole P an).2.1⟩
  have bn := right_nonneg P.ab P.H_nonneg (by omega)
  have cn := right_nonneg P.ac P.K_nonneg (by omega)
  have ab := one_zero P.ab h (by omega) bn
  have ac := one_zero P.ac k (by omega) cn
  have bc := one_zero P.bc d bn cn
  have e := P.cube
  omega

/-- The two numerators collide. The valuation signature lies on a line,
regardless of the ramification index. -/
theorem numerator_collision {a b c H K D : ℤ} (P : Profile a b c H K D)
    (k : K=0) (d : D=0) : (3:ℤ) ∣ a+b := by
  by_cases an : a<0
  · exact dvd_add (pole P an).1 (pole P an).2.1
  have bn := right_nonneg P.ab P.H_nonneg (by omega)
  have cn := right_nonneg P.ac P.K_nonneg (by omega)
  have ac := one_zero P.ac k (by omega) cn
  have bc := one_zero P.bc d bn cn
  have e := P.cube
  omega

/-- An isolated numerator collision of cube-multiple depth contributes
zero valuation signature. -/
theorem numerator_cube_depth {a b c H K D : ℤ} (P : Profile a b c H K D)
    (k : K=0) (d : D=0) (hc : 3∣H) : (3:ℤ)∣a ∧ (3:ℤ)∣b := by
  have ab := numerator_collision P k d
  by_cases e : a=b
  · omega
  · have vd := P.ab.exact_of_ne e
    omega

theorem first_denominator_collision {a b c H K D : ℤ} (P : Profile a b c H K D)
    (h : H=0) (d : D=0) : (3:ℤ)∣b := by
  by_cases an : a<0
  · exact (pole P an).2.1
  have bn := right_nonneg P.ab P.H_nonneg (by omega)
  have cn := right_nonneg P.ac P.K_nonneg (by omega)
  have ab := one_zero P.ab h (by omega) bn
  have bc := one_zero P.bc d bn cn
  have e := P.cube
  omega

theorem second_denominator_collision {a b c H K D : ℤ} (P : Profile a b c H K D)
    (h : H=0) (k : K=0) : (3:ℤ)∣a := by
  by_cases an : a<0
  · exact (pole P an).1
  have bn := right_nonneg P.ab P.H_nonneg (by omega)
  have cn := right_nonneg P.ac P.K_nonneg (by omega)
  have ab := one_zero P.ab h (by omega) bn
  have ac := one_zero P.ac k (by omega) cn
  have e := P.cube
  omega

/-- Norms and arbitrary divisor multiplicities preserve every linear
valuation constraint. The weight includes the residue field degree. -/
theorem signature_sum {I : Type*} (S : Finset I) (w a b : I → ℤ) (u v : ℤ)
    (rule : ∀ i∈S, (3:ℤ)∣u*a i+v*b i) :
    (3:ℤ)∣u*(∑ i∈S, w i*a i)+v*(∑ i∈S, w i*b i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro i hi
  convert (rule i hi).mul_left (w i) using 1 <;> ring

private theorem pair_card {S : Finset ℕ} {p q : ℕ} (pS : p∈S) (qS : q∈S)
    (e : p≠q) : 2≤S.card := by
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact pS
    · exact qS
  simpa [e] using Finset.card_le_card sub

/-- The coarse bound is already strictly above one when both adjacent
positive gaps exceed one. The support includes their sum. -/
theorem coarse_bound_floor {h d : ℕ} (hh : 1<h) (hd : 1<d) :
    2 ≤ (h*(h+d)*d).primeFactors.card+(h.gcd d).primeFactors.card := by
  have h0 := (zero_lt_one.trans hh).ne'
  have d0 := (zero_lt_one.trans hd).ne'
  have s0 : h*(h+d)*d ≠ 0 := by positivity
  obtain ⟨p,hp,ph⟩ := Nat.exists_prime_and_dvd hh.ne'
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd hd.ne'
  let S := (h*(h+d)*d).primeFactors
  have pS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,(ph.mul_right _).mul_right _,s0⟩
  have qS : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq,qd.mul_left _,s0⟩
  by_cases e : p=q
  · have u : 1 ≤ S.card := Finset.card_pos.mpr ⟨p,pS⟩
    have pq : p ∈ (h.gcd d).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd ph (e.symm ▸ qd),Nat.gcd_ne_zero_left h0⟩
    have v := Finset.card_pos.mpr ⟨p,pq⟩
    change 2 ≤ S.card + (h.gcd d).primeFactors.card
    omega
  · have u := pair_card pS qS e
    change 2 ≤ S.card + (h.gcd d).primeFactors.card
    omega

private theorem adjacent_prime_factors {d : ℕ} (hd : 1<d) :
    2≤((1+d)*d).primeFactors.card := by
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hd.ne'
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show 1+d≠1 by omega)
  have nz : (1+d)*d≠0 := by positivity
  apply pair_card (p:=p) (q:=q)
    (Nat.mem_primeFactors.mpr ⟨hp,pd.mul_left _,nz⟩)
    (Nat.mem_primeFactors.mpr ⟨hq,qd.mul_right _,nz⟩)
  intro e
  have h := Nat.dvd_sub (e.symm ▸ qd : p∣1+d) pd
  exact hp.not_dvd_one (by simpa using h)

/-- Even after rational root scaling, integral gaps of three positive
distinct cubes never give a support budget at most one. -/
theorem rational_cube_coarse_floor {a b c : ℚ} (a0 : 0<a) (ab : a<b) (bc : b<c)
    {h d : ℕ} (ha : (h:ℚ)=b^3-a^3) (da : (d:ℚ)=c^3-b^3) :
    2 ≤ (h*(h+d)*d).primeFactors.card+(h.gcd d).primeFactors.card := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hp : 0<h := by exact_mod_cast (ha.symm ▸ sub_pos.mpr (mono ab))
  have dp : 0<d := by exact_mod_cast (da.symm ▸ sub_pos.mpr (mono bc))
  have ne : h≠d := by
    intro eq
    have v : (h:ℚ)=(d:ℚ) := by rw [eq]
    exact CubeProgressions.no_positive_rational_cube_progression a0 ab bc (by linarith)
  by_cases hh : h=1
  · subst h
    have lo := adjacent_prime_factors (d:=d) (by omega)
    simpa using lo
  by_cases dd : d=1
  · subst d
    have lo := adjacent_prime_factors (d:=h) (by omega)
    simpa [mul_comm,add_comm] using lo
  exact coarse_bound_floor (by omega) (by omega)

/-- Cube-class coordinate of a 3-adic unit via reduction modulo nine.
The two generators of the constant kernel use these unit coordinates. -/
def unitClass9 (x : ZMod 9) : ZMod 3 :=
  if x=2 ∨ x= -2 then 1 else if x=4 ∨ x= -4 then 2 else 0

def unit9 (x : ZMod 9) : Prop :=
  x=1 ∨ x= -1 ∨ x=2 ∨ x= -2 ∨ x=4 ∨ x= -4

private instance (x : ZMod 9) : Decidable (unit9 x) := by unfold unit9; infer_instance

theorem unit_class_product : ∀ x y : ZMod 9, unit9 x → unit9 y →
    unitClass9 (x*y)=unitClass9 x+unitClass9 y := by decide +kernel

/-- With three distinct cube residues mod three, the torsion classes
already have a nonzero unit direction at the ramified prime. -/
theorem unit_gaps_torsion_at_three : ∀ x y z : ZMod 9,
    let H := y^3-x^3
    let K := z^3-x^3
    let D := z^3-y^3
    unit9 H → unit9 K → unit9 D →
    let h := unitClass9 H
    let k := unitClass9 K
    let d := unitClass9 D
    ((k-h,h) ≠ (0,0) ∨ (h,d-h) ≠ (0,0)) ∧ (k-h)*(d-h)-h*h=0 := by
  decide +kernel

theorem unit_annihilator_count : ∀ w : ZMod 3 × ZMod 3, w ≠ (0,0) →
    (Finset.univ.filter fun v : ZMod 3 × ZMod 3 => w.1*v.1+w.2*v.2=0).card=3 := by
  decide +kernel

#print axioms no_collision
#print axioms numerator_collision
#print axioms numerator_cube_depth
#print axioms first_denominator_collision
#print axioms second_denominator_collision
#print axioms signature_sum
#print axioms coarse_bound_floor
#print axioms rational_cube_coarse_floor
#print axioms unit_class_product
#print axioms unit_gaps_torsion_at_three
#print axioms unit_annihilator_count

end OMA.SemiMagicCubes.WholeSquareSexticIsogenySupport
