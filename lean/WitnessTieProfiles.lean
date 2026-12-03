import WitnessCubeClassJoin

/-! Two opposite-parity ratios specify the third on an exact score tie. -/

namespace OMA.WitnessTieProfiles

open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

def thirdCube (r s : ℚ) : ℚ := (2-r^3-s^3)/(1-r^3*s^3)

theorem thirdCube_comm (r s : ℚ) : thirdCube r s=thirdCube s r := by
  unfold thirdCube
  rw [mul_comm (r^3)]
  congr 1
  ring

theorem normalized_scores {k u p q r : ℚ} (hu : u≠0)
    (prod : k*u*u=p*q*r) (trace : k^3+u^3+u^3=p^3+q^3+r^3) :
    (p/u)^3+(q/u)^3+(r/u)^3=2+((p/u)*(q/u)*(r/u))^3 := by
  have e : (p/u)*(q/u)*(r/u)=k/u := by
    field_simp
    linear_combination -prod
  rw [e]
  simp only [div_pow]
  field_simp
  linear_combination -trace

theorem third_cube_iff {r s t : ℚ} (h : 1-r^3*s^3≠0) :
    t^3=thirdCube r s ↔ r^3+s^3+t^3=2+(r*s*t)^3 := by
  unfold thirdCube
  rw [eq_div_iff h, mul_pow, mul_pow]
  constructor <;> intro e <;> linear_combination e

theorem reciprocal_iff {r s t : ℚ} (hr : 1-r^3≠0) (hs : 1-s^3≠0) (ht : 1-t^3≠0) :
    1/(1-r^3)+1/(1-s^3)+1/(1-t^3)=1 ↔ r^3+s^3+t^3=2+(r*s*t)^3 := by
  rw [mul_pow,mul_pow]
  constructor
  · intro h
    field_simp [hr,hs,ht] at h
    linear_combination -h
  · intro h
    field_simp [hr,hs,ht]
    linear_combination -h

def smallRatios : List ℚ := (List.range 17).flatMap fun d =>
  ((List.range d).filter fun n => 0<n && Nat.Coprime n d).map fun (n : ℕ) => (n:ℚ)/d

theorem small_mem {q : ℚ} (hp : 0<q) (hq : q<1) (hd : q.den≤16) : q ∈ smallRatios := by
  have hdQ : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  have e := Rat.num_div_den q
  have hn : (0:ℚ)<q.num := (div_pos_iff_of_pos_right hdQ).mp (by rwa [e])
  have hn' : 0<q.num := by exact_mod_cast hn
  have hc : (q.num.natAbs:ℚ)=q.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn'.le]
  have hlt : (q.num.natAbs:ℚ)<q.den := by
    rw [hc]
    exact (div_lt_one hdQ).mp (by rwa [e])
  unfold smallRatios
  refine List.mem_flatMap.mpr ⟨q.den,List.mem_range.mpr (by omega),?_⟩
  have cop : q.num.natAbs.Coprime q.den := q.reduced
  have mem : q.num.natAbs ∈ (List.range q.den).filter (fun n => 0<n && Nat.Coprime n q.den) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by exact_mod_cast hlt),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.natAbs_pos.mpr hn'.ne'), decide_eq_true cop⟩⟩
  exact (List.mem_map (f := fun n : ℕ => (n:ℚ)/(q.den:ℚ))).mpr
    ⟨q.num.natAbs,mem,by rw [hc,e]⟩

def orient (b : Bool) (x : ℚ) : ℚ := if b then 1/x else x

def fails (a b : ℚ) : Bool := [false,true].all fun s =>
  !(cubeRat (thirdCube (orient s a) (orient s b)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : smallRatios.all (fun a =>
    smallRatios.all (fun b => if a≤b then fails a b else true))=true := by
  decide +kernel

theorem no_profile {a b : ℚ} (ha : a ∈ smallRatios) (hb : b ∈ smallRatios) (s : Bool) :
    ¬ ∃ t : ℚ, t^3=thirdCube (orient s a) (orient s b) := by
  have of_order {x y : ℚ} (hx : x ∈ smallRatios) (hy : y ∈ smallRatios) (h : x≤y) :
      ¬ ∃ t : ℚ, t^3=thirdCube (orient s x) (orient s y) := by
    have e := List.all_eq_true.mp (List.all_eq_true.mp checked _ hx) _ hy
    rw [if_pos h] at e
    have et := List.all_eq_true.mp e s (by cases s <;> simp)
    rintro ⟨t,ht⟩
    rw [← ht,cubeRat_of_cube] at et
    exact Bool.noConfusion et
  rcases le_total a b with h | h
  · exact of_order ha hb h
  · rw [thirdCube_comm]
    exact of_order hb ha h

theorem denominator_nonzero {a b : ℚ} (ha : 0<a) (ha' : a<1) (hb : 0<b) (hb' : b<1)
    (s : Bool) : 1-(orient s a)^3*(orient s b)^3≠0 := by
  let mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  cases s
  · have e : a^3*b^3 < 1 := by
      calc
        _ < (1:ℚ)^3*b^3 := mul_lt_mul_of_pos_right (mono ha') (pow_pos hb 3)
        _ < 1 := by simpa using mono hb'
    exact sub_ne_zero.mpr e.ne'
  · have hA : 1 < 1/a := (lt_div_iff₀ ha).mpr (by simpa using ha')
    have hB : 1 < 1/b := (lt_div_iff₀ hb).mpr (by simpa using hb')
    have e : (1:ℚ) < (1/a)^3*(1/b)^3 := by
      calc
        _ < (1:ℚ)^3*(1/b)^3 := by simpa using mono hB
        _ < _ := mul_lt_mul_of_pos_right (mono hA) (pow_pos (one_div_pos.mpr hb) 3)
    exact sub_ne_zero.mpr e.ne

theorem bounded_profile {a b : ℚ} (ha : 0<a) (ha' : a<1) (hb : 0<b) (hb' : b<1)
    (da : a.den≤16) (db : b.den≤16) (s : Bool) :
    ¬ ∃ t : ℚ, (orient s a)^3+(orient s b)^3+t^3=2+(orient s a*orient s b*t)^3 := by
  rintro ⟨t,ht⟩
  exact no_profile (small_mem ha ha' da) (small_mem hb hb' db) s ⟨t,(third_cube_iff (denominator_nonzero ha ha' hb hb' s)).mpr ht⟩

end OMA.WitnessTieProfiles

#print axioms OMA.WitnessTieProfiles.normalized_scores
#print axioms OMA.WitnessTieProfiles.third_cube_iff
#print axioms OMA.WitnessTieProfiles.reciprocal_iff
#print axioms OMA.WitnessTieProfiles.small_mem
#print axioms OMA.WitnessTieProfiles.checked
#print axioms OMA.WitnessTieProfiles.bounded_profile
