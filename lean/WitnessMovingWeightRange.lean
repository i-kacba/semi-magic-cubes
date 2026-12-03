import WitnessMovingWeightCertified
import WitnessIndependentAxes

/-! Complete reduced denominator range for the degree-24 ninth-cell test. -/

namespace OMA.WitnessMovingWeight

open OMA.WitnessIndependentAxes (Mask MaskOK)

def modPass (a b : ℕ) (k : Mask) : Bool :=
  let (m,n) := parameters a b
  let p : ℤ := k.1
  k.2.testBit ((homogeneous residual (m%p) (n%p))%p).toNat

theorem mask_covers {k : Mask} (good : MaskOK k) {n : ℤ} (h : cubeResidue k.1 n=true) :
    k.2.testBit (n%(k.1:ℤ)).toNat=true := by
  obtain ⟨r,hr,hc⟩ := List.any_eq_true.mp h
  have hit := List.all_eq_true.mp good.2 r hr
  rwa [beq_iff_eq.mp hc] at hit

theorem masks_valid : ∀ k ∈ masks, MaskOK k := by
  intro k hk
  have hs : masks.all (fun m => decide (MaskOK m))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hs k hk)

def pass (a b : ℕ) : Bool := masks.all (modPass a b)

theorem pass_of_cube {a b : ℕ} {r : ℤ}
    (h : homogeneous residual (parameters a b).1 (parameters a b).2=r^3) :
    pass a b=true := by
  apply List.all_eq_true.mpr
  intro k hk
  have good := masks_valid k hk
  exact mask_covers good (homogeneous_cube_pass good.1.ne' residual h)

def Reduced (a b : ℕ) : Prop :=
  0<a ∧ a<b ∧ a.Coprime b ∧ b≠2*a ∧ b≠3*a

instance (a b : ℕ) : Decidable (Reduced a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def admissible (b : ℕ) : List ℕ := (List.range b).filter (fun a => decide (Reduced a b))

theorem admissible_exact {a b : ℕ} : a ∈ admissible b ↔ Reduced a b := by
  constructor
  · intro hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h.2.1,decide_eq_true h⟩

def rowChecked (b : ℕ) : Bool := (admissible b).all (fun a => !(pass a b))
def block (s n : ℕ) : Bool := (List.range' s n).all rowChecked

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checked0 : block 0 16=true := by decide +kernel
theorem checked1 : block 16 16=true := by decide +kernel
theorem checked2 : block 32 16=true := by decide +kernel
theorem checked3 : block 48 16=true := by decide +kernel
theorem checked4 : block 64 16=true := by decide +kernel
theorem checked5 : block 80 16=true := by decide +kernel
theorem checked6 : block 96 1=true := by decide +kernel

theorem all_checked : (List.range 97).all rowChecked=true := by
  have split : List.range 97=List.range' 0 16 ++ List.range' 16 16 ++
      List.range' 32 16 ++ List.range' 48 16 ++ List.range' 64 16 ++ List.range' 80 16 ++
      List.range' 96 1 := by decide +kernel
  rw [split]
  simp only [List.all_append]
  change (block 0 16 && block 16 16 && block 32 16 && block 48 16 &&
    block 64 16 && block 80 16 && block 96 1)=true
  simp only [checked0,checked1,checked2,checked3,checked4,checked5,checked6,Bool.true_and]

theorem parameter_count : ((List.range 97).map fun b => (admissible b).length).sum=2803 := by
  decide +kernel

theorem no_completion {a b : ℕ} (h : Reduced a b) (hb : b≤96)
    (hd : (model a b).den≠0) (hp : 0<forced (model a b)) :
    ¬ ∃ x : ℚ, x^3=forced (model a b) := by
  rintro ⟨x,hx⟩
  have row := List.all_eq_true.mp all_checked b (List.mem_range.mpr (by omega))
  have bad := List.all_eq_true.mp row a (admissible_exact.mpr h)
  obtain ⟨r,hr⟩ := model_cube hd hp hx
  change (!(pass a b))=true at bad
  rw [pass_of_cube hr] at bad
  cases bad

theorem rational_scope {t : ℚ} (ht : 0<t) (htt : t<1) (half : t≠1/2) (third : t≠1/3) :
    Reduced t.num.natAbs t.den := by
  have hnum : ((t.num.natAbs:ℕ):ℚ)=t.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ht.le)]
  have rep : (t.num.natAbs:ℚ)/t.den=t := by rw [hnum,Rat.num_div_den]
  have hden : 0<(t.den:ℚ) := by exact_mod_cast t.pos
  have repl := (eq_div_iff hden.ne').mp rep.symm
  have ap : 0<(t.num.natAbs:ℚ) := by rw [←repl]; positivity
  have al : (t.num.natAbs:ℚ)<t.den := by
    rw [←repl]
    simpa using mul_lt_mul_of_pos_right htt hden
  refine ⟨by exact_mod_cast ap,by exact_mod_cast al,t.reduced,?_,?_⟩
  · intro hh
    apply half
    rw [←rep]
    apply (div_eq_iff hden.ne').mpr
    have hc : (t.den:ℚ)=2*t.num.natAbs := by exact_mod_cast hh
    rw [hc]
    ring
  · intro hh
    apply third
    rw [←rep]
    apply (div_eq_iff hden.ne').mpr
    have hc : (t.den:ℚ)=3*t.num.natAbs := by exact_mod_cast hh
    rw [hc]
    ring

theorem no_completion_q {t : ℚ} (ht : 0<t) (htt : t<1) (hb : t.den≤96)
    (half : t≠1/2) (third : t≠1/3) (hd : (model t.num.natAbs t.den).den≠0)
    (hp : 0<forced (model t.num.natAbs t.den)) :
    ¬ ∃ x : ℚ, x^3=forced (model t.num.natAbs t.den) :=
  no_completion (rational_scope ht htt half third) hb hd hp

def sampleRoots : List ℚ :=
  let (m,n) := parameters 43 69
  let F := chart m n
  let (r,R) := chord (F.y,F.x) (F.v,F.u) (true,true)
  let (c,C) := chord (F.u,F.x) (F.v,F.y) (true,true)
  [F.x,F.y,F.u,F.v].map (fun a => (a:ℚ)/F.den) ++
  [(r.2:ℚ)/(R*F.den),(r.1:ℚ)/(R*F.den),(c.2:ℚ)/(C*F.den),(c.1:ℚ)/(C*F.den)]

def sampleValues : Fin 3 → Fin 3 → ℚ :=
  let g := sampleRoots
  ![![g[7]!^3,g[1]!^3,g[4]!^3],
    ![g[0]!^3,forced (model 43 69),g[3]!^3],
    ![g[5]!^3,g[2]!^3,g[6]!^3]]

theorem sample_positive :
    Reduced 43 69 ∧ (model 43 69).den≠0 ∧ sampleRoots.length=8 ∧ sampleRoots.Nodup ∧
    sampleRoots.all (fun r => decide (0<r))=true ∧ 0<forced (model 43 69) ∧
    forced (model 43 69) ∉ sampleRoots.map (·^3) := by decide +kernel

theorem sample_local :
    (masks.filter (fun m => m.1 != 199)).all (modPass 43 69)=true ∧
    (masks.filter (fun m => m.1 == 199)).any (fun m => !modPass 43 69 m)=true := by
  decide +kernel

theorem sample_sums :
    (∀ i, ∑ j, sampleValues i j = (∑ j, sampleValues 0 j)) ∧
    (∀ j, ∑ i, sampleValues i j = (∑ j, sampleValues 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessMovingWeight

#print axioms OMA.WitnessMovingWeight.pass_of_cube
#print axioms OMA.WitnessMovingWeight.admissible_exact
#print axioms OMA.WitnessMovingWeight.all_checked
#print axioms OMA.WitnessMovingWeight.parameter_count
#print axioms OMA.WitnessMovingWeight.no_completion
#print axioms OMA.WitnessMovingWeight.rational_scope
#print axioms OMA.WitnessMovingWeight.no_completion_q
#print axioms OMA.WitnessMovingWeight.sample_positive
#print axioms OMA.WitnessMovingWeight.sample_local
#print axioms OMA.WitnessMovingWeight.sample_sums
