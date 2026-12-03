import WitnessMovingDiagonalSectionsRepeat

/-! Complete finite scopes for the moving linear sections and repeated-row chords. -/

namespace OMA.WitnessMovingDiagonalSections

open OMA.WitnessCommonProduct (sqrt? sqrt_of_square)

def marks : List ℚ := [1/5,1/4,1/3,1/2,2/3,3/4,4/5,5/6]
def slopes : List ℚ := (-1)::marks.map secantSlope

def tParameters : List (ℕ × ℕ) :=
  (List.range 49).flatMap fun n =>
    ((List.range n).filter fun a => decide (0<a ∧ a.Coprime n)).map fun a => (a,n)

theorem t_parameter_mem {a n : ℕ} (ha : 0<a) (han : a<n) (hn : n≤48)
    (hc : a.Coprime n) : (a,n) ∈ tParameters := by
  have hr : a ∈ (List.range n).filter (fun a => decide (0<a ∧ a.Coprime n)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr han,decide_eq_true ⟨ha,hc⟩⟩
  unfold tParameters
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨a,hr,rfl⟩⟩

def integralCoeffs (a n p q : ℤ) : ℤ × ℤ × ℤ :=
  (p^3*n^3+q^3*(-a^3+3*a^2*n+21*a*n^2+n^3),
   18*a*q*(p^2*n^2+4*q^2*(n^2-a^2)),
   54*a*q^2*(2*a*p*n-5*a^2*q+q*n^2))

theorem integral_coeffs {a n p q : ℤ} (hn : n≠0) (hq : q≠0) :
    let c := integralCoeffs a n p q
    let t := (a:ℚ)/n
    let s := (p:ℚ)/q
    let D := (q:ℚ)^3*(n:ℚ)^3
    (c.1:ℚ)=D*aCoeff t s ∧ (c.2.1:ℚ)=D*bCoeff t s ∧ (c.2.2:ℚ)=D*cCoeff t s := by
  have hnr : (n:ℚ)≠0 := by exact_mod_cast hn
  have hqr : (q:ℚ)≠0 := by exact_mod_cast hq
  dsimp [integralCoeffs,aCoeff,bCoeff,cCoeff]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp [hnr,hqr] <;> ring

def sectionRoots (s : ℚ) (p : ℕ × ℕ) : List ℚ :=
  let c := integralCoeffs p.1 p.2 s.num s.den
  quadraticRoots c.1 c.2.1 c.2.2

theorem section_covered {a n : ℕ} {s k : ℚ} (ha : 0<a) (han : a<n) (hk : k≠0)
    (hz : (6*((a:ℚ)/n)+s*k)^3=quotient ((a:ℚ)/n) k) :
    k ∈ sectionRoots s (a,n) := by
  have hn : n≠0 := by omega
  have hi : (n:ℤ)≠0 := by exact_mod_cast hn
  have hd : (s.den:ℤ)≠0 := by exact_mod_cast s.den_nz
  have hnq : 0<(n:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hdq : 0<(s.den:ℚ) := by exact_mod_cast s.pos
  have ht : 0<(a:ℚ)/n := div_pos (by exact_mod_cast ha) hnq
  have hlt : (a:ℚ)/n<1 :=
    (div_lt_iff₀ hnq).mpr (by simpa using (show (a:ℚ)<n by exact_mod_cast han))
  have he := slope_factor ((a:ℚ)/n) s k
  rw [hz,sub_self] at he
  have hz₀ := (mul_eq_zero.mp he.symm).resolve_left hk
  obtain ⟨hA,hB,hC⟩ := integral_coeffs (a:=(a:ℤ)) (p:=s.num) hi hd
  push_cast at hA hB hC
  rw [Rat.num_div_den] at hA hB hC
  unfold sectionRoots
  refine quadratic_covered (Or.inr ?_) ?_
  · rw [hB]
    exact (mul_pos (mul_pos (pow_pos hdq 3) (pow_pos hnq 3))
      (positive_linear_coeff ht hlt s)).ne'
  · rw [hA,hB,hC]
    linear_combination ((s.den:ℚ)^3*(n:ℚ)^3)*hz₀

def linearRoster : List (ℚ × ℚ) :=
  slopes.flatMap fun s => tParameters.flatMap fun p =>
    (sectionRoots s p).map fun k => ((p.1:ℚ)/p.2,k)

def expected : List (ℚ × ℚ) :=
  [(1/5,21/2),(1/5,0),(1/4,-684/103),(1/4,0),(1/3,-3),(1/3,0),
   (1/2,-84/37),(1/2,0),(2/3,-1008/461),(2/3,0),(3/4,-13932/6359),(3/4,0),
   (4/5,-14016/6373),(4/5,0),(5/6,-3700/1677),(5/6,0)]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem linear_counts : slopes.length=9 ∧ tParameters.length=711 := by decide +kernel
theorem exact_linear_roster : linearRoster=expected := by decide +kernel

theorem no_lift_in_linear_scope {a n : ℕ} {s k : ℚ}
    (ha : 0<a) (han : a<n) (hn : n≤48) (hc : a.Coprime n) (hs : s ∈ slopes)
    (hk : 0<k) (hw : k<3*((a:ℚ)/n)^2)
    (hz : (6*((a:ℚ)/n)+s*k)^3=quotient ((a:ℚ)/n) k) : False := by
  have hp := t_parameter_mem ha han hn hc
  have hr := section_covered ha han hk.ne' hz
  have hm : ((a:ℚ)/n,k) ∈ linearRoster := by
    unfold linearRoster
    exact List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ⟨(a,n),hp,List.mem_map.mpr ⟨k,hr,rfl⟩⟩⟩
  have hbad : expected.all (fun p => !decide (0<p.2 ∧ p.2<3*p.1^2))=true := by decide +kernel
  rw [exact_linear_roster] at hm
  have hf := List.all_eq_true.mp hbad _ hm
  simp [hk,hw] at hf

def ratioParameters : List (ℕ × ℕ) :=
  (List.range 29).flatMap fun n =>
    ((List.range (2*n)).filter fun a => decide (n<a ∧ a^3<2*n^3 ∧ a.Coprime n)).map fun a => (a,n)

theorem ratio_parameter_mem {a n : ℕ} (hna : n<a) (ha : a<2*n) (hn : n≤28)
    (hc : a^3<2*n^3) (hd : a.Coprime n) : (a,n) ∈ ratioParameters := by
  have hr : a ∈ (List.range (2*n)).filter (fun a => decide (n<a ∧ a^3<2*n^3 ∧ a.Coprime n)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ha,decide_eq_true ⟨hna,hc,hd⟩⟩
  unfold ratioParameters
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨a,hr,rfl⟩⟩

def crossResidual (q : ℚ) (p r : Option Point) : Option Point :=
  p.bind (fun x => r.bind (residual (ratioGap q) x))

def crossOperations (q : ℚ) : List (Option Point) :=
  match tangents q with
  | [a,b,c] => [crossResidual q a a,crossResidual q a b,crossResidual q a c,
                crossResidual q b b,crossResidual q b c,crossResidual q c c]
  | _ => []

def testedOperations (q : ℚ) : List (Option Point) := operations q ++ crossOperations q

theorem operations_count (q : ℚ) : (testedOperations q).length=12 := by rfl

def liftDisc (q t : ℚ) : ℚ := (3*t^2-ratioGap q)/(3*q^2)

def liftRoots (q : ℚ) (p : Point) (b : ℚ) : List ℚ :=
  let t := p.1
  let μ := q^2
  let k := ratioGap q
  [(1-t)/2,(μ-b)/2,(μ+b)/2,(1+t)/2,
   (3*μ*t-(2*μ^3+1)*b)/(2*k),((2+μ^3)*t-3*μ^2*b)/(2*k),
   (3*μ*t+(2*μ^3+1)*b)/(2*k),((2+μ^3)*t+3*μ^2*b)/(2*k),p.2/(2*k)]

def liftStatus (q : ℚ) (p : Option Point) : ℕ :=
  match p with
  | none => 0
  | some pt =>
    if pt.1=0 then 1
    else if ¬ (0<pt.1 ∧ pt.1<1 ∧ 0<ratioGap q ∧ ratioGap q<3*pt.1^2) then 2
    else
      match sqrt? (liftDisc q pt.1) with
      | none => 3
      | some b =>
        let g := liftRoots q pt b
        if !(g.all (fun r => decide (0<r))) then 4
        else if g.Nodup then 6 else 5

def slate (p : ℕ × ℕ) : List ℕ :=
  let q := (p.1:ℚ)/p.2
  (testedOperations q).map (liftStatus q)

theorem repeat_checked :
    ratioParameters.length=61 ∧
      ratioParameters.all (fun p => slate p==[2,2,2,2,5,2,2,2,2,2,2,2])=true := by
  decide +kernel

theorem no_lift_in_repeat_scope {a n : ℕ} (hp : (a,n) ∈ ratioParameters)
    {t z b : ℚ} (hq : some (t,z) ∈ testedOperations ((a:ℚ)/n))
    (ht : 0<t) (ht₁ : t<1) (hk : 0<ratioGap ((a:ℚ)/n))
    (hw : ratioGap ((a:ℚ)/n)<3*t^2) (hb : 0≤b) (hs : b^2=liftDisc ((a:ℚ)/n) t)
    (hpos : (liftRoots ((a:ℚ)/n) (t,z) b).all (fun r => decide (0<r))=true)
    (hd : (liftRoots ((a:ℚ)/n) (t,z) b).Nodup) : False := by
  have hr : sqrt? (liftDisc ((a:ℚ)/n) t)=some b := by rw [←hs,sqrt_of_square hb]
  have hm : liftStatus ((a:ℚ)/n) (some (t,z)) ∈ slate (a,n) := by
    change _ ∈ (testedOperations ((a:ℚ)/n)).map (liftStatus ((a:ℚ)/n))
    exact List.mem_map.mpr ⟨some (t,z),hq,rfl⟩
  have he := beq_iff_eq.mp (List.all_eq_true.mp repeat_checked.2 (a,n) hp)
  have hwin : 0<t ∧ t<1 ∧ 0<ratioGap ((a:ℚ)/n) ∧ ratioGap ((a:ℚ)/n)<3*t^2 :=
    ⟨ht,ht₁,hk,hw⟩
  have hcase : liftStatus ((a:ℚ)/n) (some (t,z))=6 := by
    rw [liftStatus,if_neg ht.ne',if_neg (fun hh => hh hwin),hr]
    simp [hpos,hd]
  rw [hcase,he] at hm
  simp at hm

def control : List ℚ := liftRoots (5/4) (31/32,750327/131072) (1/80)

theorem control_repeats :
    (testedOperations (5/4))[4]? = some (some (31/32,750327/131072)) ∧
    ratioGap (5/4)=11529/4096 ∧ (1/80:ℚ)^2=liftDisc (5/4) (31/32) ∧
    control.all (fun r => decide (0<r))=true ∧ control[4]! = control[2]! ∧
    control[5]! = control[3]! ∧ control[8]! = control[7]! := by decide +kernel

def controlValues : Fin 3 → Fin 3 → ℚ :=
  ![![control[7]!^3,control[1]!^3,control[4]!^3],
    ![control[0]!^3,control[8]!^3,control[3]!^3],
    ![control[5]!^3,control[2]!^3,control[6]!^3]]

theorem control_sums :
    (∀ i, ∑ j, controlValues i j=(∑ j, controlValues 0 j)) ∧
    (∀ j, ∑ i, controlValues i j=(∑ j, controlValues 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

end OMA.WitnessMovingDiagonalSections

#print axioms OMA.WitnessMovingDiagonalSections.t_parameter_mem
#print axioms OMA.WitnessMovingDiagonalSections.integral_coeffs
#print axioms OMA.WitnessMovingDiagonalSections.section_covered
#print axioms OMA.WitnessMovingDiagonalSections.linear_counts
#print axioms OMA.WitnessMovingDiagonalSections.exact_linear_roster
#print axioms OMA.WitnessMovingDiagonalSections.no_lift_in_linear_scope
#print axioms OMA.WitnessMovingDiagonalSections.ratio_parameter_mem
#print axioms OMA.WitnessMovingDiagonalSections.operations_count
#print axioms OMA.WitnessMovingDiagonalSections.repeat_checked
#print axioms OMA.WitnessMovingDiagonalSections.no_lift_in_repeat_scope
#print axioms OMA.WitnessMovingDiagonalSections.control_repeats
#print axioms OMA.WitnessMovingDiagonalSections.control_sums
