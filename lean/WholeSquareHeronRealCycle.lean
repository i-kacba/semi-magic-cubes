import WholeSquareHeronFourPositions
import WholeSquareHeronSexticMenu

/-! Real Cayley-cycle balance and a primitive value-table counterprofile. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRealCycle

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (Grid pair corner trace localJ)
open WholeSquareHeronSexticMenu (D chart)
open WholeSquareHeronFourPositions (Mask bit exists_mask hasCycle)
open scoped BigOperators

theorem negative_conjugates (x : ℝ) :
    Complex.normSq ⟨-1/2,x/2⟩=(1+x^2)/4 ∧
      Complex.normSq ⟨-1/2,-x/2⟩=(1+x^2)/4 := by
  constructor <;> simp [Complex.normSq] <;> ring

theorem positive_conjugate_product {x : ℝ} (hx : 1≤x) :
    max 1 (|(x-1)/2|)*max 1 (|(-x-1)/2|) =
      if x≤3 then (x+1)/2 else (x^2-1)/4 := by
  rw [abs_of_nonneg (by linarith : 0≤(x-1)/2),abs_of_nonpos (by linarith : (-x-1)/2≤0)]
  rw [max_eq_right (by linarith : 1≤ -((-x-1)/2))]
  split
  · rw [max_eq_left (by linarith : (x-1)/2≤1)]
    ring
  · rw [max_eq_right (by linarith : 1≤(x-1)/2)]
    ring

/-- In the real split branch, negating the root of the discriminant
can change one local factor by at most two relative to the product scale. -/
theorem positive_conjugate_bounds {a b : ℝ} (ha : 0≤a) (hb : b=a+1) :
    max 1 (a*b) ≤ max 1 a*max 1 b ∧ max 1 a*max 1 b ≤ 2*max 1 (a*b) := by
  rw [max_eq_right (by linarith : 1≤b)]
  by_cases h : a≤1
  · rw [max_eq_left h, one_mul]
    have ab : a*b≤b := mul_le_of_le_one_left (by linarith) h
    have b₂ : b≤2 := by linarith
    exact ⟨max_le (by linarith) ab,
      b₂.trans (by linarith [le_max_left (1:ℝ) (a*b)])⟩
  · have ab : 1≤a*b := by nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤b-1 by linarith)]
    rw [max_eq_right (le_of_not_ge h),max_eq_right ab]
    exact ⟨le_rfl,by linarith⟩

private abbrev twoHits (m : Grid Bool) (r : I) : Prop :=
  ∃ a b : I, a≠b ∧ m r a=true ∧ m r b=true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cycle_mask_facts :
    ∀ s : Mask, hasCycle (bit s)=true →
      (∀ k : I, ∃ i j : I, i≠k ∧ j≠k ∧ bit s i j=true) ∧
      ((∀ k : I, bit s k k=false) → ∀ i j : I, i≠j → bit s i j=true) ∧
      (∃ i j : I, i≠j ∧ twoHits (bit s) i ∧ twoHits (bit s) j) := by
  decide +kernel

theorem cycle_facts (m : Grid Bool) (h : hasCycle m=true) :
    (∀ k : I, ∃ i j : I, i≠k ∧ j≠k ∧ m i j=true) ∧
      ((∀ k : I, m k k=false) → ∀ i j : I, i≠j → m i j=true) ∧
      (∃ i j : I, i≠j ∧ twoHits m i ∧ twoHits m j) := by
  obtain ⟨s,e⟩ := exists_mask m
  have eq : bit s=m := funext (fun i => funext (e i))
  rw [←eq] at h ⊢
  exact cycle_mask_facts s h

/-- Positive magnitudes, with the unique negative position relabelled to
the diagonal in each row and column of the signed Cayley reading. -/
def Balance (q : Grid ℝ) : Prop :=
  (∀ i, q i i=q i (i+1)+q i (i+2)) ∧
    (∀ j, q j j=q (j+1) j+q (j+2) j)

private theorem fin_zero : (⟨0, by decide⟩ : I) = 0 := rfl
private theorem fin_one : (⟨1, by decide⟩ : I) = 1 := rfl
private theorem fin_two : (⟨2, by decide⟩ : I) = 2 := rfl

set_option maxHeartbeats 2500000 in
private theorem small_cross (q : Grid ℝ) (η : ℝ) (hη : 0≤η) (nonneg : ∀ i j, 0≤q i j)
    (bal : Balance q) (k a b : I) (ak : a≠k) (bk : b≠k)
    (h₁ : q k k≤η) (h₂ : q a b≤η) (i j : I) : q i j≤2*η := by
  have r₀ : q 0 0=q 0 1+q 0 2 := bal.1 0
  have r₁ : q 1 1=q 1 2+q 1 0 := bal.1 1
  have r₂ : q 2 2=q 2 0+q 2 1 := bal.1 2
  have c₀ : q 0 0=q 1 0+q 2 0 := bal.2 0
  have c₁ : q 1 1=q 2 1+q 0 1 := bal.2 1
  have c₂ : q 2 2=q 0 2+q 1 2 := bal.2 2
  have p₀₁ := nonneg 0 1
  have p₀₂ := nonneg 0 2
  have p₁₀ := nonneg 1 0
  have p₁₂ := nonneg 1 2
  have p₂₀ := nonneg 2 0
  have p₂₁ := nonneg 2 1
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp at ak bk
  all_goals
    fin_cases i <;> fin_cases j <;> dsimp only at h₁ h₂ ⊢ <;>
      simp only [fin_zero,fin_one,fin_two] at h₁ h₂ ⊢ <;>
      linarith only [hη,h₁,h₂,r₀,r₁,r₂,c₀,c₁,c₂,p₀₁,p₀₂,p₁₀,p₁₂,p₂₀,p₂₁]

/-- One cycle of small Cayley magnitudes bounds all nine magnitudes. -/
theorem signed_small_cycle (q : Grid ℝ) (η : ℝ) (hη : 0≤η) (nonneg : ∀ i j, 0≤q i j)
    (bal : Balance q) (cyc : hasCycle (fun i j => decide (q i j≤η))=true) :
    ∀ i j, q i j≤2*η := by
  have f := cycle_facts _ cyc
  by_cases d : ∃ k, q k k≤η
  · obtain ⟨k,small⟩ := d
    obtain ⟨a,b,ak,bk,extra⟩ := f.1 k
    exact small_cross q η hη nonneg bal k a b ak bk small (of_decide_eq_true extra)
  · have diag (k : I) : decide (q k k≤η)=false := by
      simp [show ¬ q k k≤η from fun n => d ⟨k,n⟩]
    have off (i j : I) (ij : i≠j) : q i j≤η := of_decide_eq_true (f.2.1 diag i j ij)
    intro i j
    by_cases h : i=j
    · subst j
      rw [bal.1 i]
      have h₁ : i≠i+1 := by revert i; decide
      have h₂ : i≠i+2 := by revert i; decide
      linarith only [off i (i+1) h₁,off i (i+2) h₂]
    · linarith only [off i j h,hη]

abbrev AngleClose (η L θ : ℝ) : Prop := θ≤η ∨ L-θ≤η

theorem two_angles_force_heavy {η L a b c : ℝ} (hη : 0≤η)
    (sum : a+b+c=L) (ha : AngleClose η L a) (hb : AngleClose η L b) :
    L-2*η≤a ∨ L-2*η≤b ∨ L-2*η≤c := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)

theorem angle_permutation_from_two (θ : Grid ℝ) (η L : ℝ)
    (hη : 0≤η) (nn : ∀ i j, 0≤θ i j)
    (rows : ∀ i, ∑ j, θ i j=L) (cols : ∀ j, ∑ i, θ i j=L)
    (h₀ : L-2*η≤θ 0 0) (h₁ : L-2*η≤θ 1 1) :
    (∀ i, L-4*η≤θ i i) ∧ (∀ i j, i≠j → θ i j≤4*η) := by
  simp only [Fin.sum_univ_three] at rows cols
  have h₂ : L-4*η≤θ 2 2 := by
    linarith only [h₀,h₁,cols 0,cols 1,rows 2,nn 1 0,nn 0 1]
  have D (i : I) : L-4*η≤θ i i := by
    fin_cases i <;> simp only [fin_zero,fin_one,fin_two] <;>
      first | linarith only [h₀,hη] | linarith only [h₁,hη] | exact h₂
  refine ⟨D,?_⟩
  intro i j ij
  have nn₀ := nn i 0
  have nn₁ := nn i 1
  have nn₂ := nn i 2
  have r := rows i
  have d := D i
  fin_cases i <;> fin_cases j <;> simp at ij <;>
    simp only [fin_zero,fin_one,fin_two] at nn₀ nn₁ nn₂ r d ⊢ <;>
    linarith only [nn₀,nn₁,nn₂,r,d]

theorem centered_angle_cost {θ η L : ℝ} (b : Bool)
    (outer : if b then η<θ else θ<L-η) :
    AngleClose η L θ ↔ (if b then L-θ else θ)≤η := by
  cases b
  · simp only [Bool.false_eq_true,if_false] at outer ⊢
    constructor
    · rintro (small | large)
      · exact small
      · linarith
    · exact Or.inl
  · simp only [if_true] at outer ⊢
    constructor
    · rintro (small | large)
      · linarith
      · exact large
    · exact Or.inr

/-- The archimedean matching can be taken to be the identity after
the two heavy entries have been relabelled to (0,0) and (1,1). -/
theorem negative_angle_cycle_after_matching (θ : Grid ℝ) (η L : ℝ)
    (hη : 0≤η) (sep : 5*η<L) (nn : ∀ i j, 0≤θ i j)
    (rows : ∀ i, ∑ j, θ i j=L) (cols : ∀ j, ∑ i, θ i j=L)
    (h₀ : L-2*η≤θ 0 0) (h₁ : L-2*η≤θ 1 1)
    (cyc : hasCycle (fun i j => decide (AngleClose η L (θ i j)))=true) :
    ∀ i j, (if i=j then L-θ i j else θ i j)≤2*η := by
  classical
  let q (i j : I) := if i=j then L-θ i j else θ i j
  have rs := rows
  have cs := cols
  simp only [Fin.sum_univ_three] at rs cs
  have qr (i : I) : L-θ i i=θ i (i+1)+θ i (i+2) := by
    fin_cases i
    · change L-θ 0 0=θ 0 1+θ 0 2
      linarith only [rs 0]
    · change L-θ 1 1=θ 1 2+θ 1 0
      linarith only [rs 1]
    · change L-θ 2 2=θ 2 0+θ 2 1
      linarith only [rs 2]
  have qc (i : I) : L-θ i i=θ (i+1) i+θ (i+2) i := by
    fin_cases i
    · change L-θ 0 0=θ 1 0+θ 2 0
      linarith only [cs 0]
    · change L-θ 1 1=θ 2 1+θ 0 1
      linarith only [cs 1]
    · change L-θ 2 2=θ 0 2+θ 1 2
      linarith only [cs 2]
  have first_ne (i : I) : i≠i+1 := by revert i; decide
  have second_ne (i : I) : i≠i+2 := by revert i; decide
  have bal : Balance q := by
    constructor <;> intro i
    · simpa [q,first_ne,second_ne] using qr i
    · simpa [q,(first_ne i).symm,(second_ne i).symm] using qc i
  have qn (i j : I) : 0≤q i j := by
    by_cases ij : i=j
    · subst j
      simpa [q,qr i] using add_nonneg (nn i (i+1)) (nn i (i+2))
    · simpa [q,ij] using nn i j
  obtain ⟨diag,off⟩ := angle_permutation_from_two θ η L hη nn rows cols h₀ h₁
  have bits : (fun i j => decide (AngleClose η L (θ i j))) =
      (fun i j => decide (q i j≤η)) := by
    funext i j
    have same : AngleClose η L (θ i j) ↔ q i j≤η := by
      by_cases e : i=j
      · subst j
        have heavy : η < θ i i := by linarith only [diag i,sep]
        simpa [q] using centered_angle_cost true heavy
      · have light : θ i j < L-η := by linarith only [off i j e,sep]
        simpa [q,e] using centered_angle_cost false light
    by_cases h : AngleClose η L (θ i j)
    · rw [decide_eq_true h, decide_eq_true (same.mp h)]
    · rw [decide_eq_false h, decide_eq_false (mt same.mpr h)]
  rw [bits] at cyc
  exact signed_small_cycle q η hη qn bal cyc

def arc (n h : ℤ) : Grid ℤ := chart (14641*n) (12321*n) (16*n) (1296*n) (7569*n+h)
def alpha : ℤ := 2*(12321*1296+16*7569-2304*5776)*2320-4*12321*1296*16
def beta : ℤ := 2320^2

theorem arc_entries (n h : ℤ) :
    arc n h= ![![12321*n,16*n,2304*n],
      ![1296*n,7569*n+h,5776*n-h],![1024*n,7056*n-h,6561*n+h]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [arc,chart] <;> ring

theorem arc_discriminant (n h : ℤ) :
    D (arc n h)=n^2*(alpha*n*h+beta*h^2) := by
  simp [arc,chart,D,localJ,corner,trace,pair,first,second,third,alpha,beta]
  ring

theorem arc_resultants :
    0<alpha ∧ 0<beta ∧
      7569*beta-alpha≠0 ∧ 5776*beta+alpha≠0 ∧
      7056*beta+alpha≠0 ∧ 6561*beta-alpha≠0 ∧ 2*alpha≠beta := by
  norm_num [alpha,beta]

theorem arc_primitive (n h q : ℤ) (all : ∀ i j, q∣arc n h i j) : q∣h := by
  rw [arc_entries] at all
  have n₀ : q∣12321*n := all 0 0
  have n₁ : q∣16*n := all 0 1
  have nn : q∣n := by
    have t := dvd_sub n₀ (dvd_mul_of_dvd_right n₁ 770)
    rw [show 12321*n-770*(16*n)=n by ring] at t
    exact t
  have p : q∣7569*n+h := all 1 1
  have t := dvd_sub p (dvd_mul_of_dvd_right nn 7569)
  rw [add_sub_cancel_left] at t
  exact t

theorem arc_non_cube (n h z : ℤ) (hn : n % 4 = 2) : z^3 ≠ arc n h 0 0 := by
  have cube : z^3 % 4 ≠ 2 := by
    rw [show z^3=z*z*z by ring, Int.mul_emod (z*z) z 4, Int.mul_emod z z 4]
    have hm : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm <;> norm_num [hm]
  have entry : arc n h 0 0 % 4 = 2 := by
    rw [arc_entries]
    change (12321*n) % 4 = 2
    rw [Int.mul_emod 12321 n 4]
    norm_num [hn]
  intro eq
  exact cube (eq ▸ entry)

private noncomputable def crossDepth (k : ℝ) (i j : I) : ℝ := if i=0 ∨ j=0 then k/3 else 0
private def rectDepth (a : Grid ℝ) (i j : I) :=
  a (first (third i)) (first (third j))+a (first (third i)) (second (third j))+
  a (second (third i)) (first (third j))+a (second (third i)) (second (third j))

private theorem cross_rectangle (k : ℝ) (i j : I) :
    rectDepth (crossDepth k) i j =
      if i=0 ∧ j=0 then 0 else if i=0 ∨ j=0 then 2*k/3 else k := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [rectDepth,crossDepth] <;> ring

theorem cross_depth_ledger (k : ℝ) (hk : 0≤k) :
    (∑ i,∑ j, crossDepth k i j)=5*k/3 ∧
      (∀ i j, max 0 (2*k-3*rectDepth (crossDepth k) i j)=if i=0 ∧ j=0 then 2*k else 0) ∧
      (2*k-5*(2*k)+6*(5*k/3)=2*k) := by
  have plus : max (0:ℝ) (2*k)=2*k := max_eq_right (by positivity)
  refine ⟨by simp [crossDepth,Fin.sum_univ_three]; ring,?_,by ring⟩
  intro i j
  rw [cross_rectangle]
  by_cases diagonal : i=0 ∧ j=0
  · simpa [diagonal] using plus
  · rw [if_neg diagonal, if_neg diagonal]
    split <;> exact max_eq_left (by linarith)

/-- Convert a cycle's archimedean edge bound to a bound on the same
edge after adding its exact finite contribution. -/
theorem edge_with_finite_cost {a H b g gc s c₀ c : ℝ}
    (height : H=a+(b-g)/2) (gcd : gc≤g) (err : c₀≤c)
    (arch : 2*a ≤ max c₀ (3*s-b+c)) :
    2*H ≤ max b (3*s)-gc+c := by
  rw [max_def] at arch
  split at arch
  · linarith [le_max_right b (3*s)]
  · linarith [le_max_left b (3*s)]

theorem cycle_counterprofile_numbers :
    (2+4+8:ℚ)=14 ∧ (9-5:ℚ)=4 ∧
      ((2+14+4:ℚ)/(2*16)=5/8) ∧ (5/8:ℚ)<1 := by norm_num

#print axioms negative_conjugates
#print axioms positive_conjugate_product
#print axioms positive_conjugate_bounds
#print axioms cycle_facts
#print axioms signed_small_cycle
#print axioms two_angles_force_heavy
#print axioms angle_permutation_from_two
#print axioms centered_angle_cost
#print axioms negative_angle_cycle_after_matching
#print axioms arc_entries
#print axioms arc_discriminant
#print axioms arc_resultants
#print axioms arc_primitive
#print axioms arc_non_cube
#print axioms cross_depth_ledger
#print axioms edge_with_finite_cost
#print axioms cycle_counterprofile_numbers

end OMA.SemiMagicCubes.WholeSquareHeronRealCycle
