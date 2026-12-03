import WholeSquareArrangementRationalCurves

/-! Coefficient and local contact lemmas for the moving cubic case. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCubics

open WholeSquareArrangementLines (Additive)
open Polynomial

abbrev Coeffs := Fin 4 → ℝ

def cube (a b : ℝ) : Coeffs := ![a^3,3*a^2*b,3*a*b^2,b^3]

theorem pure_sum_factor (a b : ℝ) :
    a^3+b^3=(a+b)*(a^2-a*b+b^2) := by ring

theorem pure_difference_factor (a b : ℝ) :
    a^3-b^3=(a-b)*(a^2+a*b+b^2) := by ring

theorem pure_sum_quadratic_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < a^2-a*b+b^2 := by
  have sq : 0 ≤ (a-b)^2 := sq_nonneg _
  rcases h with ha|hb
  · nlinarith only [sq, sq_pos_of_ne_zero ha, sq_nonneg b]
  · nlinarith only [sq, sq_nonneg a, sq_pos_of_ne_zero hb]

/-- In the chart with parameter zero, the constant and first coefficients
determine a pure cubic as long as its constant coefficient is nonzero. -/
theorem pure_first_jet {a b c d : ℝ}
    (av : b ≠ 0) (e0 : b^3=d^3) (e1 : 3*a*b^2=3*c*d^2) : a=c ∧ b=d := by
  have eb := ConicSection.cube_inj e0
  subst d
  have ne : 3*b^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ av)
  exact ⟨mul_right_cancel₀ ne (by linear_combination e1),rfl⟩

private def U (a : ℝ) : Coeffs := ![0,a,0,0]
private def V (b : ℝ) : Coeffs := ![b,2*b,b,0]
private def W (c : ℝ) : Coeffs := ![0,0,c,0]
private def Y (d : ℝ) : Coeffs := ![0,d,2*d,d]

def qPair (flip : Bool) (a b : ℝ) : Coeffs × Coeffs :=
  if flip then (V b,U a) else (U a,V b)

def rPair (flip : Bool) (c d : ℝ) : Coeffs × Coeffs :=
  if flip then (Y d,W c) else (W c,Y d)

/-- When the two paired gaps use different marked roots, the two completing
pure cubics cannot both be positive at a parameter in the marked chart. -/
theorem different_gap_pairs {a b c d s t u v w z : ℝ} (qa ra : Bool)
    (apos : 0 < a) (bpos : 0 < b) (dpos : 0 < d) (sp : 0 < s) (tp : 0 < t)
    (first : 0 < u*s+v*t) (second : 0 < w*s+z*t)
    (e : cube u v = (qPair qa a b).2 + (rPair ra c d).2 - (rPair ra c d).1)
    (f : cube w z = (rPair ra c d).1 + (qPair qa a b).1 - (qPair qa a b).2) : False := by
  cases qa <;> cases ra
  · have f₀ := congrFun f 0
    have f₃ := congrFun f 3
    simp [qPair,rPair,W,U,V,cube] at f₀ f₃
    have wz : z=0 := ConicSection.cube_inj (by simpa using f₃)
    have fw : w < 0 := by
      by_contra! h
      have h' := pow_nonneg h 3
      linarith
    rw [wz,zero_mul,add_zero] at second
    linarith only [second,mul_neg_of_neg_of_pos fw sp]
  · have e₀ := congrFun e 0
    have e₃ := congrFun e 3
    have f₀ := congrFun f 0
    have f₃ := congrFun f 3
    simp [qPair,rPair,Y,W,U,V,cube] at e₀ e₃ f₀ f₃
    have hw : w = -u := ConicSection.cube_inj (by rw [neg_pow]; norm_num; linarith)
    have hz : z = -v := ConicSection.cube_inj (by rw [neg_pow]; norm_num; linarith)
    rw [hw,hz] at second
    linarith only [first,second]
  · have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    simp [qPair,rPair,U,V,W,Y,cube] at h₀ h₁
    have hu : u=0 := ConicSection.cube_inj (by simpa using h₀)
    simp [hu] at h₁
    linarith
  · have h₀ := congrFun e 0
    have h₃ := congrFun e 3
    simp [qPair,rPair,U,V,W,Y,cube] at h₀ h₃
    have hu : u=0 := ConicSection.cube_inj (by simpa using h₀)
    have hv : v < 0 := by
      by_contra! h
      have h' := pow_nonneg h 3
      linarith
    rw [hu,zero_mul,zero_add] at first
    linarith only [first,mul_neg_of_neg_of_pos hv tp]

def sumPair (i j : ℕ) : Bool :=
  let a := min i j
  let b := max i j
  ([(2,12),(2,14),(3,4),(3,12),(3,14),(4,7),(7,12),(7,14)] : List (ℕ×ℕ)).contains (a,b)

def diffPair (i j : ℕ) : Bool :=
  let a := min i j
  let b := max i j
  ([(2,7),(4,14)] : List (ℕ×ℕ)).contains (a,b)

theorem sum_pairs_triangle_free : ∀ i j k : Fin 15,
    sumPair i j → sumPair j k → sumPair i k = false := by decide +kernel

theorem difference_pairs_disjoint : ∀ i j k : Fin 15,
    diffPair i j → diffPair i k → j=k := by decide +kernel

open WholeSquareArrangementConics (bit boxes cellReindex encode)

def mixedMaskReps : List ℕ :=
  [87,94,95,119,127,238,239,255,27,29,31,63,84,85,118]

def intersectsAllBoxes (m : ℕ) : Bool :=
  boxes.all (fun e => bit m e.1 || bit m e.2.1 || bit m e.2.2.1 || bit m e.2.2.2)

def movedMask (m : ℕ) (r c : Fin 6) (swap : Bool) : ℕ :=
  encode (fun e => bit m (cellReindex r c swap e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The masks with no pure rectangle and at least one pure cell are
covered by the eight connected and seven disconnected representatives. -/
theorem mixed_mask_coverage : ∀ m : Fin 512, m.val ≠ 511 →
    intersectsAllBoxes m.val → ∃ (r c : Fin 6) (swap : Bool),
      movedMask m.val r c swap ∈ mixedMaskReps := by
  decide +kernel

/-- In a three-dimensional value system with independent triples, the
loss at a marked point is at most one unit compared with a third of its
total contact order. -/
theorem marked_rank_three_budget (m n v : ℕ) (bound : m+n ≤ v+3) :
    m+n ≤ 3*v+3 := by omega

theorem unmarked_rank_three_budget (m n v : ℕ) (a : 3 ∣ m) (b : 3 ∣ n)
    (bound : m+n ≤ v+3) (single : m+n=3 → 1 ≤ v) :
    m+n ≤ 3*v := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  by_cases ij : i+j=1
  · have h : m+n=3 := by omega
    have vpos := single h
    omega
  · omega

/-- A mobile triple contact can occur at an ordinary point of the full
five-dimensional additive linear system. The normalized first five
coefficient jets have a nonsingular matrix there. -/
def contactExample (z : ℚ) (i j : Fin 3) : ℚ :=
  z^3 + (![0,1,2+z] : Fin 3 → ℚ) i + (![0,4+z^2,8+z^4] : Fin 3 → ℚ) j

theorem contactExample_additive (z : ℚ) : Additive (contactExample z) := by
  intro i j
  simp [contactExample]
  ring

theorem contactExample_values : ∀ i j : Fin 3,
    (contactExample 0 i j = 0 ↔ i=0 ∧ j=0) := by decide +kernel

noncomputable def contactSections (i j : Fin 3) : ℚ[X] :=
  X^3 + (![0,1,2+X] : Fin 3 → ℚ[X]) i + (![0,4+X^2,8+X^4] : Fin 3 → ℚ[X]) j

theorem contactSections_eval (z : ℚ) (i j : Fin 3) :
    (contactSections i j).eval z = contactExample z i j := by
  fin_cases i <;> fin_cases j <;> simp [contactSections,contactExample]

noncomputable def contactBasis (i : Fin 5) : ℚ[X] := X^i.val

theorem contactBasis_jets (i j : Fin 5) :
    (contactBasis i).coeff j.val = if i=j then 1 else 0 := by
  rw [contactBasis, coeff_X_pow]
  by_cases h : i=j
  · subst j
    simp
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h,Ne.symm ne]

theorem contactBasis_from_anchors :
    contactBasis 0 = contactSections 1 0 - contactSections 0 0 ∧
    contactBasis 1 = contactSections 2 0 - contactSections 0 0 - 2*contactBasis 0 ∧
    contactBasis 2 = contactSections 0 1 - contactSections 0 0 - 4*contactBasis 0 ∧
    contactBasis 3 = contactSections 0 0 ∧
    contactBasis 4 = contactSections 0 2 - contactSections 0 0 - 8*contactBasis 0 := by
  constructor <;> simp [contactBasis,contactSections]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCubics

open OMA.SemiMagicCubes.WholeSquareArrangementMovingCubics
#print axioms pure_sum_quadratic_pos
#print axioms pure_first_jet
#print axioms different_gap_pairs
#print axioms sum_pairs_triangle_free
#print axioms difference_pairs_disjoint
#print axioms mixed_mask_coverage
#print axioms marked_rank_three_budget
#print axioms unmarked_rank_three_budget
#print axioms contactExample_additive
#print axioms contactExample_values
#print axioms contactSections_eval
#print axioms contactBasis_jets
#print axioms contactBasis_from_anchors
