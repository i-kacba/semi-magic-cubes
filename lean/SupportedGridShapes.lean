import QuarticClassDescent
import EdgeProductThreeTree
import ResearchClaims
import SixGapProduct

/-! The 25 possible labelled masks on a sorted integer grid whose rectangle
products are supported on 2 and 3 modulo rational fourth powers. -/

namespace OMA.SemiMagicCubes.SupportedGridShapes

open ResearchClaims ThreeAdicTree EdgeGluing QuarticClassDescent

def Supported (g : Grid ℤ) : Prop :=
  ∀ p q : Fin 3, ∃ i j : Fin 4, ∃ t : ℚ,
    (rectangleProduct g p q : ℚ) = (2:ℚ)^i.val * 3^j.val * t^4

/-- The reduced denominator of a rational scale has fourth power dividing the coefficient. -/
theorem denominator_fourth_dvd (P D : ℤ) (hD : D ≠ 0) (t : ℚ)
    (h : (P : ℚ) = (D : ℚ) * t^4) : (t.den : ℤ)^4 ∣ D := by
  have d := Rat.den_dvd P D
  have e : (P : ℚ) / D = t^4 := (div_eq_iff (by exact_mod_cast hD)).mpr (by rw [h,mul_comm])
  rw [Rat.divInt_eq_div, e, Rat.den_pow, Nat.cast_pow] at d
  exact d

theorem supported_scale_integral (P D : ℤ) (hD : D=9 ∨ D=27) (t : ℚ)
    (h : (P : ℚ) = (D : ℚ) * t^4) : t.den=1 := by
  have d := denominator_fourth_dvd P D (by rcases hD with rfl|rfl <;> decide) t h
  have pos := t.den_pos
  have le := Int.le_of_dvd (show 0<D by rcases hD with rfl|rfl <;> decide) d
  have small : t.den≤2 := by
    by_contra! hn
    have bound : (3:ℤ)^4 ≤ (t.den:ℤ)^4 := by gcongr; exact_mod_cast hn
    rcases hD with rfl|rfl <;> norm_num at bound <;> omega
  by_cases hd : t.den=2
  · rw [hd] at d
    rcases hD with rfl|rfl <;> norm_num at d
  · omega

private theorem integer_scale {P D : ℤ} (hD : D=9 ∨ D=27) {t : ℚ} (ht : 0<t)
    (e : (P:ℚ)=(D:ℚ)*t^4) : ∃ n : ℤ, 0<n ∧ P=D*n^4 := by
  have n := Rat.coe_int_num_of_den_eq_one (supported_scale_integral _ _ hD t e)
  rw [←n] at ht e
  exact ⟨t.num,by exact_mod_cast ht,by exact_mod_cast e⟩

private theorem rectangle_of_grid {g : Grid ℤ} (hg : SortedRootGrid g) (p q : Fin 3) :
    let i := (indexPair p).1; let k := (indexPair p).2
    let j := (indexPair q).1; let l := (indexPair q).2
    PositiveRect (g i j) (g i l) (g k j) (g k l) := by
  obtain ⟨_,hp,hr,hc,ha⟩ := hg
  dsimp only
  refine ⟨by exact_mod_cast hp _ _, by exact_mod_cast hr _ (pair_lt q),
    by exact_mod_cast hc _ (pair_lt p), by exact_mod_cast hc _ (pair_lt p),
    by exact_mod_cast hr _ (pair_lt q), ?_⟩
  have wrap (i k j l : Fin 3) : g i j^3+g k l^3=g i l^3+g k j^3 := by
    linarith only [ha i j, ha k l, ha i l, ha k j]
  exact_mod_cast wrap (indexPair p).1 (indexPair p).2 (indexPair q).1 (indexPair q).2

private theorem rational_edge (g : Grid ℤ) (p q : Fin 3) :
    edge (g (indexPair p).1 (indexPair q).1) (g (indexPair p).1 (indexPair q).2)
      (g (indexPair p).2 (indexPair q).1) (g (indexPair p).2 (indexPair q).2) =
      (rectangleProduct g p q : ℚ) := by
  unfold edge rectangleProduct horizontalStep verticalStep
  push_cast
  ring

theorem integer_classes {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g) (p q : Fin 3) :
    ∃ t : ℤ, 0 < t ∧ (rectangleProduct g p q=9*t^4 ∨ rectangleProduct g p q=27*t^4) := by
  obtain ⟨i,j,t,e⟩ := hs p q
  have rect := rectangle_of_grid hg p q
  dsimp only at rect
  have pos : 0 < (rectangleProduct g p q : ℚ) := by
    rw [←rational_edge]; unfold edge
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr rect.hab) (sub_pos.mpr rect.hac))
      (sub_pos.mpr rect.hbd)) (sub_pos.mpr rect.hcd)
  have ne : t ≠ 0 := by rintro rfl; simp [e] at pos
  have ap : |t|^4=t^4 := by rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have E := (rational_edge g p q).trans e
  rcases smooth_rectangle_classes rect (abs_pos.mpr ne) i j (by rwa [ap]) with d|d <;> rw [d] at e
  · obtain ⟨n,hn,en⟩ := integer_scale (D:=9) (Or.inl rfl) (abs_pos.mpr ne) (by simpa [ap] using e)
    exact ⟨n,hn,Or.inl en⟩
  · obtain ⟨n,hn,en⟩ := integer_scale (D:=27) (Or.inr rfl) (abs_pos.mpr ne) (by simpa [ap] using e)
    exact ⟨n,hn,Or.inr en⟩

/-- The marked predicate uses the rational fourth-power class of the actual integer product. -/
theorem supported_shape {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g) :
    FiveShapes (fun p q => ∃ t : ℚ, 0<t ∧ (rectangleProduct g p q : ℚ)=27*t^4) := by
  obtain ⟨hi,hp,hr,hc,ha⟩ := hg
  have shape := restrictedRectangleShape g hi hp hr hc ha (integer_classes ⟨hi,hp,hr,hc,ha⟩ hs)
  apply FiveShapes.congr shape
  intro p q
  constructor
  · rintro ⟨t,ht,e⟩
    exact ⟨t,by exact_mod_cast ht,by exact_mod_cast e⟩
  · rintro ⟨t,ht,e⟩
    exact integer_scale (D:=27) (Or.inr rfl) ht (by simpa using e)

#print axioms denominator_fourth_dvd
#print axioms supported_scale_integral
#print axioms integer_classes
#print axioms supported_shape

/-- Product of the three positive root differences within a row, times the
corresponding product in a column. This uses only the five roots on their union. -/
def cross (g : Grid ℤ) (i j : Fin 3) : ℚ :=
  (∏ q, (horizontalStep g i q : ℚ)) * (∏ p, (verticalStep g p j : ℚ))

/-- The unique pair index omitting the given index. -/
def opposite : Fin 3 → Fin 3 := ![2,1,0]

/-- Five rectangles get exponent 1 and the other four get exponent 3,
which represents an inverse modulo fourth powers. -/
def weight (i j p q : Fin 3) : ℕ :=
  if (p=opposite i ↔ q=opposite j) then 1 else 3

def crossExponent (e : Fin 3 → Fin 3 → ℕ) (i j : Fin 3) : ℕ :=
  ∑ p, ∑ q, e p q * weight i j p q

private def faces (h v : Fin 3 → Fin 3 → ℚ) (p q : Fin 3) : ℚ :=
  h (indexPair p).1 q * h (indexPair p).2 q * v p (indexPair q).1 * v p (indexPair q).2

private def negativeProduct (f : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : ℚ :=
  ∏ p, ∏ q, if weight i j p q=3 then f p q else 1

set_option maxHeartbeats 1000000 in
private theorem cross_identity (h v : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) :
    (∏ p, ∏ q, faces h v p q ^ weight i j p q) * (h i (opposite j) * v (opposite i) j)^4 =
    ((∏ q, h i q) * (∏ p, v p j))^2 * (negativeProduct (faces h v) i j)^4 := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [Fin.prod_univ_three,faces,weight,negativeProduct,opposite,indexPair,Fin.isValue] <;> ring

private theorem weighted_product (e : Fin 3 → Fin 3 → ℕ) (t : Fin 3 → Fin 3 → ℚ)
    (i j : Fin 3) :
    (∏ p, ∏ q, ((3:ℚ)^e p q * (t p q)^4) ^ weight i j p q) =
    3^crossExponent e i j * (∏ p, ∏ q, (t p q)^weight i j p q)^4 := by
  have eq (p q : Fin 3) :
      ((3:ℚ)^e p q*(t p q)^4)^weight i j p q =
      3^(e p q*weight i j p q)*((t p q)^weight i j p q)^4 := by
    rw [mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, Nat.mul_comm 4]
  simp_rw [eq,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow]
  rfl

theorem cross_positive {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : 0<cross g i j := by
  obtain ⟨_,_,hr,hc,_⟩ := hg
  apply mul_pos <;> apply Finset.prod_pos <;> intro p _
  · exact_mod_cast sub_pos.mpr (hr i (pair_lt p))
  · exact_mod_cast sub_pos.mpr (hc j (pair_lt p))

/-- A weighted combination of all nine fourth-power classes determines the
fourth-power class of the square of the five-cell cross. -/
theorem cross_fourth_power {g : Grid ℤ} (e : Fin 3 → Fin 3 → ℕ)
    (t : Fin 3 → Fin 3 → ℚ) (ht : ∀ p q, 0<t p q)
    (he : ∀ p q, (rectangleProduct g p q : ℚ)=3^e p q*(t p q)^4) (i j : Fin 3) :
    ∃ z : ℚ, (cross g i j)^2=3^crossExponent e i j*z^4 := by
  let h (r q : Fin 3) : ℚ := horizontalStep g r q
  let v (p c : Fin 3) : ℚ := verticalStep g p c
  have fp (p q : Fin 3) : faces h v p q=3^e p q*(t p q)^4 := by
    rw [←he]
    unfold faces rectangleProduct h v
    push_cast
    rfl
  let B := negativeProduct (faces h v) i j
  have hB : 0<B := by
    apply Finset.prod_pos; intro p _
    apply Finset.prod_pos; intro q _
    split
    · rw [fp]; exact mul_pos (by positivity) (pow_pos (ht p q) 4)
    · norm_num
  have X := cross_identity h v i j
  change (∏ p, ∏ q, faces h v p q ^ weight i j p q) * _ =
      (cross g i j)^2 * B^4 at X
  simp_rw [fp] at X
  rw [weighted_product] at X
  refine ⟨((∏ p, ∏ q, (t p q)^weight i j p q) * (h i (opposite j)*v (opposite i) j))/B,?_⟩
  field_simp
  linear_combination -X

private theorem square_root_class {x z : ℚ} (hx : 0<x) (n : ℕ) (h : x^2=3^n*z^4) :
    (n%4=0 ∧ IsSquare x) ∨ (n%4=2 ∧ ∃ v : ℚ, x=3*v^2) := by
  let s : ℚ := 3^(n/4)*z
  have splitPow : (3:ℚ)^n=3^(n%4)*(3^(n/4))^4 := by
    rw [←pow_mul,←pow_add]; congr 1; omega
  have H : x^2=3^(n%4)*s^4 := by rw [h,splitPow]; dsimp [s]; ring
  have sn : s ≠ 0 := by intro e; rw [e] at H; simp at H; linarith
  have square : IsSquare ((3:ℚ)^(n%4)) := by
    refine ⟨x/s^2,?_⟩
    field_simp
    linear_combination -H
  have cases : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases cases with r|r|r|r <;> rw [r] at square H
  · left
    refine ⟨r,s,?_⟩
    apply (sq_eq_sq₀ hx.le (mul_self_nonneg s)).mp
    linear_combination H
  · norm_num at square
  · right
    refine ⟨r,s,?_⟩
    apply (sq_eq_sq₀ hx.le (by positivity)).mp
    linear_combination H
  · norm_num at square

/-- The shared roots force a square or three times a square at each cross.
The labels specify which one, via the exponent modulo four. -/
theorem cross_square_class {g : Grid ℤ} (hg : SortedRootGrid g) (e : Fin 3 → Fin 3 → ℕ)
    (t : Fin 3 → Fin 3 → ℚ) (ht : ∀ p q, 0<t p q)
    (he : ∀ p q, (rectangleProduct g p q : ℚ)=3^e p q*(t p q)^4) (i j : Fin 3) :
    (crossExponent e i j%4=0 ∧ IsSquare (cross g i j)) ∨
    (crossExponent e i j%4=2 ∧ ∃ v : ℚ, cross g i j=3*v^2) := by
  obtain ⟨z,hz⟩ := cross_fourth_power e t ht he i j
  exact square_root_class (cross_positive hg i j) _ hz

theorem supported_cross {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g) (i j : Fin 3) :
    IsSquare (cross g i j) ∨ ∃ v : ℚ, cross g i j=3*v^2 := by
  have classes (p q : Fin 3) : ∃ k : ℕ, ∃ u : ℚ, 0<u ∧
      (rectangleProduct g p q : ℚ)=3^k*u^4 := by
    obtain ⟨u,hu,h9|h27⟩ := integer_classes hg hs p q
    · exact ⟨2,u,by exact_mod_cast hu,by exact_mod_cast h9⟩
    · exact ⟨3,u,by exact_mod_cast hu,by exact_mod_cast h27⟩
  choose e t ht he using classes
  exact (cross_square_class hg e t ht he i j).imp And.right And.right

/-- An all-square supported grid has all nine rectangle products in class 9.
For that label pattern every row-column cross is three times a rational square. -/
theorem all_nine_cross {g : Grid ℤ} (hg : SortedRootGrid g)
    (h9 : ∀ p q, ∃ t : ℚ, 0<t ∧ (rectangleProduct g p q : ℚ)=9*t^4) (i j : Fin 3) :
    ∃ v : ℚ, cross g i j=3*v^2 := by
  choose t ht he using h9
  have n : crossExponent (fun _ _ => 2) i j=34 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases cross_square_class hg (fun _ _ => 2) t ht (by norm_num; exact he) i j with h|h
  · rw [n] at h; norm_num at h
  · exact h.2

theorem supported_all_square_cross {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g)
    (squares : ∀ p q, IsSquare (rectangleProduct g p q : ℚ)) (i j : Fin 3) :
    ∃ v : ℚ, cross g i j=3*v^2 := by
  apply all_nine_cross hg _ i j
  intro p q
  obtain ⟨n,hn,e|e⟩ := integer_classes hg hs p q
  · exact ⟨n,by exact_mod_cast hn,by exact_mod_cast e⟩
  · obtain ⟨w,hw⟩ := squares p q
    have e' : (rectangleProduct g p q : ℚ)=27*(n:ℚ)^4 := by exact_mod_cast e
    have hn' : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
    have impossible : IsSquare (3:ℚ) := by
      refine ⟨w/(3*(n:ℚ)^2),?_⟩
      field_simp
      linear_combination hw-e'
    norm_num at impossible

#print axioms cross_identity
#print axioms cross_positive
#print axioms cross_fourth_power
#print axioms cross_square_class
#print axioms supported_cross
#print axioms all_nine_cross
#print axioms supported_all_square_cross

def countTrue (b : Fin 3 → Fin 3 → Bool) : ℕ :=
  ∑ i, ∑ j, (b i j).toNat

private def labelExponent (b : Fin 3 → Fin 3 → Bool) (p q : Fin 3) : ℕ :=
  if b p q then 3 else 2

private def countPair (b : Fin 3 → Fin 3 → Bool) : ℕ × ℕ :=
  (countTrue b, countTrue (fun i j => decide (crossExponent (labelExponent b) i j % 4 = 0)))

private def counts : List (ℕ × ℕ) := [(0,0),(4,0),(6,3),(8,4)]

private theorem five_mask_counts (b : Fin 3 → Fin 3 → Bool)
    (h : FiveShapes (fun p q => b p q=true)) : countPair b ∈ counts := by
  have replaceMask (M : Fin 3 → Fin 3 → Prop) [DecidableRel M]
      (hm : ∀ i j, b i j=true ↔ M i j) : b=fun i j => decide (M i j) :=
    funext fun i => funext fun j => Bool.eq_iff_iff.mpr (by simpa using hm i j)
  rcases h with none|⟨r,c,block⟩|⟨r,row⟩|⟨c,col⟩|⟨r,c,one⟩
  · rw [replaceMask (fun _ _ => False) (by simpa using none)]
    decide +kernel
  · rw [replaceMask _ block]
    exact (show ∀ r c : Fin 3, countPair (fun i j => decide (i≠r ∧ j≠c)) ∈ counts by decide +kernel) r c
  · rw [replaceMask _ row]
    exact (show ∀ r : Fin 3, countPair (fun i _ => decide (i≠r)) ∈ counts by decide +kernel) r
  · rw [replaceMask _ col]
    exact (show ∀ c : Fin 3, countPair (fun _ j => decide (j≠c)) ∈ counts by decide +kernel) c
  · rw [replaceMask _ one]
    exact (show ∀ r c : Fin 3, countPair (fun i j => decide (i≠r ∨ j≠c)) ∈ counts by decide +kernel) r c

def Marked (g : Grid ℤ) (p q : Fin 3) : Prop :=
  ∃ t : ℚ, 0<t ∧ (rectangleProduct g p q : ℚ)=27*t^4

private noncomputable def truth (P : Prop) : Bool := @decide P (Classical.propDecidable P)

private theorem truth_iff (P : Prop) : truth P=true ↔ P := @decide_eq_true_iff P (Classical.propDecidable P)

noncomputable def countWhere (M : Fin 3 → Fin 3 → Prop) : ℕ :=
  countTrue fun i j => truth (M i j)

/-- Number of class-27 faces versus number of square five-cell crosses.
In particular at least five of the nine crosses are nonsquares. -/
theorem supported_counts {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g) :
    (countWhere (Marked g), countWhere (fun i j => IsSquare (cross g i j))) ∈
      ([(0,0),(4,0),(6,3),(8,4)] : List (ℕ × ℕ)) := by
  classical
  let b (p q : Fin 3) := truth (Marked g p q)
  have sh : FiveShapes (fun p q => b p q=true) :=
    (supported_shape hg hs).congr (fun p q => (truth_iff (Marked g p q)).symm)
  have e (p q : Fin 3) : ∃ t : ℚ, 0<t ∧
      (rectangleProduct g p q : ℚ)=3^(labelExponent b p q)*t^4 := by
    by_cases m : Marked g p q
    · have bit : b p q=true := (truth_iff _).mpr m
      simpa [labelExponent,bit,Marked,show (3:ℚ)^3=27 by norm_num] using m
    · obtain ⟨t,ht,eq|eq⟩ := integer_classes hg hs p q
      · refine ⟨t,by exact_mod_cast ht,?_⟩
        have bit : ¬b p q=true := fun h => m ((truth_iff _).mp h)
        simpa [labelExponent,bit,show (3:ℚ)^2=9 by norm_num] using
          (show (rectangleProduct g p q : ℚ)=9*(t:ℚ)^4 by exact_mod_cast eq)
      · exact False.elim (m ⟨t,by exact_mod_cast ht,by exact_mod_cast eq⟩)
  choose t ht he using e
  have same (i j : Fin 3) :
      IsSquare (cross g i j) ↔ crossExponent (labelExponent b) i j % 4=0 := by
    rcases cross_square_class hg _ t ht he i j with ⟨h,yes⟩|⟨h,v,hv⟩
    · exact iff_of_true yes h
    · have nv : v≠0 := by rintro rfl; have := cross_positive hg i j; rw [hv] at this; norm_num at this
      have no : ¬IsSquare (cross g i j) := by
        rintro ⟨x,hx⟩
        have bad : IsSquare (3:ℚ) := by
          refine ⟨x/v,?_⟩
          field_simp
          linear_combination hx-hv
        norm_num at bad
      exact iff_of_false no (by omega)
  have pattern : (fun i j => truth (IsSquare (cross g i j))) =
      (fun i j => decide (crossExponent (labelExponent b) i j % 4=0)) :=
    funext fun i => funext fun j => Bool.eq_iff_iff.mpr <|
      (truth_iff _).trans ((same i j).trans decide_eq_true_iff.symm)
  change (countTrue b, countTrue (fun i j => truth (IsSquare (cross g i j)))) ∈ counts
  rw [pattern]
  exact five_mask_counts b sh

/-- The five positive entries on the first row and first column of the
eight-cube control already obstruct supported completion. -/
theorem eight_cube_cross_exclusion {g : Grid ℤ} (hg : SortedRootGrid g)
    (row : ∀ j, g 0 j=(eightRoots 0 j : ℤ)) (col : ∀ i, g i 0=(eightRoots i 0 : ℤ)) :
    ¬Supported g := by
  intro hs
  have val : cross g 0 0=5540547750545915037225732358285056 := by
    simp only [cross,Fin.prod_univ_three,horizontalStep,verticalStep,row,col]
    decide +kernel
  rcases supported_cross hg hs 0 0 with s|⟨v,hv⟩
  · rw [val] at s; norm_num at s
  · have s : IsSquare (3*cross g 0 0) := ⟨3*v,by rw [hv]; ring⟩
    rw [val] at s; norm_num at s

#print axioms five_mask_counts
#print axioms supported_counts
#print axioms eight_cube_cross_exclusion

private def Norm (d : ℚ) : Prop := ∃ a b : ℚ, d=a^2+a*b+b^2

private theorem norm_mul {x y : ℚ} (hx : Norm x) (hy : Norm y) : Norm (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a*c-b*d,a*d+b*c+b*d,by ring⟩

private theorem norm_triple (f : Fin 3 → ℚ) (h : ∀ p, Norm (f p)) : Norm (∏ p, f p) := by
  rw [Fin.prod_univ_three]
  exact norm_mul (norm_mul (h 0) (h 1)) (h 2)

/-- A condition on the six axial cube gaps alone. Their positive product is
a norm from the Eisenstein field in every supported grid. -/
theorem six_gap_norm {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g) :
    ∃ a b : ℚ, (SixGaps.gapProduct g : ℚ)=a^2+a*b+b^2 := by
  let lin (f : Fin 3 → ℤ) (p : Fin 3) : ℚ := f (indexPair p).2 - (f (indexPair p).1 : ℚ)
  let quad (f : Fin 3 → ℤ) (p : Fin 3) : ℚ :=
    let x : ℚ := f (indexPair p).2
    let y : ℚ := f (indexPair p).1
    x^2+x*y+y^2
  have factor (f : Fin 3 → ℤ) (p : Fin 3) :
      ((f (indexPair p).2 ^ 3 - f (indexPair p).1 ^ 3 : ℤ) : ℚ) = lin f p*quad f p := by
    push_cast
    dsimp [lin,quad]; ring
  let r := g 0
  let c (i : Fin 3) := g i 0
  have cp : cross g 0 0=(∏ p, lin r p)*(∏ p, lin c p) := by
    simp [cross,horizontalStep,verticalStep,lin,r,c]
  have gap : (SixGaps.gapProduct g : ℚ)=cross g 0 0*((∏ p, quad r p)*(∏ p, quad c p)) := by
    rw [cp]
    unfold SixGaps.gapProduct SixGaps.gap SixGaps.transpose
    simp only [Int.cast_mul,Int.cast_prod]
    change (∏ p, ((c (indexPair p).2 ^3 - c (indexPair p).1 ^3 : ℤ) : ℚ)) *
      (∏ p, ((r (indexPair p).2 ^3 - r (indexPair p).1 ^3 : ℤ) : ℚ)) = _
    simp_rw [factor,Finset.prod_mul_distrib]
    ac_rfl
  have cn : Norm (cross g 0 0) := by
    rcases supported_cross hg hs 0 0 with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨a,0,by rw [ha]; ring⟩
    · exact ⟨a,a,by rw [ha]; ring⟩
  have qn (f : Fin 3 → ℤ) := norm_triple (quad f) fun p =>
    (show Norm (quad f p) from ⟨f (indexPair p).2, f (indexPair p).1, rfl⟩)
  rw [gap]
  exact norm_mul cn (norm_mul (qn r) (qn c))

theorem six_gap_inert_even {g : Grid ℤ} (hg : SortedRootGrid g) (hs : Supported g)
    (p : ℕ) [Fact p.Prime] (hp : p%3=2) : Even (padicValInt p (SixGaps.gapProduct g)) := by
  obtain ⟨a,b,h⟩ := six_gap_norm hg hs
  have E : Even (padicValRat p (a^2+a*b+b^2)) := by
    rcases lt_trichotomy b 0 with hb|hb|hb
    · convert inert_pair hp (-a) (-b) (by linarith) using 2; ring
    · rw [hb]; simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0),padicValRat.pow]
      exact ⟨padicValRat p a,by ring⟩
    · exact inert_pair hp a b hb
  rw [←h,padicValRat.of_int] at E
  exact_mod_cast E

#print axioms six_gap_norm
#print axioms six_gap_inert_even

/-- This uses only the first row and first column of the eight-cube control. -/
def controlGapProduct : ℤ := SixGaps.gapProduct fun i j => (eightRoots i j : ℤ)

theorem control_gap_eleven : padicValInt 11 controlGapProduct=1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have d : (11:ℤ)^1 ∣ controlGapProduct := by decide +kernel
  have n : ¬(11:ℤ)^2 ∣ controlGapProduct := by decide +kernel
  have nonzero : controlGapProduct≠0 := by decide +kernel
  have lo := ((padicValInt_dvd_iff (p:=11) 1 controlGapProduct).mp d).resolve_left nonzero
  have hi : ¬2≤padicValInt 11 controlGapProduct :=
    fun h => n ((padicValInt_dvd_iff (p:=11) 2 controlGapProduct).mpr (Or.inr h))
  omega

/-- The exclusion survives arbitrary common rescaling of all six cube gaps
and translation of the cube values, since those preserve this square class. -/
theorem control_gap_squareclass_exclusion {g : Grid ℤ} (hg : SortedRootGrid g) {s : ℚ}
    (hs : s≠0) (h : (SixGaps.gapProduct g : ℚ)=(controlGapProduct : ℚ)*s^2) : ¬Supported g := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro supp
  obtain ⟨k,hk⟩ := six_gap_inert_even hg supp 11 (by decide)
  have v := congrArg (padicValRat 11) h
  rw [padicValRat.mul (by exact_mod_cast (by decide +kernel : controlGapProduct≠0)) (pow_ne_zero _ hs),
    padicValRat.pow,padicValRat.of_int,padicValRat.of_int,control_gap_eleven] at v
  omega

theorem control_gap_homothety_exclusion {g : Grid ℤ} (hg : SortedRootGrid g) {k : ℚ} (hk : k≠0)
    (row : ∀ p, (SixGaps.gap g p : ℚ)=k*SixGaps.gap (fun i j => (eightRoots i j : ℤ)) p)
    (col : ∀ q, (SixGaps.gap (SixGaps.transpose g) q : ℚ)=
      k*SixGaps.gap (SixGaps.transpose (fun i j => (eightRoots i j : ℤ))) q) : ¬Supported g := by
  apply control_gap_squareclass_exclusion hg (s:=k^3) (pow_ne_zero _ hk)
  simp only [controlGapProduct,SixGaps.gapProduct,Int.cast_mul,Int.cast_prod]
  simp_rw [row,col,Finset.prod_mul_distrib]
  simp
  ring

#print axioms control_gap_eleven
#print axioms control_gap_squareclass_exclusion
#print axioms control_gap_homothety_exclusion

end OMA.SemiMagicCubes.SupportedGridShapes
