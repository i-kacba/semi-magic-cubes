import WholeSquareXiaoMarkedBudget

/-! A uniform reduction to one adjacent difference of residual line products. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoLineGap

open ResearchClaims WholeSquareXiaoHeight WholeSquareXiaoMatching
open WholeSquareXiaoMarkedBudget (deficit)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareMixedResidualHeight (minGap minGap_axial minGap_pos)
open scoped BigOperators

def physicalResidue (X : Data) (i j : I) := X.r (j-i) (j+i)
def rowScore (X : Data) (i : I) := ∏ j, physicalResidue X i j
def colScore (X : Data) (j : I) := ∏ i, physicalResidue X i j

private theorem index_arithmetic :
    ((0:I)-1=2) ∧ ((0:I)-2=1) ∧ ((1:I)-2=2) ∧ ((2:I)-1=1) ∧
    ((0:I)-0=0) ∧ ((1:I)-0=1) ∧ ((2:I)-0=2) ∧ ((1:I)-1=0) ∧ ((2:I)-2=0) ∧
    ((0:I)+0=0) ∧ ((0:I)+1=1) ∧ ((0:I)+2=2) ∧ ((1:I)+0=1) ∧ ((1:I)+1=2) ∧
    ((1:I)+2=0) ∧ ((2:I)+0=2) ∧ ((2:I)+1=0) ∧ ((2:I)+2=1) := by decide

private theorem index_cases : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide

private theorem physical_factor {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    let X := gridData hg
    g i j = (X.u (j-i):ℤ)*physicalResidue X i j*X.v (j+i) := by
  let X := gridData hg
  change g i j = (X.u (j-i):ℤ)*X.r (j-i) (j+i)*X.v (j+i)
  rw [←cross_back g i j]
  exact X.factor _ _

theorem row_product {g : Grid ℤ} (hg : g∈candidates) (i : I) :
    (∏ j, g i j)=((gridData hg).P:ℤ)*rowScore (gridData hg) i := by
  let X := gridData hg
  have fact (j : I) := physical_factor hg i j
  change (∏ j, g i j)=(X.P:ℤ)*rowScore X i
  simp only [Fin.prod_univ_three, fact, rowScore, Data.P, Nat.cast_mul]
  rcases index_cases i with rfl|rfl|rfl
  all_goals
    simp only [index_arithmetic]
    ring

theorem col_product {g : Grid ℤ} (hg : g∈candidates) (j : I) :
    (∏ i, g i j)=((gridData hg).P:ℤ)*colScore (gridData hg) j := by
  let X := gridData hg
  have fact (i : I) := physical_factor hg i j
  change (∏ i, g i j)=(X.P:ℤ)*colScore X j
  simp only [Fin.prod_univ_three, fact, colScore, Data.P, Nat.cast_mul]
  rcases index_cases j with rfl|rfl|rfl
  all_goals
    simp only [index_arithmetic]
    ring

theorem score_products (X : Data) :
    rowScore X 0*rowScore X 1*rowScore X 2=total X.r ∧
    colScore X 0*colScore X 1*colScore X 2=total X.r := by
  simp only [rowScore,colScore,total,physicalResidue,Fin.prod_univ_three,index_arithmetic]
  constructor <;> ring

private theorem cube_amgm {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    3*a*b*c≤a^3+b^3+c^3 := by
  have h := mul_nonneg (show 0≤a+b+c by omega)
    (show 0≤(a-b)^2+(b-c)^2+(c-a)^2 by positivity)
  nlinarith only [h]

/-- A common positive shift of three cubes increases the geometric mean
of their values by at least the shift. Both triples are expressed in roots. -/
theorem common_shift {a b c d e f h : ℤ} (ap : 0≤a) (bp : 0≤b) (cp : 0≤c) (hp : 0≤h)
    (ea : d^3=a^3+h) (eb : e^3=b^3+h) (ec : f^3=c^3+h) : h≤d*e*f-a*b*c := by
  have h1 := mul_le_mul_of_nonneg_right (cube_amgm ap bp cp) (sq_nonneg h)
  have h2 := mul_le_mul_of_nonneg_right
    (cube_amgm (mul_nonneg ap bp) (mul_nonneg bp cp) (mul_nonneg cp ap)) hp
  suffices a*b*c+h≤d*e*f by linarith only [this]
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
  rw [mul_pow,mul_pow,ea,eb,ec]
  nlinarith only [h1,h2]

private theorem geom_row_gap {g : Grid ℤ} (hg : SortedRootGrid g) {i j : I} (ij : i<j) :
    g j 0^3-g i 0^3 ≤ (∏ k, g j k)-(∏ k, g i k) := by
  let h := g j 0^3-g i 0^3
  have hp : 0<h := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
    (hg.2.2.2.1 0 ij))
  have shift (k : I) : g j k^3=g i k^3+h := by
    dsimp only [h]
    linarith only [AxialSearch.rectangle hg j i k 0]
  simpa only [Fin.prod_univ_three] using common_shift (hg.2.1 i 0).le (hg.2.1 i 1).le
    (hg.2.1 i 2).le hp.le (shift 0) (shift 1) (shift 2)

/-- Use the smaller of the two residual product increments at the lower end
of the physical axes. -/
def gapScore (X : Data) := min (rowScore X 1-rowScore X 0) (colScore X 1-colScore X 0)

private theorem physical_lines {g : Grid ℤ} (hg : g∈candidates) :
    (minGap g≤(∏ j, g 1 j)-(∏ j, g 0 j)) ∧
    (minGap g≤(∏ i, g i 1)-(∏ i, g i 0)) := by
  have rv : minGap g ≤ g 1 0^3-g 0 0^3 :=
    (min_le_left _ _ : minGap g ≤ min (SixGaps.gap g 0) (SixGaps.gap g 2)).trans (min_le_left _ _)
  have cv : minGap g ≤ g 0 1^3-g 0 0^3 :=
    (min_le_right _ _ : minGap g ≤ min (SixGaps.gap (SixGaps.transpose g) 0)
      (SixGaps.gap (SixGaps.transpose g) 2)).trans (min_le_left _ _)
  exact ⟨rv.trans (geom_row_gap hg.1 (by decide)),
    cv.trans (geom_row_gap (AxialSearch.transpose_grid hg.1) (by decide))⟩

theorem minimum_le {g : Grid ℤ} (hg : g∈candidates) :
    minGap g≤((gridData hg).P:ℤ)*gapScore (gridData hg) := by
  let X := gridData hg
  obtain ⟨r,c⟩ := physical_lines hg
  rw [row_product hg 1,row_product hg 0,←mul_sub] at r
  rw [col_product hg 1,col_product hg 0,←mul_sub] at c
  unfold gapScore
  rcases le_total (rowScore X 1-rowScore X 0) (colScore X 1-colScore X 0) with h|h
  · rw [min_eq_left h]
    exact r
  · rw [min_eq_right h]
    exact c

private theorem score_pos (X : Data) (i : I) : 0<rowScore X i :=
  Finset.prod_pos fun _ _ => X.rpos _ _

private theorem P_pos (X : Data) : 0<(X.P:ℤ) := by
  have u : 0<∏ i, X.u i := Finset.prod_pos fun i _ => X.up i
  have v : 0<∏ j, X.v j := Finset.prod_pos fun j _ => X.vp j
  exact_mod_cast mul_pos u v

private theorem normalized_mono {g : Grid ℤ} (hg : SortedRootGrid g) {P : ℤ} (pp : 0<P)
    {f : I → ℤ} (eq : ∀ i, (∏ j, g i j)=P*f i) : StrictMono f := by
  intro i k ik
  have big : (∏ j, g i j)<∏ j, g k j := by
    apply Finset.prod_lt_prod
    · exact fun j _ => hg.2.1 i j
    · exact fun j _ => (hg.2.2.2.1 j ik).le
    · exact ⟨0,Finset.mem_univ _,hg.2.2.2.1 0 ik⟩
  rw [eq,eq] at big
  exact lt_of_mul_lt_mul_left big pp.le

private theorem row_asc {g : Grid ℤ} (hg : g∈candidates) : StrictMono (rowScore (gridData hg)) :=
  normalized_mono hg.1 (P_pos _) (row_product hg)

theorem score_smaller {g : Grid ℤ} (hg : g∈candidates) :
    0<gapScore (gridData hg) ∧ gapScore (gridData hg)^2 < (budget g:ℤ) := by
  let X := gridData hg
  have gp := pos_of_mul_pos_right ((minGap_pos hg.1).trans_le (minimum_le hg)) (P_pos X).le
  have gap_lt : gapScore X < rowScore X 1 :=
    (min_le_left _ _).trans_lt (sub_lt_self _ (score_pos X 0))
  have asc : rowScore X 1 < rowScore X 2 := row_asc hg (by decide)
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  refine ⟨gp,?_⟩
  calc
    _ < (rowScore X 1)^2 := pow_lt_pow_left₀ gap_lt gp.le (by decide)
    _ ≤ rowScore X 0*rowScore X 1*rowScore X 2 := by
      have h := mul_le_mul_of_nonneg_left asc.le (score_pos X 1).le
      have h' := mul_le_mul_of_nonneg_right (show 1≤rowScore X 0 from score_pos X 0)
        (mul_pos (score_pos X 1) (score_pos X 2)).le
      nlinarith only [h,h']
    _ = _ := (score_products X).1.trans B

/-- The remaining axial parameter is the exact scale deficit times the cube
of one residual line increment. -/
def axialBudget (X : Data) : ℤ := (deficit X:ℤ)*gapScore X^3

theorem axial_cap {g : Grid ℤ} (hg : g∈candidates) :
    (minGap g)^3 ≤ 3*(g 2 2)^3*axialBudget (gridData hg) := by
  let X := gridData hg
  have bound := WholeSquareXiaoMarkedBudget.scale_le_deficit hg
  calc
    _ ≤ ((X.P:ℤ)*gapScore X)^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
      (minimum_le hg)
    _ = (X.P:ℤ)^3*gapScore X^3 := mul_pow _ _ _
    _ ≤ ((deficit X:ℤ)*(3*g 2 2^3))*gapScore X^3 := mul_le_mul_of_nonneg_right bound
      (pow_nonneg (score_smaller hg).1.le _)
    _ = _ := by unfold axialBudget; ring

theorem axial_height {g : Grid ℤ} (hg : g∈candidates) :
    200*g 2 2 < axialBudget (gridData hg) := by
  obtain ⟨h₁,h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg.1 (minGap_axial g)
  have h := h₂.trans (h₁.trans_le (axial_cap hg))
  apply lt_of_mul_lt_mul_right _ (show (0:ℤ)≤3*g 2 2^3 from
    mul_nonneg (by decide) (pow_nonneg (hg.1.2.1 2 2).le _))
  nlinarith only [h]

private theorem retained_mul {d a b c : ℤ} (da : d≤b-a) (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    (d+1)*c≤a*b*c := by
  have db : d+1≤b := by omega
  calc
    _ ≤ b*c := mul_le_mul_of_nonneg_right db cp.le
    _ ≤ a*b*c := mul_le_mul_of_nonneg_right
      (by have h := mul_le_mul_of_nonneg_right (show 1≤a from ap) bp.le; simpa using h) cp.le

/-- The selected three-cell product omits two lines whose combined weight
is at least one plus the least residual increment. -/
theorem retention {g : Grid ℤ} (hg : g∈candidates) :
    (gapScore (gridData hg)+1)*WholeSquareXiaoMarkedBudget.markedProduct (gridData hg) ≤ (budget g:ℤ) := by
  let X := gridData hg
  have hr : rowScore X 2=X.r 0 1*WholeSquareXiaoMarkedBudget.rowPair X := by
    simp only [rowScore,physicalResidue,Fin.prod_univ_three,index_arithmetic,
      WholeSquareXiaoMarkedBudget.rowPair]
    ring
  have hc : colScore X 2=X.r 0 1*WholeSquareXiaoMarkedBudget.colPair X := by
    simp only [colScore,physicalResidue,Fin.prod_univ_three,index_arithmetic,
      WholeSquareXiaoMarkedBudget.colPair]
    ring
  have cp (i : I) : 0<colScore X i := Finset.prod_pos fun _ _ => X.rpos _ _
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  change (gapScore X+1)*WholeSquareXiaoMarkedBudget.markedProduct X ≤ (budget g:ℤ)
  unfold WholeSquareXiaoMarkedBudget.markedProduct
  rcases le_total (WholeSquareXiaoMarkedBudget.rowPair X) (WholeSquareXiaoMarkedBudget.colPair X) with h|h
  · rw [max_eq_right h,←hc,←B,←(score_products X).2]
    exact retained_mul (min_le_right _ _) (cp 0) (cp 1) (cp 2)
  · rw [max_eq_left h,←hr,←B,←(score_products X).1]
    exact retained_mul (min_le_left _ _) (score_pos X 0) (score_pos X 1) (score_pos X 2)

#print axioms row_product
#print axioms col_product
#print axioms score_products
#print axioms common_shift
#print axioms minimum_le
#print axioms score_smaller
#print axioms axial_cap
#print axioms axial_height
#print axioms retention

end OMA.SemiMagicCubes.WholeSquareXiaoLineGap
