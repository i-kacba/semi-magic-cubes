import WholeSquareRectangleQuotients
import WholeSquareProductShapeLocalGrid

/-! The nine ordered rectangle quotients of the fixed locally soluble marked sample. -/
namespace OMA.SemiMagicCubes.WholeSquareNineRankSample

open WholeSquareProductShape WholeSquareProductShape.Local.Sample
open WholeSquareRectangleQuotients WholeSquareShapeQuotients

/-- The order on pairs is (0,1), (0,2), (1,2), on both axes. -/
def firstIndex : Fin 3 → Fin 3 := ![0,0,1]
def lastIndex : Fin 3 → Fin 3 := ![1,2,2]

/-- Row and column select their respective pair. -/
def root : Fin 3 → Fin 3 → ℚ :=
  ![![15/2, 3458106279/389010439, 2305404186/1945052195],
    ![10, 384234031/14329251, 384234031/143292510],
    ![4/3, 389010439/128963259, 389010439/171951012]]

theorem quotient_table (r c : Fin 3) :
    1 < root r c ∧
    ratio k v w (firstIndex r) (lastIndex r) (firstIndex c) (lastIndex c) = (root r c)^3 := by
  fin_cases r <;> fin_cases c <;>
    norm_num [firstIndex,lastIndex,root,ratio,coeff,k,v,w,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]

/-- Any rational lift would produce negative abscissas on both models for each
entry, with the same parameter u on the two curves of a given rectangle. -/
theorem tests_of_lift {h : ℚ} (range : InRange v w h) (bd : Boundary k v w h) (r c : Fin 3) :
    Test ((root r c)^3) := by
  have increasing (i : Fin 3) : firstIndex i < lastIndex i := by
    fin_cases i <;> decide
  rw [← (quotient_table r c).2]
  exact all_rectangles (h := h) ⟨ordered,interior,range,bd⟩ (increasing r) (increasing c)

/-- The two consequences of the common parameter used by the rank tests. -/
theorem negative_points {Q : ℚ} (test : Test Q) :
    (∃ X Y, X<0 ∧ Minus (Q-1) X Y) ∧ (∃ X Y, X<0 ∧ Plus (Q-1) X Y) := by
  obtain ⟨hq,_,u,Y₁,Y₂,hu,minus,plus⟩ := test
  refine ⟨⟨-4*(Q-1)/(u-2),Y₁,?_,minus⟩,⟨-4*((Q-1)+1)/(u+2),Y₂,?_,plus⟩⟩
  all_goals exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- Either zero-abscissa classification established by the external rank and
torsion computations suffices to exclude a lift. -/
theorem no_lift_of_zero_abscissas
    (zeros : (∀ X Y : ℚ, Minus 999 X Y → X=0) ∨ (∀ X Y : ℚ, Plus (37/27) X Y → X=0)) :
    ¬ ∃ h : ℚ, InRange v w h ∧ Boundary k v w h := by
  rintro ⟨h,range,bd⟩
  rcases zeros with minusZero | plusZero
  · obtain ⟨X,Y,neg,onCurve⟩ := (negative_points (tests_of_lift range bd 1 0)).1
    exact neg.ne (minusZero X Y (by norm_num [root] at onCurve; exact onCurve))
  · obtain ⟨X,Y,neg,onCurve⟩ := (negative_points (tests_of_lift range bd 2 0)).2
    change Plus ((4/3:ℚ)^3-1) X Y at onCurve
    exact neg.ne (plusZero X Y (by norm_num at onCurve; exact onCurve))

/-- This excludes every sorted rational cube grid with these three shape coordinates. -/
theorem no_grid_of_zero_abscissas
    (zeros : (∀ X Y : ℚ, Minus 999 X Y → X=0) ∨ (∀ X Y : ℚ, Plus (37/27) X Y → X=0)) :
    ¬ ∃ (g : ResearchClaims.Grid ℚ) (h : ℚ),
      ResearchClaims.SortedRootGrid g ∧ Coordinates g k v w h := by
  rintro ⟨g,h,hg,coords⟩
  have cond := grid_conditions hg coords
  exact no_lift_of_zero_abscissas zeros ⟨h,cond.2.2.1,cond.2.2.2⟩

/-- The plus model at q=10 has a negative rational point. -/
theorem plus_ten_point :
    (-160 : ℚ)<0 ∧ Plus 999 (-160) 2880 := by norm_num [Plus]

/-- On the opposite side of the second obstructed rectangle. -/
theorem minus_four_thirds_point :
    (-740/81 : ℚ)<0 ∧ Minus (37/27) (-740/81) (13024/729) := by norm_num [Minus]

/-- The two points at q=15/2 meet the separate negative-abscissa tests. -/
theorem fifteen_halves_points :
    let d := (15/2:ℚ)^3-1
    (-20202/121:ℚ)<0 ∧ Minus d (-20202/121) (912457/2662) ∧
      (-20250/169:ℚ)<0 ∧ Plus d (-20250/169) (-914625/4394) := by
  norm_num [Minus,Plus]

/-- At h=1 the first two rows remain finite, giving an actual rational
two-by-three rectangle of cube values (displayed here by its roots). -/
def top : Fin 3 → ℚ := ![1,10,384234031/14329251]
def bottom : Fin 3 → ℚ := ![9,12,389010439/14329251]

/-- In the first row of the quotient table, the two rational points even share
the parameter u = z + 1/z. These explicit expressions use the four finite roots
at h=1 and also apply to the two large quotients where the descent is costly. -/
theorem marked_face_points (c : Fin 3) :
    let s := firstIndex c
    let l := lastIndex c
    let Q := (root 0 c)^3
    let z := bottom l / top s
    let y := ((top l)^3 - (bottom s)^3) / (top s)^3
    let u := z+1/z
    let X₁ := -4*(Q-1)/(u-2)
    let X₂ := -4*Q/(u+2)
    2<u ∧ X₁<0 ∧ Minus (Q-1) X₁ (-4*(Q-1)*y/(z-1)^3) ∧
      X₂<0 ∧ Plus (Q-1) X₂ (-4*Q*y/(z+1)^3) := by
  fin_cases c <;> norm_num [root,top,bottom,firstIndex,lastIndex,Minus,Plus,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

#print axioms quotient_table
#print axioms tests_of_lift
#print axioms negative_points
#print axioms no_lift_of_zero_abscissas
#print axioms no_grid_of_zero_abscissas
#print axioms plus_ten_point
#print axioms minus_four_thirds_point
#print axioms fifteen_halves_points
#print axioms marked_face_points
#print axioms OMA.SemiMagicCubes.WholeSquareProductShape.Local.Sample.finite_grids
end OMA.SemiMagicCubes.WholeSquareNineRankSample
