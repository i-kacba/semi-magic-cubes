import ResearchClaims

/-! Eigensheaf data for the arrangement of the nine lines t_i=β_j
on the plane where the three coordinates sum to the sum of β. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionCharacters
abbrev F := ZMod 3
abbrev I := Fin 3
abbrev M := I → I → F
/-- Fix the redundant row digit at the first row to zero. -/
structure Digits where
  a : F
  b : F
  c : F
  d : F
  e : F
deriving DecidableEq, Fintype
def weight (x : Digits) : M := fun i j => ![0,x.a,x.b] i+ ![x.c,x.d,x.e] j
def charge (x : Digits) : F := x.a+x.b+x.c+x.d+x.e

theorem faithful (x y : Digits) : weight x=weight y → x=y := by
  intro e
  have v (i j : I) := congrFun (congrFun e i) j
  have c := v 0 0
  have d := v 0 1
  have f := v 0 2
  have a := v 1 0
  have b := v 2 0
  simp [weight] at a b c d f
  rw [c] at a b
  cases x; cases y
  simp_all

def uncharged : {x : Digits // charge x=0} ≃ F × F × F × F where
  toFun x := (x.val.a,x.val.b,x.val.c,x.val.d)
  invFun v := ⟨⟨v.1,v.2.1,v.2.2.1,v.2.2.2,-(v.1+v.2.1+v.2.2.1+v.2.2.2)⟩,by simp [charge]⟩
  left_inv x := by
    rcases x with ⟨⟨a,b,c,d,e⟩,h⟩
    change a+b+c+d+e=0 at h
    obtain rfl : e= -(a+b+c+d) := eq_neg_of_add_eq_zero_right h
    rfl
  right_inv _ := rfl

theorem degree_score : Nat.card {x : Digits // charge x=0}=81 := by
  rw [Nat.card_congr uncharged,Nat.card_eq_fintype_card]
  norm_num [F]

def ppm : Fin 6 → I → I := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def ceilSum (x : Digits) :=
  let w := weight x
  (w 0 0).val+(w 0 1).val+(w 0 2).val+
  (w 1 0).val+(w 1 1).val+(w 1 2).val+
  (w 2 0).val+(w 2 1).val+(w 2 2).val
def full (x y z : F) : ℕ := if x=2 ∧ y=2 ∧ z=2 then 1 else 0
def atInf (w : M) (i : I) := full (w i 0) (w i 1) (w i 2)
def atPerm (w : M) (k : Fin 6) := full (w 0 (ppm k 0)) (w 1 (ppm k 1)) (w 2 (ppm k 2))
def heavy (x : Digits) :=
  let w := weight x
  atInf w 0+atInf w 1+atInf w 2+atPerm w 0+atPerm w 1+atPerm w 2+
    atPerm w 3+atPerm w 4+atPerm w 5
def pencil : Digits := ⟨0,0,2,2,2⟩
def oneRow (i : I) : Digits := ![⟨1,1,2,2,2⟩,⟨2,0,0,0,0⟩,⟨0,2,0,0,0⟩] i

/-- Each case has an immediate plane interpolation dimension: empty
base locus, one point imposed on constants, or two on linear forms.
The two exceptional types are the nine complete-intersection points
in degree three and one point in degree minus one. -/
def interpolation (x : Digits) : Prop :=
  ceilSum x%3=0 ∧
  ((x=pencil ∧ heavy x=9 ∧ ceilSum x=18 ∧ charge x=0) ∨
   ((x=oneRow 0 ∨ x=oneRow 1 ∨ x=oneRow 2) ∧ heavy x=1 ∧ ceilSum x=6 ∧ charge x≠0) ∨
   heavy x=0 ∨ (heavy x≤1 ∧ 9≤ceilSum x) ∨ (heavy x≤2 ∧ 12≤ceilSum x))
instance (x : Digits) : Decidable (interpolation x) := by unfold interpolation; infer_instance

set_option maxRecDepth 8192 in
theorem character_table : ∀ a b c d e : F,interpolation ⟨a,b,c,d,e⟩ := by decide +kernel

theorem classify (x : Digits) : interpolation x := by
  cases x; exact character_table ..

/-- Row inertia at infinity is sometimes nonzero. The sum of the three
inertias at a permutation point evaluates to the character's charge.
The added row character has charge two and detects the exceptional. -/
theorem permutation_sum (x : Digits) (k : Fin 6) :
    weight x 0 (ppm k 0)+weight x 1 (ppm k 1)+weight x 2 (ppm k 2)=charge x := by
  fin_cases k <;> simp [weight,ppm,charge] <;> ring

theorem infinity_sum (x : Digits) (i : I) :
    weight x i 0+weight x i 1+weight x i 2=x.c+x.d+x.e := by
  fin_cases i <;> simp [weight] <;> linear_combination (norm := ring) congrArg (fun z : F => z*_) (show (3:F)=0 by decide)

theorem one_row_weights : ∀ i j k : I, weight (oneRow i) j k=if j=i then 2 else 0 := by decide +kernel

/-- On the quotient arrangement each branch line has inertia independent
of the exceptional inertia at its infinite triple point. -/
theorem crossing_independent : ∀ (i j : I) (u v : F),
    (∀ a b c d e : F, charge ⟨a,b,c,d,e⟩=0 →
      u*weight ⟨a,b,c,d,e⟩ i j+v*(c+d+e)=0) → u=0 ∧ v=0 := by decide +kernel

def separate : {x : Digits // x.a+x.b=0 ∧ x.c+x.d+x.e=0} ≃ F × F × F where
  toFun x := (x.val.a,x.val.c,x.val.d)
  invFun v := ⟨⟨v.1,-v.1,v.2.1,v.2.2,-(v.2.1+v.2.2)⟩,by simp⟩
  left_inv x := by
    rcases x with ⟨⟨a,b,c,d,e⟩,p,q⟩
    obtain rfl : b= -a := eq_neg_of_add_eq_zero_right p
    obtain rfl : e= -(c+d) := eq_neg_of_add_eq_zero_right q
    rfl
  right_inv _ := rfl

theorem degree_two_projective :
    Nat.card {x : Digits // x.a+x.b=0 ∧ x.c+x.d+x.e=0}=27 := by
  rw [Nat.card_congr separate,Nat.card_eq_fintype_card]
  norm_num [F]

theorem line_pair_independent : ∀ (i j k l : I) (u v : F), (i,j)≠(k,l) →
    (∀ a b c d e : F, charge ⟨a,b,c,d,e⟩=0 →
      u*weight ⟨a,b,c,d,e⟩ i j+v*weight ⟨a,b,c,d,e⟩ k l=0) → u=0 ∧ v=0 := by decide +kernel

#print axioms degree_two_projective
#print axioms line_pair_independent
#print axioms faithful
#print axioms degree_score
#print axioms character_table
#print axioms classify
#print axioms permutation_sum
#print axioms infinity_sum
#print axioms one_row_weights
#print axioms crossing_independent
end OMA.SemiMagicCubes.WholeSquareDirectionCharacters
