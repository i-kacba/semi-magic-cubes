import WholeSquareDirectionCharacters
import WholeSquareTwistMenuDescent

/-! The two axial cubic classes on the fixed-direction score surface,
including all three physical cells of each row and column. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionAxial
open ResearchClaims WholeSquareProjectiveUniform WholeSquareTwistMenuDescent
open WholeSquareDirectionCharacters (F Digits weight charge ppm)

def plus (i : I) (c : I) := c+i
def minus (j : I) (c : I) := 2*j-c
def tri (g : Grid ℚ) (p : I → I) (h : ℚ) :=
  edge g (p 0) 0/h * (edge g (p 1) 1/h) * (edge g (p 2) 2/h)

theorem row_indices : ∀ i c : I, commonRow (plus i c) c=i ∧ commonCol (plus i c) c=c+2*i := by decide
theorem col_indices : ∀ j c : I, commonRow (minus j c) c=2*j-2*c ∧ commonCol (minus j c) c=j := by decide

theorem row_triangle {g : Grid ℚ} (hg : g∈normalized) (i : I) (h : ℚ) :
    tri g (plus i) h=H g 0*H g 1*H g 2*(V g i*g i 0*g i 1*g i 2/h)^3 := by
  have e (c : I) : edge g (plus i c) c=g i (c+2*i)^3*H g (c+2*i)*V g i := by
    rw [signed_edge hg,(row_indices i c).1,(row_indices i c).2]
  unfold tri
  rw [e,e,e]
  fin_cases i <;> dsimp <;> ring

theorem col_triangle {g : Grid ℚ} (hg : g∈normalized) (j : I) (h : ℚ) :
    tri g (minus j) h=V g 0*V g 1*V g 2*(H g j*g 0 j*g 1 j*g 2 j/h)^3 := by
  have e (c : I) : edge g (minus j c) c=g (2*j-2*c) j^3*H g j*V g (2*j-2*c) := by
    rw [signed_edge hg,(col_indices j c).1,(col_indices j c).2]
  unfold tri
  rw [e,e,e]
  fin_cases j <;> dsimp <;> ring

def overlap (f g : I → I) : F := ∑ i,if f i=g i then 1 else 0

theorem split_orders : ∀ i j : I,
    overlap (plus i) (plus j)=0 ∧ overlap (minus i) (minus j)=0 ∧
    overlap (plus i) (minus j)=1 ∧ overlap (minus i) (plus j)=1 := by decide +kernel

/-- The private branch divisors detect the two independent classes
after imposing all the score-ratio characters. -/
theorem axial_independent (u v : F) (x : Digits) (zero : charge x=0)
    (rel : ∀ i j : I,weight x i j+
      u*(if j=plus 0 i then 1 else 0)+v*(if j=minus 0 i then 1 else 0)=0) :
    u=0 ∧ v=0 := by
  have sum (p : I → I) : (∑ i,weight x i (p i))+u*overlap p (plus 0)+v*overlap p (minus 0)=0 := by
    unfold overlap
    simp only [Fin.sum_univ_three]
    simpa only [mul_add] using (show
      (weight x 0 (p 0)+weight x 1 (p 1)+weight x 2 (p 2))+
      (u*(if p 0=plus 0 0 then 1 else 0)+u*(if p 1=plus 0 1 then 1 else 0)+u*(if p 2=plus 0 2 then 1 else 0))+
      (v*(if p 0=minus 0 0 then 1 else 0)+v*(if p 1=minus 0 1 then 1 else 0)+v*(if p 2=minus 0 2 then 1 else 0))=0 by
      linear_combination rel 0 (p 0)+rel 1 (p 1)+rel 2 (p 2))
  have p := sum (plus 0)
  have m := sum (minus 0)
  have ip : plus 0=ppm 0 := by decide
  have im : minus 0=ppm 1 := by decide
  rw [(split_orders 0 0).1,(split_orders 0 0).2.2.1,ip,Fin.sum_univ_three,
    WholeSquareDirectionCharacters.permutation_sum,zero] at p
  rw [(split_orders 0 0).2.2.2,(split_orders 0 0).2.1,im,Fin.sum_univ_three,
    WholeSquareDirectionCharacters.permutation_sum,zero] at m
  simpa using And.intro m p

theorem star_curve {a b c z D : ℚ} (sum : a+b+c=0) (nz : c≠0)
    (cube : a*b*c=D*z^3) : D*(z/c)^3= -(a/c)*(1+a/c) := by
  field_simp [nz]
  linear_combination -cube+a*c*sum

/-- Weights of the surface cover that untwists both physical axial
products.  The 243 unrestricted row-plus-column characters already
include the common twist; one more matching direction gives 729. -/
def both (x : Digits) (k : F) (i j : I) := weight x i j + if i=j then k else 0
def digitSum (w : I → I → F) : ℕ :=
  (w 0 0).val+(w 0 1).val+(w 0 2).val+(w 1 0).val+(w 1 1).val+
  (w 1 2).val+(w 2 0).val+(w 2 1).val+(w 2 2).val
def basePoints (w : I → I → F) : ℕ :=
  let u := WholeSquareDirectionCharacters.atInf w
  let v := WholeSquareDirectionCharacters.atPerm w
  u 0+u 1+u 2+v 0+v 1+v 2+v 3+v 4+v 5
def star (w : I → I → F) : Prop :=
  (∃ i : I, ∀ j k : I,w j k=if j=i then 2 else 0) ∨
    (∃ p : Fin 6,∀ j k : I,w j k=if k=ppm p j then 2 else 0)
instance (w : I → I → F) : Decidable (star w) := by unfold star; infer_instance

def splitInterpolation (w : I → I → F) : Prop :=
  let d := digitSum w
  let z := basePoints w
  d%3=0 ∧
   (((∀ i j,w i j=2) ∧ d=18 ∧ z=9) ∨ (star w ∧ d=6 ∧ z=1) ∨
    z=0 ∨ (d≥9 ∧ z≤1) ∨ (d≥12 ∧ z≤3) ∨ (d≥15 ∧ z≤4))
instance (w : I → I → F) : Decidable (splitInterpolation w) := by unfold splitInterpolation; infer_instance

set_option maxRecDepth 8192 in
theorem split_character_table : ∀ a b c d e k : F,splitInterpolation (both ⟨a,b,c,d,e⟩ k) := by
  decide +kernel

theorem matching_lifts : ∀ j : Fin 6, ∃ a b c d e k : F,
    ∀ i l : I,both ⟨a,b,c,d,e⟩ k i l=if l=ppm j i then 2 else 0 := by decide +kernel

/-- The diagonal cubic contributed by the two actual new axial roots
has cubic twist equal to the corresponding signed product of gaps. -/
theorem fibre_twist {p u w : ℚ} (un : u≠0) (wn : w≠0) (gap : u^3-p^3≠0) :
    let k := (1-p^3/w^3)/(1-p^3/u^3)
    k*(k-1)=(w^3-p^3)*(w^3-u^3)*(u^3-p^3)*(p*u/(w^2*(u^3-p^3)))^3 := by
  dsimp only
  have n : 1-p^3/u^3≠0 := by
    intro e
    apply gap
    field_simp [un] at e
    linear_combination e
  field_simp [wn,un,gap,n]
  ring

theorem axial_diagonal {U W k v : ℚ} (hu : U^3=1-v) (hw : W^3=1-k*v) :
    W^3=k*U^3+(1-k) := by linear_combination hw-k*hu

#print axioms fibre_twist
#print axioms axial_diagonal
#print axioms split_character_table
#print axioms matching_lifts
#print axioms row_indices
#print axioms col_indices
#print axioms row_triangle
#print axioms col_triangle
#print axioms split_orders
#print axioms axial_independent
#print axioms star_curve
end OMA.SemiMagicCubes.WholeSquareDirectionAxial
