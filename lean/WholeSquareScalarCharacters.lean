import WholeSquareDirectionAxial

/-! Eigensheaf conditions on the cubic surface of fixed nonzero
Vandermonde ratio, including its two split levels. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarCharacters
open WholeSquareDirectionCharacters (F Digits weight charge ceilSum)
abbrev I := Fin 3

def multiplicity (w : I → I → F) (i j : I) : ℕ :=
  ((w i j).val + (w (i+1) (j+1)).val + (w (i+1) (j+2)).val +
   (w (i+2) (j+1)).val + (w (i+2) (j+2)).val)/3-1

def countMult (w : I → I → F) (s : ℕ) :=
  ∑ i : I, ∑ j : I, if multiplicity w i j=s then 1 else 0

def genericConditions (x : Digits) : Prop :=
  let n := ceilSum x / 3
  let c := countMult (weight x) 1
  let d := countMult (weight x) 2
  (∀ i j,multiplicity (weight x) i j≤2) ∧
   ((n=0 ∧ c=0 ∧ d=0) ∨ (n=2 ∧ c=0 ∧ d=0) ∨
    (n=3 ∧ c≤3 ∧ d=0) ∨ (n=4 ∧ c=6 ∧ d=1) ∨ (n=6 ∧ c=0 ∧ d=9))
instance (x : Digits) : Decidable (genericConditions x) := by
  unfold genericConditions; infer_instance

set_option maxRecDepth 8192 in
theorem generic_table : ∀ a b c d e : F, charge ⟨a,b,c,d,e⟩=0 →
    genericConditions ⟨a,b,c,d,e⟩ := by decide +kernel

/-- Each permutation line belongs to three mixed planes. The residual
conics form three pencils and the eigenbundle is their nef sum. -/
def pencilSum (w : I → I → F) (cyclic : Bool) (k : I) :=
  let f : I → I := fun i => if cyclic then i+k else k-i
  (w 0 (f 0)).val+(w 1 (f 1)).val+(w 2 (f 2)).val

def splitConditions (x : Digits) (c : Bool) : Prop :=
  let p := pencilSum (weight x) c
  (∀ i,p i%3=0) ∧ (p 0+p 1+p 2=ceilSum x) ∧
   (ceilSum x=0 ∨ ∃ i j : I,i≠j ∧ 0<p i ∧ 0<p j)
instance (x : Digits) (c : Bool) : Decidable (splitConditions x c) := by
  unfold splitConditions; infer_instance

set_option maxRecDepth 8192 in
theorem split_table : ∀ a b c d e : F, charge ⟨a,b,c,d,e⟩=0 →
    ∀ side : Bool,splitConditions ⟨a,b,c,d,e⟩ side := by decide +kernel

theorem quadric_grid {K : Type*} [Field K] (ζ u v : K) (z : ζ^3=1)
    (pq : u^3=1) (rs : v^3=1) :
    (u*v)^3=1 ∧ (ζ*u)^3=1 ∧ (ζ*v)^3=1 := by simp [mul_pow,z,pq,rs]

/-- At a 3-by-3 grid, multiplying a Lagrange value separator by
u^3-1 changes only the desired first u derivative. -/
theorem first_jet {K : Type*} [Field K] (u f df : K) (root : u^3=1) :
    (u^3-1)*f=0 ∧ 3*u^2*f+(u^3-1)*df=3*u^2*f := by simp [root]

theorem nef_square (a b c : ℕ)
    (support : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a)) :
    0<2*(a*b+b*c+c*a) := by rcases support with h|h|h <;> obtain ⟨_,_⟩:=h <;> positivity

/-- At the quintuple point, the sum of its five inertias is the
negative of that of the singleton-to-singleton mixed plane. -/
theorem quintuple_inertia : ∀ a b c d e : F, charge ⟨a,b,c,d,e⟩=0 →
    ∀ i j : I,
    let w := weight ⟨a,b,c,d,e⟩
    w i j+w (i+1) (j+1)+w (i+1) (j+2)+w (i+2) (j+1)+w (i+2) (j+2)= -w i j := by
  decide +kernel

theorem general_chern :
    (81*(3*5^2:ℚ)-81*9*(5/3)^2-243/3=3969) ∧
    (81*63-27*108+9*54+27*9+243:ℤ)=3159 ∧
    (3969+3159:ℤ)=12*(1+593) := by norm_num

theorem split_chern :
    (81*(3*5^2-2*5*2*3-4*3):ℤ)=243 ∧
    (81*18-27*36+9*27:ℤ)=729 ∧ (243+729:ℤ)=12*(1+80) := by norm_num

/-- The diagonal matching times one row gives the physical ratio
of axial products. Its local monodromy is trivial even at the
resolution of each dependent crossing. -/
def axialRatioDigit (i j : I) : F := (if i=j then 1 else 0)+(if i=0 then 1 else 0)

theorem axial_ratio_unramified : ∀ i j : I,
    let w := axialRatioDigit
    2*w i j+w (i+1) (j+1)+w (i+1) (j+2)+w (i+2) (j+1)+w (i+2) (j+2)=0 := by
  decide +kernel

theorem axial_ratio_new : ¬∃ x : Digits,weight x=axialRatioDigit := by
  rintro ⟨x,h⟩
  have eq : weight x 0 0+weight x 1 1=weight x 0 1+weight x 1 0 := by
    dsimp [weight]; ring
  rw [h] at eq
  exact (by decide : axialRatioDigit 0 0+axialRatioDigit 1 1≠
    axialRatioDigit 0 1+axialRatioDigit 1 0) eq

theorem positive_segre : 3159+810=3969 := by decide

#print axioms axial_ratio_unramified
#print axioms axial_ratio_new
#print axioms positive_segre
#print axioms quintuple_inertia
#print axioms general_chern
#print axioms split_chern
#print axioms generic_table
#print axioms split_table
#print axioms quadric_grid
#print axioms first_jet
#print axioms nef_square
end OMA.SemiMagicCubes.WholeSquareScalarCharacters
