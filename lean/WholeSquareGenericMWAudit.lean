import WholeSquareHeronTransversalIsogeny

/-! The ternary transversal code and the independent specialization characters
from the side group's generic Mordell–Weil calculation. -/
namespace OMA.SemiMagicCubes.WholeSquareGenericMWAudit

abbrev F := ZMod 3
abbrev Word := F → F → F
abbrev Params := F × F × F × F × F

def evenIndicator (t : F) : Word := fun i j => if j-i=t then 1 else 0
def oddIndicator (t : F) : Word := fun i j => if j+i=t then 1 else 0

def encode (a : Params) : Word := fun i j =>
  a.1*evenIndicator 0 i j+a.2.1*evenIndicator 1 i j+a.2.2.1*evenIndicator 2 i j+
    a.2.2.2.1*oddIndicator 1 i j+a.2.2.2.2*oddIndicator 2 i j

def read (w : Word) : Params :=
  (w 0 0,w 1 2,w 2 1,w 2 2-w 0 0,w 1 1-w 0 0)

theorem read_encode (a : Params) : read (encode a) = a := by
  obtain ⟨a,b,c,d,e⟩ := a
  have h02 : (0 : F) ≠ 2 := by decide
  have h20 : (2 : F) ≠ 0 := by decide
  have h12 : (1 : F) ≠ 2 := by decide
  have h21 : (2 : F) ≠ 1 := by decide
  have d21 : (2 : F)-1=1 := by decide
  have d12 : (1 : F)-2=2 := by decide
  have s22 : (2 : F)+2=1 := by decide
  have s11 : (1 : F)+1=2 := by decide
  have s21 : (2 : F)+1=0 := by decide
  have s12 : (1 : F)+2=0 := by decide
  simp [read,encode,evenIndicator,oddIndicator,h02,h20,h12,h21,d21,d12,s22,s11,s21,s12]

def chars : Fin 4 → Fin 9 → F :=
  ![![2,1,2,2,1,2,0,2,0], ![2,2,2,2,2,2,2,2,2],
    ![2,1,0,1,0,2,0,2,1], ![2,1,0,2,1,0,2,1,0]]

def dot (a : Fin 9 → F) (w : Word) : F :=
  a 0*w 0 0+a 1*w 0 1+a 2*w 0 2+a 3*w 1 0+a 4*w 1 1+
    a 5*w 1 2+a 6*w 2 0+a 7*w 2 1+a 8*w 2 2

def InKernel (w : Word) : Prop := ∀ l, dot (chars l) w=0

instance (w : Word) : Decidable (InKernel w) :=
  inferInstanceAs (Decidable (∀ l : Fin 4, dot (chars l) w=0))

theorem six_annihilated : ∀ t : F, InKernel (evenIndicator t) ∧ InKernel (oddIndicator t) :=
  by decide

theorem encode_annihilated (a : Params) : InKernel (encode a) := by
  intro l
  have linear : dot (chars l) (encode a) =
      a.1*dot (chars l) (evenIndicator 0)+a.2.1*dot (chars l) (evenIndicator 1)+
      a.2.2.1*dot (chars l) (evenIndicator 2)+a.2.2.2.1*dot (chars l) (oddIndicator 1)+
      a.2.2.2.2*dot (chars l) (oddIndicator 2) := by
    unfold dot encode
    ring
  rw [linear,(six_annihilated 0).1 l,(six_annihilated 1).1 l,(six_annihilated 2).1 l,
    (six_annihilated 1).2 l,(six_annihilated 2).2 l]
  simp

theorem dot_sub (a : Fin 9 → F) (x y : Word) :
    dot a (fun i j => x i j-y i j)=dot a x-dot a y := by unfold dot; ring

theorem kernel_cross_injective {x y : Word} (hx : InKernel x) (hy : InKernel y)
    (same : read x=read y) : x=y := by
  have f₀ : x 0 0=y 0 0 := congrArg Prod.fst same
  have f₁ : x 1 2=y 1 2 := congrArg (fun t : Params => t.2.1) same
  have f₂ : x 2 1=y 2 1 := congrArg (fun t : Params => t.2.2.1) same
  have f₃ : x 2 2=y 2 2 := by
    have h := congrArg (fun t : Params => t.2.2.2.1) same
    change x 2 2-x 0 0=y 2 2-y 0 0 at h
    linear_combination h+f₀
  have f₄ : x 1 1=y 1 1 := by
    have h := congrArg (fun t : Params => t.2.2.2.2) same
    change x 1 1-x 0 0=y 1 1-y 0 0 at h
    linear_combination h+f₀
  let w : Word := fun i j => x i j-y i j
  have h (l : Fin 4) : dot (chars l) w=0 := by
    rw [show dot (chars l) w=dot (chars l) x-dot (chars l) y from dot_sub _ _ _,hx l,hy l,sub_zero]
  have e₀ : w 0 0=0 := sub_eq_zero.mpr f₀
  have e₁ : w 1 2=0 := sub_eq_zero.mpr f₁
  have e₂ : w 2 1=0 := sub_eq_zero.mpr f₂
  have e₃ : w 2 2=0 := sub_eq_zero.mpr f₃
  have e₄ : w 1 1=0 := sub_eq_zero.mpr f₄
  have a : w 0 1+2*w 0 2+2*w 1 0=0 := by
    simpa [dot,chars,e₀,e₁,e₂,e₃,e₄] using h 0
  have b : 2*w 0 1+2*w 0 2+2*w 1 0+2*w 2 0=0 := by
    simpa [dot,chars,e₀,e₁,e₂,e₃,e₄] using h 1
  have c : w 0 1+w 1 0=0 := by
    simpa [dot,chars,e₀,e₁,e₂,e₃,e₄] using h 2
  have d : w 0 1+2*w 1 0+2*w 2 0=0 := by
    simpa [dot,chars,e₀,e₁,e₂,e₃,e₄] using h 3
  have h₅ : 2*w 0 1=0 := by linear_combination b+2*c-a-d
  have e₅ : w 0 1=0 := (mul_eq_zero.mp h₅).resolve_left (by decide)
  have e₆ : w 1 0=0 := by simpa [e₅] using c
  have h₇ : 2*w 0 2=0 := by simpa [e₅,e₆] using a
  have e₇ : w 0 2=0 := (mul_eq_zero.mp h₇).resolve_left (by decide)
  have h₈ : 2*w 2 0=0 := by simpa [e₅,e₆] using d
  have e₈ : w 2 0=0 := (mul_eq_zero.mp h₈).resolve_left (by decide)
  funext i j
  apply sub_eq_zero.mp
  change w i j=0
  fin_cases i <;> fin_cases j <;> assumption

theorem kernel_normal_form (w : Word) : InKernel w ↔ w=encode (read w) := by
  constructor
  · intro h
    exact kernel_cross_injective h (encode_annihilated _) (read_encode _).symm
  · intro h
    rw [h]
    exact encode_annihilated _

def kernelEquiv : Params ≃ {w : Word // InKernel w} where
  toFun a := ⟨encode a,encode_annihilated a⟩
  invFun w := read w.1
  left_inv := read_encode
  right_inv w := Subtype.ext ((kernel_normal_form w.1).mp w.2).symm

theorem kernel_card : Nat.card {w : Word // InKernel w}=3^5 := by
  rw [← Nat.card_congr kernelEquiv]
  simp [Nat.card_eq_fintype_card]

def controlValues : Fin 3 → Fin 3 → ℤ :=
  ![![72^3,165^3,618^3],![115^3,178^3,619^3],![675^3,678^3,543202659]]

def controlP (i : Fin 3) : ℤ := controlValues i 0
def controlQ (j : Fin 3) : ℤ := controlValues 0 0-controlValues 0 j

theorem control_additive : ∀ i j : Fin 3, controlValues i j=controlP i-controlQ j := by
  decide

theorem control_discriminant :
    let e₂ (f : Fin 3 → ℤ) := f 0*f 1+f 0*f 2+f 1*f 2
    let e₃ (f : Fin 3 → ℤ) := f 0*f 1*f 2
    let S := (∑ i, controlP i)-(∑ j, controlQ j)
    (e₂ controlP-e₂ controlQ)^2-4*S*(e₃ controlP-e₃ controlQ)=
      -233349566335403570674885634751 := by
  decide

def rawRoots (p : ℕ) (θ : ZMod p) : Fin 3 → Fin 3 → ZMod p :=
  ![![72,165,618],![115,178,619],![675,678,θ]]

def rawEval (p : ℕ) (θ δ : ZMod p) (i j : Fin 3) : ZMod p :=
  let m := fun k l => (rawRoots p θ k l)^3
  let S := m 0 0+m 1 1+m 2 2
  let row := ∏ l ∈ Finset.univ.erase j, m i l
  let col := ∏ k ∈ Finset.univ.erase i, m k j
  4*(row+col-S*m i j-δ)

def evaluationTest (p : ℕ) (θ δ ω : ZMod p) (l : Fin 4) : Prop :=
  θ^3=543202659 ∧ δ^2= -233349566335403570674885634751 ∧
    3*θ^2≠0 ∧ 2*δ≠0 ∧ ω^3=1 ∧ ω≠1 ∧
    ∀ i j : Fin 3, rawEval p θ δ i j≠0 ∧
      (rawEval p θ δ i j)^((p-1)/3)=ω^(chars l ⟨3*i.val+j.val,by omega⟩).val

set_option maxRecDepth 4096 in
theorem control_reductions :
    evaluationTest 13 10 6 3 0 ∧ evaluationTest 19 10 7 7 1 ∧
      evaluationTest 271 26 99 28 2 ∧ evaluationTest 331 287 40 31 3 := by
  unfold evaluationTest
  decide

theorem no_square_minus_three_D : ∀ z : ZMod 5, z^2≠ -3*(-233349566335403570674885634751) :=
  by decide

#print axioms six_annihilated
#print axioms kernel_normal_form
#print axioms kernel_card
#print axioms control_additive
#print axioms control_discriminant
#print axioms control_reductions
#print axioms no_square_minus_three_D

end OMA.SemiMagicCubes.WholeSquareGenericMWAudit
