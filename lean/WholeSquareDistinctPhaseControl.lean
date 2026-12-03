import WholeSquareSplitPhaseLocal

/-! A cubic product-pencil test on the existing three-distinct phase model. -/
namespace OMA.SemiMagicCubes.WholeSquareDistinctPhase

open ResearchClaims WholeSquareMixedMinor WholeSquareSplitPhase

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def rowProduct {R : Type} [Mul R] (g : Grid R) (i : Fin 3) : R :=
  g i 0 * g i 1 * g i 2

def colProduct {R : Type} [Mul R] (g : Grid R) (j : Fin 3) : R :=
  g 0 j * g 1 j * g 2 j

def productPencil {R : Type} [Semiring R] (a b : Fin 3 → R) (g : Grid R) : R :=
  a 0 * rowProduct g 0 + a 1 * rowProduct g 1 + a 2 * rowProduct g 2 +
    b 0 * colProduct g 0 + b 1 * colProduct g 1 + b 2 * colProduct g 2

def base31 : Grid (ZMod 31) := fun i j => phaseSeed31 true i j

/-- Multiply only the first entry of the noncolliding row by the phase 5. -/
def twist31 : Grid (ZMod 31) := ![![1,17,11],![1,23,27],![20,8,6]]

def controls31 : Fin 6 → Grid (ZMod 31) :=
  ![base31,
    fun i j => base31 (Equiv.swap 0 2 i) j,
    fun i j => base31 (Equiv.swap 1 2 i) j,
    fun i j => base31 i (Equiv.swap 0 1 j),
    fun i j => base31 i (Equiv.swap 1 2 j),
    twist31]

def UnitDistinct31 (g : Grid (ZMod 31)) : Prop :=
  (∀ i j, g i j^3+g 0 0^3 = g i 0^3+g 0 j^3) ∧
  (∀ i j, g i j ≠ 0) ∧
  Function.Injective (fun j => g 0 j^3) ∧
  (∃ i k : Fin 3, i ≠ k ∧ Function.Injective (fun j => g k j / g i j) ∧
    ∀ u v : Fin 3, u ≠ v → (g u 0^3 = g v 0^3 ↔ (u=i ∧ v=k) ∨ (u=k ∧ v=i))) ∧
  (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0

theorem controls_distinct31 : ∀ t, UnitDistinct31 (controls31 t) := by
  intro t
  unfold UnitDistinct31 Function.Injective
  fin_cases t <;> decide +kernel

private def featureTable : Fin 6 → (Fin 3 → ZMod 31) × (Fin 3 → ZMod 31) :=
  ![(![1,1,6], ![4,28,15]),(![6,1,1], ![4,28,15]),(![1,6,1], ![4,28,15]),
    (![1,1,6], ![28,4,15]),(![1,1,6], ![4,15,28]),(![1,1,30], ![20,28,15])]

private theorem table :
    ∀ t, (rowProduct (controls31 t),colProduct (controls31 t)) = featureTable t := by
  decide +kernel

private theorem equations (a b : Fin 3 → ZMod 31)
    (h : ∀ t, productPencil a b (controls31 t) = 0) :
    a 0 + a 1 + 6*a 2 + 4*b 0 + 28*b 1 + 15*b 2 = 0 ∧
    6*a 0 + a 1 + a 2 + 4*b 0 + 28*b 1 + 15*b 2 = 0 ∧
    a 0 + 6*a 1 + a 2 + 4*b 0 + 28*b 1 + 15*b 2 = 0 ∧
    a 0 + a 1 + 6*a 2 + 28*b 0 + 4*b 1 + 15*b 2 = 0 ∧
    a 0 + a 1 + 6*a 2 + 4*b 0 + 15*b 1 + 28*b 2 = 0 ∧
    a 0 + a 1 + 30*a 2 + 20*b 0 + 28*b 1 + 15*b 2 = 0 := by
  have f₁ (t : Fin 6) (i : Fin 3) : rowProduct (controls31 t) i = (featureTable t).1 i :=
    congrFun (congrArg Prod.fst (table t)) i
  have f₂ (t : Fin 6) (i : Fin 3) : colProduct (controls31 t) i = (featureTable t).2 i :=
    congrFun (congrArg Prod.snd (table t)) i
  simp_rw [productPencil,f₁,f₂] at h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 0
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 1
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 2
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 3
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 4
  · simpa [featureTable,Matrix.cons_val_two,mul_comm] using h 5

/-- No fixed nonzero linear combination of the six cubic line products
vanishes on all unit three-distinct single-collision data, even at 31. -/
theorem product_pencil_obstruction31 (a b : Fin 3 → ZMod 31)
    (h : ∀ g, UnitDistinct31 g → productPencil a b g = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := equations a b (fun t => h _ (controls_distinct31 t))
  have cancel {c x y : ZMod 31} (hc : c ≠ 0) (hd : c*(x-y)=0) : x=y :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hc)
  have a0 : a 0=a 2 := cancel (by decide : (5 : ZMod 31) ≠ 0) (by linear_combination h1-h0)
  have a1 : a 1=a 2 := cancel (by decide : (5 : ZMod 31) ≠ 0) (by linear_combination h2-h0)
  have b0 : b 0=b 1 := cancel (by decide : (24 : ZMod 31) ≠ 0) (by linear_combination h3-h0)
  have b1 : b 1=b 2 := cancel (by decide : (13 : ZMod 31) ≠ 0) (by linear_combination h0-h4)
  rw [a0,a1,b0,b1] at h0 h5
  have s : a 2+b 2=0 := by
    have v : (32 : ZMod 31)*a 2+63*b 2=0 := by linear_combination h5
    simpa only [show (32 : ZMod 31)=1 by decide,show (63 : ZMod 31)=1 by decide,one_mul] using v
  have vb : (39 : ZMod 31)*b 2=0 := by linear_combination h0-8*s
  have bz : b 2=0 := (mul_eq_zero.mp vb).resolve_left (by decide)
  have az : a 2=0 := by simpa only [bz,add_zero] using s
  constructor
  · funext i
    fin_cases i <;> simp [a0,a1,az]
  · funext i
    fin_cases i <;> simp [b0,b1,bz]

private def secant (g : Grid (ZMod 31)) : ZMod 31 :=
  (g 2 0^3-g 0 0^3)*(rowProduct g 1-rowProduct g 0) -
    (g 1 0^3-g 0 0^3)*(rowProduct g 2-rowProduct g 0)

/-- Even at one row collision the corresponding column secant can be a unit. -/
theorem opposite_secant31 :
    secant base31 = 0 ∧ secant (SixGaps.transpose base31) = 22 ∧
      secant twist31 = 0 ∧ secant (SixGaps.transpose twist31) = 15 := by
  decide +kernel

#print axioms controls_distinct31
#print axioms product_pencil_obstruction31
#print axioms opposite_secant31

end OMA.SemiMagicCubes.WholeSquareDistinctPhase
