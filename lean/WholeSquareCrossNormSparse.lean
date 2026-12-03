import WholeSquareCrossNormCoupling
import WholeSquareQuarticUnitSupport
import WholeSquareMixedMinor

/-! Sparse collisions separate the two axes even with the coupled
quadratic norm chart. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormSparse

open ResearchClaims WholeSquareMixedMinor
open WholeSquareCrossNormCoupling
open SixGapSharpness (indexPair)
open scoped BigOperators

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
private abbrev F := ZMod 43
private abbrev R := ℤ_[43]
private noncomputable abbrev red : R →+* F := PadicInt.toZMod

def sparseResidue (edge : Bool) : Grid F :=
  ![![17,41,6],![if edge then 17 else 16,31,1],![24,32,17]]

def offset (t : ℤ) : Fin 3 → ℤ := ![0,t,96+43*t]
def sparseValues (t : ℤ) (i j : Fin 3) : ℤ := (![11,35,1]:Fin 3→ℤ) j+offset t i

theorem sparse_additive (t : ℤ) : SixGapSharpness.IsAdditive (sparseValues t) := by
  intro i j
  unfold sparseValues
  ring

theorem sparse_residue_data :
    ∀ edge : Bool,
      (∀ i j, sparseResidue edge i j≠0) ∧
      (∀ i j, (sparseResidue edge i j)^3=(sparseValues 0 i j:F)) ∧
      (Matrix.of (sparseResidue edge)).det≠0 ∧ minor (sparseResidue edge)≠0 ∧
      (∀ i j, (sparseResidue edge (indexPair i).2 j)^3=
          (sparseResidue edge (indexPair i).1 j)^3 ↔ i=0) ∧
      (∀ i j, (sparseResidue edge i (indexPair j).2)^3≠
          (sparseResidue edge i (indexPair j).1)^3) ∧
      (∀ i j, sparseResidue edge (indexPair i).2 j=
          sparseResidue edge (indexPair i).1 j ↔ i=0 ∧ j=0 ∧ edge=true) := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

/-- Both sparse templates lift with exact cubic equations and unit
determinants at every positive collision depth. -/
theorem sparse_lift (edge : Bool) {s : ℕ} (sp : 0<s) :
    ∃ g : Grid R,
      (∀ i j, g i j^3=(sparseValues (43^s) i j:R)) ∧
      (∀ i j, red (g i j)=sparseResidue edge i j) ∧
      red (Matrix.of g).det ≠ 0 ∧ red (minor g) ≠ 0 := by
  have pn : (((43:ℤ)^s:ℤ):F)=0 := by
    rw [Int.cast_pow,show ((43:ℤ):F)=0 by decide,zero_pow sp.ne']
  have v0 (i j : Fin 3) : (sparseValues (43^s) i j:F)=(sparseValues 0 i j:F) := by
    fin_cases i <;> fin_cases j <;> simp [sparseValues,offset,pn] <;> norm_num
  have data := sparse_residue_data edge
  obtain ⟨g,cu,res⟩ := WholeSquareQuarticUnitSupport.phase_lift (p:=43) (by decide)
    data.1 (fun i j => (data.2.1 i j).trans (v0 i j).symm)
  refine ⟨g,cu,res,?_,?_⟩
  · have eq : red.mapMatrix (Matrix.of g)=Matrix.of (sparseResidue edge) := by
      ext i j
      exact res i j
    rw [red.map_det,eq]
    exact data.2.2.1
  · simp only [minor,m,map_sub,map_add,map_mul,res]
    exact data.2.2.2.1

def sparseBox (edge : Bool) (C : F→F→F→F→F) (i j : Fin 3) : F :=
  let f := sparseResidue edge
  C (f (indexPair i).1 (indexPair j).1) (f (indexPair i).1 (indexPair j).2)
    (f (indexPair i).2 (indexPair j).1) (f (indexPair i).2 (indexPair j).2)

/-- The three product readings choose one common minor in the no-step
case and leave it unused in the one-step case. -/
theorem sparse_channels : ∀ edge : Bool, ∀ i j : Fin 3,
    (sparseBox edge X i j=0 ↔ i=0 ∧ j=0 ∧ edge=false) ∧
    sparseBox edge Y i j≠0 ∧
    (sparseBox edge Z' i j=0 ↔ i=0 ∧ (j=2 ∨ j=1 ∧ edge=false)) := by
  decide +kernel

/- Exact exponent arithmetic in units of log-height divided by 40. -/
namespace Relaxation

private abbrev I := Fin 3

def common (i : I) := if i=1 then 80 else 78
def extra (i : I) := if i=1 then 0 else 1
def assigned (i j : I) := if i=1 ∧ j≠0 then 27 else 26
def gap (i : I) := common i+3*extra i
def residual (i : I) := 2*gap i-3*extra i

def commonMinor (i j : I) := assigned i j+assigned j i
def horizontalProduct (i j : I) := common j-assigned j i+extra j
def verticalProduct (i j : I) := common i-assigned i j+extra i

/-- The algebraic phase constraints and the Archimedean exponent
capacities alone admit the exponent 239/10. -/
theorem exponent_certificate :
    (∀ i, (∑ j, assigned i j)=common i ∧ common i+2*extra i=80 ∧ gap i≤120) ∧
    (∀ i j, commonMinor i j≤80 ∧ horizontalProduct i j≤80 ∧ verticalProduct i j≤80 ∧
      gap i+gap j-commonMinor i j≤160) ∧
    5*(2*(80-common 0)+(80-common 1)+2*(80-common 2))=40 ∧
    (2*(∑ i, common i))=472 ∧ (2*(∑ i, residual i))=956 := by
  decide +kernel

end Relaxation

#print axioms sparse_additive
#print axioms sparse_residue_data
#print axioms sparse_lift
#print axioms sparse_channels
#print axioms Relaxation.exponent_certificate

end OMA.SemiMagicCubes.WholeSquareCrossNormSparse
