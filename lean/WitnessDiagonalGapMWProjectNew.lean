import WitnessDiagonalGapMWRefineControls

/-! A new two-generator fiber and the exact diamond search. -/

namespace OMA.WitnessDiagonalGapMWProject

open OMA.WitnessDiagonalGapMWLattice
open OMA.WitnessDiagonalRatios (fromRect)
open OMA.WitnessFixedDiagonalGapRatio (gapRatio mark OnCurve PositiveEight Lift passes passes_cube)

def newFiber : Fiber :=
  ⟨fromRect 23 60 95 102,(2245492/391875,10135677773/257984375),1⟩

def newPlaces : List Row := ([
  (181,94,94,1,1),(271,134,134,1,1),(367,95,190,1,1),(223,50,25,1,1),(7,6,6,1,1)
  ] : List Spec).map (row newFiber)

def lines : List ℤ := (List.range 29).map (fun n : ℕ => (n:ℤ)-14)

theorem coords (n : ℤ) : n∈lines ↔ -14≤n ∧ n≤14 := by
  unfold lines
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have := List.mem_range.mp hi
    omega
  · rintro ⟨hl,hu⟩
    exact ⟨(n+14).toNat,List.mem_range.mpr (by omega),by omega⟩

def rectangle : List Word :=
  lines.flatMap fun n => lines.flatMap fun j => [(n,j,false),(n,j,true)]

def Diamond (w : Word) : Prop := w.1.natAbs+w.2.1.natAbs≤14 ∧ w.2.1≠0

instance (w : Word) : Decidable (Diamond w) := by unfold Diamond; infer_instance

def diamond : List Word := rectangle.filter fun w => decide (Diamond w)

theorem diamond_exact (n j : ℤ) (tr : Bool) :
    (n,j,tr)∈diamond ↔ n.natAbs+j.natAbs≤14 ∧ j≠0 := by
  constructor
  · intro hm
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true h⟩
    unfold rectangle
    refine List.mem_flatMap.mpr ⟨n,(coords n).mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨j,(coords j).mpr (by omega),?_⟩
    cases tr <;> simp

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem new_marks : gapRatio newFiber.seed=35/79 ∧
    OnCurve (gapRatio newFiber.seed) (mark newFiber.seed) ∧
    OnCurve (gapRatio newFiber.seed) newFiber.second := by decide +kernel

theorem new_orders : newPlaces.all (verified newFiber)=true := by decide +kernel

theorem square_classes :
    (177075:ℤ)=787*15^2 ∧
    (154784799:ℤ)=13*787*123^2 ∧
    (1298590137:ℤ)=13*787*1567*9^2 := by decide

theorem new_result : diamond.length=784 ∧ restrictBox diamond newPlaces=[] := by
  decide +kernel

theorem new_no_witness (n j : ℤ) (tr : Bool) (h : n.natAbs+j.natAbs≤14) (hj : j≠0) :
    passesBox newPlaces (n,j,tr)≠true := by
  intro hc
  have hm := (mem_restrictBox diamond newPlaces _).mpr ⟨(diamond_exact n j tr).mpr ⟨h,hj⟩,hc⟩
  simp only [new_result.2,List.not_mem_nil] at hm

def newControl : Word := (3,-7,true)
def newGrid : Lift := liftAt newFiber newControl

theorem new_control : positive newFiber newControl=true ∧ SixSums newGrid ∧
    passes newGrid.ninth=false ∧ trace (newPlaces.take 4) newControl=[true,true,true,false] ∧
    (newPlaces.take 4).all (fun r => decide
      (actualReduction r.left.p (rationalPoint newFiber newControl)=
        computedReduction r newControl))=true := by
  unfold SixSums
  decide +kernel

theorem new_noncube : ¬ ∃ z : ℚ, z^3=newGrid.ninth := by
  rintro ⟨z,hz⟩
  have h := passes_cube z
  rw [hz,new_control.2.2.1] at h
  cases h

end OMA.WitnessDiagonalGapMWProject

#print axioms OMA.WitnessDiagonalGapMWProject.diamond_exact
#print axioms OMA.WitnessDiagonalGapMWProject.new_marks
#print axioms OMA.WitnessDiagonalGapMWProject.new_orders
#print axioms OMA.WitnessDiagonalGapMWProject.square_classes
#print axioms OMA.WitnessDiagonalGapMWProject.new_result
#print axioms OMA.WitnessDiagonalGapMWProject.new_no_witness
#print axioms OMA.WitnessDiagonalGapMWProject.new_control
#print axioms OMA.WitnessDiagonalGapMWProject.new_noncube

