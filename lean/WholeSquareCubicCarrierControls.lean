import WholeSquareDistinctPhaseControl

/-! The unit, single-collision data defining the cubic control family. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicCarrier

open ResearchClaims WholeSquareMixedMinor SixGapSharpness

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

abbrev F := ZMod 31

def swapAxes {R : Type} (g : Grid R) : Grid R := fun i j => g j i

def leftGap {R : Type} [Sub R] (y : Grid R) (t : Fin 3) : R :=
  y (indexPair t).2 0 - y (indexPair t).1 0

def topGap {R : Type} [Sub R] (y : Grid R) (t : Fin 3) : R :=
  y 0 (indexPair t).2 - y 0 (indexPair t).1

def cubes {R : Type} [Monoid R] (g : Grid R) : Grid R := fun i j => g i j ^ 3

def RowCollision (g : Grid F) (t : Fin 3) : Prop :=
  (∀ u, leftGap (cubes g) u = 0 ↔ u = t) ∧
  (∀ u, topGap (cubes g) u ≠ 0) ∧
  (∀ j k : Fin 3, g (indexPair t).2 j = g (indexPair t).1 j →
    g (indexPair t).2 k = g (indexPair t).1 k → j = k)

def Control (g : Grid F) : Prop :=
  (∀ i j, g i j ≠ 0) ∧
  (∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) ∧
  (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0 ∧
  ((∃ t, RowCollision g t) ∨ ∃ t, RowCollision (swapAxes g) t)

/-- The selected controls have either three different phases or a repeated phase
with at most one agreement. Three equal phases would make the determinant vanish. -/
instance (g : Grid F) : Decidable (Control g) := by
  unfold Control RowCollision
  infer_instance

end OMA.SemiMagicCubes.WholeSquareCubicCarrier
