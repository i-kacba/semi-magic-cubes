import RowThreeSplitLines

/-! The two projective charts used to check a row label at a prime. -/

namespace OMA.SemiMagicCubes.RowThreeSplitCharts

def lin {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![y-x,z-y,z-x,x+y+z] k

def other {R : Type*} [CommRing R] (k : Fin 4) (x y z : R) : R :=
  ![(z-y)*(z-x)*(x+y+z), (y-x)*(z-x)*(x+y+z),
    (y-x)*(z-y)*(x+y+z), (y-x)*(z-y)*(z-x)] k

/-- Finite-denominator chart w=1 and infinite-denominator chart w=0, x=1. -/
def Chart (p : ℕ) (k : Fin 4) (n : ℕ) : Prop :=
  (∃ x y z : ZMod p, y^3=x^3+152551 ∧ z^3=x^3+8727992 ∧
    (n : ZMod p)=3*other k x y z) ∨
  (∃ y z : ZMod p, y^3=1 ∧ z^3=1 ∧
    (n : ZMod p)*lin k 1 y z + 3*152551*(z-1)=3*8727992*(y-1) ∧
    (y=1 → z=1 → (n : ZMod p)=0))

end OMA.SemiMagicCubes.RowThreeSplitCharts
