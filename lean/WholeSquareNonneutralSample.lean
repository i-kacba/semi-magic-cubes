import WholeSquareTwistCouplingControl
import Mathlib

/-! Cubic residue characters of the sixteen selected marks and the six aggregate classes. -/
namespace OMA.SemiMagicCubes.WholeSquareNonneutral.Sample

open WholeSquareTwistCouplingControl (root missing)
open scoped Matrix

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def p : Fin 16 → ℕ := ![67,103,271,283,331,367,379,499,547,601,607,643,907,937,967,997]
def w : Fin 16 → ℕ := ![29,46,28,44,31,83,51,139,40,24,210,177,384,322,142,304]
def z : Fin 16 → ℕ := ![34,38,141,20,105,184,191,290,135,296,65,163,370,43,299,108]

def vertex (i : Fin 16) (r c : Fin 3) : ℤ := if (r,c)=(2,2) then z i else root r c
def fromCell : Fin 18 → Fin 3 × Fin 3 := ![(0,0),(1,0),(2,0),(0,0),(1,0),(2,0),(0,1),(1,1),(2,1),
  (0,0),(0,1),(0,2),(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
def toCell : Fin 18 → Fin 3 × Fin 3 := ![(0,1),(1,1),(2,1),(0,2),(1,2),(2,2),(0,2),(1,2),(2,2),
  (1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,0),(2,1),(2,2)]
def digit : Fin 16 → Fin 18 → ℕ := ![
  ![1,1,0,2,2,2,2,0,1,1,2,0,0,0,2,2,2,0],
  ![0,2,0,0,1,0,1,2,1,0,2,0,0,2,1,1,0,2],
  ![2,1,0,0,1,0,2,0,1,1,0,0,2,2,2,2,1,2],
  ![1,1,0,1,0,2,0,0,1,1,2,0,2,1,0,1,2,2],
  ![2,2,0,2,1,0,2,0,0,2,1,0,0,1,0,0,2,0],
  ![1,0,0,2,2,1,1,0,1,2,0,0,1,0,2,2,2,2],
  ![2,1,0,0,0,2,0,1,1,2,2,0,0,2,2,0,2,2],
  ![1,1,0,2,2,0,1,0,1,0,2,0,2,2,2,2,1,1],
  ![0,1,0,1,0,1,0,0,0,2,2,0,0,2,2,0,1,2],
  ![2,2,0,1,0,2,0,1,0,1,1,0,2,2,2,2,0,0],
  ![2,0,0,0,1,2,1,1,1,1,0,0,2,1,0,2,1,0],
  ![0,2,0,2,2,2,1,0,2,2,2,0,1,0,2,0,0,0],
  ![1,0,0,0,2,2,0,2,2,2,0,0,1,2,1,1,0,1],
  ![2,1,0,2,0,2,0,0,1,0,0,0,2,0,2,1,1,1],
  ![1,1,0,1,1,1,1,2,1,1,1,0,0,2,2,1,1,0],
  ![2,2,0,1,1,0,2,2,0,1,2,0,0,2,2,2,2,0]]

theorem places : ∀ i, Nat.Prime (p i) ∧ (p i)%3=1 ∧ w i % p i ≠ 1 ∧
    ((w i)^2+w i+1) % p i = 0 ∧ (z i : ℤ)^3 % p i = missing % p i ∧ z i % p i ≠ 0 := by
  decide +kernel

/-- All 288 cubic residue characters, including the four edges at the algebraic corner. -/
theorem local_characters : ∀ (i : Fin 16) (e : Fin 18),
    let a := vertex i (fromCell e).1 (fromCell e).2
    let b := vertex i (toCell e).1 (toCell e).2
    let n := (b-w i*a) % (p i : ℤ)
    let d := (a-w i*b) % (p i : ℤ)
    let k := (p i-1)/3
    n≠0 ∧ d≠0 ∧ n^k % (p i : ℤ) = ((w i : ℤ)^(digit i e)*d^k) % (p i : ℤ) := by
  decide +kernel

def independentEdges : Fin 16 → Fin 18 := ![0,1,3,4,5,6,7,8,9,10,12,13,14,15,16,17]
def minor : Matrix (Fin 16) (Fin 16) (ZMod 3) := fun i j => digit i (independentEdges j)
def leftInverse : Matrix (Fin 16) (Fin 16) (ZMod 3) := ![
  ![0,1,1,2,1,2,1,1,1,2,0,2,0,1,2,0],
  ![0,1,0,2,1,1,2,1,0,2,0,2,2,0,0,1],
  ![1,0,2,1,0,0,0,1,1,0,1,0,1,2,2,1],
  ![2,2,1,2,0,2,1,2,1,1,0,0,1,0,1,1],
  ![1,0,2,1,0,0,0,1,2,1,2,1,2,2,0,1],
  ![2,0,0,2,2,1,0,1,0,0,0,0,2,0,2,2],
  ![1,0,2,2,0,1,2,2,2,1,1,0,1,0,2,0],
  ![1,1,2,0,1,0,0,0,2,0,2,2,2,0,2,0],
  ![1,2,2,1,2,2,0,1,2,2,1,1,0,2,1,0],
  ![0,0,2,0,0,2,2,1,1,2,0,1,1,2,2,1],
  ![2,1,2,0,2,0,1,0,1,0,2,0,2,0,0,0],
  ![0,2,2,0,1,0,0,1,0,0,1,0,2,1,1,2],
  ![1,1,0,1,0,0,2,0,1,1,2,1,1,1,0,0],
  ![2,2,1,1,0,2,1,1,1,1,2,2,0,1,1,1],
  ![1,0,0,0,0,1,0,2,1,0,2,2,2,1,0,0],
  ![1,2,1,2,1,1,1,2,2,1,1,2,0,2,1,0]]

theorem left_inverse : leftInverse*minor=1 := by decide +kernel

/-- Products equal to cubes force zero selected exponents after applying each character. -/
theorem sixteen_separate {x : Fin 16 → ZMod 3} (h : minor *ᵥ x = 0) : x=0 := by
  have q := congrArg (fun y => leftInverse *ᵥ y) h
  simpa [Matrix.mulVec_mulVec,left_inverse] using q

def sixRows : Fin 6 → Fin 16 := ![0,1,2,3,4,5]
def triple : Fin 6 → Fin 3 → Fin 18 := ![![0,1,2],![3,4,5],![6,7,8],![9,10,11],![12,13,14],![15,16,17]]
def aggregate : Matrix (Fin 6) (Fin 6) (ZMod 3) := fun i j => ∑ k, (digit (sixRows i) (triple j k) : ZMod 3)
def sixInverse : Matrix (Fin 6) (Fin 6) (ZMod 3) := ![
  ![2,0,2,1,2,2],
  ![0,2,2,1,0,0],
  ![2,0,0,0,2,0],
  ![0,1,0,0,0,1],
  ![0,0,2,0,1,2],
  ![0,0,1,1,0,1]]
theorem six_inverse : sixInverse*aggregate=1 := by decide +kernel

theorem six_separate {x : Fin 6 → ZMod 3} (h : aggregate *ᵥ x = 0) : x=0 := by
  have q := congrArg (fun y => sixInverse *ᵥ y) h
  simpa [Matrix.mulVec_mulVec,six_inverse] using q

def noncubePlace : Fin 6 → Fin 16 := ![0,0,0,1,0,2]
def firstMark : Fin 6 → Fin 18 := ![0,3,6,9,12,15]

/-- Every gap remains noncubical over the real cubic completion. -/
theorem gap_noncubes : ∀ j,
    let i := noncubePlace j
    let e := firstMark j
    let a := vertex i (fromCell e).1 (fromCell e).2
    let b := vertex i (toCell e).1 (toCell e).2
    let g := (b^3-a^3) % (p i : ℤ)
    g≠0 ∧ g^((p i-1)/3) % (p i : ℤ) ≠ 1 := by decide +kernel

#print axioms places
#print axioms local_characters
#print axioms left_inverse
#print axioms sixteen_separate
#print axioms six_inverse
#print axioms six_separate
#print axioms gap_noncubes
end OMA.SemiMagicCubes.WholeSquareNonneutral.Sample

