import WholeSquareSplitPhaseLocal
import WholeSquareMixedColumnCarrier

/-! A two-prime obstruction to a common Eisenstein element from a pair of cells. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitIdealHeight

open ResearchClaims WholeSquareMixedMinor WholeSquareSplitPhase

private def seed79 : Grid ℤ := ![![2,2,-5],![3,69,-3],![5,38,-2]]

/-- (869 equiv (1,0)), and (-868 equiv (0,1)) modulo ((31,79)). -/
def control : Grid ℤ := fun i j => 869*phaseSeed31 true i j-868*seed79 i j

private def reductions (p : ℕ) : Grid (ZMod p) := fun i j => control i j

private theorem reduction31 : reductions 31 = fun i j => (phaseSeed31 true i j : ZMod 31) := by
  funext i j
  simp only [reductions,control,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  rw [show (869 : ZMod 31) = 1 by decide,show (868 : ZMod 31) = 0 by decide]
  ring

private theorem reduction79 : reductions 79 = fun i j => (seed79 i j : ZMod 79) := by
  funext i j
  simp only [reductions,control,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  rw [show (869 : ZMod 79) = 0 by decide,show (868 : ZMod 79) = -1 by decide]
  ring

def residueGrid {R : Type} [CommRing R] (g : Grid R) : Prop :=
  (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
    (∀ i j, g i j ≠ 0) ∧ (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0

theorem control_additive_units :
    residueGrid (reductions 31) ∧ residueGrid (reductions 79) := by
  rw [reduction31,reduction79]
  unfold residueGrid
  decide +kernel

/-- Even across diagonals the two cube-collision equivalence relations have
discrete intersection. At 31 the only nontrivial pairs are vertical, and
at 79 the only nontrivial pairs are horizontal. -/
theorem control_disjoint_collisions :
    ∀ a b : Fin 3 × Fin 3,
      (reductions 31 a.1 a.2)^3 = (reductions 31 b.1 b.2)^3 →
      (reductions 79 a.1 a.2)^3 = (reductions 79 b.1 b.2)^3 → a = b := by
  rw [reduction31,reduction79]
  decide +kernel

theorem control_single_collisions :
    (∀ i k : Fin 3, (reductions 31 i 0)^3 = (reductions 31 k 0)^3 ↔
      i = k ∨ i ≠ 2 ∧ k ≠ 2) ∧
    (∀ j l : Fin 3, (reductions 31 0 j)^3 = (reductions 31 0 l)^3 ↔ j = l) ∧
    (∀ i k : Fin 3, (reductions 79 i 0)^3 = (reductions 79 k 0)^3 ↔ i = k) ∧
    (∀ j l : Fin 3, (reductions 79 0 j)^3 = (reductions 79 0 l)^3 ↔
      j = l ∨ j ≠ 2 ∧ l ≠ 2) := by
  rw [reduction31,reduction79]
  decide +kernel

/-- There is no common cell pair, even allowing different cube-root phases
at the two primes and including the ordinary phase. -/
theorem control_no_pair {a b : Fin 3 × Fin 3} (hab : a ≠ b)
    {u : ZMod 31} {v : ZMod 79} (hu : u^3=1) (hv : v^3=1) :
    reductions 31 b.1 b.2 ≠ u*reductions 31 a.1 a.2 ∨
      reductions 79 b.1 b.2 ≠ v*reductions 79 a.1 a.2 := by
  by_contra! h
  apply hab
  apply control_disjoint_collisions a b
  · rw [h.1,mul_pow,hu,one_mul]
  · rw [h.2,mul_pow,hv,one_mul]

/-- The norm of one pair difference cannot contain both selected primes. -/
theorem control_no_pair_norm {a b : Fin 3 × Fin 3} (h : a ≠ b) :
    ¬ (31*79 : ℤ) ∣
      (control a.1 a.2)^2+control a.1 a.2*control b.1 b.2+(control b.1 b.2)^2 := by
  intro d
  let x := control a.1 a.2
  let y := control b.1 b.2
  have f {p : ℕ} (d : (p : ℤ) ∣ x^2+x*y+y^2) :
      (reductions p a.1 a.2)^3 = (reductions p b.1 b.2)^3 := by
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at eq
    change (x : ZMod p)^3=(y : ZMod p)^3
    linear_combination ((x : ZMod p)-y)*eq
  exact h (control_disjoint_collisions a b
    (f ((dvd_mul_right (31 : ℤ) 79).trans d)) (f ((dvd_mul_left (79 : ℤ) 31).trans d)))

/-- Both primes are missed by all six raw mixed-column contents in this
local model, despite their unique cube-gap collisions and unit determinants. -/
theorem control_no_column_content :
    ∀ c : Fin 3,
      (¬ (31 : ℤ) ∣ WholeSquareMixedColumnCarrier.content control c) ∧
      (¬ (79 : ℤ) ∣ WholeSquareMixedColumnCarrier.content control c) ∧
      (¬ (31 : ℤ) ∣ WholeSquareMixedColumnCarrier.content (SixGaps.transpose control) c) ∧
      (¬ (79 : ℤ) ∣ WholeSquareMixedColumnCarrier.content (SixGaps.transpose control) c) := by
  decide +kernel

#print axioms control_additive_units
#print axioms control_single_collisions
#print axioms control_no_pair
#print axioms control_no_pair_norm
#print axioms control_no_column_content

end OMA.SemiMagicCubes.WholeSquareSplitIdealHeight
