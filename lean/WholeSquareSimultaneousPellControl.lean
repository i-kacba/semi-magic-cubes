import ResearchClaims

/-! Two complete intersecting Pell strips can generate independent
quadratic fields before the outer cube test. -/
namespace OMA.SemiMagicCubes.WholeSquareSimultaneousPell

open ResearchClaims
open scoped BigOperators

private def roots (z : ℤ) : Grid ℤ :=
  ![![6512,28305,35169],![25863,34114,39262],![45399,48766,z]]

private def missing : ℤ := 136793410578280

private def values : Grid ℤ :=
  ![![6512^3,28305^3,35169^3],![25863^3,34114^3,39262^3],![45399^3,48766^3,missing]]

private def radicands : Fin 4 → ℤ :=
  ![3367*8251,3367*21793,4093*5809,4093*19351]

theorem control_additivity :
    values.Injective2 ∧ (∀ i j, 0 < values i j) ∧ (∀ i, StrictMono (values i)) ∧
      (∀ j, StrictMono (fun i => values i j)) ∧
      (∀ i j, values i j+values 0 0=values i 0+values 0 j) := by
  unfold Function.Injective2 StrictMono
  decide +kernel

theorem control_strips (z : ℤ) :
    (∀ i, (roots z i 1)^3-(roots z i 0)^3=22401053662897) ∧
    (∀ j, (roots z 1 j)^3-(roots z 0 j)^3=17023476600919) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [roots]

theorem control_differences (z : ℤ) :
    (fun i => roots z i 1-roots z i 0)=(![21793,8251,3367] : Fin 3 → ℤ) ∧
      (fun j => roots z 1 j-roots z 0 j)=(![19351,5809,4093] : Fin 3 → ℤ) := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [roots]

private def rejects (p : ℕ) (n : ℤ) : Prop :=
  ∀ x : ZMod p, x^2 ≠ (n : ZMod p)

private theorem rejects_square {p : ℕ} {n : ℤ} (h : rejects p n) : ¬ IsSquare n := by
  rintro ⟨x,hx⟩
  apply h (x : ZMod p)
  rw [pow_two,hx,Int.cast_mul]

theorem control_independent : ∀ S : Finset (Fin 4), S.Nonempty →
    ¬ IsSquare (∏ i ∈ S, radicands i) := by
  have check : ∀ S : Finset (Fin 4), S.Nonempty →
      let P := ∏ i ∈ S, radicands i
      rejects 5 P ∨ rejects 11 P ∨ rejects 29 P ∨ rejects 43 P := by
    unfold rejects
    decide +kernel
  intro S sn
  rcases check S sn with h|h|h|h <;> exact rejects_square h

theorem control_no_ninth (z : ℤ) : z^3 ≠ missing := by
  intro hz
  have data : ∀ x : ZMod 19, x^3 ≠ (missing : ZMod 19) := by
    unfold missing
    decide
  have eq := congrArg (Int.cast : ℤ → ZMod 19) hz
  exact data (z : ZMod 19) (by simpa only [Int.cast_pow] using eq)

#print axioms control_additivity
#print axioms control_strips
#print axioms control_differences
#print axioms control_independent
#print axioms control_no_ninth

end OMA.SemiMagicCubes.WholeSquareSimultaneousPell
