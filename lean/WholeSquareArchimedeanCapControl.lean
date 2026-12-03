import WholeSquareArchimedeanCap
import WholeSquareEightGapContentPell

/-! Lower-dimensional controls for the normalized step bound. -/
namespace OMA.SemiMagicCubes.WholeSquareArchimedeanCap

open WholeSquarePellRectangle

/-- A single wide positive rectangle, even primitive, has no height cap from
the first width in common horizontal step units. Both horizontal steps are
multiples of three and the first is exactly nine throughout the Pell family. -/
theorem rectangle_fixed_normalized_span (M : ℤ) :
    ∃ n : ℕ, let r := rectangle n
      M < r 1 1 ∧ r 0 0 < 2*(r 1 1-r 0 0) ∧
      r 0 1-r 0 0=3*3 ∧ r 1 1-r 1 0=3 ∧
      r 0 0^3+r 1 1^3=r 0 1^3+r 1 0^3 ∧ IsCoprime (r 0 0) (r 0 1) ∧
      r.Injective2 ∧ (∀ i j, 0<r i j) ∧
      (∀ i, StrictMono (r i)) ∧ (∀ j, StrictMono (fun i => r i j)) := by
  let n := M.toNat+4
  obtain ⟨grow,_,_,_⟩ := growth_and_units n
  obtain ⟨wide,_⟩ := WholeSquarePellStrip.span_ratio (by dsimp [n]; omega : 4≤n)
  have hM : M < (n : ℤ) := by dsimp [n]; omega
  refine ⟨n,?_,?_,?_,?_,cube_rectangle n,primitive n,distinct n,positive n,
    (ordered n).1,(ordered n).2⟩
  · have h := (growth_and_units n).2.1
    change M < c n+3
    omega
  · change a n < 2*(c n+3-a n)
    omega
  · change a n+9-a n=3*3
    ring
  · change c n+3-c n=3
    ring

#print axioms rectangle_fixed_normalized_span
#print axioms WholeSquareEightGapContent.periodic_family
#print axioms WholeSquareEightGapContent.control_corner_not_cube

end OMA.SemiMagicCubes.WholeSquareArchimedeanCap
