import SlopeQuarticReversePair

/-! Common widths and the four norm correspondences on the relative cubic triple. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymCharacters
open ResearchClaims RowSlopeSquare SlopeQuarticFibers SlopeQuarticReverse

theorem product_lift {F : Type*} [Field F] {f₀ f₁ f₂ a b : F}
    (an : a≠0) (bn : b≠0) (h : a^3*f₁=f₀) (j : b^3*f₂=f₀) :
    (f₀/(a*b))^3 = f₀*f₁*f₂ := by
  field_simp [an,bn]
  linear_combination -(f₀^2)*h - (a^3*f₀*f₁)*j

theorem pair_and_product {F : Type*} [Field F] {f₀ f₁ f₂ a w : F}
    (a0 : a≠0) (wn : w≠0) (h : a^3*f₁=f₀) (j : w^3=f₀*f₁*f₂) :
    (f₀/(a*w))^3*f₂=f₀ := by
  field_simp [a0,wn]
  linear_combination -(a^3*f₀)*j - (f₀^2*f₂)*h

/-- All four rational lifts from one actual three-row grid, with their common gap. -/
theorem nine_cell_lifts {g : Grid ℚ} (hg : SortedRootGrid g) :
    ∃ (y d : Fin 3 → ℚ), (∀ i, OnBranch (ratio g) (slope g i) (y i) ∧
        0<d i ∧ d i^3*firstGap (ratio g) (slope g i) (y i)=gap g 1) ∧
      ∃ (w : ℚ), w^3=∏ i, firstGap (ratio g) (slope g i) (y i) := by
  have gp := gap_pos hg (by decide : (0:Fin 3)<1)
  have every (i : Fin 3) := (row_iff_quartic gp (slope_range hg i).1
      (slope_range hg i).2).mp (positive_row hg i)
  choose y d h using every
  refine ⟨y,d,h, gap g 1/(d 0*d 1*d 2),?_⟩
  have ne (i : Fin 3) := (h i).2.1.ne'
  rw [Fin.prod_univ_three]
  field_simp [ne]
  linear_combination -((gap g 1)^2)*(h 0).2.2-
    ((d 0)^3*firstGap (ratio g) (slope g 0) (y 0)*gap g 1)*(h 1).2.2-
    ((d 0)^3*(d 1)^3*firstGap (ratio g) (slope g 0) (y 0)*
      firstGap (ratio g) (slope g 1) (y 1))*(h 2).2.2

abbrev G := ZMod 3 × ZMod 3
def row (i : Fin 4) (x : G) : ZMod 3 :=
  (![x.1,x.2,x.1-x.2,x.1+x.2] : Fin 4 → ZMod 3) i
def norm (i : Fin 4) (x : G) : ℤ := if row i x=0 then 1 else 0
def relative (i : Fin 4) (x : G) : ℤ := 3*norm i x-1
def convolution (f g : G → ℤ) (x : G) := ∑ y, f y*g (x-y)

theorem projector_products : ∀ (i j : Fin 4) (x : G),
    convolution (relative i) (relative j) x = if i=j then 9*relative i x else 0 := by
  decide +kernel

theorem projector_sum : ∀ x : G, ∑ i, relative i x = (if x=0 then 9 else 0)-1 := by
  decide +kernel

theorem relative_sum_zero : ∀ i, ∑ x, relative i x=0 := by decide +kernel

/-- Distinct character components cannot cancel across an integer linear relation
unless a nonzero coefficient kills the indicated point up to nine-torsion. -/
theorem no_cancellation {A : Type*} [AddCommGroup A] (T : Fin 4 → A)
    (proj : Fin 4 → A →+ A) (action : ∀ i j, proj i (T j)=if i=j then (9:ℤ) • T i else 0)
    (a : Fin 4 → ℤ) (rel : ∑ i, a i • T i=0) (i : Fin 4) : (9*a i) • T i=0 := by
  have image := congrArg (proj i) rel
  rw [map_sum,map_zero] at image
  simp only [map_zsmul,action,smul_ite,smul_zero] at image
  simpa [mul_comm, mul_smul] using image

#print axioms product_lift
#print axioms pair_and_product
#print axioms nine_cell_lifts
#print axioms projector_products
#print axioms projector_sum
#print axioms relative_sum_zero
#print axioms no_cancellation
end OMA.SemiMagicCubes.WholeSquarePrymCharacters

