import WholeSquareTransversalWidths
import WholeSquareProjectiveTransversalFiniteness

/-! The common line factors cancel from all six primitive projective coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveCellFactors

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquarePhysicalScale (rowScale colScale crossGcd)
open WholeSquareProjectiveTransversalFiniteness
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareCanonicalAbelianIntegral (AbelianIntegralFiniteness)

def cells (g : Grid ℤ) (σ : Perm) : ℕ := ∏ i, crossGcd g i (σ i)
def common (g : Grid ℤ) : ℕ := Finset.univ.gcd (cells g)
def scales (g : Grid ℤ) : ℕ := (∏ i, rowScale g i) * ∏ j, colScale g j

theorem raw {g : Grid ℤ} (hg : g ∈ candidates) (σ : Perm) :
    (transProd g σ).natAbs = scales g * cells g σ := by
  have perm := Equiv.prod_comp σ (colScale g)
  change (∏ i, colScale g (σ i)) = ∏ j, colScale g j at perm
  unfold scales cells transProd
  rw [←perm]
  simp only [Int.natAbs_mul, Fin.prod_univ_three,
    WholeSquarePhysicalScale.cell_factors hg.1 hg.2]
  ring

theorem exact_content {g : Grid ℤ} (hg : g ∈ candidates) :
    transversalContent g = scales g * common g := by
  simp only [transversalContent, raw hg, Finset.gcd_mul_left, normalize_eq, common]

theorem coordinate {g : Grid ℤ} (hg : g ∈ candidates) (σ : Perm) :
    projectiveCoordinate g σ = (cells g σ / common g : ℕ) := by
  have pos : 0 < transProd g σ := mul_pos
    (mul_pos (hg.1.2.1 0 _) (hg.1.2.1 1 _)) (hg.1.2.1 2 _)
  have sp : 0 < scales g := Nat.pos_of_mul_pos_right
    ((raw hg σ) ▸ Int.natAbs_pos.mpr pos.ne')
  have e := congrArg (fun n : ℕ => (n:ℤ)) (raw hg σ)
  rw [Int.natAbs_of_nonneg pos.le] at e
  unfold projectiveCoordinate
  rw [e,exact_content hg,←Int.natCast_ediv,Nat.mul_div_mul_left _ _ sp]

/-- Fixed B bounds the three residual cell factors along a nonidentity
permutation. The six full shared denominators may vary freely. -/
theorem finite_cells (curves : FibreFinite) (abelian : AbelianIntegralFiniteness) (B : ℕ) :
    {g ∈ candidates | ∃ σ : Perm, σ≠1 ∧ cells g σ ≤ B}.Finite := by
  apply (finite_bounded_projective_nonidentity curves abelian (B:ℤ)).subset
  rintro g ⟨hg,σ,hσ,cap⟩
  refine ⟨hg,σ,hσ,?_⟩
  rw [coordinate hg]
  exact_mod_cast (Nat.div_le_self (cells g σ) (common g)).trans cap

#print axioms raw
#print axioms exact_content
#print axioms coordinate
#print axioms finite_cells

end OMA.SemiMagicCubes.WholeSquareProjectiveCellFactors
