import WholeSquareTieEllipticPairEffective

/-! Physical grids force two distinct arm readings on the bounded index surfaces. -/
namespace OMA.SemiMagicCubes.WholeSquarePlaneSieveBridge

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareTieEllipticPair
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range)
open WholeSquareSixShiftGlobal (Plane)
open WholeSquareSixShiftShared (cells)
open WholeSquareSixShiftBands (readValue word positiveMultiple)
open WholeSquareTieEllipticPairEffective

theorem distinct_arms {g : Grid ℤ} (hg : g ∈ candidates) (low : Plane (cells hg)) :
    ratio g 2 1 ≠ ratio g 0 1 := by
  obtain ⟨n,m,_,_,_,u,v,tie⟩ := plane_pair hg low
  rw [ratio_mul hg 2] at u
  rw [ratio_mul hg 0] at v
  intro eq
  rw [←eq] at v
  rcases tie with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [u,v] at h
  · exact even_off_diagonal (ratio_range hg 2 1) h
  · exact odd_off_diagonal (ratio_range hg 2 1) h

def eligible (a : Indices) : Prop :=
  a.1≠a.2.1 ∧ a.1≠1 ∧ a.2.1≠1 ∧ a.2.2≠1

theorem physical_indices {g : Grid ℤ} (hg : g ∈ candidates) (low : Plane (cells hg)) :
    ∃ a : Indices, surfaceIndices a ∧ eligible a := by
  have arm := distinct_arms hg low
  have lift {p : ℚ × ℚ × ℚ} (h : p ∈ sumSurface 0 ∨ p ∈ sumSurface 1 ∨ p ∈ productSurface)
      (ne : p.1 ≠ p.2.1) : ∃ a : Indices, surfaceIndices a ∧ eligible a := by
    obtain ⟨a,hs,eq⟩ := index_surface h
    have one : readValue 1 = 1 := by norm_num [readValue,word,positiveMultiple]
    have strict := hs.2.1
    change (0 < readValue a.1 ∧ readValue a.1 < 1) ∧
      (0 < readValue a.2.1 ∧ readValue a.2.1 < 1) ∧
      (0 < readValue a.2.2 ∧ readValue a.2.2 < 1) at strict
    have notOne {n : ℤ} (small : readValue n < 1) : n ≠ 1 := by
      rintro rfl
      exact one.not_lt small
    refine ⟨a,hs,?_,notOne strict.1.2,notOne strict.2.1.2,notOne strict.2.2.2⟩
    intro same
    apply ne
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have x : readValue a.1 = p.1^3 := congrArg Prod.fst eq
    have y : readValue a.2.1 = p.2.1^3 := congrArg (fun z : ℚ × ℚ × ℚ => z.2.1) eq
    exact x.symm.trans ((congrArg readValue same).trans y)
  rcases plane_third_mark hg low with ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h⟩
  · exact lift (Or.inl h) arm
  · exact lift (Or.inr (Or.inl h)) arm
  · exact lift (Or.inr (Or.inr h)) arm
  · exact lift (Or.inr (Or.inr h)) arm.symm

theorem no_plane_of_empty_box {N : ℤ}
    (bound : ∀ a, surfaceIndices a → eligible a → a ∈ indexBox N)
    (empty : ∀ a ∈ indexBox N, eligible a → ¬surfaceIndices a)
    {g : Grid ℤ} (hg : g ∈ candidates) : ¬ Plane (cells hg) := by
  intro low
  obtain ⟨a,hs,ha⟩ := physical_indices hg low
  exact empty a (bound a hs ha) ha hs

#print axioms distinct_arms
#print axioms physical_indices
#print axioms no_plane_of_empty_box
end OMA.SemiMagicCubes.WholeSquarePlaneSieveBridge
