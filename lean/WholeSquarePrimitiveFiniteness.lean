import AxialGapSearch
import PrimitiveRootGrid

/-! Finiteness of all primitive grids via one small axial gap in each grid. -/
namespace OMA.SemiMagicCubes.WholeSquarePrimitiveFiniteness

open ResearchClaims PrimitiveRoots

def candidates : Set (Grid ℤ) := {g | SortedRootGrid g ∧ Primitive g}

/-- Three horizontal and three vertical gaps. Additivity permits either
coordinate on the unused axis to be set to zero. -/
def Axial (g : Grid ℤ) (H : ℤ) : Prop :=
  ∃ j k : Fin 3, j < k ∧
    (H = g 0 k ^ 3 - g 0 j ^ 3 ∨ H = g k 0 ^ 3 - g j 0 ^ 3)

theorem fourth_lt_cube {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H) :
    g 2 2 ^ 4 < H ^ 3 := by
  obtain ⟨j,k,jk,rfl|rfl⟩ := axis
  · exact AxialSearch.max_root_fourth_lt_gap_cube hg 0 j k jk
  · exact AxialSearch.max_root_fourth_lt_gap_cube (AxialSearch.transpose_grid hg) 0 j k jk

private theorem le_largest {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
    ((hg.2.2.2.1 2).monotone (show i≤2 by omega))

theorem below_gap {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H)
    (i j : Fin 3) : g i j < H := by
  have one : 1 ≤ g 2 2 := hg.2.1 2 2
  have cube : g 2 2 ^ 3 ≤ g 2 2 ^ 4 := pow_le_pow_right₀ one (by decide)
  have strict := cube.trans_lt (fourth_lt_cube hg axis)
  exact (le_largest hg i j).trans_lt ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp strict)

/-- A single absolute bound on one gap per primitive grid is exactly global
finiteness. The chosen axis and gap may vary with the grid. -/
theorem finite_iff_bounded_gap :
    candidates.Finite ↔ ∃ B : ℤ, ∀ g ∈ candidates, ∃ H, Axial g H ∧ H ≤ B := by
  constructor
  · intro finite
    let gap (g : Grid ℤ) := g 0 1 ^ 3 - g 0 0 ^ 3
    obtain ⟨B,hB⟩ := (finite.image gap).bddAbove
    refine ⟨B,fun g hg => ⟨gap g,⟨0,1,by decide,Or.inl rfl⟩,?_⟩⟩
    exact hB ⟨g,hg,rfl⟩
  · rintro ⟨B,bound⟩
    have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) B}.Finite :=
      Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
    apply box.subset
    intro g hg i j
    obtain ⟨H,axis,le⟩ := bound g hg
    exact ⟨hg.1.2.1 i j,(below_gap hg.1 axis i j).le.trans le⟩

/-- A relative upper bound H ≤ C*Z already gives an effective absolute
bound Z < C³ without having to estimate H separately. -/
theorem height_of_linear_gap {g : Grid ℤ} (hg : SortedRootGrid g)
    {C H : ℤ} (axis : Axial g H) (saving : H ≤ C*g 2 2) : g 2 2 < C^3 := by
  have h := (fourth_lt_cube hg axis).trans_le ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone saving)
  rw [mul_pow, pow_succ (g 2 2) 3] at h
  exact lt_of_mul_lt_mul_right (by simpa only [mul_comm (g 2 2 ^ 3) (g 2 2)] using h)
    (pow_nonneg (hg.2.1 2 2).le 3)

#print axioms fourth_lt_cube
#print axioms below_gap
#print axioms finite_iff_bounded_gap
#print axioms height_of_linear_gap
end OMA.SemiMagicCubes.WholeSquarePrimitiveFiniteness
