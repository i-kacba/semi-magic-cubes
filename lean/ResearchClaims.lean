import Mathlib

/-! Open formal statements for written or computational results on which other
work relies. A definition here is a target, not a proof of the proposition. -/
namespace OMA.SemiMagicCubes.ResearchClaims

abbrev Grid (α : Type) := Fin 3 → Fin 3 → α

/-- A positive, strictly ordered additive array of cubes, expressed in roots. -/
def SortedRootGrid {K : Type} [CommRing K] [LinearOrder K] (g : Grid K) : Prop :=
  g.Injective2 ∧ (∀ i j, 0 < g i j) ∧ (∀ i, StrictMono (g i)) ∧
    (∀ j, StrictMono (fun i => g i j)) ∧
    ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3

/-- The normalized representative has smallest root one. The ratios refer to
cube gaps along the two axes; neither gap scale is fixed. -/
def FixedTwoRatiosFinite : Prop :=
  ∀ rowRatio colRatio : ℚ, 1 < rowRatio → 1 < colRatio →
    Set.Finite {g : Grid ℚ | SortedRootGrid g ∧ g 0 0 = 1 ∧
      g 0 2 ^ 3 - g 0 0 ^ 3 = rowRatio * (g 0 1 ^ 3 - g 0 0 ^ 3) ∧
      g 2 0 ^ 3 - g 0 0 ^ 3 = colRatio * (g 1 0 ^ 3 - g 0 0 ^ 3)}

/-- Scope of the completed axial gap search at arbitrary integral root height. -/
def AxialGapBound : Prop :=
  ∀ g : Grid ℤ, SortedRootGrid g → ∀ i j k : Fin 3, j < k →
    10^13 < g i k ^ 3 - g i j ^ 3 ∧ 10^13 < g k i ^ 3 - g j i ^ 3

/-- Both perpendicular increments at any chosen corner of a rectangle. -/
def PerpendicularIncrementBound : Prop :=
  ∀ g : Grid ℤ, SortedRootGrid g → ∀ i k j l : Fin 3, i ≠ k → j ≠ l →
    10000 < |g i j - g k j| ∨ 10000 < |g i j - g i l|

/-- Values of the eight-cube example with a rank-one axis discussed in
axial_marked_rank.md. The explicit certificate below has no rank assumption. -/
def eightCube : Grid ℕ :=
  ![![118218^3, 284199^3, 507642^3],
    ![264252^3, 341295^3, 528504^3],
    ![1813664^3, 5987127171824175311, 1826660^3]]

def eightRoots : Grid ℕ :=
  ![![118218, 284199, 507642], ![264252, 341295, 528504], ![1813664, 0, 1826660]]

theorem eightCube_certificate :
    (∀ i j : Fin 3, eightCube i j + eightCube 0 0 = eightCube i 0 + eightCube 0 j) ∧
    (∀ i j k l : Fin 3, eightCube i j = eightCube k l → i = k ∧ j = l) ∧
    (∀ i j : Fin 3, (i, j) ≠ (2, 1) → 0 < eightRoots i j ∧ eightCube i j = eightRoots i j^3) ∧
    (1815820^3 < eightCube 2 1 ∧ eightCube 2 1 < 1815821^3) := by
  decide +kernel

theorem eightCube_missing_cell : ¬ ∃ n : ℕ, eightCube 2 1 = n^3 := by
  obtain ⟨lo, hi⟩ := eightCube_certificate.2.2.2
  rintro ⟨n, hn⟩
  rcases le_or_gt n 1815820 with h | h
  · have hpow : n^3 ≤ 1815820^3 := by gcongr
    omega
  · have hnext : 1815821 ≤ n := by omega
    have hpow : 1815821^3 ≤ n^3 := by gcongr
    omega

#print axioms eightCube_certificate
#print axioms eightCube_missing_cell

end OMA.SemiMagicCubes.ResearchClaims
