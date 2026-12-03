import SlopeQuarticReverseModuliMenu

/-! Conditional global finiteness from a uniform denominator bound for one pair. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic

open SlopeQuarticReverse WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

/-- The written real branch-order argument proves this statement. -/
def MarkedWindow : Prop :=
  ∀ q r : ℚ, 0<q → q<r → r<1 → r^3<q → 0<jMark q r ∧ jMark q r<1

theorem finite_of_den_cap (F : PairFiniteness) (S : ShiftFiniteness) (L : LevelFiniteness)
    (W : MarkedWindow) {B : ℕ}
    (cap : candidates ⊆ primitiveMenu {j : ℚ | j.den≤B}) :
    candidates.Finite := by
  apply (primitive_menu_finite F S L (small_slopes_finite B)).subset
  have narrow {g : ResearchClaims.Grid ℚ} (hg : ResearchClaims.SortedRootGrid g)
      (hit : hitsMenu g {j : ℚ | j.den≤B}) : hitsMenu g (smallSlopes B) := by
    obtain ⟨i,j,lt,den⟩ := hit
    obtain ⟨q0,qr,r1,win⟩ := compatible_slope_pair hg lt
    obtain ⟨j0,j1⟩ := W _ _ q0 qr r1 win
    exact ⟨i,j,lt,j0,j1,den⟩
  intro g hg
  have gh := normalize_mem hg
  obtain ⟨_, hit|hit⟩ := cap hg
  · exact ⟨hg,Or.inl (narrow gh.1 hit)⟩
  · exact ⟨hg,Or.inr (narrow (tr_normalized gh).1 hit)⟩

#print axioms finite_of_den_cap

end OMA.SemiMagicCubes.SlopeQuarticReverseArithmetic
