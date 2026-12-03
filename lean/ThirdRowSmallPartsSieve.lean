import ThirdRowSmallPartsCertificate

/-! The three enumeration certificates rule out every listed pair of small exclusive factors. -/

namespace OMA.SemiMagicCubes.ThirdRowSmallParts

private theorem all_cases (m : Fin 3) : roots.all (lane m) = true := by
  fin_cases m
  · exact all_0
  · exact all_1
  · exact all_2

theorem check (m : Fin 3) {p l : ℕ} (hp : p ∈ roots) (hl : l ∈ roots) : pairFails m p l = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp (all_cases m) _ hp) _ hl

#print axioms check

end OMA.SemiMagicCubes.ThirdRowSmallParts
