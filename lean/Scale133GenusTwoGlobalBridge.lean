import Scale133GenusTwoGlobalField
import Scale133GenusTwoGlobalRank
import Scale133GenusTwo8192Extra

/-! The global rank input for the ten certified places, specialized to the actual curve. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Scale133Local Scale133Local.High

theorem actual_mod_two_card [Module.Finite ℤ G] :
    Nat.card (G ⧸ twice G)=2^Module.finrank ℤ G := mod_two_card double_injective

theorem actual_upper_of_rank [Module.Finite ℤ G] (rank : Module.finrank ℤ G≤2) :
    Nonempty ((G ⧸ twice G) ↪ Fin 4) := mod_two_upper double_injective rank

theorem actual_upper_iff_rank [Module.Finite ℤ G] :
    Nonempty ((G ⧸ twice G) ↪ Fin 4) ↔ Module.finrank ℤ G≤2 := by
  refine ⟨?_,actual_upper_of_rank⟩
  rintro ⟨e⟩
  have v := Nat.card_le_card_of_injective e e.injective
  rw [actual_mod_two_card,Nat.card_fin] at v
  by_contra! h
  have H := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤Module.finrank ℤ G from h)
  omega

theorem actual_height_of_rank [Module.Finite ℤ G] {R A B : G} {a b c w : ℕ} (hw : 0<w)
    (bg : b^3=a^3+152551*w^3) (cg : c^3=a^3+8727992*w^3)
    (newA : a^3≠13824*w^3) (newB : 27*a^3≠1520875*w^3)
    (rank : Module.finrank ℤ G≤2) (maps : AllMaps R A B a b c w) :
    10^9<w :=
  height_verified_places hw bg cg newA newB (actual_upper_of_rank rank) maps

#print axioms actual_mod_two_card
#print axioms actual_upper_of_rank
#print axioms actual_upper_iff_rank
#print axioms actual_height_of_rank

end OMA.SemiMagicCubes.Scale133Global
