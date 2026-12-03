import PairwiseGapControl

/-!
# An AP-free pairwise control

`cell3 i j = 84 (1 + a i + b j)` with `a = (0, 25, 52)` and `b = (0, 18, 33)`. The nine cells
are distinct and positive, they share the two axes, and no three of them are in arithmetic
progression (`cell3_apfree`). So Euler's three-cell test (`noCubesInAP`) does not exclude this
array, unlike the controls in `PairwiseGapControl`. Every one of its 24 distinct positive cell
differences `84 g` is a difference of two positive rational cubes (`pairwise_control3`).
Explicit witnesses come from PARI `ellrank` generators of `Y² = X³ − 432 c²`, mapped to
`x³ + y³ = c`; three classes (`126`, `420`, `2100`) have rank 2, the others rank 1. Lean checks
only the witnesses; the rank data is computation.
-/

namespace OMA.SemiMagicCubes.PairwiseScaleControl

open PairwiseGapControl

/-- The AP-free control `84 (1 + a i + b j)`, `a = (0, 25, 52)`, `b = (0, 18, 33)`. -/
def cell3 (i j : Fin 3) : ℕ := 84 * (1 + ![0, 25, 52] i + ![0, 18, 33] j)

theorem cell3_additive : ∀ i j, cell3 i j + cell3 0 0 = cell3 i 0 + cell3 0 j := by decide

theorem cell3_pos : ∀ i j, 0 < cell3 i j := by decide

theorem cell3_injective : ∀ i j k l, cell3 i j = cell3 k l → i = k ∧ j = l := by decide

/-- No three cells form an arithmetic progression. -/
theorem cell3_apfree : ∀ i j k l m n,
    cell3 i j + cell3 m n = 2 * cell3 k l → cell3 i j = cell3 k l := by decide

/-- The 24 distinct positive cell differences. -/
def diffs3 : List ℕ := [504, 588, 672, 756, 840, 1008, 1260, 1512, 1596, 2100, 2268, 2772, 2856, 3108, 3360, 3528, 3612, 3780, 4368, 4872, 5040, 5628, 5880, 7140]

theorem cell3_diff_mem : ∀ i j k l, cell3 k l < cell3 i j → cell3 i j - cell3 k l ∈ diffs3 := by
  decide

/-- The table is exactly the set of positive cell differences and has cardinality 24. -/
theorem differences_exact :
    ((Finset.univ : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).image
      (fun p => cell3 p.1.1 p.1.2 - cell3 p.2.1 p.2.2)).erase 0 = diffs3.toFinset ∧
      diffs3.toFinset.card = 24 := by decide +kernel

theorem diffs3_cubeDiff : ∀ D ∈ diffs3, CubeDiff (D : ℚ) := by
  intro D hD
  simp only [diffs3, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨341520539532742661341823 / 22344390084394271764260, 359323233987705175165823 / 22344390084394271764260, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63328588343 / 2635388085, 64334824343 / 2635388085, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨165 / 26, 261 / 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617468828765039 / 11013145135278, 618448258637999 / 11013145135278, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23 / 7, 71 / 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38989 / 3783, 50329 / 3783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51 / 19, 219 / 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8751869607902903 / 531822130101210, 9692005286930903 / 531822130101210, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1889 / 1623, 20789 / 1623, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63328588343 / 1756925390, 64334824343 / 1756925390, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74320999571541386359068181199 / 1558662142539322713761799060, 74949115240099843051666165199 / 1558662142539322713761799060, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨93852474902880623 / 9338412039397170, 146628583437624623 / 9338412039397170, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16173541 / 795756, 17963749 / 795756, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13358 / 1263, 20918 / 1263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62975 / 866, 63167 / 866, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨155200405249 / 1733760060, 155460469249 / 1733760060, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨274315705213321799 / 35823373051608402, 579312089702234279 / 35823373051608402, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110502095325803 / 1313635776330, 110771736333803 / 1313635776330, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨784246288650791903 / 77039774790523350, 1394197405971791903 / 77039774790523350, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨214902315750779 / 9848777903022, 245185904775419 / 9848777903022, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60982237 / 12959505, 231932737 / 12959505, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5766014554696669654079 / 963748240459840328628, 17603601393827825409599 / 963748240459840328628, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571031 / 21423, 635291 / 21423, by norm_num, by norm_num, by norm_num⟩

/-- **AP-free pairwise control.** Every positive difference of two cells is a difference of two
positive rational cubes. -/
theorem pairwise_control3 :
    ∀ i j k l, (cell3 k l : ℚ) < cell3 i j → CubeDiff ((cell3 i j : ℚ) - cell3 k l) := by
  intro i j k l h
  have h' : cell3 k l < cell3 i j := by exact_mod_cast h
  have := diffs3_cubeDiff _ (cell3_diff_mem i j k l h')
  rwa [Nat.cast_sub h'.le] at this

end OMA.SemiMagicCubes.PairwiseScaleControl

#print axioms OMA.SemiMagicCubes.PairwiseScaleControl.cell3_apfree
#print axioms OMA.SemiMagicCubes.PairwiseScaleControl.differences_exact
#print axioms OMA.SemiMagicCubes.PairwiseScaleControl.pairwise_control3
