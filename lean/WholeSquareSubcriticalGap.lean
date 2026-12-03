import WholeSquareSharpAxialGap

/-! An effective root box from a power saving on one axial gap of each primitive grid. -/

namespace OMA.SemiMagicCubes.WholeSquareSubcriticalGap

open ResearchClaims WholeSquarePrimitiveFiniteness

/-- Only one gap needs to satisfy the saving. Both constants may be real. -/
theorem power_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H)
    {C α : ℝ} (hC : 0 < C) (hα : α < 4/3)
    (saving : (H : ℝ) ≤ C * (g 2 2 : ℝ) ^ α) :
    (g 2 2 : ℝ) < (C^3 / 600) ^ (4 - 3*α)⁻¹ := by
  let Z : ℝ := g 2 2
  have zpos : 0 < Z := by dsimp [Z]; exact_mod_cast hg.2.1 2 2
  obtain ⟨h₁,h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg axis
  have lower : (600:ℝ)*Z^4 < (H:ℝ)^3 := by dsimp [Z]; exact_mod_cast h₂.trans h₁
  have upper := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).monotone saving
  change (H:ℝ)^3 ≤ (C*Z^α)^3 at upper
  have powers : (Z^α)^3 = Z^(3*α) := by
    rw [← Real.rpow_natCast (Z^α) 3, ← Real.rpow_mul zpos.le]
    norm_num
    rw [mul_comm]
  rw [mul_pow, powers] at upper
  apply (Real.lt_rpow_inv_iff_of_pos zpos.le (by positivity) (by linarith : 0 < 4-3*α)).2
  rw [Real.rpow_sub zpos, Real.rpow_ofNat]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos zpos _)).2
  linarith only [lower.trans_le upper]

/-- A common power saving leaves a finite set even when each grid chooses a different gap. -/
theorem finite_of_power_saving {C α : ℝ} (hC : 0 < C) (hα : α < 4/3)
    (saving : ∀ g ∈ candidates, ∃ H, Axial g H ∧ (H : ℝ) ≤ C*(g 2 2 : ℝ)^α) :
    candidates.Finite := by
  obtain ⟨B,hB⟩ := exists_int_gt ((C^3 / 600) ^ (4-3*α)⁻¹)
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) B}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  intro g hg i j
  obtain ⟨H,axis,gap⟩ := saving g hg
  have bound : g 2 2 < B := by exact_mod_cast (power_bound hg.1 axis hC hα gap).trans hB
  have row := (hg.1.2.2.1 i).monotone (show j≤2 by omega)
  have col := (hg.1.2.2.2.1 2).monotone (show i≤2 by omega)
  exact ⟨hg.1.2.1 i j,(row.trans col).trans bound.le⟩

#print axioms power_bound
#print axioms finite_of_power_saving

end OMA.SemiMagicCubes.WholeSquareSubcriticalGap
