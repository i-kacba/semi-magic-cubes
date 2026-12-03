import WholeSquareCubicCarrierControls

/-! Lift arbitrary unit single-collision data, perturbing exactly the marked gap. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicCarrier

open ResearchClaims WholeSquareMixedMinor SixGapSharpness

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private def integral (x : F) : ℤ := x.val

private theorem reduce_integral (x : F) : (integral x : F) = x := by
  simpa only [integral, Int.cast_natCast] using ZMod.natCast_zmod_val x

private def values (g : Grid F) (t : Fin 3) (q : ℤ) : Grid ℤ :=
  fun i j => integral (g i 0^3) - integral (g 0 0^3) + integral (g 0 j^3) +
    if i = (indexPair t).2 then q else 0

/-- The gap indexed by `t` is exactly `31^s`. The other five axial gaps
are 31-adic units, and every root has its prescribed reduction. -/
theorem row_control_lifts {g : Grid F} (unit : ∀ i j, g i j ≠ 0)
    (additive : ∀ i j, g i j^3 + g 0 0^3 = g i 0^3 + g 0 j^3)
    {t : Fin 3} (collision : RowCollision g t) {s : ℕ} (hs : 0 < s) :
    ∃ (y : Grid ℤ) (z : Grid ℤ_[31]), SixGapSharpness.IsAdditive y ∧
      (∀ i j, z i j^3 = (y i j : ℤ_[31])) ∧ (∀ i j, PadicInt.toZMod (z i j) = g i j) ∧
      leftGap y t = (31 : ℤ)^s ∧ (∀ u ≠ t, ¬ (31 : ℤ) ∣ leftGap y u) ∧
      (∀ u, ¬ (31 : ℤ) ∣ topGap y u) := by
  let q : ℤ := 31^s
  let y := values g t q
  have qmod : (q : F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    (dvd_pow (dvd_refl 31) hs.ne')
  have red (i j : Fin 3) : (y i j : F) = g i j^3 := by
    change ((integral (g i 0^3) - integral (g 0 0^3) + integral (g 0 j^3) +
      if i = (indexPair t).2 then q else 0 : ℤ) : F) = _
    push_cast
    split <;> simp only [reduce_integral, qmod, add_zero] <;>
      linear_combination -(additive i j)
  have near (i j : Fin 3) : ∃ ρ : ℤ_[31], ρ^3 = (y i j : ℤ_[31]) ∧
      PadicInt.toZMod ρ = g i j := by
    have h₃ : ((3 * integral (g i j)^2 : ℤ) : F) ≠ 0 := by
      push_cast
      exact mul_ne_zero (by decide) (pow_ne_zero _ (by simpa only [reduce_integral] using unit i j))
    have h₀ : ((integral (g i j)^3 - y i j : ℤ) : F) = 0 := by
      push_cast
      rw [red, reduce_integral, sub_self]
    obtain ⟨ρ, hc, hr⟩ := RowPrimePatternControl.root_near h₃ h₀
    exact ⟨ρ, hc, hr.trans (reduce_integral _)⟩
  choose z hc hr using near
  refine ⟨y, z, ?_, hc, hr, ?_, ?_, ?_⟩
  · intro i j
    change y i j + y 0 0 = y i 0 + y 0 j
    unfold y values
    ring
  · have eq : g (indexPair t).2 0^3 = g (indexPair t).1 0^3 :=
      sub_eq_zero.mp ((collision.1 t).2 rfl)
    have indices : ∀ k : Fin 3, (indexPair k).1 ≠ (indexPair k).2 := by decide
    simp [y, values, leftGap, indices t, eq, q]
  · intro u hu hdiv
    have zmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr hdiv
    have eq : leftGap (cubes g) u = 0 := by
      simpa only [leftGap, Int.cast_sub, red, cubes] using zmod
    exact hu ((collision.1 u).mp eq)
  · intro u hdiv
    have zmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr hdiv
    have eq : topGap (cubes g) u = 0 := by
      simpa only [topGap, Int.cast_sub, red, cubes] using zmod
    exact collision.2.1 u eq

/-- The residue matrix, its determinant, and its mixed minor are all preserved. -/
theorem lift_units {g : Grid F} {z : Grid ℤ_[31]}
    (hK : (Matrix.of g).det ≠ 0) (hD : minor g ≠ 0)
    (h : ∀ i j, PadicInt.toZMod (z i j) = g i j) :
    PadicInt.toZMod (Matrix.of z).det ≠ 0 ∧ PadicInt.toZMod (minor z) ≠ 0 := by
  have eqK : PadicInt.toZMod (Matrix.of z).det = (Matrix.of g).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, map_add, map_sub, map_mul, h]
  have eqD : PadicInt.toZMod (minor z) = minor g := by
    simp only [minor, m, map_add, map_sub, map_mul, h]
  exact ⟨by rwa [eqK], by rwa [eqD]⟩

/-- The selected axis can be either the rows or the columns. -/
theorem control_lifts {g : Grid F} (h : Control g) {s : ℕ} (hs : 0 < s) :
    ∃ (y : Grid ℤ) (z : Grid ℤ_[31]), SixGapSharpness.IsAdditive y ∧
      (∀ i j, z i j^3 = (y i j : ℤ_[31])) ∧ (∀ i j, PadicInt.toZMod (z i j) = g i j) ∧
      PadicInt.toZMod (Matrix.of z).det ≠ 0 ∧ PadicInt.toZMod (minor z) ≠ 0 ∧
      ((∃ t, leftGap y t = (31 : ℤ)^s ∧ (∀ u ≠ t, ¬ (31 : ℤ) ∣ leftGap y u) ∧
        (∀ u, ¬ (31 : ℤ) ∣ topGap y u)) ∨
       (∃ t, topGap y t = (31 : ℤ)^s ∧ (∀ u ≠ t, ¬ (31 : ℤ) ∣ topGap y u) ∧
        (∀ u, ¬ (31 : ℤ) ∣ leftGap y u))) := by
  obtain ⟨hu, ha, hK, hD, row | col⟩ := h
  · obtain ⟨t, hrow⟩ := row
    obtain ⟨y, z, add, cube, red, gap, left, top⟩ := row_control_lifts hu ha hrow hs
    obtain ⟨K, D⟩ := lift_units hK hD red
    exact ⟨y, z, add, cube, red, K, D, Or.inl ⟨t, gap, left, top⟩⟩
  · obtain ⟨t, hcol⟩ := col
    have trans_add (i j : Fin 3) : (swapAxes g) i j^3 + (swapAxes g) 0 0^3 =
        (swapAxes g) i 0^3 + (swapAxes g) 0 j^3 := by
      simpa only [swapAxes, add_comm] using ha j i
    obtain ⟨y, z, add, cube, red, gap, left, top⟩ :=
      row_control_lifts (fun i j => hu j i) trans_add hcol hs
    have red' (i j : Fin 3) : PadicInt.toZMod ((swapAxes z) i j) = g i j := red j i
    obtain ⟨K,D⟩ := lift_units hK hD red'
    refine ⟨swapAxes y, swapAxes z, ?_, fun i j => cube j i, red', K,D,
      Or.inr ⟨t, gap, left, top⟩⟩
    intro i j
    simpa only [swapAxes, add_comm] using add j i

#print axioms row_control_lifts
#print axioms control_lifts
#print axioms lift_units

end OMA.SemiMagicCubes.WholeSquareCubicCarrier
