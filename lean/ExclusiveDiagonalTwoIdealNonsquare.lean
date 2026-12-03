import ExclusiveDiagonalWeakTwoTranslation

/-! # `dval G = −7 − θ` is not a square in `L = ℚ(θ)`, `θ³ = −784`

`X³ + 784` takes the value `785 ≡ 0 (mod 5)` at `1`, and its derivative `3` is a 5-adic unit, so
Hensel's lemma gives `z ∈ ℤ₅` with `z³ = −784` (`cubeRoot5`), and `θ ↦ z` embeds `L` in `ℚ₅`. If
`−7 − θ = s²`, the image `w` of `s` satisfies `w² = −7 − z ∈ ℤ₅`, so `w` is integral over `ℤ₅` and
lies in `ℤ₅`. Reducing modulo 5 gives `ŵ² = −7 − ẑ` with `ẑ³ = −784` in `𝔽₅`. There `ẑ = 1`
(`residue_root`) and `−7 − 1 = 2` is not a square (`two_not_square`), so there is no solution
(`residue_obstruction`).

Consequences: `dval_G_not_sq`, and `G_not_double` (`G ∉ 2E(ℚ)`, from `dval_hom`). The two classes
`1` and `dval G` of the image bound in `ExclusiveDiagonalWeakTwoTranslation.weak2_of_image` are
therefore distinct. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare

open Polynomial ExclusiveDiagonalMW ExclusiveDiagonalWeakTwoTranslation

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A 5-adic cube root of `−784` (Hensel at the simple root `1` of `X³ + 784` modulo 5). -/
theorem cubeRoot5 : ∃ z : ℤ_[5], z ^ 3 = -784 := by
  let f : ℤ[X] := X ^ 3 + C 784
  have v : aeval (1 : ℤ_[5]) f = 785 := by
    simp only [f, map_add, map_pow, aeval_X, aeval_C]; norm_num
  have d : aeval (1 : ℤ_[5]) (derivative f) = 3 := by
    simp only [f, derivative_X_pow, derivative_C, map_add, map_mul, map_pow, aeval_X, aeval_C]
    norm_num
  have d' : ‖(3 : ℤ_[5])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 3)
  have cond : ‖aeval (1 : ℤ_[5]) f‖ < ‖aeval (1 : ℤ_[5]) (derivative f)‖ ^ 2 := by
    rw [v, d, d', one_pow]
    exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide : 5 ∣ 785)
  obtain ⟨z, h, _⟩ := hensels_lemma cond
  have hz : z ^ 3 + 784 = 0 := by
    simpa only [f, map_add, map_pow, aeval_X, aeval_C, map_ofNat] using h
  exact ⟨z, eq_neg_of_add_eq_zero_left hz⟩

/-- In `𝔽₅`, the only cube root of `−784` is `1`. -/
theorem residue_root : ∀ b : ZMod 5, b ^ 3 = -784 ↔ b = 1 := by
  decide +kernel

/-- `2` is not a square in `𝔽₅`. -/
theorem two_not_square : ∀ a : ZMod 5, a ^ 2 ≠ 2 := by
  decide +kernel

/-- Modulo 5: `b³ = −784` forces `b = 1`, and then `−7 − b = 2` is not a square. -/
theorem residue_obstruction : ∀ a b : ZMod 5, b ^ 3 = -784 → a ^ 2 ≠ -7 - b := by
  intro a b hb
  rw [(residue_root b).mp hb, show (-7 - 1 : ZMod 5) = 2 by decide]
  exact two_not_square a

/-- **`dval G = −7 − θ` is not a square in `L`.** -/
theorem dval_G_not_sq : ¬ ∃ s : L, dval G = s ^ 2 := by
  rintro ⟨s, hs⟩
  obtain ⟨z, hz⟩ := cubeRoot5
  let zq : ℚ_[5] := algebraMap ℤ_[5] ℚ_[5] z
  have hzq : zq ^ 3 = -784 := by
    simp only [zq, ← map_pow, hz, map_neg, map_ofNat]
  let σ : L →+* ℚ_[5] := AdjoinRoot.lift (algebraMap ℚ ℚ_[5]) zq (by
    change aeval zq fθ = 0
    rw [fθ, map_add, map_pow, aeval_X, aeval_C, hzq, map_ofNat, neg_add_cancel])
  have hθσ : σ θ = zq := AdjoinRoot.lift_root _
  have hισ : σ (ι (-7)) = -7 := by
    rw [show σ (ι (-7)) = algebraMap ℚ ℚ_[5] (-7) from AdjoinRoot.lift_of _, map_neg, map_ofNat]
  have e := congrArg σ hs
  rw [show dval G = ι (-7) - θ from rfl, map_sub, map_pow, hισ, hθσ] at e
  -- `e : −7 − z = σ(s)²` in `ℚ₅`, so `σ s` is integral over `ℤ₅`.
  have integral : IsIntegral ℤ_[5] (σ s) := ⟨X ^ 2 - C (-7 - z),
    monic_X_pow_sub_C _ (by decide), by
      change aeval (σ s) (X ^ 2 - C (-7 - z)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, map_sub, map_neg, map_ofNat, ← e, sub_self]⟩
  obtain ⟨y, hy⟩ :=
    (isIntegrallyClosed_iff ℚ_[5]).mp (inferInstance : IsIntegrallyClosed ℤ_[5]) integral
  have ey : y ^ 2 = -7 - z := by
    apply IsFractionRing.injective ℤ_[5] ℚ_[5]
    rw [map_pow, hy, ← e, map_sub, map_neg, map_ofNat]
  apply residue_obstruction (PadicInt.toZMod y) (PadicInt.toZMod z)
  · simpa only [map_pow, map_neg, map_ofNat] using congrArg PadicInt.toZMod hz
  · simpa only [map_pow, map_sub, map_neg, map_ofNat] using congrArg PadicInt.toZMod ey

/-- **`G ∉ 2E(ℚ)`**: `dval (2R)` is a square for every `R` (`dval_hom R R`). -/
theorem G_not_double : ¬ ∃ R : E.Point, G = (2 : ℕ) • R := by
  rintro ⟨R, hR⟩
  obtain ⟨s, hs⟩ := dval_hom R R
  apply dval_G_not_sq
  refine ⟨s / dval R, ?_⟩
  rw [hR, two_nsmul, div_pow, eq_div_iff (pow_ne_zero 2 (dval_ne R)), ← hs]
  ring

end OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.cubeRoot5
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.residue_root
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.two_not_square
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.residue_obstruction
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.dval_G_not_sq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTwoIdealNonsquare.G_not_double
