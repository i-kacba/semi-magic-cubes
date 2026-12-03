import WholeSquareSplitPhaseLocal

/-! A repeated unit phase can leave the entire single-collision gap power. -/
namespace OMA.SemiMagicCubes.WholeSquareRepeatedPhase

open ResearchClaims WholeSquareSplitPhase WholeSquareMixedMinor

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

private def seed : Grid ℤ := ![![1,17,11],![1,23,24],![4,8,6]]

/-- The same additive integer values used for the other phase patterns support
the ratios `(1,5,5)` over the 31-adic integers at arbitrary depth. -/
theorem repeated_local_model31 {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid ℤ_[31],
      (∀ i j, g i j^3 = (localValues31 ((31 : ℤ)^s) i j : ℤ_[31])) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      (fun j => PadicInt.toZMod (g 1 j) / PadicInt.toZMod (g 0 j)) =
        (![1,5,5] : Fin 3 → ZMod 31) ∧
      PadicInt.toZMod ((Matrix.of g).det) = 25 ∧
      PadicInt.toZMod (minor g) = 15 := by
  let q : ℤ := 31^s
  have z : (q : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    (dvd_pow (dvd_refl 31) hs.ne')
  have same (i j : Fin 3) : (localValues31 q i j : ZMod 31) = (localValues31 0 i j : ZMod 31) := by
    fin_cases i <;> simp [localValues31,z]
  have nz : ∀ i j, (seed i j : ZMod 31) ≠ 0 := by decide +kernel
  have cube : ∀ i j, (seed i j : ZMod 31)^3 = (localValues31 0 i j : ZMod 31) := by
    decide +kernel
  have cell (i j : Fin 3) : ∃ t : ℤ_[31], t^3 = (localValues31 q i j : ℤ_[31]) ∧
      PadicInt.toZMod t = (seed i j : ZMod 31) := by
    apply RowPrimePatternControl.root_near
    · push_cast
      exact mul_ne_zero (by decide) (pow_ne_zero 2 (nz i j))
    · push_cast
      rw [same,cube,sub_self]
  choose g c r using cell
  refine ⟨g,c,fun i j => by rw [r]; exact nz i j, ?_, ?_, ?_⟩
  · funext j
    rw [r,r]
    have h : ∀ j : Fin 3, (seed 1 j : ZMod 31) / (seed 0 j : ZMod 31) =
        (![1,5,5] : Fin 3 → ZMod 31) j := by decide +kernel
    exact h j
  · have e : (Matrix.of (fun i j => (seed i j : ZMod 31))).det = 25 := by decide +kernel
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,r] using e
  · have e : minor (fun i j => (seed i j : ZMod 31)) = 15 := by decide +kernel
    simpa only [minor,m,map_add,map_sub,map_mul,r] using e

#print axioms repeated_local_model31

end OMA.SemiMagicCubes.WholeSquareRepeatedPhase
