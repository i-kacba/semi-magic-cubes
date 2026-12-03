import WholeSquareSplitPhase
import RowPrimePatternControl
import WholeSquareBlackboard

/-! Local split phase losses at arbitrary depth with one colliding pair. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitPhase

open ResearchClaims WholeSquareMixedMinor
open scoped BigOperators

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def localValues31 (q : ℤ) : Grid ℤ :=
  fun i j => (![0,q,2*q+1] : Fin 3 → ℤ) i + (1+14*(j.val : ℤ))

def localGaps31 (q : ℤ) : Fin 6 → ℤ :=
  ![localValues31 q 1 0-localValues31 q 0 0,
    localValues31 q 2 0-localValues31 q 0 0,
    localValues31 q 2 0-localValues31 q 1 0,
    localValues31 q 0 1-localValues31 q 0 0,
    localValues31 q 0 2-localValues31 q 0 0,
    localValues31 q 0 2-localValues31 q 0 1]

theorem local_gap_data31 {s : ℕ} (hs : 0 < s) :
    let q : ℤ := 31^s
    SixGapSharpness.IsAdditive (localValues31 q) ∧
      localGaps31 q = ![q,2*q+1,q+1,14,28,14] ∧
      IsLeast (Set.range (localGaps31 q)) 14 ∧
      padicValInt 31 (SixGapSharpness.gapProduct (localValues31 q)) = s := by
  let q : ℤ := 31^s
  have q31 : 31 ≤ q := by
    calc
      (31 : ℤ) = 31^1 := (pow_one _).symm
      _ ≤ q := pow_le_pow_right₀ (by decide) (by omega)
  have gaps : localGaps31 q = ![q,2*q+1,q+1,14,28,14] := by
    funext k
    fin_cases k <;> norm_num [localGaps31,localValues31,Matrix.cons_val_two]
    all_goals ring
  have qmod : (q : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    (dvd_pow (dvd_refl 31) hs.ne')
  have prod : SixGapSharpness.gapProduct (localValues31 q) = q*(5488*(2*q+1)*(q+1)) := by
    norm_num [SixGapSharpness.gapProduct,SixGapSharpness.indexPair,Fin.prod_univ_three,
      localValues31,Matrix.cons_val_two]
    ring
  have unit : ¬ (31 : ℤ) ∣ 5488*(2*q+1)*(q+1) := by
    intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
    push_cast at e
    rw [qmod] at e
    exact (by decide : (5488*(2*0+1)*(0+1) : ZMod 31) ≠ 0) e
  refine ⟨fun i j => by unfold localValues31; ring, gaps, ?_, ?_⟩
  · rw [gaps]
    refine ⟨⟨3,rfl⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp <;> omega
  · have nz : 5488*(2*q+1)*(q+1) ≠ 0 := fun h => unit (h ▸ dvd_zero _)
    rw [prod, padicValInt.mul (by omega : q ≠ 0) nz, padicValInt.eq_zero_of_not_dvd unit,add_zero]
    change padicValInt 31 ((31 : ℤ)^s) = s
    have v : padicValInt 31 (31 : ℤ) = 1 := padicValInt_self (p := 31)
    rw [WholeSquareBlackboard.padicValInt_pow (by decide : (31 : ℤ) ≠ 0),v,mul_one]

def phaseSeed31 (distinct : Bool) : Grid ℤ :=
  ![![1,17,11],![if distinct then 1 else 5,23,27],![4,8,6]]

/-- Both phase patterns carry the full colliding gap to arbitrary 31-adic depth.
The branch ratios are `(5,5,25)` or `(1,5,25)`, with both determinants units. -/
theorem local_phase_model31 {s : ℕ} (hs : 0 < s) (distinct : Bool) :
    ∃ g : Grid ℤ_[31],
      (∀ i j, g i j^3 = (localValues31 ((31 : ℤ)^s) i j : ℤ_[31])) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      (fun j => PadicInt.toZMod (g 1 j) / PadicInt.toZMod (g 0 j)) =
        (![if distinct then 1 else 5,5,25] : Fin 3 → ZMod 31) ∧
      PadicInt.toZMod ((Matrix.of g).det) = (if distinct then 19 else 25) ∧
      PadicInt.toZMod (minor g) = (if distinct then 20 else 4) := by
  let q : ℤ := 31^s
  let A := phaseSeed31 distinct
  have z : (q : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr
    (dvd_pow (dvd_refl 31) hs.ne')
  have same (i j : Fin 3) : (localValues31 q i j : ZMod 31) = (localValues31 0 i j : ZMod 31) := by
    fin_cases i <;> simp [localValues31,z]
  have nz : ∀ i j, (A i j : ZMod 31) ≠ 0 := by
    cases distinct <;> decide +kernel
  have cube : ∀ i j, (A i j : ZMod 31)^3 = (localValues31 0 i j : ZMod 31) := by
    cases distinct <;> decide +kernel
  have cell (i j : Fin 3) : ∃ t : ℤ_[31], t^3 = (localValues31 q i j : ℤ_[31]) ∧
      PadicInt.toZMod t = (A i j : ZMod 31) := by
    apply RowPrimePatternControl.root_near
    · push_cast
      exact mul_ne_zero (by decide) (pow_ne_zero 2 (nz i j))
    · push_cast
      rw [same,cube,sub_self]
  choose g c r using cell
  refine ⟨g,c,fun i j => by rw [r]; exact nz i j, ?_, ?_, ?_⟩
  · funext j
    rw [r,r]
    have h : ∀ j : Fin 3, (A 1 j : ZMod 31) / (A 0 j : ZMod 31) =
        (![if distinct then 1 else 5,5,25] : Fin 3 → ZMod 31) j := by
      cases distinct <;> decide +kernel
    exact h j
  · have e : (Matrix.of (fun i j => (A i j : ZMod 31))).det = (if distinct then 19 else 25) := by
      cases distinct <;> decide +kernel
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_sub,map_mul,r] using e
  · have e : minor (fun i j => (A i j : ZMod 31)) = (if distinct then 20 else 4) := by
      cases distinct <;> decide +kernel
    simpa only [minor,m,map_add,map_sub,map_mul,r] using e

#print axioms local_gap_data31
#print axioms local_phase_model31

end OMA.SemiMagicCubes.WholeSquareSplitPhase
