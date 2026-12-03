import WholeSquareSplitPhaseLocal
import WholeSquareInertNonunitControl

/-! A split obstruction to extending the inert allocation to the whole cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareJointCofactorStepControl

open ResearchClaims WholeSquareMixedMinor WholeSquareSplitPhase
open WholeSquareInertNonunitControl (gapProduct)
open scoped BigOperators

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local notation "R" => ℤ_[31]
local notation "red" => PadicInt.toZMod

noncomputable section

def steps (g : Grid R) : R :=
  (∏ r : Fin 3, ∏ j : Fin 3, (g (indexPair r).2 j - g (indexPair r).1 j)) *
    (∏ r : Fin 3, ∏ i : Fin 3, (g i (indexPair r).2 - g i (indexPair r).1))

def vGap (g : Grid R) (r : Fin 3) : R :=
  g (indexPair r).2 0 ^ 3 - g (indexPair r).1 0 ^ 3

def hGap (g : Grid R) (r : Fin 3) : R :=
  g 0 (indexPair r).2 ^ 3 - g 0 (indexPair r).1 ^ 3

private theorem unit_of_red {x : R} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  exact h (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])

private theorem valuation_int (a : ℤ) : (a : R).valuation = padicValInt 31 a := by
  simp only [PadicInt.valuation,PadicInt.coe_intCast,Padic.valuation_intCast,Int.toNat_natCast]

private theorem other_pairs : ∀ r j : Fin 3, r ≠ 0 →
    (localValues31 0 (indexPair r).2 j : ZMod 31) ≠ localValues31 0 (indexPair r).1 j := by
  decide +kernel

private theorem perpendicular_pairs : ∀ r i : Fin 3,
    (localValues31 0 i (indexPair r).2 : ZMod 31) ≠ localValues31 0 i (indexPair r).1 := by
  decide +kernel

/-- At one split row collision with zero ordinary agreements, the full gap
depth survives the two determinants and the product of all root steps is a
unit. At depth one all six cubical normalization scales are units as well. -/
theorem split_step_denominator_obstruction {s : ℕ} (hs : 0 < s) :
    ∃ g : Grid R, (∀ i j, g i j^3 = (localValues31 ((31 : ℤ)^s) i j : R)) ∧
      (∀ i j, IsUnit (g i j)) ∧ IsUnit (steps g) ∧
      (gapProduct (Matrix.of fun i j => g i j^3)).valuation = s ∧
      IsUnit (minor g) ∧ IsUnit (Matrix.of g).det ∧
      (s=1 → ∀ r : Fin 3, (vGap g r).valuation / 3=0 ∧ (hGap g r).valuation / 3=0) := by
  obtain ⟨g,cube,units,ratios,det,minorUnit⟩ := local_phase_model31 hs false
  let B := localValues31 ((31 : ℤ)^s)
  have mod : (((31:ℤ)^s : ℤ) : ZMod 31) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr (dvd_pow (dvd_refl 31) hs.ne')
  have same (i j : Fin 3) : (B i j : ZMod 31) = localValues31 0 i j := by
    fin_cases i <;> simp [B,localValues31,mod]
  have redcube (i j : Fin 3) : red (g i j)^3 = localValues31 0 i j := by
    rw [← map_pow,cube,map_intCast,same]
  have active (j : Fin 3) : red (g 1 j) ≠ red (g 0 j) := by
    intro e
    have h := congrFun ratios j
    rw [e,div_self (units 0 j)] at h
    fin_cases j
    · exact (by decide : (1:ZMod 31) ≠ 5) h
    · exact (by decide : (1:ZMod 31) ≠ 5) h
    · exact (by decide : (1:ZMod 31) ≠ 25) h
  have vstep (r j : Fin 3) : red (g (indexPair r).2 j) ≠ red (g (indexPair r).1 j) := by
    by_cases h : r=0
    · subst r
      exact active j
    intro e
    apply other_pairs r j h
    rw [← redcube, ← redcube, e]
  have hstep (r i : Fin 3) : red (g i (indexPair r).2) ≠ red (g i (indexPair r).1) := by
    intro e
    apply perpendicular_pairs r i
    rw [← redcube, ← redcube, e]
  have stepUnit : IsUnit (steps g) := by
    apply unit_of_red
    simp only [steps,map_mul,map_prod,map_sub]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (vstep r j))
      (Finset.prod_ne_zero_iff.mpr fun r _ =>
        Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hstep r i))
  have gap_cast : gapProduct (Matrix.of fun i j => g i j^3) = (SixGapSharpness.gapProduct B : R) := by
    simp [gapProduct,SixGapSharpness.gapProduct,SixGapSharpness.indexPair,
      Fin.prod_univ_three,cube,Int.cast_mul,Int.cast_sub,B]
  have val := (local_gap_data31 hs).2.2.2
  have vd : (gapProduct (Matrix.of fun i j => g i j^3)).valuation = s := by
    rw [gap_cast,valuation_int]
    exact val
  have mv : IsUnit (minor g) := unit_of_red (by rw [minorUnit]; decide)
  have dv : IsUnit (Matrix.of g).det := unit_of_red (by rw [det]; decide)
  refine ⟨g,cube,fun i j => unit_of_red (units i j),stepUnit,vd,mv,dv,?_⟩
  intro h r
  have vg : vGap g r = ((B (indexPair r).2 0 - B (indexPair r).1 0 : ℤ) : R) := by
    rw [vGap,cube,cube,Int.cast_sub]
  have hg : hGap g r = ((B 0 (indexPair r).2 - B 0 (indexPair r).1 : ℤ) : R) := by
    rw [hGap,cube,cube,Int.cast_sub]
  rw [vg,hg,valuation_int,valuation_int]
  dsimp [B]
  rw [h]
  fin_cases r <;> decide +kernel

#print axioms split_step_denominator_obstruction

end

end OMA.SemiMagicCubes.WholeSquareJointCofactorStepControl
