import WholeSquareAxialSaturation
import WholeSquareAxialDenominatorHeight

/-! The half-sum height cut on physical strips and on the two outer strips. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSaturationGrid

open WholeSquareAxialHeightBridge WholeSquareAxialRelationBudget
open WholeSquareAxialRelationGrid WholeSquareAxialDenominatorHeight WholeSquareAxialSaturation
open WholeSquareBiaxialDescent (Axis axisGap)
open WholeSquareIntegralTwist (Models)
open ResearchClaims (Grid SortedRootGrid)

variable {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)

noncomputable def markHeight (s : Axis) (j : Fin 3) : ℝ :=
  ratioCanonical (by have := M.dp s; positivity) (stripMark hg M s j)

def span (s : Axis) : AddSubgroup (Point (M.d s)) :=
  markedSpan (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2)

noncomputable def rootCap (s : Axis) (j : Fin 3) : ℝ :=
  Real.log (finish g s j) - Real.log (Int.gcd (start g s j) (finish g s j))

include hg in
theorem physical_floor (s : Axis) (X : Point (M.d s)) (nz : X ≠ 0) :
    lower (M.d s) ≤ ratioCanonical (by have := M.dp s; positivity) X :=
  canonical_ge_lower (physical_class_ge_three hg M s) (by decide : 0 < (1:ℕ))
    (M.free s) (by simp) (by have := M.dp s; positivity) nz

theorem mark_cap_exact (s : Axis) (j : Fin 3) :
    markHeight hg M s j ≤ rootCap (g:=g) s j + Real.log 3/3 := by
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
  have gap := (physical_gap hg s j).trans (M.gap s)
  have h := (physical_cancellation hg M s j).2
  have gamma := (gamma_exact (M.dp s) (M.mp s) (M.free s) xp xy gap).2.2
  have gp := gamma_pos (M.m s) (start g s j) (finish g s j)
  have kp : 0 < Int.gcd (start g s j) (finish g s j) := by
    by_contra! h
    have z : Int.gcd (start g s j) (finish g s j) = 0 := by omega
    rw [z,zero_mul] at gamma
    have := M.mp s
    omega
  have logGamma : Real.log (Int.gcd (start g s j) (finish g s j)) +
      Real.log (WholeSquareAxialDenominatorHeight.gamma (M.m s) (start g s j) (finish g s j)) =
      Real.log (M.m s) := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    exact_mod_cast gamma
  have logGap : Real.log (axisGap g s) = Real.log (M.d s) + 3*Real.log (M.m s) := by
    rw [show (axisGap g s:ℝ) = (M.d s:ℝ)*(M.m s:ℝ)^3 by exact_mod_cast M.gap s,
      Real.log_mul (by have := M.dp s; positivity) (by have := M.mp s; positivity),Real.log_pow]
    norm_num
  change markHeight hg M s j -
    Real.log (WholeSquareAxialDenominatorHeight.gamma (M.m s) (start g s j) (finish g s j)) -
    Real.log (M.d s)/3 ≤ Real.log (finish g s j)-Real.log (axisGap g s)/3+Real.log 3/3 at h
  unfold rootCap
  linarith only [h,logGap,logGamma]

theorem physical_index_one_or_two (s : Axis) (short : upper (axisGap g s) < 2*lower (M.d s)) :
    saturationIndex (span hg M s) = 1 ∨
      ∃ W ∉ span hg M s, (2:ℤ) • W = stripMark hg M s 0 + stripMark hg M s 1 +
        stripMark hg M s 2 ∧ saturationIndex (span hg M s) = 2 := by
  have cap (j : Fin 3) : markHeight hg M s j ≤ upper (axisGap g s) := by
    obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
    have h := ratioCanonical_mark_upper (M.dp s) (M.mp s)
      ((physical_gap hg s j).trans (M.gap s)) xp xy
    have e : ((finish g s j ^ 3 - start g s j ^ 3 : ℤ):ℝ) = axisGap g s :=
      congrArg (Int.cast : ℤ → ℝ) (physical_gap hg s j)
    rw [e] at h
    exact h
  have nz := strip_mark_ne_zero hg M s 0
  have e := lower_pos (M.d s)
  have M0 := e.le.trans ((physical_floor hg M s _ nz).trans (cap 0))
  exact index_one_or_two (by have := M.dp s; positivity) e
    (physical_floor hg M s) M0 short (cap 0) (cap 1) (cap 2)

/-- This cut retains all three pair contents. It applies to a half-sum outside
the marked span even without shortness; the narrow index test produces it. -/
theorem half_core_cut (s : Axis) {W : Point (M.d s)} (w : W ∉ span hg M s)
    (h : (2:ℤ) • W = stripMark hg M s 0 + stripMark hg M s 1 + stripMark hg M s 2) :
    (4/3)*Real.log (M.d s) ≤ (4/3)*Real.log 12 + Real.log 3 +
      rootCap (g:=g) s 0 + rootCap (g:=g) s 1 + rootCap (g:=g) s 2 := by
  have budget := half_height_cost_of_outside
    (D:=(M.d s:ℚ)) (by have := M.dp s; positivity) (physical_floor hg M s) w h
  change 4*lower (M.d s) ≤ markHeight hg M s 0 + markHeight hg M s 1 + markHeight hg M s 2 at budget
  have floor : (Real.log (M.d s)-Real.log 12)/3 ≤ lower (M.d s) := le_max_right _ _
  linarith only [budget,floor,mark_cap_exact hg M s 0,mark_cap_exact hg M s 1,mark_cap_exact hg M s 2]

theorem core_large_of_short (s : Axis)
    (short : upper (axisGap g s) < 2*lower (M.d s)) :
    Real.log 12 + (3/4)*Real.log (axisGap g s) + Real.log 3/2 < Real.log (M.d s) := by
  have c : 2*Real.log (4/3) ≤ Real.log 3 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,←Real.log_pow]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have gap : 0 < axisGap g s := by
    rw [M.gap s]
    have := M.dp s
    have := M.mp s
    positivity
  have loggap := Real.log_nonneg (show (1:ℝ) ≤ axisGap g s by
    exact_mod_cast (show (1:ℤ) ≤ axisGap g s by omega))
  have active : Real.log (4/3)/3 ≤ (Real.log (M.d s)-Real.log 12)/3 := by
    by_contra! bad
    rw [lower,max_eq_left bad.le] at short
    unfold upper at short
    linarith only [c,loggap,short]
  rw [lower,max_eq_right active] at short
  unfold upper at short
  linarith only [short]

/-- In the narrow gap window a nonzero half-coset bounds the product of
physical pair contents in terms of the relative size of the gap. -/
theorem half_root_product (s : Axis) (short : upper (axisGap g s) < 2*lower (M.d s))
    {W : Point (M.d s)} (w : W ∉ span hg M s)
    (h : (2:ℤ) • W = stripMark hg M s 0 + stripMark hg M s 1 + stripMark hg M s 2) :
    Real.log (axisGap g s) < Real.log 3/3 +
      rootCap (g:=g) s 0 + rootCap (g:=g) s 1 + rootCap (g:=g) s 2 := by
  linarith only [core_large_of_short M s short,half_core_cut hg M s w h]

include hg in
theorem root_cap_le_top (s : Axis) (j : Fin 3) :
    rootCap (g:=g) s j ≤ Real.log (g 2 2) := by
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
  have zp (i j : Fin 3) : g i j ≤ g 2 2 :=
    ((hg.2.2.2.1 j).monotone (by omega : i ≤ 2)).trans
      ((hg.2.2.1 2).monotone (by omega : j ≤ 2))
  have le : finish g s j ≤ g 2 2 := by cases s <;> exact zp _ _
  have logy := Real.log_le_log (show (0:ℝ)<finish g s j by exact_mod_cast xp.trans xy)
    (show (finish g s j:ℝ) ≤ g 2 2 by exact_mod_cast le)
  have gp : 0 < Int.gcd (start g s j) (finish g s j) := by
    exact Nat.pos_of_ne_zero (fun h => xp.ne' (Int.gcd_eq_zero_iff.mp h).1)
  have logg := Real.log_nonneg (show (1:ℝ) ≤ Int.gcd (start g s j) (finish g s j) by
    exact_mod_cast (show 1 ≤ Int.gcd (start g s j) (finish g s j) by omega))
  unfold rootCap
  linarith

theorem nonsaturation_log_top (s : Axis)
    (index : saturationIndex (span hg M s) ≠ 1) :
    Real.log (M.d s) ≤ Real.log 12 + (3/4)*Real.log 3 + (9/4)*Real.log (g 2 2) := by
  let U := Real.log (g 2 2) + Real.log 3/3
  have cap (j : Fin 3) : markHeight hg M s j ≤ U := by
    dsimp [U]
    linarith only [mark_cap_exact hg M s j,root_cap_le_top hg s j]
  have e := lower_pos (M.d s)
  have U0 := e.le.trans ((physical_floor hg M s _ (strip_mark_ne_zero hg M s 0)).trans (cap 0))
  have floor : (Real.log (M.d s)-Real.log 12)/3 ≤ lower (M.d s) := le_max_right _ _
  by_contra! h
  have short : 3*U < 4*lower (M.d s) := by
    dsimp [U]
    linarith only [h,floor]
  exact index (index_one_of_very_short (by have := M.dp s; positivity) e (physical_floor hg M s) U0 short
    (cap 0) (cap 1) (cap 2))

theorem both_outer_half_cut
    {V : Point (M.d (.inl 1))} {W : Point (M.d (.inr 1))}
    (v : V ∉ span hg M (.inl 1)) (w : W ∉ span hg M (.inr 1))
    (hv : (2:ℤ) • V = stripMark hg M (.inl 1) 0 + stripMark hg M (.inl 1) 1 +
      stripMark hg M (.inl 1) 2)
    (hw : (2:ℤ) • W = stripMark hg M (.inr 1) 0 + stripMark hg M (.inr 1) 1 +
      stripMark hg M (.inr 1) 2) :
    (4/3)*(Real.log (M.d (.inl 1)) + Real.log (M.d (.inr 1))) ≤
      (8/3)*Real.log 12 + 2*Real.log 3 +
      (rootCap (g:=g) (.inl 1) 0 + rootCap (g:=g) (.inl 1) 1 + rootCap (g:=g) (.inl 1) 2) +
      (rootCap (g:=g) (.inr 1) 0 + rootCap (g:=g) (.inr 1) 1 + rootCap (g:=g) (.inr 1) 2) := by
  linarith only [half_core_cut hg M (.inl 1) v hv,half_core_cut hg M (.inr 1) w hw]

/-- On the gap curve, remove the common square from the product of the
three Kummer abscissae, keeping the original root differences. -/
theorem kummer_difference_product {K : Type*} [Field K] (t s₀ s₁ s₂ : K)
    (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    (3*t^3/s₀-3*t^2)*(3*t^3/s₁-3*t^2)*(3*t^3/s₂-3*t^2) =
      (3*t^3)^2 * (3*(t-s₀)*(t-s₁)*(t-s₂)/(s₀*s₁*s₂)) := by
  field_simp

#print axioms mark_cap_exact
#print axioms physical_index_one_or_two
#print axioms half_core_cut
#print axioms core_large_of_short
#print axioms half_root_product
#print axioms nonsaturation_log_top
#print axioms both_outer_half_cut
#print axioms kummer_difference_product

end OMA.SemiMagicCubes.WholeSquareAxialSaturationGrid
