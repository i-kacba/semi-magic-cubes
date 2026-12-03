import WholeSquareCanonicalFibres
import WholeSquareIdentityHesse
import WholeSquareShiftFinitenessBridge

/-! A rectangle fibre maps to a smooth monic sextic by completing the square
in the cube of the second axis. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreSexticLift

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize_mem)
open WholeSquareCanonicalFibres (fibre FibreFinite ratio finite_two_ratios)
open WholeSquareIdentityHesse (oddKey TransversalFinite)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness points no_multiple_root)

private def rectanglePoint (r : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let q := p.1 / p.2
  (q, 2*r^3*q^3*p.2^3-(q^3+1))

private theorem rectangle_point {r : ℚ} {p : ℚ × ℚ} (hf : p ∈ fibre r) (hv : p.2 ≠ 0) :
    rectanglePoint r p ∈ points (2-4*r^3) 1 := by
  let q := p.1 / p.2
  have hq : q*p.2 = p.1 := div_mul_cancel₀ _ hv
  change p.2^3*((r*p.1)^3-1)=p.1^3-1 at hf
  rw [← hq] at hf
  change (2*r^3*q^3*p.2^3-(q^3+1))^2 = q^6+(2-4*r^3)*q^3+1
  linear_combination 4*r^3*q^3*hf

private theorem rectangle_point_inj {r : ℚ} (hr : r ≠ 0) :
    Set.InjOn (rectanglePoint r) {p : ℚ × ℚ | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
  intro a ha b hb e
  have hq : a.1/a.2 = b.1/b.2 := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  change 2*r^3*(a.1/a.2)^3*a.2^3-((a.1/a.2)^3+1) =
    2*r^3*(b.1/b.2)^3*b.2^3-((b.1/b.2)^3+1) at hy
  rw [← hq] at hy
  have nc : 2*r^3*(a.1/a.2)^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hr))
      (pow_ne_zero 3 (div_ne_zero ha.1 ha.2))
  have hv : a.2 = b.2 := by
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
    apply mul_left_cancel₀ nc
    exact (sub_left_inj.mp hy)
  refine Prod.ext ?_ hv
  calc a.1 = (a.1/a.2)*a.2 := (div_mul_cancel₀ _ ha.2).symm
       _ = (b.1/b.2)*b.2 := by rw [hq, hv]
       _ = b.1 := div_mul_cancel₀ _ hb.2

/-- Smooth sextic finiteness suffices on every rectangle fibre with
(0<r<1). The two zero-axis points are included separately. -/
theorem rectangle_finite (F : SmoothSexticFiniteness) : FibreFinite := by
  intro r rp r1
  let k := r^3
  have kp : 0 < k := pow_pos rp 3
  have k1 : k < 1 := by
    simpa [k] using (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) r1
  have hD : (2-4*k)^2 ≠ 4*(1:ℚ) := by
    intro e
    have pos := mul_pos (mul_pos (by norm_num : (0:ℚ)<16) kp) (sub_pos.mpr k1)
    nlinarith only [e, pos]
  have hp := F (2-4*k) 1
    (no_multiple_root (by norm_num) (by exact_mod_cast hD))
  let s := {p ∈ fibre r | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hs : s.Finite := by
    apply Set.Finite.of_injOn (f := rectanglePoint r) (ht := hp)
    · intro p h
      exact rectangle_point h.1 h.2.2
    · exact (rectangle_point_inj rp.ne').mono (fun _ h => h.2)
  apply ((hs.insert (0,1)).insert (1,0)).subset
  intro p hf
  have cubeInj := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  by_cases hu : p.1 = 0
  · have hv : p.2 = 1 := by
      apply cubeInj
      change p.2^3*((r*p.1)^3-1)=p.1^3-1 at hf
      norm_num [hu] at hf ⊢
      linarith only [hf]
    exact Set.mem_insert_of_mem _ (Or.inl (Prod.ext hu hv))
  by_cases hv : p.2 = 0
  · have hu₁ : p.1 = 1 := by
      apply cubeInj
      change p.2^3*((r*p.1)^3-1)=p.1^3-1 at hf
      norm_num [hv] at hf ⊢
      linarith only [hf]
    exact Or.inl (Prod.ext hu₁ hv)
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hf, hu, hv⟩)

/-- The odd transversals through the opposite diagonal cells determine
the two rectangle ratios used in primitive reconstruction. -/
private theorem ratios_from_oddKey {g : Grid ℤ} (hg : g ∈ candidates) :
    ratio g 1 = 1/(oddKey g).2.1 ∧ ratio g 2 = 1/(oddKey g).2.2 := by
  let q := WholeSquareProjectiveUniform.normalize g
  have nz (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have nzq (i j : Fin 3) : q i j ≠ 0 := ((normalize_mem hg).1.2.1 i j).ne'
  have norm_ratio (j : Fin 3) : ratio g j = q 0 0*q j j/(q 0 j*q j 0) := by
    unfold ratio q WholeSquareProjectiveUniform.normalize
    field_simp [nz]
  constructor
  · rw [norm_ratio]
    change q 0 0*q 1 1/(q 0 1*q 1 0) =
      1 / (q 0 1*q 1 0*q 2 2/(q 0 0*q 1 1*q 2 2))
    field_simp [nzq]
  · rw [norm_ratio]
    change q 0 0*q 2 2/(q 0 2*q 2 0) =
      1 / (q 0 2*q 1 1*q 2 0/(q 0 0*q 1 1*q 2 2))
    field_simp [nzq]

/-- The two anchored ratios give finite fibres on primitive integer grids,
including profiles with repeated scores. -/
theorem transversal_finiteness (F : SmoothSexticFiniteness) : TransversalFinite := by
  intro x t
  let menu : Set ℚ := {1/t.2.1, 1/t.2.2}
  have hm : menu.Finite := (Set.finite_singleton _).insert _
  apply (finite_two_ratios (rectangle_finite F) hm).subset
  rintro g ⟨hg, _, ht⟩
  obtain ⟨h₁, h₂⟩ := ratios_from_oddKey hg
  rw [ht] at h₁ h₂
  exact ⟨hg, by simp [menu, h₁], by simp [menu, h₂]⟩

#print axioms rectangle_point
#print axioms rectangle_point_inj
#print axioms rectangle_finite
#print axioms ratios_from_oddKey
#print axioms transversal_finiteness
end OMA.SemiMagicCubes.WholeSquareScoreSexticLift
