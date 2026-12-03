import Mathlib
import CubeRectangle

/-! On the positive additive real chamber the full axial norm quotient
can approach one with both outer spans bounded away from zero. -/
namespace OMA.SemiMagicCubes.WholeSquarePhaseProductRealControl

open scoped BigOperators Topology

private def levels : Fin 3 → ℤ := ![0,1,3]

private theorem level_bounds (i : Fin 3) : 0 ≤ levels i ∧ levels i ≤ 3 := by
  fin_cases i <;> decide

private theorem levels_strict : StrictMono levels := by
  exact fun {i j} h => (by decide : ∀ i j : Fin 3, i<j → levels i<levels j) i j h

def values (t : ℝ) (i j : Fin 3) : ℝ :=
  1 + (levels i : ℝ) + (levels j : ℝ) + (j.val : ℝ)*t

noncomputable def roots (t : ℝ) (i j : Fin 3) : ℝ := values t i j ^ (1/3 : ℝ)

private theorem label_bounds (j : Fin 3) : 0 ≤ (j.val:ℝ) ∧ (j.val:ℝ) ≤ 2 :=
  ⟨by positivity,by exact_mod_cast (show j.val ≤ 2 by omega)⟩

private theorem values_pos {t : ℝ} (ht : 0 ≤ t) (i j : Fin 3) : 0 < values t i j := by
  have I : 0 ≤ (levels i : ℝ) := by exact_mod_cast (level_bounds i).1
  have J : 0 ≤ (levels j : ℝ) := by exact_mod_cast (level_bounds j).1
  unfold values
  positivity

theorem cube_root_val {t : ℝ} (ht : 0 ≤ t) (i j : Fin 3) : roots t i j ^ 3 = values t i j := by
  unfold roots
  rw [← Real.rpow_natCast,← Real.rpow_mul (values_pos ht i j).le]
  norm_num

private theorem roots_pos {t : ℝ} (ht : 0≤t) (i j : Fin 3) : 0<roots t i j :=
  Real.rpow_pos_of_pos (values_pos ht i j) _

/-- All nine roots are distinct for small positive t, even though the
limiting grid is symmetric. The outer cube spans are 3 and 3+2t. -/
theorem whole_grid_control {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    (∀ i j, 1 ≤ roots t i j ∧ roots t i j < 2) ∧
    Function.Injective2 (roots t) ∧
    (∀ i, StrictMono (roots t i)) ∧ (∀ j, StrictMono (fun i => roots t i j)) ∧
    (∀ i j, roots t i j^3+roots t 0 0^3=roots t i 0^3+roots t 0 j^3) ∧
    roots t 2 0^3-roots t 0 0^3=3 ∧ roots t 0 2^3-roots t 0 0^3=3+2*t := by
  have C := cube_root_val ht.le
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  refine ⟨?_,?_,?_,?_,?_ ,?_,?_⟩
  · intro i j
    have I : 0 ≤ (levels i : ℝ) ∧ (levels i : ℝ) ≤ 3 := by exact_mod_cast level_bounds i
    have J : 0 ≤ (levels j : ℝ) ∧ (levels j : ℝ) ≤ 3 := by exact_mod_cast level_bounds j
    have lp := mul_nonneg (label_bounds j).1 ht.le
    have up := mul_le_mul_of_nonneg_right (label_bounds j).2 ht.le
    constructor
    · apply mono.le_iff_le.mp
      rw [C,one_pow]
      unfold values
      linarith
    · apply mono.lt_iff_lt.mp
      rw [C]
      unfold values
      nlinarith only [I.2,J.2,up,hu]
  · intro i k j l equ
    have e : values t i j=values t k l := by
      have E := congrArg (fun x : ℝ => x^3) equ
      change roots t i j^3=roots t k l^3 at E
      rwa [C i j,C k l] at E
    let d : ℤ := levels i+levels j-levels k-levels l
    have de : (d:ℝ) = ((l.val:ℝ)-(j.val:ℝ))*t := by
      unfold values at e
      dsimp [d]
      push_cast
      linarith only [e]
    have low : (-2:ℝ) ≤ (l.val:ℝ)-(j.val:ℝ) :=
      by linarith only [(label_bounds l).1,(label_bounds j).2]
    have high : (l.val:ℝ)-(j.val:ℝ) ≤ 2 :=
      by linarith only [(label_bounds l).2,(label_bounds j).1]
    have hlo : (-1:ℝ)<d := by linarith only [de,mul_le_mul_of_nonneg_right low ht.le,hu]
    have hhi : (d:ℝ)<1 := by linarith only [de,mul_le_mul_of_nonneg_right high ht.le,hu]
    have dl : (-1:ℤ)<d := by exact_mod_cast hlo
    have dr : d<(1:ℤ) := by exact_mod_cast hhi
    have d0 : d=0 := by omega
    rw [d0,Int.cast_zero] at de
    have j0 : (l.val:ℝ)-(j.val:ℝ)=0 := (mul_eq_zero.mp de.symm).resolve_right ht.ne'
    have lvj : (l.val:ℝ) = (j.val:ℝ) := sub_eq_zero.mp j0
    have lj : l = j := Fin.ext (by exact_mod_cast lvj)
    subst l
    have eqi : levels i = levels k := by dsimp [d] at d0; omega
    exact ⟨levels_strict.injective eqi,rfl⟩
  · intro i j k jk
    apply mono.lt_iff_lt.mp
    rw [C,C]
    unfold values
    have E : (levels j : ℝ)<levels k := by exact_mod_cast levels_strict jk
    have F : (j.val:ℝ) ≤ k.val := by exact_mod_cast jk.le
    linarith only [E,mul_le_mul_of_nonneg_right F ht.le]
  · intro j i k ik
    apply mono.lt_iff_lt.mp
    rw [C,C]
    unfold values
    have E : (levels i : ℝ)<levels k := by exact_mod_cast levels_strict ik
    linarith only [E]
  · intro i j
    simp only [C,values]
    ring
  · have L0 : levels 0=0 := rfl
    have L2 : levels 2=3 := rfl
    rw [C,C]
    norm_num [values,L0,L2]
  · have L0 : levels 0=0 := rfl
    have L2 : levels 2=3 := rfl
    rw [C,C]
    norm_num [values,L0,L2]
    ring

private noncomputable def realNorm (g : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∏ r : Fin 3, ∏ j : Fin 3,
    let a := g (indexPair r).1 j
    let b := g (indexPair r).2 j
    a^2+a*b+b^2

/-- The quotient appearing in the full two-axis phase-norm comparison. -/
noncomputable def normQuotient (t : ℝ) : ℝ :=
  realNorm (fun i j => roots t j i)/realNorm (roots t)

@[fun_prop]
private theorem root_continuous (i j : Fin 3) : Continuous (fun t => roots t i j) := by
  unfold roots
  exact (show Continuous (fun t => values t i j) by unfold values; fun_prop).rpow_const
    (fun _ => Or.inr (by norm_num))

private theorem norm_pos_zero : 0 < realNorm (roots 0) := by
  apply Finset.prod_pos
  intro r _
  apply Finset.prod_pos
  intro j _
  dsimp only
  have ha := roots_pos le_rfl (indexPair r).1 j
  have hb := roots_pos le_rfl (indexPair r).2 j
  positivity

/-- Near symmetry makes the quotient arbitrarily close to one while the
entire real grid remains ordered, positive and pairwise distinct. -/
theorem quotient_tends_one : Filter.Tendsto normQuotient (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have v : Continuous (fun t => realNorm (roots t)) := by
    simp only [realNorm,Fin.prod_univ_three]
    fun_prop
  have h : Continuous (fun t => realNorm (fun i j => roots t j i)) := by
    simp only [realNorm,Fin.prod_univ_three]
    fun_prop
  have e : (fun i j => roots 0 j i) = roots 0 := by
    funext i j
    unfold roots values
    congr 1
    ring
  have zero : normQuotient 0=1 := by unfold normQuotient; rw [e,div_self norm_pos_zero.ne']
  have cont : ContinuousAt normQuotient 0 := h.continuousAt.div v.continuousAt norm_pos_zero.ne'
  rw [← zero]
  exact cont.continuousWithinAt.tendsto

private noncomputable def axisPhase (z : ℂ) (g : Fin 3 → Fin 3 → ℝ) : ℂ :=
  ∏ r : Fin 3, ∏ j : Fin 3,
    let a : ℂ := (g (indexPair r).1 j : ℂ)
    let b : ℂ := (g (indexPair r).2 j : ℂ)
    (a-z*b)/(a-z^2*b)

/-- The signed comparison of all vertical and horizontal phases. -/
noncomputable def phaseQuotient (z : ℂ) (t : ℝ) : ℂ :=
  axisPhase z (roots t) / axisPhase z (fun i j => roots t j i)

private theorem pair_factors (z : ℂ) (hz : z^2+z+1=0) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a:ℂ)-z*b ≠ 0 ∧ (a:ℂ)-z^2*b ≠ 0 := by
  have z3 : z^3=1 := by linear_combination (z-1)*hz
  have qp : 0<a^2+a*b+b^2 := by positivity
  apply mul_ne_zero_iff.mp
  rw [show ((a:ℂ)-z*b)*((a:ℂ)-z^2*b) = ((a^2+a*b+b^2:ℝ):ℂ) by
    push_cast
    calc
      _ = (a:ℂ)^2-(z+z^2)*a*b+z^3*b^2 := by ring
      _ = _ := by rw [z3,show z+z^2= -1 by linear_combination hz]; ring]
  exact_mod_cast qp.ne'

/-- The angular comparison also tends to one on the same nine distinct
positive-root grids. The two outer cube spans remain nonzero in the limit. -/
theorem phase_quotient_tends_one (z : ℂ) (hz : z^2+z+1=0) :
    Filter.Tendsto (phaseQuotient z) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have cont (f : ℝ → Fin 3 → Fin 3 → ℝ)
      (hf : ∀ i j, ContinuousAt (fun t => f t i j) 0) (hp : ∀ i j, 0<f 0 i j) :
      ContinuousAt (fun t => axisPhase z (f t)) 0 := by
    unfold axisPhase
    apply tendsto_finsetProd
    intro r _
    apply tendsto_finsetProd
    intro j _
    have A := Complex.continuous_ofReal.continuousAt.comp (hf (indexPair r).1 j)
    have B := Complex.continuous_ofReal.continuousAt.comp (hf (indexPair r).2 j)
    exact (A.sub (continuousAt_const.mul B)).div
      (A.sub (continuousAt_const.mul B)) (pair_factors z hz (hp _ _) (hp _ _)).2
  have e : (fun i j => roots 0 j i) = roots 0 := by
    funext i j
    unfold roots values
    congr 1
    ring
  have ne : axisPhase z (roots 0) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    obtain ⟨pn,dn⟩ := pair_factors z hz (roots_pos le_rfl (indexPair r).1 j)
      (roots_pos le_rfl (indexPair r).2 j)
    exact div_ne_zero pn dn
  have ne' : axisPhase z (fun i j => roots 0 j i) ≠ 0 := by rw [e]; exact ne
  have atZero : phaseQuotient z 0=1 := by unfold phaseQuotient; rw [e,div_self ne]
  have c : ContinuousAt (phaseQuotient z) 0 := by
    apply ContinuousAt.div
    · exact cont roots (fun i j => (root_continuous i j).continuousAt) (roots_pos le_rfl)
    · exact cont (fun t i j => roots t j i) (fun i j => (root_continuous j i).continuousAt)
        (fun i j => roots_pos le_rfl j i)
    · exact ne'
  rw [← atZero]
  exact c.continuousWithinAt.tendsto

#print axioms whole_grid_control
#print axioms quotient_tends_one
#print axioms phase_quotient_tends_one

end OMA.SemiMagicCubes.WholeSquarePhaseProductRealControl
