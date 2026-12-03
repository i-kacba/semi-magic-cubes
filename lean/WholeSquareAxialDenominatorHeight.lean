import WholeSquareAxialRelationGrid
import WholeSquareIntegralTwistNinth

/-! Cancellation of the full Fermat-coordinate denominator in the height
comparison, on each of the eighteen actual marks. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialDenominatorHeight

open WholeSquareAxialHeightBridge WholeSquareAxialRelationGrid
open WholeSquareAxialSecantHeight (height)
open ThreeRationalTranslates (CubeFree)
open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis axisGap jointDen)
open WholeSquareIntegralTwist (Models)
open scoped BigOperators

def gamma (m : ℕ) (x y : ℤ) : ℕ := Nat.lcm ((x:ℚ)/m).den ((y:ℚ)/m).den

theorem pair_height_exact {D : ℚ} (dn : D ≠ 0) {P : Point D} {x y : ℤ}
    (xp : 0 < x) (xy : x < y) (mark : Rep P x y) :
    H P * (Int.gcd x y : ℝ) = y := by
  obtain ⟨k,_,hx,hy⟩ := integral_rep dn mark
  have co := Int.isCoprime_iff_nat_coprime.mp (primitive_coprime P)
  have content : Int.gcd x y = k.natAbs := by
    change x.natAbs.gcd y.natAbs = _
    rw [hx,hy,Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left,co.gcd_eq_one,mul_one]
  have xr : (x:ℝ) = (k:ℝ)*(primitive P).1 := by exact_mod_cast hx
  have yr : (y:ℝ) = (k:ℝ)*(primitive P).2 := by exact_mod_cast hy
  have X : (0:ℝ) < x := by exact_mod_cast xp
  have Y : (x:ℝ) < y := by exact_mod_cast xy
  calc
    H P * (Int.gcd x y : ℝ) = |(k:ℝ)| * H P := by
      rw [content,Nat.cast_natAbs,mul_comm]
      norm_cast
    _ = max |(x:ℝ)| |(y:ℝ)| := by
      unfold H height
      rw [mul_max_of_nonneg _ _ (abs_nonneg _), ←abs_mul, ←abs_mul, ←xr, ←yr]
    _ = y := by rw [abs_of_pos X,abs_of_pos (X.trans Y),max_eq_right Y.le]

/-- On a cube-free model the two Fermat coordinates have identical reduced
positive denominators, and exactly the pair content is removed. -/
theorem gamma_exact {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) :
    ((x:ℚ)/m).den = gamma m x y ∧ ((y:ℚ)/m).den = gamma m x y ∧
      Int.gcd x y * gamma m x y = m := by
  have yp := xp.trans xy
  have xc : (x.natAbs:ℤ) = x := Int.natAbs_of_nonneg xp.le
  have yc : (y.natAbs:ℤ) = y := Int.natAbs_of_nonneg yp.le
  have g : ((y.natAbs:ℤ)^3-(x.natAbs:ℤ)^3).natAbs=d*m^3 := by
    rw [xc,yc,gap,Int.natAbs_mul,Int.natAbs_pow]
    simp
  have g' : ((x.natAbs:ℤ)^3-(y.natAbs:ℤ)^3).natAbs=d*m^3 := by
    rw [← Int.natAbs_neg,neg_sub]
    exact g
  have h₁ := WholeSquareIntegralTwistNinth.pair_content mp dp df g
  have h₂ := WholeSquareIntegralTwistNinth.pair_content mp dp df g'
  rw [Nat.gcd_comm y.natAbs x.natAbs] at h₂
  have formula (z : ℤ) : ((z:ℚ)/m).den=m/(m.gcd z.natAbs) := by
    rw [←Int.cast_natCast m,←Rat.divInt_eq_div,Rat.den_divInt]
    simp [mp.ne',Int.gcd]
  have xg : ((x:ℚ)/m).den=m/Int.gcd x y := by rw [formula,h₁]; rfl
  have yg : ((y:ℚ)/m).den=m/Int.gcd x y := by rw [formula,h₂]; rfl
  have gam : gamma m x y=m/Int.gcd x y := by simp [gamma,xg,yg]
  refine ⟨xg.trans gam.symm,yg.trans gam.symm,?_⟩
  rw [gam,mul_comm]
  apply Nat.div_mul_cancel
  rw [show Int.gcd x y = x.natAbs.gcd y.natAbs from rfl,←h₁]
  exact Nat.gcd_dvd_left _ _

theorem gamma_pos (m : ℕ) (x y : ℤ) : 0 < gamma m x y :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero ((x:ℚ)/m).den_ne_zero ((y:ℚ)/m).den_ne_zero)


/-- The measured strip denominator is the lcm of its three exact point
denominators, even when their prime powers occur on different marks. -/
theorem jointDen_eq_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) :
    jointDen g s (M.m s) = (Finset.univ : Finset (Fin 3)).lcm
      (fun j => gamma (M.m s) (start g s j) (finish g s j)) := by
  have W (j : Fin 3) := gamma_exact (M.dp s) (M.mp s) (M.free s)
    (ordered_endpoints hg s j).1 (ordered_endpoints hg s j).2
    ((physical_gap hg s j).trans (M.gap s))
  unfold jointDen
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    rintro ⟨i,j⟩ h
    have on := (Finset.mem_filter.mp h).2
    cases s with
    | inl r =>
      change i = (indexPair r).1 ∨ i = (indexPair r).2 at on
      have div := Finset.dvd_lcm (s:=(Finset.univ : Finset (Fin 3)))
        (f:=fun t => gamma (M.m (.inl r)) (start g (.inl r) t) (finish g (.inl r) t)) (Finset.mem_univ j)
      rcases on with e|e
      · rw [e]
        change ((start g (.inl r) j:ℚ)/M.m (.inl r)).den ∣ _
        rw [(W j).1]
        exact div
      · rw [e]
        change ((finish g (.inl r) j:ℚ)/M.m (.inl r)).den ∣ _
        rw [(W j).2.1]
        exact div
    | inr r =>
      change j = (indexPair r).1 ∨ j = (indexPair r).2 at on
      have div := Finset.dvd_lcm (s:=(Finset.univ : Finset (Fin 3)))
        (f:=fun t => gamma (M.m (.inr r)) (start g (.inr r) t) (finish g (.inr r) t)) (Finset.mem_univ i)
      rcases on with e|e
      · rw [e]
        change ((start g (.inr r) i:ℚ)/M.m (.inr r)).den ∣ _
        rw [(W i).1]
        exact div
      · rw [e]
        change ((finish g (.inr r) i:ℚ)/M.m (.inr r)).den ∣ _
        rw [(W i).2.1]
        exact div
  · apply Finset.lcm_dvd
    intro j _
    rw [← (W j).1]
    cases s with
    | inl r => exact Finset.dvd_lcm (Finset.mem_filter.mpr
        ⟨Finset.mem_univ ((indexPair r).1,j),Or.inl rfl⟩)
    | inr r => exact Finset.dvd_lcm (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (j,(indexPair r).1),Or.inl rfl⟩)

/-- Retaining the entire denominator leaves a fixed Archimedean expression.
The comparison is unconditional for the actual rational doubling height. -/
theorem mark_cancellation {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) :
    let P := scaledMark dp mp gap
    let arch := Real.log (y:ℝ) - Real.log ((y^3-x^3:ℤ):ℝ)/3
    let residual := ratioCanonical (by positivity) P - Real.log (gamma m x y) - Real.log (d:ℝ)/3
    arch - Real.log 6/3 ≤ residual ∧ residual ≤ arch + Real.log 3/3 := by
  let P := scaledMark dp mp gap
  let k := Int.gcd x y
  let w := gamma m x y
  have dn : (d:ℚ) ≠ 0 := by positivity
  have height_eq := pair_height_exact dn xp xy (scaled_mark_rep dp mp gap)
  change H P*(k:ℝ)=y at height_eq
  have kw : k*w=m := (gamma_exact dp mp df xp xy gap).2.2
  have kp : (0:ℝ) < k := by
    have kn : k ≠ 0 := by intro h; rw [h,zero_mul] at kw; exact mp.ne' kw.symm
    exact_mod_cast Nat.pos_of_ne_zero kn
  have wp : (0:ℝ) < w := by exact_mod_cast gamma_pos m x y
  have Hp := zero_lt_one.trans_le (H_ge_one P)
  have lk := congrArg Real.log height_eq
  rw [Real.log_mul Hp.ne' kp.ne'] at lk
  have lkw : Real.log (k:ℝ)+Real.log (w:ℝ)=Real.log (m:ℝ) := by
    rw [←Real.log_mul kp.ne' wp.ne']
    congr 1
    exact_mod_cast kw
  have lg : Real.log ((y^3-x^3:ℤ):ℝ) = Real.log (d:ℝ)+3*Real.log (m:ℝ) := by
    rw [gap]; push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  obtain ⟨lo,hi⟩ := ratioCanonical_comparison dn P
  change Real.log (H P)-Real.log 6/3 ≤ ratioCanonical dn P at lo
  change ratioCanonical dn P ≤ Real.log (H P)+Real.log 3/3 at hi
  change _ ≤ ratioCanonical dn P - Real.log (w:ℝ) - _ ∧ _
  constructor <;> linarith only [lo,hi,lk,lkw,lg]

noncomputable def arch {g : Grid ℤ} (s : Axis) (j : Fin 3) : ℝ :=
  Real.log (finish g s j) - Real.log (axisGap g s)/3

noncomputable def residual {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) (j : Fin 3) : ℝ :=
  ratioCanonical (by have := M.dp s; positivity) (stripMark hg M s j) -
    Real.log (gamma (M.m s) (start g s j) (finish g s j)) - Real.log (M.d s)/3

theorem physical_cancellation {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) (j : Fin 3) :
    arch (g:=g) s j - Real.log 6/3 ≤ residual hg M s j ∧
      residual hg M s j ≤ arch (g:=g) s j + Real.log 3/3 := by
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
  have eq := physical_gap hg s j
  have hh := mark_cancellation (M.dp s) (M.mp s) (M.free s) xp xy (eq.trans (M.gap s))
  dsimp only at hh
  have logs := congrArg (fun z : ℤ => Real.log (z:ℝ)) eq
  change Real.log ((finish g s j ^ 3 - start g s j ^ 3 : ℤ):ℝ) = Real.log (axisGap g s) at logs
  rw [logs] at hh
  exact hh

/-- Summing over both axes preserves the cancellation. These are all eighteen
marks, with the same nine roots used on both axes. -/
theorem total_cancellation {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) :
    (∑ e : Axis × Fin 3, arch (g:=g) e.1 e.2) - 6*Real.log 6 ≤
      (∑ e : Axis × Fin 3, residual hg M e.1 e.2) ∧
    (∑ e : Axis × Fin 3, residual hg M e.1 e.2) ≤
      (∑ e : Axis × Fin 3, arch (g:=g) e.1 e.2) + 6*Real.log 3 := by
  have lo := Finset.sum_le_sum (fun (e : Axis × Fin 3) (_ : e ∈ Finset.univ) =>
    (physical_cancellation hg M e.1 e.2).1)
  have hi := Finset.sum_le_sum (fun (e : Axis × Fin 3) (_ : e ∈ Finset.univ) =>
    (physical_cancellation hg M e.1 e.2).2)
  rw [Finset.sum_sub_distrib] at lo
  rw [Finset.sum_add_distrib] at hi
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,nsmul_eq_mul] at lo hi
  norm_num at lo hi
  exact ⟨by linarith only [lo],by linarith only [hi]⟩


/-- Each physical endpoint enters with its exact multiplicity from the two
axes. Each axial gap enters three times, canceling the factor one third. -/
theorem sum_arch_exact (g : Grid ℤ) :
    (∑ e : Axis × Fin 3, arch (g:=g) e.1 e.2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ((i.val:ℝ)+(j.val:ℝ))*Real.log (g i j)) -
      ∑ s : Axis, Real.log (axisGap g s) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type,Fin.sum_univ_three,arch,finish,indexPair]
  ring

#print axioms pair_height_exact
#print axioms gamma_exact
#print axioms gamma_pos
#print axioms jointDen_eq_lcm
#print axioms mark_cancellation
#print axioms physical_cancellation
#print axioms total_cancellation
#print axioms sum_arch_exact

end OMA.SemiMagicCubes.WholeSquareAxialDenominatorHeight
