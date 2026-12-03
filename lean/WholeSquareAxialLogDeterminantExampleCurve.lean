import WholeSquareAxialLogDeterminantExample

/-! The half-mass solution as a positive real cube array and its period relations. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantExampleCurve

open Set MeasureTheory
open WholeSquareAxialLogDeterminantTransfer (halfDensity)
open WholeSquareAxialLogDeterminantExample (delta mass exists_transverse_half_mass)
open WholeSquareAxialLogDeterminantPhysical (tail cut tail_change_variable)

noncomputable section

def offset (t : ℝ) : ℝ := 1/t^3 - 1
def offsets (x y : ℝ) : Fin 3 → ℝ := ![0,offset y,offset x]
def start (i : Fin 3) : ℝ := 1+(i.val:ℝ)*delta
def roots (x y : ℝ) (i j : Fin 3) : ℝ :=
  (start i+offsets x y j)^(1/3:ℝ)

private theorem delta_pos : 0 < delta := by norm_num [delta]

private theorem offset_separation {x y : ℝ} (hx : x ∈ Icc (1/4:ℝ) (7/16))
    (hy : y ∈ Ioo x 1) (close : |y-x-1/2| ≤ delta) :
    2*delta < offset y ∧ 2*delta < offset x-offset y := by
  have x0 : 0 < x := by linarith [hx.1]
  have y0 := x0.trans hy.1
  obtain ⟨hl,hr⟩ := abs_le.mp close
  have ycap : y < 19/20 := by norm_num [delta] at hr; linarith [hx.2]
  have sep : 1/4 < y-x := by norm_num [delta] at hl; linarith
  have x3 : 0 < x^3 := pow_pos x0 3
  have y3 : 0 < y^3 := pow_pos y0 3
  constructor
  · have H := one_div_lt_one_div_of_lt y3 (pow_lt_pow_left₀ ycap y0.le (show (3:ℕ) ≠ 0 by decide))
    unfold offset
    norm_num [delta] at H ⊢
    linarith only [H]
  · have low₁ : (y-x)^3 ≤ y^3-x^3 := by
      nlinarith only [mul_nonneg (mul_nonneg y0.le x0.le) (sub_nonneg.mpr hy.1.le)]
    have low₂ : (1/4:ℝ)^3 < (y-x)^3 := pow_lt_pow_left₀ sep (by norm_num) (by decide)
    have cap : x^3*y^3 ≤ 1 := by
      have X : x^3 ≤ 1 := by
        simpa using pow_le_pow_left₀ x0.le (hy.1.trans hy.2).le 3
      have Y : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ y0.le hy.2.le 3
      simpa using mul_le_mul X Y y3.le (by norm_num : (0:ℝ)≤1)
    have H : y^3-x^3 ≤ (y^3-x^3)/(x^3*y^3) := by
      apply (le_div_iff₀ (mul_pos x3 y3)).2
      have nn : 0 ≤ y^3-x^3 := by linarith only [low₁, low₂]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left cap nn
    have E : offset x-offset y = (y^3-x^3)/(x^3*y^3) := by
      unfold offset
      field_simp [x3.ne',y3.ne']
      ring
    rw [E]
    norm_num [delta] at low₂ ⊢
    linarith only [H, low₁, low₂]

private theorem offsets_gap {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) {j k : Fin 3} (hjk : j < k) :
    2*delta < offsets x y k-offsets x y j := by
  fin_cases j <;> fin_cases k <;> norm_num at hjk
  · change 2*delta < offset y-0
    linarith only [h₁]
  · change 2*delta < offset x-0
    linarith only [h₁,h₂,delta_pos]
  · exact h₂

private theorem offsets_nonneg {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) (j : Fin 3) : 0 ≤ offsets x y j := by
  fin_cases j
  · exact le_rfl
  · change 0 ≤ offset y
    linarith only [h₁,delta_pos]
  · change 0 ≤ offset x
    linarith only [h₁,h₂,delta_pos]

private theorem start_bounds (i : Fin 3) : start i ∈ Icc 1 (1+2*delta) := by
  have hi : (i.val:ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  constructor
  · unfold start
    linarith only [mul_nonneg (Nat.cast_nonneg' i.val) delta_pos.le]
  · unfold start
    linarith only [mul_le_mul_of_nonneg_right hi delta_pos.le]

private theorem start_strict : StrictMono start := by
  intro i j h
  have H : (i.val:ℝ) < j.val := by exact_mod_cast h
  unfold start
  linarith only [mul_lt_mul_of_pos_right H delta_pos]

private theorem cell_pos {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) (i j : Fin 3) : 0 < start i+offsets x y j := by
  linarith only [(start_bounds i).1, offsets_nonneg h₁ h₂ j]

private theorem roots_pos {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) (i j : Fin 3) : 0 < roots x y i j :=
  Real.rpow_pos_of_pos (cell_pos h₁ h₂ i j) _

private theorem roots_cube {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) (i j : Fin 3) :
    roots x y i j ^ 3 = start i+offsets x y j := by
  unfold roots
  rw [← Real.rpow_mul_natCast (cell_pos h₁ h₂ i j).le]
  norm_num

private theorem roots_inj {x y : ℝ} (h₁ : 2*delta < offset y)
    (h₂ : 2*delta < offset x-offset y) :
    Function.Injective (fun ij : Fin 3 × Fin 3 => roots x y ij.1 ij.2) := by
  intro p q eq
  have cube := congrArg (fun t : ℝ => t^3) eq
  change roots x y p.1 p.2^3 = roots x y q.1 q.2^3 at cube
  rw [roots_cube h₁ h₂,roots_cube h₁ h₂] at cube
  have js : p.2=q.2 := by
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · have H := offsets_gap h₁ h₂ h
      linarith only [H,(start_bounds p.1).2,(start_bounds q.1).1,cube]
    · exact h
    · have H := offsets_gap h₁ h₂ h
      linarith only [H,(start_bounds q.1).2,(start_bounds p.1).1,cube]
  have is : p.1=q.1 := start_strict.injective (by rw [js] at cube; linarith only [cube])
  exact Prod.ext is js

private theorem offset_add_one {t : ℝ} : offset t+1 = 1/t^3 := by unfold offset; ring

private theorem cut_offset {t : ℝ} (ht : 0 < t) : cut 1 (offset t) = t := by
  have E : t^(-3:ℝ) = 1/t^3 := by
    rw [show (-3:ℝ) = -(3:ℝ) by norm_num, Real.rpow_neg ht.le]
    norm_num
  unfold cut
  rw [offset_add_one, ← E, ← Real.rpow_mul ht.le]
  norm_num

private theorem tail_mass {gap c : ℝ} (hg : 0 ≤ gap) (hc : 0 < c+1) :
    tail 1 (1+gap) c = 3*mass (halfDensity gap) (cut 1 c) := by
  rw [tail_change_variable hc le_rfl (by linarith : (1:ℝ) ≤ 1+gap)]
  simp only [sub_self, zero_mul, add_zero, one_mul, show 1+gap-1=gap by ring]
  unfold mass
  rw [intervalIntegral.integral_const_mul]
  rfl

private theorem physical_relation {gap x y : ℝ} (hg : 0 ≤ gap) (hx : 0 < x)
    (hxy : x < y) (hy : y < 1) (h : WholeSquareAxialLogDeterminantExample.residual (halfDensity gap) x y = 0) :
    tail 1 (1+gap) 0 + 2*tail 1 (1+gap) (offset x) = 2*tail 1 (1+gap) (offset y) := by
  have yp := hx.trans hxy
  have xp' : 0 < offset x+1 := by rw [offset_add_one]; positivity
  have yp' : 0 < offset y+1 := by rw [offset_add_one]; positivity
  rw [tail_mass hg (by norm_num),tail_mass hg xp',tail_mass hg yp',
    cut_offset hx,cut_offset yp, show cut 1 0=1 by simp [cut]]
  have cont : ContinuousOn (halfDensity gap) (Icc 0 1) := by
    have H : Continuous (fun t : ℝ => 1+gap*t^3) := by fun_prop
    unfold halfDensity
    exact H.continuousOn.rpow_const (fun t ht =>
      Or.inl (show 0 < 1+gap*t^3 by have := (mem_Icc.mp ht).1; positivity).ne')
  have E := intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Icc_subset_Icc le_rfl (hxy.trans hy).le)).intervalIntegrable_of_Icc hx.le (μ:=volume))
    ((cont.mono (Icc_subset_Icc hx.le hy.le)).intervalIntegrable_of_Icc hxy.le (μ:=volume))
  unfold WholeSquareAxialLogDeterminantExample.residual at h
  unfold mass
  linarith only [E,h]

/-- The two physical tail relations hold on one grid of nine distinct positive real roots. -/
theorem exists_transverse_cube_grid :
    ∃ x y : ℝ, x ∈ Icc (1/4:ℝ) (7/16) ∧ y ∈ Ioo x 1 ∧
      (∀ i j, 0 < roots x y i j ∧ roots x y i j ^ 3 = start i+offsets x y j) ∧
      Function.Injective (fun ij : Fin 3 × Fin 3 => roots x y ij.1 ij.2) ∧
      (∀ gap ∈ ({delta,2*delta}:Set ℝ),
        tail 1 (1+gap) 0+2*tail 1 (1+gap) (offset x)=2*tail 1 (1+gap) (offset y)) ∧
      0 < halfDensity delta y * halfDensity (2*delta) x -
          halfDensity delta x * halfDensity (2*delta) y := by
  obtain ⟨x,y,hx,hy,hclose,e₁,e₂,hjac⟩ := exists_transverse_half_mass
  obtain ⟨h₁,h₂⟩ := offset_separation hx hy hclose
  have xp : 0 < x := by linarith [hx.1]
  refine ⟨x,y,hx,hy,fun i j => ⟨roots_pos h₁ h₂ i j,roots_cube h₁ h₂ i j⟩,
    roots_inj h₁ h₂,?_,hjac⟩
  intro gap hgap
  rcases hgap with rfl | hgap
  · exact physical_relation delta_pos.le xp hy.1 hy.2 e₁
  · have e := Set.mem_singleton_iff.mp hgap
    rw [e]
    exact physical_relation (by linarith [delta_pos]) xp hy.1 hy.2 e₂

/-- Zero winding implies the same identity in every period quotient. -/
theorem period_relation (period a b c : ℝ) (h : a+2*c=2*b) :
    (a : AddCircle period)+(2:ℕ) • (c : AddCircle period) =
      (2:ℕ) • (b : AddCircle period) := by
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_nsmul]
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
    congrArg (fun t : ℝ => (t : AddCircle period)) h

open ContinuousLinearMap

def differentialRow (d x y : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (snd ℝ ℝ ℝ).smulRight (halfDensity d y) - (fst ℝ ℝ ℝ).smulRight (halfDensity d x)

private theorem residual_derivative {d x y : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (hxy : x < y) (hy : y < 1) :
    HasFDerivAt (fun p : ℝ × ℝ => WholeSquareAxialLogDeterminantExample.residual (halfDensity d) p.1 p.2)
      (differentialRow d x y) (x,y) := by
  have H : Continuous (fun t : ℝ => 1+d*t^3) := by fun_prop
  have near (t : ℝ) (ht : 0 < t) : ContinuousAt (halfDensity d) t := by
    unfold halfDensity
    exact H.continuousAt.rpow_const (Or.inl (show 0 < 1+d*t^3 by positivity).ne')
  have cont : ContinuousOn (halfDensity d) (Icc x y) := fun t ht =>
    (near t (hx.trans_le ht.1)).continuousWithinAt
  have I : IntervalIntegrable (halfDensity d) volume x y :=
    cont.intervalIntegrable_of_Icc hxy.le
  have meas := ContinuousAt.stronglyMeasurableAtFilter (μ := volume)
    (s := Ioi (0:ℝ)) isOpen_Ioi (fun t ht => near t ht)
  unfold WholeSquareAxialLogDeterminantExample.residual differentialRow
  exact (intervalIntegral.integral_hasFDerivAt I
    (meas x hx) (meas y (hx.trans hxy))
    (near x hx) (near y (hx.trans hxy))).sub_const _

/-- The two equations have the stated Fréchet derivative, with a positive determinant
computed on the standard coordinate vectors. -/
theorem derivative_positive {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    HasFDerivAt (fun p : ℝ × ℝ =>
      (WholeSquareAxialLogDeterminantExample.residual (halfDensity delta) p.1 p.2,WholeSquareAxialLogDeterminantExample.residual (halfDensity (2*delta)) p.1 p.2))
      ((differentialRow delta x y).prod (differentialRow (2*delta) x y)) (x,y) ∧
    0 < differentialRow delta x y (1,0) * differentialRow (2*delta) x y (0,1) -
      differentialRow delta x y (0,1) * differentialRow (2*delta) x y (1,0) := by
  have h := WholeSquareAxialLogDeterminantTransfer.half_mass_transverse
    (d := delta) (e := 2*delta) delta_pos.le (by linarith [delta_pos]) hx.le hxy
  refine ⟨(residual_derivative delta_pos.le hx hxy hy).prodMk
    (residual_derivative (by linarith [delta_pos]) hx hxy hy), ?_⟩
  simp [differentialRow]
  nlinarith only [h]

open WeierstrassCurve

def realModel (d : ℝ) : WeierstrassCurve ℝ := ⟨0,0,0,0,-432*d^2⟩

abbrev RealPoint (d : ℝ) := (realModel d).toAffine.Point

/-- The positive Fermat mark on its actual nonsingular real Weierstrass model. -/
def realMark {d u v : ℝ} (dn : d ≠ 0) (h : v^3-u^3=d) : RealPoint d := by
  have ns : v-u ≠ 0 := by
    intro hvu
    have H := sub_eq_zero.mp hvu
    exact dn (by simpa [H] using h.symm)
  let X := 12*d/(v-u)
  let Y := 36*d*(u+v)/(v-u)
  have discr : (realModel d).Δ ≠ 0 := by
    simp [realModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, dn]
  have e : Y^2 = X^3-432*d^2 := by
    unfold X Y
    field_simp [ns]
    linear_combination 1728*h
  exact .some X Y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero discr).mp
    (by rw [Affine.equation_iff]; simpa [realModel, sub_eq_add_neg] using e))

/-- The precise conditional transfer to the actual curve group. The analytic input is
an injective additive logarithm realizing the specified lift at the three marked points. -/
theorem real_mark_relation_of_log {d : ℝ} (dn : d ≠ 0) (u v lift : Fin 3 → ℝ)
    (h : ∀ j, v j ^ 3-u j ^ 3=d) (period : ℝ)
    (log : RealPoint d →+ AddCircle period) (inj : Function.Injective log)
    (values : ∀ j, log (realMark dn (h j)) = (lift j : AddCircle period))
    (linear : lift 0+2*lift 2=2*lift 1) :
    realMark dn (h 0)+(2:ℕ) • realMark dn (h 2) = (2:ℕ) • realMark dn (h 1) := by
  apply inj
  simpa only [map_add, map_nsmul, values] using period_relation period _ _ _ linear

#print axioms exists_transverse_cube_grid
#print axioms derivative_positive
#print axioms period_relation
#print axioms real_mark_relation_of_log

end
end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantExampleCurve
