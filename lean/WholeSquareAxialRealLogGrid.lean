import WholeSquareAxialRealLogTranslation
import WholeSquareAxialRelationGrid
import WholeSquareTieWeierstrassArc
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Actual marked points, base change, and the three-gap determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRealLogGrid

open WeierstrassCurve Set MeasureTheory
open ExclusiveDiagonalMW (curve)
open WholeSquareAxialHeightBridge (E Point marked markedX markedY)
open WholeSquareTieWeierstrassArc (transportPoint transportPoint_some)
open WholeSquareAxialLogDeterminantExampleCurve (RealPoint realModel realMark)
open WholeSquareAxialRealLogTranslation (realLog realLog_injective realLog_mark cubeRootAt period tail_arc tail_strict)
open WholeSquareAxialLogDeterminantPhysical (tail kernel physicalMatrix)
open WholeSquareAxialLogDeterminantTransfer (physical_prefix_relation)

noncomputable section

private theorem cubeRootAt_cube {a c : ℝ} (h : 0 ≤ c+a) : cubeRootAt a c ^ 3 = c+a := by
  unfold cubeRootAt
  rw [← Real.rpow_mul_natCast h]
  norm_num

private theorem mark_gap {a b c : ℝ} (h : a < b) (hp : 0 < c+a) :
    cubeRootAt b c ^ 3 - cubeRootAt a c ^ 3 = b-a := by
  rw [cubeRootAt_cube hp.le, cubeRootAt_cube (by linarith only [h, hp] : 0 ≤ c+b)]
  ring

/-- The actual real marked point on the positive branch. -/
def mark {a b c : ℝ} (h : a < b) (hp : 0 < c+a) : RealPoint (b-a) :=
  realMark (sub_ne_zero.mpr h.ne') (mark_gap h hp)

private theorem mark_log {a b c : ℝ} (h : a < b) (hp : 0 < c+a) :
    realLog (sub_ne_zero.mpr h.ne') (mark h hp) = (tail a b c : AddCircle (period (b-a))) :=
  realLog_mark hp h _

/-- A relation on actual real marks is exactly a period multiple of the
corresponding positive Fermat tails. -/
theorem mark_relation_iff {a b c₀ c₁ c₂ : ℝ} {n₀ n₁ n₂ : ℤ}
    (h : a < b) (h₀ : 0 < c₀+a) (h₁ : 0 < c₁+a) (h₂ : 0 < c₂+a) :
    n₀ • mark h h₀ + n₁ • mark h h₁ + n₂ • mark h h₂ = 0 ↔
      ∃ k : ℤ, (n₀:ℝ)*tail a b c₀ + (n₁:ℝ)*tail a b c₁ +
        (n₂:ℝ)*tail a b c₂ = (k:ℝ)*period (b-a) := by
  let L := realLog (sub_ne_zero.mpr h.ne')
  let T := (n₀:ℝ)*tail a b c₀ + (n₁:ℝ)*tail a b c₁ + (n₂:ℝ)*tail a b c₂
  have E : ((T : ℝ) : AddCircle (period (b-a))) =
      L (n₀ • mark h h₀ + n₁ • mark h h₁ + n₂ • mark h h₂) := by
    change ((_ : ℝ) : AddCircle (period (b-a))) = realLog _ _
    simp only [T, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, map_add, map_zsmul,
      mark_log]
  rw [← (realLog_injective (sub_ne_zero.mpr h.ne')).eq_iff, map_zero]
  change L _ = 0 ↔ _
  rw [← E, AddCircle.coe_eq_zero_iff]
  simp only [T, zsmul_eq_mul, eq_comm]

private theorem self_baseChange (D : ℚ) : (E D).baseChange ℚ = E D := by
  ext <;> rfl

private theorem real_baseChange (D : ℚ) (d : ℝ) (h : (D:ℝ) = d) :
    (E D).baseChange ℝ = (realModel d).toAffine := by
  ext <;> simp [E, curve, realModel, WeierstrassCurve.baseChange, WeierstrassCurve.map, ← h]

/-- The actual base-change homomorphism on the rational gap model. -/
def rationalInclusion {D : ℚ} {d : ℝ} (h : (D:ℝ) = d) : Point D →+ RealPoint d :=
  (transportPoint (real_baseChange D d h)).toAddMonoidHom.comp
    ((Affine.Point.map (W' := E D) (Algebra.ofId ℚ ℝ)).comp
      (transportPoint (self_baseChange D).symm).toAddMonoidHom)

theorem rationalInclusion_injective {D : ℚ} {d : ℝ} (h : (D:ℝ) = d) :
    Function.Injective (rationalInclusion h) :=
  (transportPoint (real_baseChange D d h)).injective.comp
    ((Affine.Point.map_injective (W' := E D) (Algebra.ofId ℚ ℝ)).comp
      (transportPoint (self_baseChange D).symm).injective)

theorem rationalInclusion_mark {D u v : ℚ} {d : ℝ}
    (h : (D:ℝ) = d) (hd : d ≠ 0) (hD : D ≠ 0) (e : v^3-u^3=D)
    (er : (v:ℝ)^3-(u:ℝ)^3=d) :
    rationalInclusion h (marked hD e) = realMark hd er := by
  simp only [rationalInclusion, marked, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, transportPoint_some, Affine.Point.map_some, realMark,
    Affine.Point.some.injEq, Algebra.ofId_apply]
  constructor <;> simp [markedX, markedY, h]

private theorem rational_inclusion_positive_mark {a b c : ℝ} {D u v : ℚ}
    (h : a < b) (hp : 0 < c+a) (hn : (D:ℝ) = b-a)
    (nd : D ≠ 0) (g : v^3-u^3=D) (gu : (u:ℝ)^3=c+a) (gv : (v:ℝ)^3=c+b) :
    rationalInclusion hn (marked nd g) = mark h hp := by
  have A : (u:ℝ) = cubeRootAt a c := (Odd.pow_injective (show Odd (3:ℕ) by decide))
    (gu.trans (cubeRootAt_cube hp.le).symm)
  have B : (v:ℝ) = cubeRootAt b c := (Odd.pow_injective (show Odd (3:ℕ) by decide))
    (gv.trans (cubeRootAt_cube (by linarith only [hp, h] : 0 ≤ c+b)).symm)
  have er : (v:ℝ)^3-(u:ℝ)^3=b-a := by linarith only [gu, gv]
  rw [rationalInclusion_mark hn (sub_ne_zero.mpr h.ne') nd g er]
  unfold mark
  congr

/-- Casting actual rational marks with arbitrary denominators preserves and
reflects the exact tail-period criterion. -/
theorem rational_mark_relation_iff {a b c₀ c₁ c₂ : ℝ} {D : ℚ} {u v : Fin 3 → ℚ}
    {n₀ n₁ n₂ : ℤ}
    (h : a < b) (h₀ : 0 < c₀+a) (h₁ : 0 < c₁+a) (h₂ : 0 < c₂+a)
    (hn : (D:ℝ) = b-a) (nd : D ≠ 0)
    (g : ∀ j, v j ^ 3-u j ^ 3=D)
    (gu : ∀ j, (u j:ℝ)^3 = (![c₀,c₁,c₂] : Fin 3 → ℝ) j+a)
    (gv : ∀ j, (v j:ℝ)^3 = (![c₀,c₁,c₂] : Fin 3 → ℝ) j+b) :
    n₀ • marked nd (g 0) + n₁ • marked nd (g 1) + n₂ • marked nd (g 2) = 0 ↔
      ∃ k : ℤ, (n₀:ℝ)*tail a b c₀ + (n₁:ℝ)*tail a b c₁ +
        (n₂:ℝ)*tail a b c₂ = (k:ℝ)*period (b-a) := by
  rw [← (rationalInclusion_injective hn).eq_iff, map_add, map_add,
    map_zsmul, map_zsmul, map_zsmul, map_zero,
    rational_inclusion_positive_mark h h₀ hn nd (g 0) (gu 0) (gv 0),
    rational_inclusion_positive_mark h h₁ hn nd (g 1) (gu 1) (gv 1),
    rational_inclusion_positive_mark h h₂ hn nd (g 2) (gu 2) (gv 2)]
  exact mark_relation_iff h h₀ h₁ h₂

/-- The same positive tail after dividing all cube parameters by a common cube. -/
theorem tail_scale {a b c k : ℝ} (ha : 0 < c+a) (hab : a < b) (hk : 0 < k) :
    tail (a/k^3) (b/k^3) (c/k^3) = k*tail a b c := by
  have hk3 : 0 < k^3 := pow_pos hk 3
  let f := fun t : ℝ => t/k^3
  have himg : f '' Ioi c = Ioi (c/k^3) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_lt_div_of_pos_right ht hk3
    · intro hx
      exact ⟨x*k^3, (div_lt_iff₀ hk3).mp hx, by simp [f, hk3.ne']⟩
  have hinj : Function.Injective f := fun t s e => (div_left_inj' hk3.ne').mp e
  have H := integral_image_eq_integral_abs_deriv_smul (s := Ioi c) (f := f)
    (f' := fun _ => 1/k^3) measurableSet_Ioi
    (fun t _ => ((hasDerivAt_id t).div_const (k^3)).hasDerivWithinAt)
    hinj.injOn (kernel (a/k^3) (b/k^3))
  rw [himg] at H
  unfold tail
  rw [H, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hta : 0 < t+a := by linarith only [ha, (show c < t from ht)]
  have htb : 0 < t+b := by linarith only [hta, hab]
  have K : (k^3*k^3 : ℝ) ^ (-(2/3):ℝ) = (k^4)⁻¹ := by
    rw [← pow_add, ← Real.rpow_natCast_mul hk.le]
    rw [show (↑(3+3:ℕ):ℝ)*(-(2/3):ℝ) = -(4:ℝ) by norm_num,
      Real.rpow_neg hk.le]
    norm_num
  change |1/k^3| * kernel (a/k^3) (b/k^3) (t/k^3) = k*kernel a b t
  rw [abs_of_pos (one_div_pos.mpr hk3)]
  unfold kernel
  rw [← add_div, ← add_div, div_mul_div_comm, Real.div_rpow (mul_nonneg hta.le htb.le)
    (mul_nonneg hk3.le hk3.le), K]
  field_simp [hk.ne']

#print axioms mark_relation_iff
#print axioms rationalInclusion_mark
#print axioms rational_mark_relation_iff
#print axioms tail_scale

/-- The two row starts in omitted-index order `(1,2),(0,2),(0,1)`. -/
def lowerStart (A B : ℝ) (i : Fin 3) : ℝ := ![B,A,A] i

def upperStart (B D : ℝ) (i : Fin 3) : ℝ := ![D,D,B] i

/-- On one whole axis of a positive cube grid, a common short relation on all
three actual rational marked triples has zero coefficients. Each pair can be
on its own rescaled model, including its cube-free twist. -/
theorem common_actual_rational_relation {A B D c C : ℝ}
    (hA : 0 < A) (hAB : A < B) (hBD : B < D) (hc : 0 < c) (hC : c < C)
    {n₀ n₁ n₂ : ℤ} (h₀ : |n₀| ≤ 3) (h₁ : |n₀+n₁| ≤ 3) (h₂ : |n₀+n₁+n₂| ≤ 3)
    {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {gap : Fin 3 → ℚ} (ng : ∀ i, gap i ≠ 0)
    (hg : ∀ i, (gap i:ℝ) = (upperStart B D i-lowerStart A B i)/(m i)^3)
    {u v : Fin 3 → Fin 3 → ℚ}
    (g : ∀ i j, v i j ^ 3-u i j ^ 3=gap i)
    (gu : ∀ i j, (u i j:ℝ)^3 = ((![0,c,C] : Fin 3 → ℝ) j+lowerStart A B i)/(m i)^3)
    (gv : ∀ i j, (v i j:ℝ)^3 = ((![0,c,C] : Fin 3 → ℝ) j+upperStart B D i)/(m i)^3)
    (rel : ∀ i, n₀ • marked (ng i) (g i 0) + n₁ • marked (ng i) (g i 1) +
      n₂ • marked (ng i) (g i 2) = 0) : n₀ = 0 ∧ n₁ = 0 ∧ n₂ = 0 := by
  let a := lowerStart A B
  let b := upperStart B D
  let p (i : Fin 3) := WholeSquareAxialRealLogTranslation.period (b i/(m i)^3-a i/(m i)^3) / m i
  have ha (i : Fin 3) : 0 < a i := by
    fin_cases i
    · exact hA.trans hAB
    · exact hA
    · exact hA
  have hab (i : Fin 3) : a i < b i := by
    fin_cases i
    · exact hBD
    · exact hAB.trans hBD
    · exact hAB
  have row i : a i/(m i)^3 < b i/(m i)^3 :=
    div_lt_div_of_pos_right (hab i) (pow_pos (hm i) 3)
  have posOffset (i : Fin 3) (s : ℝ) (hs : 0 ≤ s) : 0 < s+a i :=
    add_pos_of_nonneg_of_pos hs (ha i)
  have posScaled (i : Fin 3) (s : ℝ) (hs : 0 ≤ s) :
      0 < s/(m i)^3+a i/(m i)^3 := by
    rw [← add_div]
    exact div_pos (posOffset i s hs) (pow_pos (hm i) 3)
  have rowscale (i : Fin 3) (s : ℝ) (hs : 0 ≤ s) :=
    tail_scale (posOffset i s hs) (hab i) (hm i)
  have winds (i : Fin 3) : ∃ k : ℤ,
      (n₀:ℝ)*tail (a i) (b i) 0 + (n₁:ℝ)*tail (a i) (b i) c +
        (n₂:ℝ)*tail (a i) (b i) C = (k:ℝ)*p i := by
    have hu (j : Fin 3) : (u i j:ℝ)^3 =
        (![0,c/(m i)^3,C/(m i)^3] : Fin 3 → ℝ) j+a i/(m i)^3 := by
      fin_cases j
      · simpa [← add_div, a] using gu i 0
      · simpa [← add_div, a] using gu i 1
      · simpa [← add_div, a] using gu i 2
    have hv (j : Fin 3) : (v i j:ℝ)^3 =
        (![0,c/(m i)^3,C/(m i)^3] : Fin 3 → ℝ) j+b i/(m i)^3 := by
      fin_cases j
      · simpa [← add_div, b] using gv i 0
      · simpa [← add_div, b] using gv i 1
      · simpa [← add_div, b] using gv i 2
    have hgap : (gap i:ℝ) = b i/(m i)^3-a i/(m i)^3 := by
      rw [← sub_div]
      exact hg i
    have p0 : 0 < 0+a i/(m i)^3 := by simpa using div_pos (ha i) (pow_pos (hm i) 3)
    obtain ⟨k, hk⟩ := (rational_mark_relation_iff (row i) p0
      (posScaled i c hc.le) (posScaled i C (hc.trans hC).le) hgap (ng i) (g i) hu hv).mp (rel i)
    refine ⟨k, ?_⟩
    have hscale := rowscale i 0 le_rfl
    rw [zero_div] at hscale
    rw [hscale, rowscale i c hc.le, rowscale i C (hc.trans hC).le] at hk
    unfold p
    rw [← mul_div_assoc, eq_div_iff (hm i).ne']
    linear_combination hk
  obtain ⟨wind, hw⟩ := Classical.skolem.mp winds
  have M (i j : Fin 3) :
      physicalMatrix A B D c C i j =
        tail (a i) (b i) ((![0,c,C] : Fin 3 → ℝ) j) := by
    fin_cases i <;> rfl
  refine physical_prefix_relation hA hAB hBD hc hC h₀ h₁ h₂ p wind ?_ ?_
  · intro i
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have bound := (tail_arc (posScaled i 0 le_rfl) (row i)).2
    rw [rowscale i 0 le_rfl] at bound
    exact ⟨(tail_arc (posOffset i C (hc.trans hC).le) (hab i)).1,
      tail_strict (posOffset i c hc.le) (hab i) hC,
      tail_strict (posOffset i 0 le_rfl) (hab i) hc,
      (lt_div_iff₀ (hm i)).2 (by nlinarith only [bound])⟩
  · intro i
    simpa only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using hw i

#print axioms common_actual_rational_relation

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareAxialRelationGrid (start finish physical_gap stripMark)
open WholeSquareBiaxialDescent (Axis)
open WholeSquareIntegralTwist (Models)
open WholeSquareAxialHeightBridge (scaled_mark_gap)

/-- A common bounded-prefix relation on the three actual reduced triples
of either axis of a full grid is trivial. `columns = true` selects column
pairs, and `columns = false` selects row pairs. -/
theorem on_grid {G : Grid ℤ} (hG : SortedRootGrid G) (M : Models G) (columns : Bool)
    {n₀ n₁ n₂ : ℤ} (h₀ : |n₀| ≤ 3) (h₁ : |n₀+n₁| ≤ 3) (h₂ : |n₀+n₁+n₂| ≤ 3)
    (rel : ∀ r : Fin 3, let s : Axis := if columns then .inr r else .inl r
      n₀ • stripMark hG M s 0 + n₁ • stripMark hG M s 1 +
        n₂ • stripMark hG M s 2 = 0) : n₀ = 0 ∧ n₁ = 0 ∧ n₂ = 0 := by
  let Q : Grid ℤ := if columns then fun i j => G j i else G
  let r (i : Fin 3) : Fin 3 := ![2,1,0] i
  let s (i : Fin 3) : Axis := if columns then .inr (r i) else .inl (r i)
  have hQ : SortedRootGrid Q := by
    cases columns
    · exact hG
    · exact AxialSearch.transpose_grid hG
  let A := (Q 0 0:ℝ)^3
  let B := (Q 1 0:ℝ)^3
  let D := (Q 2 0:ℝ)^3
  let c := (Q 0 1:ℝ)^3-A
  let C := (Q 0 2:ℝ)^3-A
  let m (i : Fin 3) := (M.m (s i):ℝ)
  let d (i : Fin 3) := (M.d (s i):ℚ)
  let u (i j : Fin 3) := (start G (s i) j:ℚ)/(M.m (s i):ℚ)
  let v (i j : Fin 3) := (finish G (s i) j:ℚ)/(M.m (s i):ℚ)
  have cube_inc := Odd.strictMono_pow (R := ℝ) (show Odd (3:ℕ) by decide)
  have a : 0 < A := pow_pos (by exact_mod_cast hQ.2.1 0 0) 3
  have ab : A < B := cube_inc (by exact_mod_cast hQ.2.2.2.1 0 (show (0:Fin 3) < 1 by decide))
  have bd : B < D := cube_inc (by exact_mod_cast hQ.2.2.2.1 0 (show (1:Fin 3) < 2 by decide))
  have cpos : 0 < c := sub_pos.mpr
    (cube_inc (by exact_mod_cast hQ.2.2.1 0 (show (0:Fin 3) < 1 by decide)))
  have cc : c < C := sub_lt_sub_right
    (cube_inc (by exact_mod_cast hQ.2.2.1 0 (show (1:Fin 3) < 2 by decide))) A
  have off (j : Fin 3) : (![0,c,C] : Fin 3 → ℝ) j = (Q 0 j:ℝ)^3-A := by
    fin_cases j <;> simp [A, c, C]
  have pc (i j : Fin 3) : (Q i j:ℝ)^3 = (![0,c,C] : Fin 3 → ℝ) j+(Q i 0:ℝ)^3 := by
    have H : (Q i j:ℝ)^3+(Q 0 0:ℝ)^3 = (Q i 0:ℝ)^3+(Q 0 j:ℝ)^3 := by
      exact_mod_cast hQ.2.2.2.2 i j
    rw [off]
    unfold A
    linarith only [H]
  have st (i j : Fin 3) : (start G (s i) j:ℝ)^3 =
      (![0,c,C] : Fin 3 → ℝ) j+lowerStart A B i := by
    cases columns <;> fin_cases i <;> exact pc _ j
  have en (i j : Fin 3) : (finish G (s i) j:ℝ)^3 =
      (![0,c,C] : Fin 3 → ℝ) j+upperStart B D i := by
    cases columns <;> fin_cases i <;> exact pc _ j
  have hm (i : Fin 3) : 0 < m i := by
    change (0:ℝ) < (M.m (s i):ℝ)
    exact_mod_cast M.mp (s i)
  have nd (i : Fin 3) : d i ≠ 0 := by
    change (M.d (s i):ℚ) ≠ 0
    exact_mod_cast (M.dp (s i)).ne'
  have hg (i : Fin 3) : (d i:ℝ) = (upperStart B D i-lowerStart A B i)/(m i)^3 := by
    have H : (finish G (s i) 0:ℝ)^3-(start G (s i) 0:ℝ)^3 = (d i:ℝ)*(m i)^3 := by
      dsimp [d, m]
      exact_mod_cast (physical_gap hG (s i) 0).trans (M.gap (s i))
    rw [st i 0, en i 0] at H
    rw [eq_div_iff (pow_ne_zero _ (hm i).ne')]
    linear_combination -H
  have g (i j : Fin 3) : v i j ^ 3-u i j ^ 3=d i :=
    scaled_mark_gap (M.mp (s i)) ((physical_gap hG (s i) j).trans (M.gap (s i)))
  have gu (i j : Fin 3) : (u i j:ℝ)^3 =
      ((![0,c,C] : Fin 3 → ℝ) j+lowerStart A B i)/(m i)^3 := by
    dsimp [u, m]
    push_cast
    rw [div_pow, st]
  have gv (i j : Fin 3) : (v i j:ℝ)^3 =
      ((![0,c,C] : Fin 3 → ℝ) j+upperStart B D i)/(m i)^3 := by
    dsimp [v, m]
    push_cast
    rw [div_pow, en]
  exact common_actual_rational_relation a ab bd cpos cc h₀ h₁ h₂ hm nd hg g gu gv
    (fun i => rel (r i))

#print axioms on_grid

end
end OMA.SemiMagicCubes.WholeSquareAxialRealLogGrid

