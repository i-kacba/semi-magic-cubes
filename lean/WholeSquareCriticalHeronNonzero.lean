import WholeSquareCriticalHeronNonzeroBounds
import WholeSquareCriticalHeronZero

/-! A polynomial height cap when the first-pair Heron discriminant
is nonzero. -/
namespace OMA.SemiMagicCubes.WholeSquareCriticalHeronNonzero

open ResearchClaims

def heightBound (S : ℤ) : ℤ := 175000000000000*S^71

private def cofactor (a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1*a 2,a 0*a 2,a 0*a 1]

private theorem cofactor_mul (a : Fin 3 → ℤ) (i : Fin 3) :
    cofactor a i*a i=a 0*a 1*a 2 := by
  fin_cases i <;> simp [cofactor] <;> ring

private def cleared (a w : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => (w i)^2*(cofactor a i)^3

private theorem grid_cleared (g : Grid ℤ) :
    WholeSquareCriticalHeron.gridDisc g =
      heron (cleared (steps g) (weights g) 0) (cleared (steps g) (weights g) 1)
        (cleared (steps g) (weights g) 2) := by
  simp [WholeSquareCriticalHeron.gridDisc,WholeSquareCriticalHeron.disc,
    heron,cleared,cofactor,steps,weights]
  rw [show g 0 2-g 2 2= -(g 2 2-g 0 2) by ring,neg_sq]

private theorem steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0 < steps g i := sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<1))

/-- The rational discriminant and the integer discriminator of the
zero branch have the same vanishing locus on a sorted grid. -/
theorem disc_scale {g : Grid ℤ} (hg : SortedRootGrid g) :
    (WholeSquareCriticalHeron.gridDisc g : ℚ) =
      ((steps g 0 : ℚ)*steps g 1*steps g 2)^6*discriminant g := by
  let a := steps g
  let w := weights g
  let A : ℚ := (a 0 : ℚ)*a 1*a 2
  have n (i : Fin 3) : (a i : ℚ) ≠ 0 := by exact_mod_cast (steps_pos hg i).ne'
  have scaled (i : Fin 3) :
      (cleared a w i : ℚ)=A^3*((w i : ℚ)^2/(a i : ℚ)^3) := by
    have e : (cofactor a i : ℚ)*(a i : ℚ)=A := by
      dsimp only [A]
      exact_mod_cast cofactor_mul a i
    unfold cleared
    push_cast
    rw [←e,mul_pow]
    field_simp [n i]
  rw [grid_cleared]
  unfold heron
  push_cast
  change heron (cleared a w 0 : ℚ) (cleared a w 1 : ℚ) (cleared a w 2 : ℚ) =
    A^6*discriminant g
  rw [scaled,scaled,scaled,heron_scale]
  unfold discriminant
  rw [←pow_mul]

private theorem endpoint_sum {g : Grid ℤ} (hg : SortedRootGrid g) :
    let u := g 1 2-g 0 2
    let v := g 2 2-g 1 2
    let k := g 2 2-g 0 2
    (weights g 0)*(g 0 0)^3+(weights g 1)*(g 1 0)^3+(weights g 2)*(g 2 0)^3 =
      u*v*k*(g 0 2+g 1 2+g 2 2) := by
  have e1 := AxialSearch.rectangle hg 0 1 0 2
  have e2 := AxialSearch.rectangle hg 0 2 0 2
  simp [weights]
  linear_combination (g 2 2-g 0 2)*e1-(g 1 2-g 0 2)*e2

/-- This uses only the integer nonvanishing hypothesis shared with the
zero branch and bounds on the three parallel steps and the far span. -/
theorem grid_height_cleared {g : Grid ℤ} (hg : SortedRootGrid g) {T K : ℤ}
    (stepBound : ∀ i, g i 1-g i 0 ≤ T) (spanBound : g 2 2-g 0 2 ≤ K)
    (nonzero : WholeSquareCriticalHeron.gridDisc g ≠ 0) :
    g 2 2 ≤ heightBound (T+K) := by
  let S := T+K
  let a := steps g
  let w := weights g
  let b := g 2 0
  let Z := g 2 2
  let H := (g 0 1)^3-(g 0 0)^3
  let x (i : Fin 3) := g i 0
  let A := a 0*a 1*a 2
  let U (i : Fin 3) := w i*(x i)^3
  let B (i : Fin 3) := H^3*cleared a w i
  let C (i : Fin 3) := (27*A^3)*(U i)^2
  have p := steps_pos hg
  have t1 : 1 ≤ T := (p 0).trans_le (stepBound 0)
  have col := hg.2.2.2.1 2
  have z01 : g 0 2 < g 1 2 := col (by decide : (0:Fin 3)<1)
  have z12 : g 1 2 < g 2 2 := col (by decide : (1:Fin 3)<2)
  have z02 := z01.trans z12
  have k1 : 1 ≤ K := (sub_pos.mpr z02).trans_le spanBound
  have s1 : 1 ≤ S := by dsimp [S]; omega
  have sp : 0 ≤ S := by omega
  have b1 : 1 ≤ b := hg.2.1 2 0
  have bp : 0 ≤ b := by omega
  have zp : 0 < Z := hg.2.1 2 2
  have ap (i : Fin 3) : 1 ≤ a i := p i
  have aS (i : Fin 3) : a i ≤ S := (stepBound i).trans (by dsimp [S]; omega)
  have xp (i : Fin 3) : 0 ≤ x i := (hg.2.1 i 0).le
  have xb (i : Fin 3) : x i ≤ b := (hg.2.2.2.1 0).monotone (by omega)
  have gap (i : Fin 3) : H=(x i+a i)^3-(x i)^3 := by
    have e := AxialSearch.rectangle hg 0 i 0 1
    dsimp [H,x,a,steps]
    linear_combination -e
  have small := cube_gap_estimates (ap 2) (aS 2) (xp 2) (xb 2) b1 (gap 2)
  have hhigh : H ≤ 7*S^3*b^2 := small.2.1
  have hlow : b^2 ≤ H := by
    apply le_trans _ small.1
    change b^2 ≤ 3*a 2*b^2
    exact le_mul_of_one_le_left (sq_nonneg b) (by have := ap 2; omega)
  have hp : 0 ≤ H := (sq_nonneg b).trans hlow
  have fourth : Z^4 < H^3 := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg
    ⟨0,1,by decide,Or.inl rfl⟩
  have zh : Z ≤ H := by
    apply le_of_lt
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    have z3 : Z^3 ≤ Z^4 := pow_le_pow_right₀ (show 1 ≤ Z from zp) (by decide)
    exact z3.trans_lt fourth
  have wS (i : Fin 3) : |w i| ≤ S := by
    fin_cases i <;> simp [w,weights] <;> apply abs_le.mpr <;>
      dsimp [S] <;> omega
  have cpos (i : Fin 3) : 0 ≤ cofactor a i := by
    have low (j : Fin 3) : 0 ≤ a j := (p j).le
    fin_cases i <;> simp [cofactor] <;> exact mul_nonneg (low _) (low _)
  have cS (i : Fin 3) : cofactor a i ≤ S^2 := by
    have pair (i j : Fin 3) : a i*a j ≤ S^2 := by
      rw [pow_two]
      exact mul_le_mul (aS i) (aS j) (by have := ap j; omega) sp
    fin_cases i <;> simp [cofactor] <;> apply pair
  have eS (i : Fin 3) : cleared a w i ≤ S^8 := by
    have e : (w i)^2 ≤ S^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w i)) (wS i) 2
    have f := pow_le_pow_left₀ (cpos i) (cS i) 3
    calc
      _ ≤ S^2*(S^2)^3 := mul_le_mul e f (pow_nonneg (cpos i) _) (by positivity)
      _ = _ := by ring
  have e0 (i : Fin 3) : 0 ≤ cleared a w i :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (cpos i) _)
  have A0 : 0 ≤ A := mul_nonneg (mul_nonneg (p 0).le (p 1).le) (p 2).le
  have AS : A ≤ S^3 := by
    have low (i : Fin 3) : 0 ≤ a i := (p i).le
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (aS 0) (aS 1) (low 1) sp) (aS 2) (low 2) (by positivity)
  have coord (i : Fin 3) : 0 ≤ C i ∧ C i ≤ B i ∧
      B i ≤ 343*S^17*b^6 ∧ B i-C i ≤ 588*S^17*b^5 := by
    obtain ⟨low, high⟩ := cube_gap_error (ap i) (aS i) (xp i) (xb i) b1 (gap i)
    have e : (cofactor a i)^3*(a i)^3=A^3 := by rw [←mul_pow,cofactor_mul]
    have eq : B i-C i=cleared a w i*(H^3-27*(a i)^3*(x i)^6) := by
      dsimp [B,C,cleared,U]
      linear_combination 27*(w i)^2*(x i)^6*e
    refine ⟨by dsimp [C]; positivity, sub_nonneg.mp (eq ▸ mul_nonneg (e0 i) low), ?_, ?_⟩
    · calc
        B i ≤ (7*S^3*b^2)^3*S^8 :=
          mul_le_mul (pow_le_pow_left₀ hp hhigh 3) (eS i) (e0 i) (by positivity)
        _ = _ := by ring
    · rw [eq]
      calc
        _ ≤ S^8*(588*S^9*b^5) := mul_le_mul (eS i) high low (by positivity)
        _ = _ := by ring
  have ub (i : Fin 3) : |U i| ≤ S*b^3 := by
    dsimp [U]
    rw [abs_mul,abs_of_nonneg (pow_nonneg (xp i) _)]
    exact mul_le_mul (wS i) (pow_le_pow_left₀ (xp i) (xb i) 3) (pow_nonneg (xp i) 3) sp
  have sum : |U 0+U 1+U 2| ≤ 3*S^3*Z := by
    dsimp [U,x,w]
    rw [endpoint_sum hg]
    have s0 : 0 ≤ g 0 2+g 1 2+g 2 2 := by
      exact add_nonneg (add_nonneg (hg.2.1 0 2).le (hg.2.1 1 2).le) zp.le
    have prod0 : 0 ≤ (g 1 2-g 0 2)*(g 2 2-g 1 2)*(g 2 2-g 0 2)*(g 0 2+g 1 2+g 2 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr z01.le) (sub_nonneg.mpr z12.le))
        (sub_nonneg.mpr z02.le)) s0
    rw [abs_of_nonneg prod0]
    have k : g 2 2-g 0 2 ≤ S := spanBound.trans (by dsimp [S]; omega)
    have u : g 1 2-g 0 2 ≤ S := by omega
    have v : g 2 2-g 1 2 ≤ S := by omega
    have f : g 0 2+g 1 2+g 2 2 ≤ 3*Z := by dsimp [Z]; omega
    calc
      _ ≤ S*S*S*(3*Z) := by gcongr
      _ = _ := by ring
  have smallHeron := heron_small_sum (ub 0) (ub 1) (ub 2) sum
  have mc : |heron (C 0) (C 1) (C 2)| ≤ 413343*S^27*b^11 := by
    dsimp [C]
    rw [heron_scale,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (27*(S^3)^3)^2 * ((3*S^3*Z)*(3*(S*b^3))^3) := by
        apply mul_le_mul _ smallHeron (abs_nonneg _) (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 AS 3) (by decide)
      _ ≤ (27*(S^3)^3)^2 * ((3*S^3*(7*S^3*b^2))*(3*(S*b^3))^3) := by gcongr; exact zh.trans hhigh
      _ = _ := by ring
  have delta : |heron (B 0) (B 1) (B 2)| ≤ 5000000*S^34*b^11 := by
    let P := heron (B 0) (B 1) (B 2)
    let Q := heron (C 0) (C 1) (C 2)
    have error := heron_error coord
    have powS : S^27 ≤ S^34 := pow_le_pow_right₀ s1 (by decide)
    have mc' : |Q| ≤ 413343*S^34*b^11 := mc.trans (by gcongr)
    calc
      |P| = |(P-Q)+Q| := by rw [sub_add_cancel]
      _ ≤ |P-Q|+|Q| := abs_add_le _ _
      _ ≤ 18*(343*S^17*b^6)*(588*S^17*b^5)+413343*S^34*b^11 :=
        add_le_add error mc'
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg sp 34) (pow_nonneg bp 11)]
  have scale : heron (B 0) (B 1) (B 2)=H^6*WholeSquareCriticalHeron.gridDisc g := by
    rw [grid_cleared]
    dsimp [B,a,w]
    rw [heron_scale,←pow_mul]
  have d1 : 1 ≤ |WholeSquareCriticalHeron.gridDisc g| := (abs_pos.mpr nonzero)
  have bpow : b^12 ≤ H^6 := by
    rw [show (12:ℕ)=2*6 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg b) hlow 6
  rw [scale,abs_mul,abs_of_nonneg (pow_nonneg hp _)] at delta
  have bound : b^12 ≤ 5000000*S^34*b^11 :=
    (bpow.trans (le_mul_of_one_le_right (pow_nonneg hp 6) d1)).trans delta
  have bcap : b ≤ 5000000*S^34 := by
    rw [show b^12=b*b^11 by ring] at bound
    exact le_of_mul_le_mul_right bound (pow_pos (by omega : 0 < b) 11)
  change Z ≤ heightBound S
  calc
    Z ≤ 7*S^3*b^2 := zh.trans hhigh
    _ ≤ 7*S^3*(5000000*S^34)^2 := by gcongr
    _ = _ := by unfold heightBound; ring

theorem grid_height {g : Grid ℤ} (hg : SortedRootGrid g) {T K : ℤ}
    (stepBound : ∀ i, g i 1-g i 0 ≤ T) (spanBound : g 2 2-g 0 2 ≤ K)
    (nonzero : discriminant g ≠ 0) : g 2 2 ≤ heightBound (T+K) := by
  apply grid_height_cleared hg stepBound spanBound
  intro h
  have pos (i : Fin 3) : (steps g i : ℚ) ≠ 0 := by exact_mod_cast (steps_pos hg i).ne'
  have eq := disc_scale hg
  rw [h,Int.cast_zero] at eq
  exact nonzero ((mul_eq_zero.mp eq.symm).resolve_left
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pos 0) (pos 1)) (pos 2))))

#print axioms disc_scale
#print axioms grid_height_cleared
#print axioms grid_height

end OMA.SemiMagicCubes.WholeSquareCriticalHeronNonzero
