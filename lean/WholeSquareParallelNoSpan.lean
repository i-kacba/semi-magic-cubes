import WholeSquareCriticalGapPolynomial
import WholeSquareSecantArea

/-! The far span of a full grid with one bounded parallel step, and the
effect of a shared step square class. -/
namespace OMA.SemiMagicCubes.WholeSquareParallelNoSpan

open ResearchClaims WholeSquareFarArmSteps

theorem parallel_strict {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    g k l-g k j < g i l-g i j := by
  have m := mixed_difference_pos (g i j) (g i l) (g k j) (g k l)
    (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
    ((AxialSearch.rectangle hg i k j l).trans (add_comm _ _))
  omega

private theorem bottom_step_le {g : Grid ℤ} (hg : SortedRootGrid g) {T : ℤ}
    (i : Fin 3) (step : g i 1-g i 0 ≤ T) : g 2 1-g 2 0 ≤ T := by
  obtain hi|hi : i=2 ∨ i<2 := by omega
  · simpa only [hi] using step
  · exact (parallel_strict hg hi (by decide : (0:Fin 3)<1)).le.trans step

/-- A single step, in any row, controls the two-sided scale of the
opposite span. The scale itself can vary with the two corner heights. -/
theorem span_scale {g : Grid ℤ} (hg : SortedRootGrid g) {T : ℤ} (i : Fin 3)
    (step : g i 1-g i 0 ≤ T) :
    let b := g 2 0
    let Z := g 2 2
    let k := Z-g 0 2
    k*Z^2 < b^3 ∧ b^3 < 6*(T+1)*k*Z^2 := by
  let x := g 0 0
  let b := g 2 0
  let Z := g 2 2
  let k := Z-g 0 2
  let a := g 0 1-x
  let c := g 2 1-b
  let U := 2*x+a
  let V := 2*b+c
  have xp : 0 < x := hg.2.1 0 0
  have bp : 0 < b := hg.2.1 2 0
  have zp : 0 < Z := hg.2.1 2 2
  have xl : x < b := hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)
  have cp : 0 < c := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have ca : c < a := parallel_strict hg (by decide : (0:Fin 3)<2)
    (by decide : (0:Fin 3)<1)
  have ap := cp.trans ca
  have cT : c ≤ T := bottom_step_le hg i step
  have Tp : 1 ≤ T := cp.trans_le cT
  have up : 0 < U := by dsimp [U]; positivity
  have vp : 0 < V := by dsimp [V]; positivity
  have ac := AxialSearch.rectangle hg 0 2 0 1
  have cent : 3*a*U^2+a^3=3*c*V^2+c^3 := by
    dsimp [a,c,U,V,x,b]
    linear_combination -4*ac
  have av : a*U^2 < c*V^2 := by
    have := pow_lt_pow_left₀ ca cp.le (show 3≠0 by decide)
    linarith only [cent,this]
  have uv : U < V := by
    by_contra! h
    have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vp.le h 2) ap.le
    have q := mul_le_mul_of_nonneg_right ca.le (sq_nonneg V)
    linarith only [p,q,av]
  have coefficient : a ≤ (c+1)*(a-c) := by
    nlinarith only [mul_nonneg cp.le (show 0 ≤ a-c-1 by omega)]
  have compare : a*V^2 < a*((c+1)*(V^2-U^2)) := calc
    _ ≤ ((c+1)*(a-c))*V^2 := mul_le_mul_of_nonneg_right coefficient (sq_nonneg V)
    _ < (c+1)*(a*V^2-a*U^2) := by
      rw [mul_assoc,sub_mul]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left av _) (by omega)
    _ = _ := by ring
  have raw : V^2 < (c+1)*(V^2-U^2) := lt_of_mul_lt_mul_left compare ap.le
  have low : V^2 < (4*(c+1)*(b-x))*V := calc
    _ < (c+1)*(V^2-U^2) := raw
    _ = ((c+1)*(V-U))*(V+U) := by ring
    _ ≤ ((c+1)*(2*(b-x)))*(2*V) := by
      have vu : V-U ≤ 2*(b-x) := by dsimp [V,U]; omega
      exact mul_le_mul (mul_le_mul_of_nonneg_left vu (by omega)) (by omega)
        (by positivity) (by positivity)
    _ = _ := by ring
  have vlow : V < 4*(c+1)*(b-x) := lt_of_mul_lt_mul_right
    (by simpa only [pow_two] using low) vp.le
  have blow : b < 2*(T+1)*(b-x) := by
    have h := mul_le_mul_of_nonneg_right (show 4*(c+1) ≤ 4*(T+1) by omega)
      (sub_nonneg.mpr xl.le)
    dsimp [V] at vlow
    linarith only [vlow,h,cp]
  have vl := gap_bounds xp xl
  have vr := gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))
  have cross := AxialSearch.rectangle hg 0 2 0 2
  have cubes : Z^3-(g 0 2)^3=b^3-x^3 := by
    dsimp [x,b,Z]
    linarith only [cross]
  change k*Z^2 < b^3 ∧ b^3 < 6*(T+1)*k*Z^2
  change k*Z^2 < Z^3-(g 0 2)^3 ∧ Z^3-(g 0 2)^3 ≤ 3*k*Z^2 at vr
  constructor
  · linarith only [vr.1,cubes,pow_pos xp 3]
  · have h := mul_lt_mul_of_pos_right blow (pow_pos bp 2)
    have j := mul_lt_mul_of_pos_left vl.1 (show 0 < 2*(T+1) by omega)
    have e := mul_le_mul_of_nonneg_left vr.2 (show 0 ≤ 2*(T+1) by omega)
    calc
      b^3 = b*b^2 := by ring
      _ < 2*(T+1)*(b-x)*b^2 := h
      _ = 2*(T+1)*((b-x)*b^2) := by ring
      _ < 2*(T+1)*(b^3-x^3) := j
      _ = 2*(T+1)*(Z^3-(g 0 2)^3) := by rw [cubes]
      _ ≤ 2*(T+1)*(3*k*Z^2) := e
      _ = _ := by ring

/-- A perpendicular adjacent step incident to the far corner controls
the whole opposite span together with any one first-pair step. -/
theorem span_of_incident {g : Grid ℤ} (hg : SortedRootGrid g) {T L : ℤ}
    (i : Fin 3) (step : g i 1-g i 0 ≤ T) (cross : g 2 2-g 1 2 ≤ L) :
    g 2 2-g 0 2 < 45*T*L := by
  let Z := g 2 2
  let a := g 2 1-g 2 0
  let d := Z-g 1 2
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have dp : 0 < d := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2))
  have aT : a ≤ T := bottom_step_le hg i step
  have tp := ap.trans_le aT
  have arm : (g 2 1)^3 ≤ 45*a*d*Z^2 :=
    one_incident hg (show (1:Fin 3)<2 by decide) (show (0:Fin 3)<1 by decide) (Or.inl rfl)
  have both : a*d ≤ T*L := mul_le_mul aT cross dp.le tp.le
  apply lt_of_mul_lt_mul_right _ (sq_nonneg Z)
  calc
    _ < (g 2 0)^3 := (span_scale hg i step).1
    _ ≤ (g 2 1)^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
      ((hg.2.2.1 2).monotone (show (0:Fin 3)≤1 by decide))
    _ ≤ 45*a*d*Z^2 := arm
    _ = (45*(a*d))*Z^2 := by ring
    _ ≤ (45*(T*L))*Z^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left both (by decide)) (sq_nonneg Z)
    _ = _ := by ring

/-- With even one bounded step, the critical quotient is comparable to
the square of the far span, with explicit polynomial constants. -/
theorem critical_quotient_span {g : Grid ℤ} (hg : SortedRootGrid g) {T : ℤ} (i : Fin 3)
    (step : g i 1-g i 0 ≤ T) :
    let Z := g 2 2
    let k := Z-g 0 2
    let H := g 2 1^3-g 2 0^3
    k^2*Z^4 < H^3 ∧ H^3 < 12348*T^9*(T+1)^2*k^2*Z^4 := by
  let Z := g 2 2
  let k := Z-g 0 2
  let b := g 2 0
  let H := g 2 1^3-b^3
  let a := g 2 1-b
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  have aT : a ≤ T := bottom_step_le hg i step
  have bp : 0 < b := hg.2.1 2 0
  have tp := ap.trans_le aT
  have zp : 0 < Z := hg.2.1 2 2
  have kp : 0 < k := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))
  have eq : H=(b+a)^3-b^3 := by dsimp [H,a]; ring
  obtain ⟨hl,hh,_⟩ := WholeSquareCriticalHeronNonzero.cube_gap_estimates
    (show 1 ≤ a from ap) aT bp.le le_rfl (show 1 ≤ b from bp) eq
  have base : b^2 ≤ H := (le_mul_of_one_le_left (sq_nonneg b)
    (show 1 ≤ 3*a by omega)).trans hl
  obtain ⟨lo,hi⟩ := span_scale hg i step
  change k*Z^2 < b^3 at lo
  change b^3 < 6*(T+1)*k*Z^2 at hi
  change k^2*Z^4 < H^3 ∧ H^3 < 12348*T^9*(T+1)^2*k^2*Z^4
  constructor
  · calc
      _ = (k*Z^2)^2 := by ring
      _ < (b^3)^2 := pow_lt_pow_left₀ lo (by positivity) (by decide)
      _ = (b^2)^3 := by ring
      _ ≤ H^3 := pow_le_pow_left₀ (sq_nonneg b) base 3
  · calc
      H^3 ≤ (7*T^3*b^2)^3 := pow_le_pow_left₀ ((sq_nonneg b).trans base) hh 3
      _ = 343*T^9*(b^3)^2 := by ring
      _ < 343*T^9*(6*(T+1)*k*Z^2)^2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hi (by positivity) (by decide)) (by positivity)
      _ = _ := by ring

/-- The nonzero and zero Heron branches give one polynomial in the
parallel-step cap and a single perpendicular adjacent-step cap. -/
theorem height_of_three_and_perpendicular {g : Grid ℤ} (hg : SortedRootGrid g) {T L : ℤ}
    (steps : ∀ i, g i 1-g i 0 ≤ T) (cross : g 2 2-g 1 2 ≤ L) :
    g 2 2 ≤ 175000000000000*(T+45*T*L)^71 :=
  WholeSquareCriticalGapPolynomial.bounded_steps hg steps (span_of_incident hg 2 (steps 2) cross).le

/-- Only one step on the first adjacent pair is needed if the
perpendicular adjacent step is bounded. -/
theorem height_of_one_and_perpendicular {g : Grid ℤ} (hg : SortedRootGrid g) {T L : ℤ}
    (i : Fin 3) (step : g i 1-g i 0 ≤ T) (cross : g 2 2-g 1 2 ≤ L) :
    g 2 2 ≤ WholeSquareCriticalGapPolynomial.coefficient*
      (12348*T^9*(T+1)^2*(45*T*L)^2)^355 := by
  let Z := g 2 2
  let k := Z-g 0 2
  let H := g 2 1^3-g 2 0^3
  let C := 12348*T^9*(T+1)^2*(45*T*L)^2
  have tp : 0 < T := (sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<1))).trans_le step
  have lp : 0 < L := (sub_pos.mpr (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2))).trans_le cross
  have kp : 0 < k := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))
  have sp := span_of_incident hg i step cross
  have quot := (critical_quotient_span hg i step).2
  change H^3 < 12348*T^9*(T+1)^2*k^2*Z^4 at quot
  have final : H^3 ≤ C*Z^4 := quot.le.trans (by
    dsimp [C]
    have k2 := pow_le_pow_left₀ kp.le sp.le 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 (by positivity))
      (pow_nonneg (hg.2.1 2 2).le 4))
  have ax : WholeSquarePrimitiveFiniteness.Axial g H := by
    refine ⟨0,1,by decide,Or.inl ?_⟩
    dsimp [H]
    linarith only [AxialSearch.rectangle hg 0 2 0 1]
  have c1 : 1 ≤ C := by change 0 < C; dsimp [C]; positivity
  exact WholeSquareCriticalGapPolynomial.height_bound hg c1 ax final

/-- Comparing just two ending roots is enough to propagate one small step
to all three parallel steps. -/
theorem steps_of_endpoint_ratio {g : Grid ℤ} (hg : SortedRootGrid g)
    {j l : Fin 3} (jl : j < l) (i : Fin 3) {T L : ℤ}
    (step : g i l-g i j ≤ T) (ratio : g i l ≤ L*g 0 l) :
    ∀ k, g k l-g k j ≤ 3*T*L^2 := by
  let H := g 0 l^3-g 0 j^3
  let a := g 0 l-g 0 j
  have pos := hg.2.1 0 l
  have tp : 0 < T := (sub_pos.mpr (hg.2.2.1 i jl)).trans_le step
  have hpos : 0 < g i l := hg.2.1 i l
  have low : a*(g 0 l)^2 < H := (gap_bounds (hg.2.1 0 j) (hg.2.2.1 0 jl)).1
  have high : H ≤ 3*T*(L*g 0 l)^2 := calc
    _ = (g i l)^3-(g i j)^3 := by
      unfold H
      linarith only [AxialSearch.rectangle hg 0 i j l]
    _ ≤ 3*(g i l-g i j)*(g i l)^2 := (gap_bounds (hg.2.1 i j) (hg.2.2.1 i jl)).2
    _ ≤ _ := by
      exact mul_le_mul (by linarith only [step]) (pow_le_pow_left₀ hpos.le ratio 2)
        (sq_nonneg _) (by positivity)
  have h : a ≤ 3*T*L^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos pos 2)
    calc
      _ ≤ H := low.le
      _ ≤ 3*T*(L*g 0 l)^2 := high
      _ = _ := by ring
  intro k
  obtain hk|hk : k=0 ∨ 0<k := by omega
  · simpa only [hk] using h
  · exact (parallel_strict hg hk jl).le.trans h

/-- Matching square classes of any two steps bound height without the far
span or endpoint comparability, for any pair of columns. -/
theorem height_of_square_pair {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i<k) (jl : j<l) {T q : ℤ}
    (step : g i l-g i j ≤ T) (square : q^2=(g i l-g i j)*(g k l-g k j)) :
    (g 2 2)^4 < T^21 := by
  let a := g i l-g i j
  let c := g k l-g k j
  let H := (g 0 l)^3-(g 0 j)^3
  have cp : 0 < c := sub_pos.mpr (hg.2.2.1 k jl)
  have ca : c < a := parallel_strict hg ik jl
  have ap := cp.trans ca
  have eq (r : Fin 3) : (g r j+(g r l-g r j))^3-(g r j)^3=H := by
    dsimp [H]
    linear_combination AxialSearch.rectangle hg 0 r j l
  have sq : |q|^2=a*c := by rw [sq_abs]; exact square
  have bound := WholeSquareCriticalHeron.square_pair_gap cp ca (hg.2.1 i j) (hg.2.1 k j)
    (abs_nonneg q) sq (eq i) (eq k)
  have hp : 0 < H := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
    (hg.2.2.1 0 jl))
  calc
    _ < H^3 := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg ⟨j,l,jl,Or.inl rfl⟩
    _ ≤ (a^7)^3 := pow_le_pow_left₀ hp.le bound 3
    _ = a^21 := by ring
    _ ≤ _ := pow_le_pow_left₀ ap.le step 21

/-- One complete outer row step in either earlier row suffices for
a cubic height bound. The vertical cube offset to the last row gives
a nonzero integral secant area. -/
theorem height_of_early_outer_step {g : Grid ℤ} (hg : SortedRootGrid g)
    {i : Fin 3} (i2 : i<2) {T : ℤ} (step : g i 2-g i 0 ≤ T) :
    3*g 2 2 < T^3 := by
  let x := g i
  let y := g 2
  let Z := g 2 2
  let V := (y 0)^3-(x 0)^3
  have x0 : 0 < x 0 := hg.2.1 i 0
  have y0 : 0 < y 0 := hg.2.1 2 0
  have xp : x 0 < x 1 := hg.2.2.1 i (by decide : (0:Fin 3)<1)
  have xq : x 1 < x 2 := hg.2.2.1 i (by decide : (1:Fin 3)<2)
  have xz : x 2 ≤ Z := ((hg.2.2.2.1 2) i2).le
  have zp : 0 < Z := hg.2.1 2 2
  have t0 : 0 ≤ T := (sub_nonneg.mpr (xp.trans xq).le).trans step
  have vp : 0 < V := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
    ((hg.2.2.2.1 0) i2))
  have offset (j : Fin 3) : (y j)^3=(x j)^3+V := by
    dsimp [x,y,V]
    linarith only [AxialSearch.rectangle hg i 2 0 j]
  obtain ⟨pos,dvd,bound⟩ := WholeSquareSecantArea.secant_area
    (hg.2.2.1 i) (hg.2.2.1 2) x0 y0 vp offset
  have pair : (x 1-x 0)*(x 2-x 1) ≤ T^2 := by
    rw [pow_two]
    have a : x 1-x 0 ≤ T := by change x 2-x 0 ≤ T at step; omega
    have b : x 2-x 1 ≤ T := by change x 2-x 0 ≤ T at step; omega
    exact mul_le_mul a b (sub_nonneg.mpr xq.le) t0
  have norm : (x 2)^2-(x 0)^2 ≤ 2*T*Z := calc
    _ = (x 2-x 0)*(x 2+x 0) := by ring
    _ ≤ T*(2*Z) := mul_le_mul step (by omega) (by omega) t0
    _ = _ := by ring
  have h : 6*Z^2 < 2*T^3*Z := calc
    _ ≤ WholeSquareSecantArea.area x y*Z^2 := mul_le_mul_of_nonneg_right
      (Int.le_of_dvd pos dvd) (sq_nonneg Z)
    _ < (x 1-x 0)*(x 2-x 1)*((x 2)^2-(x 0)^2) := bound
    _ ≤ T^2*(2*T*Z) := by
      apply mul_le_mul pair norm _ (sq_nonneg T)
      exact sub_nonneg.mpr (pow_le_pow_left₀ x0.le (xp.trans xq).le 2)
    _ = _ := by ring
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*Z by omega)
  nlinarith only [h]

#print axioms parallel_strict
#print axioms span_scale
#print axioms span_of_incident
#print axioms critical_quotient_span
#print axioms height_of_three_and_perpendicular
#print axioms height_of_one_and_perpendicular
#print axioms steps_of_endpoint_ratio
#print axioms height_of_square_pair
#print axioms height_of_early_outer_step

end OMA.SemiMagicCubes.WholeSquareParallelNoSpan
