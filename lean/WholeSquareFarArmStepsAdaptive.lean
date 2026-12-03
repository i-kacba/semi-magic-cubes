import WholeSquareFarArmStepsLeading
import WholeSquareFarArmStepsControl

/-! Changing the chosen adjacent arms and detecting when this reaches the
already bounded incident case. -/
namespace OMA.SemiMagicCubes.WholeSquareFarArmSteps

open ResearchClaims

abbrev ParallelCap :=
  ∀ K : ℤ, 0 < K → ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
    ∀ j l : Fin 3, j < l → (∀ t, g t l-g t j ≤ K) → height g ≤ B

theorem bounded_incident (par : ParallelCap) {K : ℤ} (kp : 0 < K) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → ∀ i j l : Fin 3, i < 2 → j < l →
      stepH g j l ≤ K → stepV g i 2 ≤ K → height g ≤ B := by
  let M := 12*K*(45*K*K)
  let L := 100*M^6
  obtain ⟨B,hB⟩ := par (3*K*L) (by dsimp [L,M]; positivity)
  refine ⟨max (max (L^2) (M^21)) B, ?_⟩
  intro g hg i j l ik jl ah av
  let a := stepH g j l
  let b := stepV g i 2
  let m := 12*a*(45*a*b)
  let l' := 100*m^6
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 jl)
  have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 2 ik)
  have mm : m ≤ M := by dsimp [m,M]; gcongr
  have ll : l' ≤ L := by
    dsimp [l',L]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [m]; positivity) mm 6) (by decide)
  have h := one_incident_three_steps hg ik jl
  change height g ≤ max (l'^2) (m^21) ∨ ∀ t : Fin 3, g t l-g t j ≤ 3*a*l' at h
  rcases h with low | steps
  · have lo : max (l'^2) (m^21) ≤ max (L^2) (M^21) :=
      max_le_max (pow_le_pow_left₀ (by dsimp [l']; positivity) ll 2)
        (pow_le_pow_left₀ (by dsimp [m]; positivity) mm 21)
    exact low.trans (lo.trans (le_max_left _ _))
  · have cmp : 3*a*l' ≤ 3*K*L := by
      exact mul_le_mul (by nlinarith only [ah]) ll (by dsimp [l']; positivity) (by positivity)
    exact (hB g hg j l jl (fun t => (steps t).trans cmp)).trans (le_max_right _ _)

/-- The shortest possible incident step on either axis joins indices 1 and 2. -/
theorem incident_choice_iff {g : Grid ℤ} (hg : SortedRootGrid g) {K : ℤ}
    (a : stepH g 0 1 ≤ K) (b : stepV g 0 1 ≤ K) :
    (∃ i k j l : Fin 3, i < k ∧ j < l ∧ (k = 2 ∨ l = 2) ∧
      stepH g j l ≤ K ∧ stepV g i k ≤ K) ↔ stepH g 1 2 ≤ K ∨ stepV g 1 2 ≤ K := by
  constructor
  · rintro ⟨i,k,j,l,ik,jl,meet,h,v⟩
    rcases meet with rfl | rfl
    · right
      have lo := (hg.2.2.2.1 2).monotone (show i ≤ 1 by omega)
      unfold stepV farV at v ⊢
      omega
    · left
      have lo := (hg.2.2.1 2).monotone (show j ≤ 1 by omega)
      unfold stepH farH at h ⊢
      omega
  · rintro (h | v)
    · exact ⟨0,1,1,2,by decide,by decide,Or.inr rfl,h,b⟩
    · exact ⟨1,2,0,1,by decide,by decide,Or.inl rfl,a,v⟩

theorem bounded_reselection (par : ParallelCap) {K : ℤ} (kp : 0 < K) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      stepH g 0 1 ≤ K → stepV g 0 1 ≤ K →
      (stepH g 1 2 ≤ K ∨ stepV g 1 2 ≤ K) → height g ≤ B := by
  obtain ⟨B,hB⟩ := bounded_incident par kp
  refine ⟨B,?_⟩
  intro g hg a b meet
  rcases meet with h | v
  · have tr : SortedRootGrid (fun i j => g j i) := AxialSearch.transpose_grid hg
    exact hB (fun i j => g j i) tr 1 0 1 (by decide) (by decide) b h
  · exact hB _ hg 1 0 1 (by decide) (by decide) a v

theorem outside_gap_bounds {g : Grid ℤ} (hg : SortedRootGrid g) :
    stepV g 1 2*(height g)^2 < (farH g 1)^3-(corner g 1 1)^3 ∧
    stepH g 1 2*(height g)^2 < (farV g 1)^3-(corner g 1 1)^3 := by
  have h := ninth_cube hg 1 1
  have v := (gap_bounds (hg.2.1 1 2) (hg.2.2.2.1 2 (show (1:Fin 3)<2 by decide))).1
  have w := (gap_bounds (hg.2.1 2 1) (hg.2.2.1 2 (show (1:Fin 3)<2 by decide))).1
  dsimp [stepV,stepH,farV,farH,height,corner] at h ⊢
  constructor <;> linarith only [v,w,h]

/-- A side endpoint comparable to the small corner gives a bounded
alternative incident step on the perpendicular axis. -/
theorem reselect_of_aspect {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℤ} (lp : 0 < L)
    (aspect : farH g 1 ≤ L*corner g 1 1) :
    stepV g 1 2 ≤ 45*stepH g 0 1*stepV g 0 1*L^5 := by
  let a := stepH g 0 1
  let b := stepV g 0 1
  let U := farH g 1
  let V := farV g 1
  let d := corner g 1 1
  let Z := height g
  let C := 45*a*b
  have dp : 0 < d := hg.2.1 1 1
  have up : 0 < U := hg.2.1 2 1
  have vp : 0 < V := hg.2.1 1 2
  have zp : 0 < Z := hg.2.1 2 2
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have vz : V ≤ Z := (hg.2.2.2.1 2).monotone (by decide)
  have hs : d^5 ≤ C*(L*d)^2*Z^2 := (far_arm_product hg
    (show (0:Fin 3)<1 by decide) (show (0:Fin 3)<1 by decide)).trans (by
      change C*U^2*V^2 ≤ C*(L*d)^2*Z^2
      gcongr)
  have vol : d^3 ≤ C*L^2*Z^2 := by
    apply le_of_mul_le_mul_right ?_ (pow_pos dp 2)
    calc
      _ = d^5 := by ring
      _ ≤ C*(L*d)^2*Z^2 := hs
      _ = _ := by ring
  have ub : U^3 ≤ C*L^5*Z^2 := calc
    _ ≤ (L*d)^3 := pow_le_pow_left₀ up.le aspect 3
    _ = L^3*d^3 := by ring
    _ ≤ L^3*(C*L^2*Z^2) := mul_le_mul_of_nonneg_left vol (by positivity)
    _ = _ := by ring
  apply le_of_mul_le_mul_right ?_ (pow_pos zp 2)
  exact (outside_gap_bounds hg).1.le.trans (by
    change U^3-d^3 ≤ C*L^5*Z^2
    linarith only [ub,pow_pos dp 3])

/-- Bounded fixed disjoint steps together with one quadratic outside gap
already suffice for an effective height cutoff. -/
theorem height_of_quadratic_outside (par : ParallelCap) {K : ℤ} (kp : 0 < K) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      stepH g 0 1 ≤ K → stepV g 0 1 ≤ K →
      (gapH g 1 2 ≤ K*(height g)^2 ∨ gapV g 1 2 ≤ K*(height g)^2) → height g ≤ B := by
  obtain ⟨B,hB⟩ := bounded_reselection par kp
  refine ⟨B,?_⟩
  intro g hg h v inc
  have zp : 0 < height g := hg.2.1 2 2
  apply hB g hg h v
  rcases inc with ah | av
  · left
    apply le_of_mul_le_mul_right ?_ (pow_pos zp 2)
    exact ((gap_bounds (hg.2.1 2 1) (hg.2.2.1 2 (show (1:Fin 3)<2 by decide))).1.le).trans ah
  · right
    apply le_of_mul_le_mul_right ?_ (pow_pos zp 2)
    exact ((gap_bounds (hg.2.1 1 2) (hg.2.2.2.1 2 (show (1:Fin 3)<2 by decide))).1.le).trans av


/-- A bounded local increment in either of the first two rows forces a
bounded alternative vertical far step. -/
theorem reselect_of_low_horizontal {g : Grid ℤ} (hg : SortedRootGrid g) {K : ℤ}
    (kp : 0 < K) {i : Fin 3} (ir : i ≤ 1) (small : g i 1-g i 0 ≤ K) :
    stepV g 1 2 ≤ 45*stepH g 0 1*stepV g 0 1*(3*K)^5 := by
  let d := corner g 1 1
  let U := farH g 1
  let s := g i 1-g i 0
  have up : 0 < U := hg.2.1 2 1
  have dp : 0 < d := hg.2.1 1 1
  have du : d ≤ U := (hg.2.2.2.1 1).monotone (by decide)
  have ep : 0 < g i 1 := hg.2.1 i 1
  have ed : g i 1 ≤ d := (hg.2.2.2.1 1).monotone ir
  have sp : 0 < s := sub_pos.mpr (hg.2.2.1 i (by decide))
  have gstep := (gap_bounds (hg.2.1 i 0) (hg.2.2.1 i (show (0:Fin 3)<1 by decide))).2
  have lo := AxialSearch.square_lt_cube_gap (hg.2.1 2 0) (hg.2.2.1 2 (show (0:Fin 3)<1 by decide))
  have bound : U^2 < 3*K*d^2 := by
    have e : g i 1^3-g i 0^3 ≤ 3*K*d^2 := calc
      _ ≤ 3*s*(g i 1)^2 := gstep
      _ ≤ 3*K*d^2 := by gcongr
    change U^2 < U^3-g 2 0^3 at lo
    have rect := AxialSearch.rectangle hg i 2 0 1
    change g i 0^3+U^3=g 2 0^3+g i 1^3 at rect
    linarith only [lo,e,rect]
  apply reselect_of_aspect hg (by omega)
  change U ≤ (3*K)*d
  by_contra! h
  have r₁ := mul_lt_mul_of_pos_right h up
  have r₂ := mul_le_mul_of_nonneg_left du (show 0 ≤ 3*K*d by positivity)
  nlinarith only [r₁,r₂,bound]

theorem height_of_bounded_low_step (par : ParallelCap) {K : ℤ} (kp : 0 < K) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      stepH g 0 1 ≤ K → stepV g 0 1 ≤ K →
      (∃ i : Fin 3, i ≤ 1 ∧ (g i 1-g i 0 ≤ K ∨ g 1 i-g 0 i ≤ K)) → height g ≤ B := by
  let J := K+45*K*K*(3*K)^5
  have kj : K ≤ J := by dsimp [J]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨B,hB⟩ := bounded_reselection par (kp.trans_le kj)
  refine ⟨B,?_⟩
  rintro g hg h v ⟨i,hi,lo | lo⟩
  · apply hB g hg (h.trans kj) (v.trans kj)
    right
    have bound := reselect_of_low_horizontal hg kp hi lo
    exact bound.trans (by
      have ap : 0 < stepH g 0 1 := sub_pos.mpr (hg.2.2.1 2 (by decide))
      have bp : 0 < stepV g 0 1 := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
      have q : 45*stepH g 0 1*stepV g 0 1*(3*K)^5 ≤ 45*K*K*(3*K)^5 := by gcongr
      exact q.trans (le_add_of_nonneg_left kp.le))
  · apply hB g hg (h.trans kj) (v.trans kj)
    left
    have tr : SortedRootGrid (fun i j => g j i) := AxialSearch.transpose_grid hg
    have bound := reselect_of_low_horizontal tr kp hi lo
    change stepH g 1 2 ≤ 45*stepV g 0 1*stepH g 0 1*(3*K)^5 at bound
    exact bound.trans (by
      have ap : 0 < stepH g 0 1 := sub_pos.mpr (hg.2.2.1 2 (by decide))
      have bp : 0 < stepV g 0 1 := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
      have q : 45*stepV g 0 1*stepH g 0 1*(3*K)^5 ≤ 45*K*K*(3*K)^5 := by gcongr
      exact q.trans (le_add_of_nonneg_left kp.le))

/-- The two last steps grow in the same five-cube control as the height. -/
theorem five_cube_complements {t Z : ℤ} (ht : 40 ≤ t) (zp : 4*t < Z)
    (dl : 0 < WholeSquareFarArmStepsControl.D t Z)
    (du : WholeSquareFarArmStepsControl.D t Z < 225*t^2) :
    t < 4*(Z-4*t) ∧ t < 4*(Z-3*t) := by
  have tp : 0 < t := by omega
  have Zp : 0 < Z := by omega
  have Zl : Z < 5*t := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    unfold WholeSquareFarArmStepsControl.D at dl
    nlinarith only [dl,pow_pos tp 3]
  have zsq := pow_le_pow_left₀ Zp.le Zl.le 2
  have cap := (gap_bounds (show 0 < 4*t by omega) zp).2
  have h : (27*t-225)*t^2 < (75*(Z-4*t))*t^2 := by
    have b := mul_le_mul_of_nonneg_left zsq (show 0 ≤ 3*(Z-4*t) by omega)
    unfold WholeSquareFarArmStepsControl.D at du
    nlinarith only [du,cap,b]
  have h' := lt_of_mul_lt_mul_right h (sq_nonneg t)
  constructor <;> omega


/-- The gap ratio in the same control varies strictly with its parameter. -/
theorem five_cube_ratio_decreases {s t : ℤ} (hs : 40 ≤ s) (st : s < t) :
    WholeSquareFarArmStepsControl.B t*WholeSquareFarArmStepsControl.A s <
      WholeSquareFarArmStepsControl.B s*WholeSquareFarArmStepsControl.A t := by
  have sp : 0 < s := by omega
  have tp : 0 < t := by omega
  have e : -108*s*t+21*(s+t)-3 < 0 := by
    nlinarith only [mul_nonneg sp.le (show 0 ≤ t-1 by omega),
      mul_nonneg tp.le (show 0 ≤ s-1 by omega),sp,tp]
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr st) e
  unfold WholeSquareFarArmStepsControl.A WholeSquareFarArmStepsControl.B
  nlinarith only [h]

#print axioms bounded_incident
#print axioms incident_choice_iff
#print axioms bounded_reselection
#print axioms outside_gap_bounds
#print axioms reselect_of_aspect
#print axioms height_of_quadratic_outside
#print axioms reselect_of_low_horizontal
#print axioms height_of_bounded_low_step
#print axioms five_cube_complements
#print axioms five_cube_ratio_decreases
end OMA.SemiMagicCubes.WholeSquareFarArmSteps
