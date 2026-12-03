import WholeSquareFarArmStepsAdaptive
import WholeSquarePrimitiveFiniteness

/-! Arithmetic at the critical axial gap scale, using the ninth cube. -/
namespace OMA.SemiMagicCubes.WholeSquareWideArithmetic

open ResearchClaims WholeSquareFarArmSteps WholeSquarePrimitiveFiniteness

private theorem cube_mono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem side_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < stepH g 0 1 ∧ 0 < stepV g 0 1 ∧
      0 < stepH g 1 2 ∧ 0 < stepV g 1 2 :=
  ⟨sub_pos.mpr (hg.2.2.1 2 (by decide)), sub_pos.mpr (hg.2.2.2.1 2 (by decide)),
    sub_pos.mpr (hg.2.2.1 2 (by decide)), sub_pos.mpr (hg.2.2.2.1 2 (by decide))⟩

/-- The first vertical gap controls the entire perpendicular far span,
via the ninth-cube equation at the upper left entry. -/
theorem critical_span_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    (stepV g 0 1)^3*(stepH g 0 2)^2*(height g)^4 < (gapV g 0 1)^3 := by
  let Z := height g
  let V := farV g 1
  let q := stepV g 0 1
  let k := stepH g 0 2
  have qp : 0 < q := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have kp : 0 < k := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have vz : farV g 0 ≤ V := (hg.2.2.2.1 2).monotone (by decide)
  have short : k*Z^2 < Z^3-(farH g 0)^3 :=
    (gap_bounds (hg.2.1 2 0) (hg.2.2.1 2 (show (0:Fin 3)<2 by decide))).1
  have e := ninth_cube hg 0 0
  have upper : k*Z^2 < V^3 := by
    change (farH g 0)^3+(farV g 0)^3=Z^3+(g 0 0)^3 at e
    have cubes := cube_mono.monotone vz
    linarith only [short,cubes,e,pow_pos (hg.2.1 0 0) 3]
  have low : q*V^2 < gapV g 0 1 :=
    (gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide))).1
  calc
    _ = q^3*(k*Z^2)^2 := by dsimp only [q,k,Z]; ring
    _ ≤ q^3*(V^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper.le 2)
        (pow_nonneg qp.le 3)
    _ = (q*V^2)^3 := by ring
    _ < _ := cube_mono low

/-- The explicit loss in the mixed step product is enough to use the
prior incident-arm cap at the critical exponent. -/
theorem vertical_critical_steps {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (cap : (gapV g 0 1)^3 ≤ C*(height g)^4) :
    stepV g 0 1 ≤ C ∧ stepH g 1 2 ≤ C := by
  let b := stepV g 0 1
  let k := stepH g 0 2
  have h := (critical_span_product hg).trans_le cap
  change b^3*k^2*(height g)^4 < C*(height g)^4 at h
  have bp : 1 ≤ b := (side_steps hg).2.1
  have kp : 1 ≤ k := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have prod := lt_of_mul_lt_mul_right h
    (pow_nonneg (show 0 ≤ height g from (hg.2.1 2 2).le) 4)
  have b3 : b ≤ b^3 := by simpa using pow_le_pow_right₀ bp (show 1 ≤ 3 by decide)
  have k2 : k ≤ k^2 := by simpa using pow_le_pow_right₀ kp (show 1 ≤ 2 by decide)
  have lo : b ≤ b^3*k^2 := calc
    _ ≤ b^3 := b3
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (kp.trans k2)
  have lo' : k ≤ b^3*k^2 := calc
    _ ≤ k^2 := k2
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (bp.trans b3)
  have subspan : stepH g 1 2 ≤ k := by
    have order := hg.2.2.1 2 (show (0:Fin 3)<1 by decide)
    dsimp [k,stepH,farH]
    omega
  exact ⟨(lo.trans_lt prod).le,(subspan.trans (lo'.trans_lt prod).le)⟩

private theorem to_far_vertical {g : Grid ℤ} (hg : SortedRootGrid g) (j k : Fin 3) :
    g k 0^3-g j 0^3 = gapV g j k := by
  unfold gapV farV
  linarith only [AxialSearch.rectangle hg j k 0 2]

private theorem horizontal_axial_bound {C B : ℤ}
    (first : ∀ g : Grid ℤ, SortedRootGrid g →
      (gapH g 0 1)^3 ≤ C*(height g)^4 → height g ≤ B)
    {g : Grid ℤ} (hg : SortedRootGrid g) {j k : Fin 3} (jk : j < k)
    (cap : (g 0 k^3-g 0 j^3)^3 ≤ C*(height g)^4) :
    height g ≤ max C B := by
  by_cases hk : k = 2
  · subst k
    have t : g 2 2^2 < g 2 2^3-g 2 j^3 :=
      AxialSearch.square_lt_cube_gap (hg.2.1 2 j) (hg.2.2.1 2 jk)
    have h : (height g)^6 < C*(height g)^4 := calc
      _ = ((height g)^2)^3 := by ring
      _ < (g 2 2^3-g 2 j^3)^3 := cube_mono t
      _ = (g 0 2^3-g 0 j^3)^3 := by
        congr 1
        linarith only [AxialSearch.rectangle hg 0 2 j 2]
      _ ≤ _ := cap
    have pos : 1 ≤ height g := hg.2.1 2 2
    have q : (height g)^2 < C := lt_of_mul_lt_mul_right
      (show (height g)^2*(height g)^4 < C*(height g)^4 by rwa [← pow_add] )
      (pow_nonneg (zero_le_one.trans pos) 4)
    have hd : height g ≤ (height g)^2 := by
      simpa using pow_le_pow_right₀ pos (show 1 ≤ 2 by decide)
    exact (hd.trans q.le).trans (le_max_left _ _)
  · have e : j = 0 ∧ k = 1 := by omega
    obtain ⟨rfl,rfl⟩ := e
    let gt : Grid ℤ := fun i j => g j i
    have ht : SortedRootGrid gt := AxialSearch.transpose_grid hg
    have e : g 0 1^3-g 0 0^3 = gapH g 0 1 := to_far_vertical ht 0 1
    rw [e] at cap
    exact (first g hg cap).trans (le_max_right _ _)

/-- It suffices to bound the height for the first horizontal gap.
The transposed gap uses the same bound, and gaps ending at index 2
have a direct integer-spacing cutoff. -/
theorem height_of_critical_gap_of_first {C B : ℤ}
    (first : ∀ g : Grid ℤ, SortedRootGrid g →
      (gapH g 0 1)^3 ≤ C*(height g)^4 → height g ≤ B)
    {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H)
    (cap : H^3 ≤ C*(height g)^4) : height g ≤ max C B := by
  obtain ⟨j,k,jk,rfl|rfl⟩ := axis
  · exact horizontal_axial_bound first hg jk cap
  · exact horizontal_axial_bound first (g := fun i j => g j i) (AxialSearch.transpose_grid hg) jk cap

/-- A fixed bound on the critical gap ratio suffices on any of the six
axial gaps, without fixing its position or assuming primitivity. -/
theorem height_of_critical_gap (par : ParallelCap) {C : ℤ} (cp : 0 < C) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g → ∀ H : ℤ, Axial g H →
      H^3 ≤ C*(height g)^4 → height g ≤ B := by
  obtain ⟨B,hB⟩ := bounded_incident par cp
  refine ⟨max C B, fun _ hg _ axis cap => height_of_critical_gap_of_first ?_ hg axis cap⟩
  intro g hg cap
  let gt : Grid ℤ := fun i j => g j i
  have ht : SortedRootGrid gt := AxialSearch.transpose_grid hg
  obtain ⟨h,v⟩ := vertical_critical_steps ht cap
  exact hB g hg 1 0 1 (by decide) (by decide) h v

/-- The constant can be fixed while the choice of gap varies with the grid. -/
theorem finite_of_critical_gap (par : ParallelCap) {C : ℤ} (cp : 0 < C)
    (small : ∀ g ∈ candidates, ∃ H, Axial g H ∧ H^3 ≤ C*(height g)^4) :
    candidates.Finite := by
  obtain ⟨B,hB⟩ := height_of_critical_gap par cp
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) B}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  intro g hg i j
  obtain ⟨H,axis,h⟩ := small g hg
  have row := (hg.1.2.2.1 i).monotone (show j≤2 by omega)
  have col := (hg.1.2.2.2.1 2).monotone (show i≤2 by omega)
  exact ⟨hg.1.2.1 i j,(row.trans col).trans (hB g hg.1 H axis h)⟩

/-- The ninth cube supplies a positive correction to the squared norm:
the correction controls the square of the smaller side. -/
theorem squared_ninth {U V Z : ℤ} (vp : 0 ≤ V) (vu : V ≤ U) (zp : 0 ≤ Z)
    (ninth : Z^3 ≤ U^3+V^3) :
    3*Z^2 ≤ 3*U^2+2*V^2 := by
  have up : 0 ≤ U := vp.trans vu
  have left : (Z^3)^2 ≤ (U^3+V^3)^2 :=
    pow_le_pow_left₀ (pow_nonneg zp 3) ninth 2
  have e1 : 0 ≤ 54*U^3*V^2*(U-V) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr vu)
  have e2 : 0 ≤ 36*(U^2-V^2)*V^4 :=
    mul_nonneg (mul_nonneg (by decide) (sub_nonneg.mpr (pow_le_pow_left₀ vp vu 2)))
      (by positivity)
  have right : 27*(U^3+V^3)^2 ≤ (3*U^2+2*V^2)^3 := by
    nlinarith only [e1,e2,pow_nonneg vp 6]
  apply cube_mono.le_iff_le.mp
  calc
    _ = 27*(Z^3)^2 := by ring
    _ ≤ 27*(U^3+V^3)^2 := mul_le_mul_of_nonneg_left left (by decide)
    _ ≤ _ := right

/-- The exact correction to the quadratic leading term of the two chords is removed in this surplus. -/
def surplus (g : Grid ℤ) : ℤ :=
  3*(stepH g 0 1*(farH g 1)^2+stepV g 0 1*(farV g 1)^2-
    min (stepH g 0 1) (stepV g 0 1)*(height g)^2)

private theorem vertical_gap_le_surplus {g : Grid ℤ} (hg : SortedRootGrid g)
    (vu : farV g 1 ≤ farH g 1) :
    gapV g 0 1 ≤ 3*surplus g := by
  let U := farH g 1
  let V := farV g 1
  let Z := height g
  let a := stepH g 0 1
  let b := stepV g 0 1
  let m := min a b
  obtain ⟨ap,bp,_,_⟩ := side_steps hg
  have mp : 0 ≤ m := le_min ap.le bp.le
  have vp : 0 ≤ V := (hg.2.1 1 2).le
  have us := pow_le_pow_left₀ vp vu 2
  have ninth : Z^3 ≤ U^3+V^3 := by
    rw [ninth_cube hg 1 1]
    exact le_add_of_nonneg_right (pow_nonneg (hg.2.1 1 1).le 3)
  have e := squared_ninth vp vu (show 0 ≤ Z from (hg.2.1 2 2).le) ninth
  have em := mul_le_mul_of_nonneg_left e mp
  have ea := mul_nonneg (sub_nonneg.mpr (min_le_left a b)) (sq_nonneg U)
  have eb := mul_nonneg (sub_nonneg.mpr (min_le_right a b)) (sq_nonneg V)
  have cap : gapV g 0 1 ≤ 3*b*V^2 :=
    (gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide))).2
  change gapV g 0 1 ≤ 3*(3*(a*U^2+b*V^2-m*Z^2))
  nlinarith only [em,ea,eb,cap]

/-- At the critical scale the centered two-arm surplus bounds the height
even when the two steps themselves are unrestricted. -/
theorem height_of_critical_surplus (par : ParallelCap) {C : ℤ} (cp : 0 < C) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      (surplus g)^3 ≤ C*(height g)^4 → height g ≤ B := by
  obtain ⟨B,hB⟩ := height_of_critical_gap par (show 0 < 27*C by positivity)
  refine ⟨B,?_⟩
  have aux {g : Grid ℤ} (hg : SortedRootGrid g) (vu : farV g 1 ≤ farH g 1)
      (cap : (surplus g)^3 ≤ C*(height g)^4) : height g ≤ B := by
    apply hB g hg (gapV g 0 1)
    · exact ⟨0,1,by decide,Or.inr (to_far_vertical hg 0 1).symm⟩
    · calc
        _ ≤ (3*surplus g)^3 := cube_mono.monotone (vertical_gap_le_surplus hg vu)
        _ = 27*(surplus g)^3 := by ring
        _ ≤ 27*(C*(height g)^4) := mul_le_mul_of_nonneg_left cap (by decide)
        _ = _ := by ring
  intro g hg cap
  rcases le_total (farV g 1) (farH g 1) with vu | uv
  · exact aux hg vu cap
  · apply aux (g := fun i j => g j i) (AxialSearch.transpose_grid hg) uv
    simpa only [surplus,stepH,stepV,farH,farV,height,add_comm,min_comm] using cap

/-- At the minimal corner-size scale one bounded local step suffices.
Neither of the initial far steps is assumed bounded. -/
theorem height_of_critical_corner (par : ParallelCap) {D K : ℤ}
    (dp : 0 < D) (kp : 0 < K) :
    ∃ B : ℤ, ∀ g : Grid ℤ, SortedRootGrid g →
      (corner g 1 1)^3 ≤ D*(height g)^2 →
      (∃ i : Fin 3, i ≤ 1 ∧ (g i 1-g i 0 ≤ K ∨ g 1 i-g 0 i ≤ K)) →
      height g ≤ B := by
  obtain ⟨B,hB⟩ := height_of_critical_gap par (show 0 < 27*K^3*D^2 by positivity)
  refine ⟨B,?_⟩
  have aux {g : Grid ℤ} (hg : SortedRootGrid g)
      (cap : (corner g 1 1)^3 ≤ D*(height g)^2)
      {i : Fin 3} (i1 : i ≤ 1) (step : g i 1-g i 0 ≤ K) : height g ≤ B := by
    let d := corner g 1 1
    let Z := height g
    have ip : 0 < g i 1 := hg.2.1 i 1
    have id : g i 1 ≤ d := (hg.2.2.2.1 1).monotone i1
    have gap : g i 1^3-g i 0^3 ≤ 3*K*d^2 := calc
      _ ≤ 3*(g i 1-g i 0)*(g i 1)^2 :=
        (gap_bounds (hg.2.1 i 0) (hg.2.2.1 i (show (0:Fin 3)<1 by decide))).2
      _ ≤ _ := by gcongr
    have first : g 0 1^3-g 0 0^3 ≤ 3*K*d^2 := by
      linarith only [gap,AxialSearch.rectangle hg 0 i 0 1]
    have hc : (d^3)^2 ≤ (D*Z^2)^2 :=
      pow_le_pow_left₀ (pow_nonneg (hg.2.1 1 1).le 3) cap 2
    apply hB g hg (g 0 1^3-g 0 0^3) ⟨0,1,by decide,Or.inl rfl⟩
    calc
      _ ≤ (3*K*d^2)^3 := cube_mono.monotone first
      _ = 27*K^3*(d^3)^2 := by ring
      _ ≤ 27*K^3*(D*Z^2)^2 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by dsimp only [Z]; ring
  rintro g hg cap ⟨i,i1,h | h⟩
  · exact aux hg cap i1 h
  · exact aux (g := fun i j => g j i) (AxialSearch.transpose_grid hg) cap i1 h

#print axioms critical_span_product
#print axioms vertical_critical_steps
#print axioms height_of_critical_gap_of_first
#print axioms height_of_critical_gap
#print axioms finite_of_critical_gap
#print axioms squared_ninth
#print axioms height_of_critical_surplus
#print axioms height_of_critical_corner

end OMA.SemiMagicCubes.WholeSquareWideArithmetic
