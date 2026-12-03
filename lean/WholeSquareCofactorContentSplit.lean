import WholeSquareSplitCofactorPhase
import WholeSquareOmittedGapAxis
import WholeSquareCofactorPivot
import WholeSquareOuterSlopeAdaptiveSigns

/-! The after-inert cofactor on and off the support of the six-gap gcd. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorContentSplit

open ResearchClaims
open SixGaps (gap transpose gapProduct)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareUncreditedGap (Q_pos Q_eq B_dvd_delta selectedPart_depth)
open WholeSquareOmittedGapAxis (axisContent axis_factor axisPart parts_coprime)
open WholeSquareSplitPhase (selectedPart)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareOuterSlopeAdaptiveDepth (N raw credit cubeSpan frame_balance)
open scoped BigOperators Classical

abbrev I := Fin 3

def G0 (g : Grid ℤ) : ℕ := Int.gcd (axisContent g) (axisContent (transpose g))

theorem content_dvd_iff (g : Grid ℤ) (d : ℤ) :
    d ∣ (G0 g : ℤ) ↔ (∀ i, d ∣ gap g i) ∧ (∀ j, d ∣ gap (transpose g) j) := by
  constructor
  · intro h
    have ax (f : Grid ℤ) (q : d ∣ axisContent f) (i : I) : d ∣ gap f i :=
      q.trans ⟨axisPart f i, (axis_factor f i).symm⟩
    exact ⟨ax g (h.trans (Int.gcd_dvd_left _ _)),
      ax (transpose g) (h.trans (Int.gcd_dvd_right _ _))⟩
  · rintro ⟨a,b⟩
    exact Int.dvd_coe_gcd (Int.dvd_coe_gcd (a 0) (a 2)) (Int.dvd_coe_gcd (b 0) (b 2))

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < G0 g := by
  have a : 0 < Int.gcd (gap g 0) (gap g 2) :=
    Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg 0).1.ne'
  exact Int.gcd_pos_of_ne_zero_left _ (Int.natCast_ne_zero.mpr a.ne')

def supported (g : Grid ℤ) (E : ℤ) : ℤ := selectedPart E (G0 g).primeFactors

def outside (g : Grid ℤ) (E : ℤ) : ℤ :=
  selectedPart E (E.natAbs.primeFactors \ (G0 g).primeFactors)

private theorem selected_pos {T : Finset ℕ} (a : ℤ) (hp : ∀ p ∈ T, p.Prime) :
    0 < selectedPart a T :=
  Finset.prod_pos fun p pm => pow_pos (Int.natCast_pos.mpr (hp p pm).pos) _

theorem content_split {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    0 < supported g (afterInert g S) ∧ 0 < outside g (afterInert g S) ∧
      supported g (afterInert g S) * outside g (afterInert g S) = afterInert g S := by
  exact ⟨selected_pos _ (fun _ => Nat.prime_of_mem_primeFactors),
    selected_pos _ (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1),
    WholeSquareSplitCofactorPhase.selected_factor (Q_pos hg S) _
      (fun _ => Nat.prime_of_mem_primeFactors)⟩

theorem support_depth {g : Grid ℤ} (hg : SortedRootGrid g) {E : ℤ} (ep : 0 < E)
    (p : ℕ) [hp : Fact p.Prime] :
    padicValInt p (supported g E) = (if p ∣ G0 g then padicValInt p E else 0) ∧
    padicValInt p (outside g E) = (if p ∣ G0 g then 0 else padicValInt p E) := by
  have mem : p ∈ (G0 g).primeFactors ↔ p ∣ G0 g := by
    simp [Nat.mem_primeFactors, hp.out, (content_pos hg).ne']
  have ex (hn : p ∉ E.natAbs.primeFactors) : padicValInt p E = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    exact hn (Nat.mem_primeFactors.mpr ⟨hp.out, by simpa using Int.natAbs_dvd_natAbs.mpr h,
      Int.natAbs_ne_zero.mpr ep.ne'⟩)
  unfold supported outside
  rw [selectedPart_depth _ _ (fun _ => Nat.prime_of_mem_primeFactors),
    selectedPart_depth _ _ (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1)]
  simp only [Finset.mem_sdiff,mem]
  by_cases a : p ∣ G0 g
  · simp [a]
  by_cases b : p ∈ E.natAbs.primeFactors
  · simp [a,b]
  · simp [a,b,ex b]

theorem supported_one (g : Grid ℤ) (E : ℤ) (h : G0 g = 1) : supported g E = 1 := by
  simp [supported, selectedPart, h]

theorem cofactor_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    afterInert g S ∣ gapProduct g := by
  rw [Q_eq hg hs]
  exact ((WholeSquareOmittedGapNumerator.remainder_dvd (WholeSquareUncreditedGap.B_pos g S)).mpr
    (dvd_mul_left _ _)).trans (B_dvd_delta g S)

private theorem dvd_by_depth {a b : ℤ} (ap : 0 < a) (bp : 0 < b)
    (f : ∀ p : ℕ, p.Prime → padicValInt p a ≤ padicValInt p b) : a ∣ b := by
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr ap.ne')
    (Int.natAbs_ne_zero.mpr bp.ne')).mp
  intro p
  by_cases h : p.Prime
  · let : Fact p.Prime := ⟨h⟩
    rw [factorization_natAbs, factorization_natAbs]
    exact f p h
  · simp [Nat.factorization_eq_zero_of_not_prime _ h]

private theorem depth_le {p : ℕ} [Fact p.Prime] {a b : ℤ} (bn : b ≠ 0) (d : a ∣ b) :
    padicValInt p a ≤ padicValInt p b :=
  ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd a).trans d)).resolve_left bn

theorem outside_normalized {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    (G0 g : ℤ)^6 * outside g (afterInert g S) ∣ gapProduct g := by
  obtain ⟨_,op,_⟩ := content_split hg S
  have gp : 0 < (G0 g : ℤ) := Int.natCast_pos.mpr (content_pos hg)
  have dp := ResidualGapProduct.gapProduct_pos hg
  have gd : (G0 g : ℤ)^6 ∣ gapProduct g := by
    obtain ⟨a,b⟩ := (content_dvd_iff g _).mp (dvd_refl _)
    change _ ∣ (∏ i : I, gap g i) * ∏ j : I, gap (transpose g) j
    rw [show (G0 g : ℤ)^6=(∏ _i : I, (G0 g : ℤ))*(∏ _j : I, (G0 g : ℤ)) by
      simp only [Fin.prod_univ_three]; ring]
    exact mul_dvd_mul (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => a i)
      (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => b j)
  apply dvd_by_depth (mul_pos (pow_pos gp _) op) dp
  intro p h
  let : Fact p.Prime := ⟨h⟩
  rw [padicValInt.mul (pow_ne_zero _ gp.ne') op.ne', (support_depth hg (Q_pos hg S) p).2]
  by_cases d : p ∣ G0 g
  · simpa [d] using depth_le (p := p) dp.ne' gd
  · have nz : ¬ (p : ℤ) ∣ (G0 g : ℤ)^6 :=
      fun pd => d (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp h).dvd_of_dvd_pow pd))
    rw [if_neg d,padicValInt.eq_zero_of_not_dvd nz,zero_add]
    exact depth_le dp.ne' (cofactor_dvd hg hs)

theorem supported_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    supported g (afterInert g S) ≤ supported g (gapProduct g) := by
  have a : 0 < supported g (afterInert g S) := (content_split hg S).1
  have b : 0 < supported g (gapProduct g) := selected_pos _ (fun _ => Nat.prime_of_mem_primeFactors)
  apply Int.le_of_dvd b (dvd_by_depth a b _)
  intro p h
  let : Fact p.Prime := ⟨h⟩
  have dp := ResidualGapProduct.gapProduct_pos hg
  rw [(support_depth hg (Q_pos hg S) p).1,(support_depth hg dp p).1]
  split_ifs
  · exact depth_le dp.ne' (cofactor_dvd hg hs)
  · rfl

theorem outside_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    (G0 g : ℤ)^6 * outside g (afterInert g S) ≤ gapProduct g :=
  Int.le_of_dvd (ResidualGapProduct.gapProduct_pos hg) (outside_normalized hg hs)

private theorem span_product_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(∏ i : I, gap g i) ≤ (gap g 1)^3 := by
  let a := gap g 0
  let b := gap g 2
  let c := gap g 1
  have ce : c = a+b := by
    change g 2 0^3-g 0 0^3 = (g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)
    ring
  have h : 4*a*b ≤ c^2 := by rw [ce]; nlinarith only [sq_nonneg (a-b)]
  rw [Fin.prod_univ_three]
  change 4*(a*c*b) ≤ c^3
  calc
    _ = (4*a*b)*c := by ring
    _ ≤ c^2*c := mul_le_mul_of_nonneg_right h (ResidualGapProduct.gap_pos hg 1).1.le
    _ = _ := by ring

/-- The two outer spans give an upper estimate for each support part.
The outside contribution pays all six copies of the common content. -/
theorem geometric_caps {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    let E := afterInert g S
    let W := g 2 2^3-g 0 0^3
    16*supported g E ≤ W^6 ∧ 16*(G0 g : ℤ)^6*outside g E ≤ W^6 := by
  let W := g 2 2^3-g 0 0^3
  let a := gap g 1
  let b := gap (transpose g) 1
  have ha : a ≤ W := by
    change g 2 0^3-g 0 0^3 ≤ _
    have := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
      ((hg.2.2.1 2).monotone (by decide : (0:I) ≤ 2))
    dsimp [W]; linarith
  have hb : b ≤ W := by
    change g 0 2^3-g 0 0^3 ≤ _
    have := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
      ((hg.2.2.2.1 2).monotone (by decide : (0:I) ≤ 2))
    dsimp [W]; linarith
  have ap : 0 < a := (ResidualGapProduct.gap_pos hg 1).1
  have bp : 0 < b := (ResidualGapProduct.gap_pos hg 1).2
  have gapBound : 16*gapProduct g ≤ W^6 := by
    have low (f : Grid ℤ) (hf : SortedRootGrid f) : 0 ≤ 4*(∏ i : I, gap f i) :=
      mul_nonneg (by decide) (Finset.prod_nonneg fun i _ => (ResidualGapProduct.gap_pos hf i).1.le)
    calc
      _ = (4*(∏ i : I, gap g i))*(4*(∏ i : I, gap (transpose g) i)) := by unfold gapProduct; ring
      _ ≤ a^3*b^3 := mul_le_mul (span_product_bound hg) (span_product_bound (AxialSearch.transpose_grid hg))
        (low _ (AxialSearch.transpose_grid hg)) (pow_nonneg ap.le 3)
      _ ≤ W^3*W^3 := mul_le_mul (pow_le_pow_left₀ ap.le ha 3) (pow_le_pow_left₀ bp.le hb 3)
        (pow_nonneg bp.le _) (pow_nonneg (ap.le.trans ha) _)
      _ = _ := by ring
  obtain ⟨_,_,eq⟩ := content_split hg S
  have s : supported g (afterInert g S) ≤ gapProduct g := by
    apply Int.le_of_dvd (ResidualGapProduct.gapProduct_pos hg)
    exact (show supported g (afterInert g S) ∣ afterInert g S from ⟨_,eq.symm⟩).trans
      (cofactor_dvd hg hs)
  dsimp only
  exact ⟨(mul_le_mul_of_nonneg_left s (by decide : (0:ℤ)≤16)).trans gapBound,
    (by simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (outside_bound hg hs) (by decide : (0:ℤ)≤16)).trans gapBound)⟩

theorem cubic_target {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    {C : ℤ} (cap : supported g (afterInert g S) * outside g (afterInert g S) ≤ C*(g 2 2)^3) :
    4*g 2 2 < C := by
  rw [(content_split hg S).2.2] at cap
  exact WholeSquareQuarticCofactor.cubic_cutoff hg prim hs cap


/-- The uniform cap on the entire cofactor is equivalent to finiteness
on any chosen subset of sorted primitive grids. It is enough to allow
one eligible selection per grid. -/
theorem finite_iff_uniform_cubic {T : Set (Grid ℤ)}
    (sub : T ⊆ WholeSquarePrimitiveFiniteness.candidates) :
    T.Finite ↔ ∃ C : ℤ, ∀ g ∈ T, ∃ S : Finset ℕ,
      Eligible g S ∧ afterInert g S ≤ C*(g 2 2)^3 := by
  constructor
  · intro finite
    obtain ⟨B,hB⟩ := (finite.image (fun g => afterInert g ∅)).bddAbove
    refine ⟨max B 1, fun g hg => ⟨∅, ?_, ?_⟩⟩
    · simp [Eligible]
    · have h := hB ⟨g,hg,rfl⟩
      have z : 1 ≤ g 2 2 := (sub hg).1.2.1 2 2
      have p : 1 ≤ (g 2 2)^3 := by
        simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) z 3
      calc
        _ ≤ B := h
        _ ≤ max B 1 := le_max_left _ _
        _ = max B 1*1 := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left p ((by decide : (0:ℤ) ≤ 1).trans (le_max_right _ _))
  · rintro ⟨C,cap⟩
    have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) C}.Finite :=
      Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
    apply box.subset
    intro g ht i j
    have hg := sub ht
    obtain ⟨S,hs,h⟩ := cap g ht
    have cut := WholeSquareQuarticCofactor.cubic_cutoff hg.1 hg.2 hs h
    have z := hg.1.2.1 2 2
    exact ⟨hg.1.2.1 i j,
      ((hg.1.2.2.1 i).monotone (by omega : j ≤ 2)).trans
        (((hg.1.2.2.2.1 2).monotone (by omega : i ≤ 2)).trans (by omega))⟩

private theorem two_gaps_dvd_axis {g : Grid ℤ} {d : ℤ} {i j : I} (ne : i ≠ j)
    (a : d ∣ gap g i) (b : d ∣ gap g j) : d ∣ axisContent g := by
  have eq : gap g 1 = gap g 0 + gap g 2 := by
    change g 2 0^3-g 0 0^3 = (g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)
    ring
  have sub₀ (h : d ∣ gap g 1) (k : d ∣ gap g 0) : d ∣ gap g 2 := by
    have t := dvd_sub h k
    rwa [eq, add_sub_cancel_left] at t
  have sub₂ (h : d ∣ gap g 1) (k : d ∣ gap g 2) : d ∣ gap g 0 := by
    have t := dvd_sub h k
    rwa [eq, add_sub_cancel_right] at t
  unfold axisContent
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | exact Int.dvd_coe_gcd a b
    | exact Int.dvd_coe_gcd b a
    | exact Int.dvd_coe_gcd a (sub₀ b a)
    | exact Int.dvd_coe_gcd b (sub₀ a b)
    | exact Int.dvd_coe_gcd (sub₂ a b) b
    | exact Int.dvd_coe_gcd (sub₂ b a) a

/-- At every prime outside the common content, one whole axis has
at most one positive depth. The choice of axis may depend on the prime. -/
theorem outside_gap_support (g : Grid ℤ) (p : ℕ) (h : ¬ p ∣ G0 g) :
    (∀ i j : I, (p : ℤ) ∣ gap g i → (p : ℤ) ∣ gap g j → i = j) ∨
    (∀ i j : I, (p : ℤ) ∣ gap (transpose g) i → (p : ℤ) ∣ gap (transpose g) j → i = j) := by
  by_cases a : (p : ℤ) ∣ axisContent g
  · right
    intro i j hi hj
    by_contra ne
    exact h (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd a (two_gaps_dvd_axis ne hi hj)))
  · left
    intro i j hi hj
    by_contra ne
    exact a (two_gaps_dvd_axis ne hi hj)

private theorem axis_depth_sum {g : Grid ℤ} (hg : SortedRootGrid g)
    (p : ℕ) [Fact p.Prime] :
    ∑ i : I, padicValInt p (gap g i) =
      2*min (padicValInt p (gap g 0)) (padicValInt p (gap g 2)) +
        max (padicValInt p (gap g 0))
          (max (padicValInt p (gap g 1)) (padicValInt p (gap g 2))) := by
  have eq : gap g 0+gap g 2=gap g 1 := by
    change (g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)=g 2 0^3-g 0 0^3
    ring
  have h := WholeSquareCofactorPivot.axis_min_depth (p:=p)
    (ResidualGapProduct.gap_pos hg 0).1 (ResidualGapProduct.gap_pos hg 2).1
  dsimp only at h
  rw [eq] at h
  rw [Fin.sum_univ_three]
  omega

/-- After taking the two uniform axis depths, at most one gap on each
axis has a further contribution. The determinant subtraction is shared. -/
theorem cofactor_axis_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) (p : ℕ) [Fact p.Prime]
    (hi : p % 3 ≠ 2) (ho : p ∉ S) :
    let a := fun i : I => padicValInt p (gap g i)
    let b := fun i : I => padicValInt p (gap (transpose g) i)
    padicValInt p (afterInert g S) =
      (2*min (a 0) (a 2) + max (a 0) (max (a 1) (a 2)) +
       (2*min (b 0) (b 2) + max (b 0) (max (b 1) (b 2)))) -
      padicValInt p (Matrix.of g).det - padicValInt p (WholeSquareMixedMinor.minor g) := by
  dsimp only
  rw [WholeSquareUncreditedGap.Q_depth_axes hg hs hi ho,axis_depth_sum hg p,
    axis_depth_sum (g := transpose g) (AxialSearch.transpose_grid hg) p]

private theorem cubeSpan_eq (g : Grid ℤ) (j : I) :
    cubeSpan g j = (gap (transpose g) (WholeSquareNineCornerCharts.pairIndex j)).natAbs := by
  fin_cases j <;> rfl

private theorem cubeSpan_product (g : Grid ℤ) :
    (∏ j : I, cubeSpan g j) = (∏ j : I, gap (transpose g) j).natAbs := by
  simp only [Fin.prod_univ_three, cubeSpan_eq, Int.natAbs_mul]
  change (gap (transpose g) 2).natAbs * (gap (transpose g) 1).natAbs *
     (gap (transpose g) 0).natAbs = _
  ac_rfl

def crossGcd (g : Grid ℤ) (i j : I) : ℕ :=
  (cubeSpan g j).gcd (cubeSpan (transpose g) i)

/-- The same nine actual frames give a joint identity, retaining both the
norm credit and the overlap in the cube spans. -/
theorem frame_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    (gapProduct g).natAbs^3 =
      (∏ i : I, ∏ j : I, N g i j) *
      (∏ i : I, ∏ j : I, credit g i j) *
      (∏ i : I, ∏ j : I, crossGcd g i j) := by
  calc
    _ = (∏ i : I, ∏ j : I, cubeSpan g j * cubeSpan (transpose g) i) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow, cubeSpan_product, SixGaps.gapProduct, Int.natAbs_mul, mul_pow]
      rw [show transpose (transpose g)=g from rfl, mul_comm]
    _ = ∏ i : I, ∏ j : I, (N g i j * credit g i j) * crossGcd g i j := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      rw [frame_balance hg i j]
      let a := cubeSpan g j
      let b := cubeSpan (transpose g) i
      change a*b=a.lcm b*a.gcd b
      rw [mul_comm (a.lcm b), Nat.gcd_mul_lcm]
    _ = _ := by simp only [Finset.prod_mul_distrib]

theorem cofactor_frame_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    let E := afterInert g S
    let L := gapProduct g / E
    (supported g E).natAbs^3*(outside g E).natAbs^3*L.natAbs^3 =
      (∏ i : I, ∏ j : I, N g i j) *
      (∏ i : I, ∏ j : I, credit g i j) *
      (∏ i : I, ∏ j : I, crossGcd g i j) := by
  let E := afterInert g S
  let L := gapProduct g / E
  have e : supported g E * outside g E = E := (content_split hg S).2.2
  have l : E*L=gapProduct g := Int.mul_ediv_cancel' (cofactor_dvd hg hs)
  have ea := congrArg Int.natAbs e
  rw [Int.natAbs_mul] at ea
  change (supported g E).natAbs^3*(outside g E).natAbs^3*L.natAbs^3 = _
  rw [←frame_product hg,←l]
  simp only [Int.natAbs_mul,←ea,mul_pow]

/-- At most three cross overlaps can carry a prime outside the common
content. This exact formula assigns them to distinct pairs on one axis. -/
theorem outside_cross_depth (g : Grid ℤ) (p : ℕ) (h : ¬ p ∣ G0 g) :
    (∑ i : I, ∑ j : I, min ((cubeSpan (transpose g) i).factorization p)
      ((cubeSpan g j).factorization p)) =
    if (∃ i : I, ∀ k : I, k ≠ i → (cubeSpan (transpose g) k).factorization p = 0)
    then ∑ j : I, min (max ((cubeSpan (transpose g) 0).factorization p)
      (max ((cubeSpan (transpose g) 1).factorization p) ((cubeSpan (transpose g) 2).factorization p)))
      ((cubeSpan g j).factorization p)
    else ∑ i : I, min ((cubeSpan (transpose g) i).factorization p)
      (max ((cubeSpan g 0).factorization p)
        (max ((cubeSpan g 1).factorization p) ((cubeSpan g 2).factorization p))) := by
  classical
  have fact_zero {a : ℕ} (h : ¬ p ∣ a) : a.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h
  have singles (a : I → ℕ)
      (pair : ∀ i j : I, (a i).factorization p ≠ 0 → (a j).factorization p ≠ 0 → i = j) :
      ∃ i : I, ∀ k : I, k ≠ i → (a k).factorization p = 0 := by
    by_cases nonzero : ∃ i : I, (a i).factorization p ≠ 0
    · obtain ⟨i,hi⟩ := nonzero
      exact ⟨i,fun k ne => by by_contra hk; exact ne (pair k i hk hi)⟩
    · exact ⟨0,fun k _ => by by_contra hk; exact nonzero ⟨k,hk⟩⟩
  have ord (f : Grid ℤ) (pair : ∀ i j : I, (p : ℤ) ∣ gap (transpose f) i →
      (p : ℤ) ∣ gap (transpose f) j → i = j) :
      ∃ i : I, ∀ k : I, k ≠ i → (cubeSpan f k).factorization p = 0 := by
    apply singles
    intro i j hi hj
    have hit (k : I) (hk : (cubeSpan f k).factorization p ≠ 0) :
        (p : ℤ) ∣ gap (transpose f) (WholeSquareNineCornerCharts.pairIndex k) := by
      rw [cubeSpan_eq] at hk
      exact Int.ofNat_dvd_left.mpr (not_not.mp (mt fact_zero hk))
    have same := pair _ _ (hit i hi) (hit j hj)
    have inj : Function.Injective WholeSquareNineCornerCharts.pairIndex := by
      intro x y
      fin_cases x <;> fin_cases y <;> decide
    exact inj same
  by_cases a : ∃ i : I, ∀ k : I, k ≠ i →
      (cubeSpan (transpose g) k).factorization p = 0
  · rw [if_pos a]
    obtain ⟨i,hi⟩ := a
    fin_cases i <;> simp [Fin.sum_univ_three, hi, Fin.reduceFinMk]
  · rw [if_neg a]
    have right := (outside_gap_support g p h).resolve_left (fun f => a (ord (transpose g) f))
    obtain ⟨j,hj⟩ := ord g right
    fin_cases j <;> simp [Fin.sum_univ_three, hj, Fin.reduceFinMk]

#print axioms outside_gap_support
#print axioms cofactor_axis_depth
#print axioms frame_product
#print axioms cofactor_frame_budget
#print axioms outside_cross_depth

#print axioms content_dvd_iff
#print axioms content_pos
#print axioms content_split
#print axioms support_depth
#print axioms supported_one
#print axioms cofactor_dvd
#print axioms outside_normalized
#print axioms supported_bound
#print axioms outside_bound
#print axioms geometric_caps
#print axioms cubic_target
#print axioms finite_iff_uniform_cubic

end OMA.SemiMagicCubes.WholeSquareCofactorContentSplit
