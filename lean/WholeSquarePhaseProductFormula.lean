import WholeSquareRamifiedCofactorBudget
import RowUnitEquation
import CubeRectangle
import WholeSquareRepeatedPhase

/-! Exact two-embedding products of phases and of their rectangle separations. -/
namespace OMA.SemiMagicCubes.WholeSquarePhaseProductFormula

open ResearchClaims
open WholeSquareRamifiedCofactor (axis_prod step gap_at)
open scoped BigOperators

local notation "q" => MixedGapObstruction.quad

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- The oriented Eisenstein phase of a root pair. -/
def phase (z : K) (a b : ℤ) : K :=
  ((a : K)-z*b)/((a : K)-z^2*b)

omit [CharZero K] in
theorem phase_eq_row (z : K) (hz : z^2+z+1=0) (a b : ℤ) :
    phase z a b = RowUnitEquation.phase z (a : ℚ) (b : ℚ) := by
  rw [RowUnitEquation.phase_ratio z hz]
  push_cast
  rfl

omit [CharZero K] in
private theorem powers (z : K) (hz : z^2+z+1=0) : z^3=1 ∧ (z^2)^2=z := by
  have h3 : z^3=1 := by linear_combination (z-1)*hz
  exact ⟨h3, by calc (z^2)^2=z^3*z := by ring
                       _ = z := by rw [h3,one_mul]⟩

omit [CharZero K] in
private theorem norm_factors (z : K) (hz : z^2+z+1=0) (a b : ℤ) :
    ((a : K)-z*b)*((a : K)-z^2*b) = (q a b : K) := by
  have h3 := (powers z hz).1
  unfold MixedGapObstruction.quad
  push_cast
  calc
    _ = (a:K)^2-(z+z^2)*a*b+z^3*b^2 := by ring
    _ = _ := by rw [h3,show z+z^2 = -1 by linear_combination hz]; ring

private theorem q_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 < q a b := by
  unfold MixedGapObstruction.quad
  positivity

private theorem pair_nonzero (z : K) (hz : z^2+z+1=0) {a b : ℤ} (ha : 0<a) (hb : 0<b) :
    (a : K)-z*b ≠ 0 ∧ (a : K)-z^2*b ≠ 0 := by
  have q0 : (q a b : K) ≠ 0 := by exact_mod_cast (q_pos ha hb).ne'
  exact mul_ne_zero_iff.mp (by rw [norm_factors z hz]; exact q0)

theorem phase_paired (z : K) (hz : z^2+z+1=0) {a b : ℤ} (ha : 0<a) (hb : 0<b) :
    phase z a b * phase (z^2) a b = 1 := by
  obtain ⟨h₁,h₂⟩ := pair_nonzero z hz ha hb
  unfold phase
  rw [(powers z hz).2]
  field_simp [h₁,h₂]

/-- All signed axial phase products have norm one in the two embeddings. -/
def signedPhase (z : K) (g : Grid ℤ) (w u : Fin 3 → Fin 3 → ℤ) : K :=
  (∏ r : Fin 3, ∏ j : Fin 3,
    phase z (g (indexPair r).1 j) (g (indexPair r).2 j) ^ w r j) *
  (∏ r : Fin 3, ∏ i : Fin 3,
    phase z (g i (indexPair r).1) (g i (indexPair r).2) ^ u r i)

theorem signed_phase_paired (z : K) (hz : z^2+z+1=0) {g : Grid ℤ}
    (hg : ∀ i j, 0 < g i j) (w u : Fin 3 → Fin 3 → ℤ) :
    signedPhase z g w u * signedPhase (z^2) g w u = 1 := by
  have axis (f : Grid ℤ) (hf : ∀ i j, 0<f i j) (t : Fin 3 → Fin 3 → ℤ) :
      (∏ r : Fin 3, ∏ j : Fin 3,
        phase z (f (indexPair r).1 j) (f (indexPair r).2 j)^t r j) *
      (∏ r : Fin 3, ∏ j : Fin 3,
        phase (z^2) (f (indexPair r).1 j) (f (indexPair r).2 j)^t r j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j _
    rw [← mul_zpow,phase_paired z hz (hf _ _) (hf _ _),one_zpow]
  let V (t : K) := ∏ r : Fin 3, ∏ j : Fin 3,
    phase t (g (indexPair r).1 j) (g (indexPair r).2 j)^w r j
  let H (t : K) := ∏ r : Fin 3, ∏ i : Fin 3,
    phase t (g i (indexPair r).1) (g i (indexPair r).2)^u r i
  change (V z*H z)*(V (z^2)*H (z^2))=1
  rw [show (V z*H z)*(V (z^2)*H (z^2)) = (V z*V (z^2))*(H z*H (z^2)) by ac_rfl,
    show V z * V (z^2) = 1 from axis g hg w,
    show H z * H (z^2) = 1 from axis (fun i j => g j i) (fun i j => hg j i) u, one_mul]

/-- The norm of the difference, taken using both Eisenstein embeddings. -/
def separation (z : K) (a b c d : ℤ) : K :=
  (phase z a b-phase z c d)*(phase (z^2) a b-phase (z^2) c d)

theorem separation_norm (z : K) (hz : z^2+z+1=0) {a b c d : ℤ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    separation z a b c d * ((q a b : K)*(q c d : K)) =
      (3:K)*((a*d-b*c : ℤ) : K)^2 := by
  obtain ⟨A,B⟩ := pair_nonzero z hz ha hb
  obtain ⟨C,D⟩ := pair_nonzero z hz hc hd
  have ⟨z3,z4⟩ := powers z hz
  let n : K := (a:K)*d-(b:K)*c
  have e : phase z a b-phase z c d =
      (z-z^2)*n / (((a:K)-z^2*b)*((c:K)-z^2*d)) := by
    unfold phase
    field_simp [B,D]
    dsimp [n]
    ring
  have ec : phase (z^2) a b-phase (z^2) c d =
      (z^2-z)*n / (((a:K)-z*b)*((c:K)-z*d)) := by
    unfold phase
    rw [z4]
    field_simp [A,C]
    dsimp [n]
    ring
  have hc : (z-z^2)*(z^2-z)=3 := by
    calc
      _ = 2*z^3-z^2-(z^2)^2 := by ring
      _ = _ := by rw [z3,z4]; linear_combination -hz
  unfold separation
  rw [e,ec,← norm_factors z hz a b,← norm_factors z hz c d]
  push_cast
  field_simp [A,B,C,D]
  linear_combination n^2 * hc

def axialNorm (g : Grid ℤ) : ℤ :=
  ∏ r : Fin 3, ∏ j : Fin 3, q (g (indexPair r).1 j) (g (indexPair r).2 j)

def crossMinorProduct (g : Grid ℤ) : ℤ :=
  ∏ r : Fin 3, ∏ s : Fin 3,
    (g (indexPair r).1 (indexPair s).1 * g (indexPair r).2 (indexPair s).2 -
      g (indexPair r).1 (indexPair s).2 * g (indexPair r).2 (indexPair s).1)

/-- All nine separations comparing parallel vertical edges. -/
def axialSeparation (z : K) (g : Grid ℤ) : K :=
  ∏ r : Fin 3, ∏ s : Fin 3,
    separation z (g (indexPair r).1 (indexPair s).1) (g (indexPair r).2 (indexPair s).1)
      (g (indexPair r).1 (indexPair s).2) (g (indexPair r).2 (indexPair s).2)

private theorem norm_incidence (g : Grid ℤ) :
    (∏ r : Fin 3, ∏ s : Fin 3,
      (q (g (indexPair r).1 (indexPair s).1) (g (indexPair r).2 (indexPair s).1) *
        q (g (indexPair r).1 (indexPair s).2) (g (indexPair r).2 (indexPair s).2))) =
      axialNorm g ^ 2 := by
  simp only [axialNorm, Fin.prod_univ_three, pow_two]
  dsimp only [indexPair]
  ac_rfl

private theorem cross_transpose (g : Grid ℤ) :
    crossMinorProduct (SixGaps.transpose g) = crossMinorProduct g := by
  unfold crossMinorProduct
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro r _
  apply Finset.prod_congr rfl
  intro s _
  dsimp only [SixGaps.transpose]
  ring

/-- The common signed-minor contribution has exactly the same weight on the
two axes after taking the two-embedding norms. -/
theorem axial_separation_product (z : K) (hz : z^2+z+1=0) {g : Grid ℤ}
    (hg : ∀ i j, 0 < g i j) :
    axialSeparation z g * (axialNorm g : K)^2 =
      (3:K)^9 * (crossMinorProduct g : K)^2 := by
  have loc (r s : Fin 3) := separation_norm z hz
    (hg (indexPair r).1 (indexPair s).1) (hg (indexPair r).2 (indexPair s).1)
    (hg (indexPair r).1 (indexPair s).2) (hg (indexPair r).2 (indexPair s).2)
  calc
    _ = ∏ r : Fin 3, ∏ s : Fin 3,
        separation z (g (indexPair r).1 (indexPair s).1) (g (indexPair r).2 (indexPair s).1)
          (g (indexPair r).1 (indexPair s).2) (g (indexPair r).2 (indexPair s).2) *
        ((q (g (indexPair r).1 (indexPair s).1) (g (indexPair r).2 (indexPair s).1) : K) *
         (q (g (indexPair r).1 (indexPair s).2) (g (indexPair r).2 (indexPair s).2) : K)) := by
      simp only [Finset.prod_mul_distrib]
      congr 1
      have d := congrArg (fun x : ℤ => (x:K)) (norm_incidence g).symm
      push_cast at d
      simpa only [Finset.prod_mul_distrib] using d
    _ = ∏ r : Fin 3, ∏ s : Fin 3, (3:K) *
        (((g (indexPair r).1 (indexPair s).1 * g (indexPair r).2 (indexPair s).2 -
           g (indexPair r).1 (indexPair s).2 * g (indexPair r).2 (indexPair s).1) : ℤ) : K)^2 := by
      apply Finset.prod_congr rfl
      intro r _
      apply Finset.prod_congr rfl
      intro s _
      rw [loc]
      push_cast
      ring
    _ = _ := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        crossMinorProduct, Int.cast_prod, Finset.prod_pow, ← pow_mul]

/-- After both sets of nine separations are multiplied, their ratio carries
only the quotient of the existing axial norm products. -/
theorem biaxial_separation_balance (z : K) (hz : z^2+z+1=0) {g : Grid ℤ}
    (hg : ∀ i j, 0<g i j) :
    axialSeparation z g * (axialNorm g : K)^2 =
      axialSeparation z (SixGaps.transpose g) * (axialNorm (SixGaps.transpose g) : K)^2 := by
  rw [axial_separation_product z hz hg, axial_separation_product (g := SixGaps.transpose g) z hz
    (fun i j => hg j i),
    cross_transpose]


theorem axial_norm_pos {g : Grid ℤ} (hg : ∀ i j, 0<g i j) : 0<axialNorm g :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => q_pos (hg _ _) (hg _ _)

private theorem cross_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) :
    crossMinorProduct g ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  apply Finset.prod_ne_zero_iff.mpr
  intro s _ e
  have c := WholeSquareRepeatedPhase.cross_identity hg r s
  change _ * _ = SixGaps.gap g r*SixGaps.gap (SixGaps.transpose g) s at c
  have ne : WholeSquareRepeatedPhase.crossMinor g r s ≠ 0 := by
    intro E
    change WholeSquareRepeatedPhase.crossMinor g r s * _ = _ at c
    rw [E,zero_mul] at c
    exact (mul_pos (ResidualGapProduct.gap_pos hg r).1 (ResidualGapProduct.gap_pos hg s).2).ne' c.symm
  apply ne
  unfold WholeSquareRepeatedPhase.crossMinor
  linear_combination -e

/-- On a sorted integer grid the phase-norm ratio is exactly the square of
the rational ratio of the two axial norm products. -/
theorem biaxial_separation_quotient (z : K) (hz : z^2+z+1=0) {g : Grid ℤ} (hg : SortedRootGrid g) :
    axialSeparation z g / axialSeparation z (SixGaps.transpose g) =
      ((axialNorm (SixGaps.transpose g) : K)/(axialNorm g : K))^2 := by
  let T := SixGaps.transpose g
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  have a : (axialNorm g : K) ≠ 0 := by exact_mod_cast (axial_norm_pos hg.2.1).ne'
  have three : (3:K)^9 ≠ 0 := pow_ne_zero _ (by norm_num)
  have m : (crossMinorProduct T : K) ≠ 0 := by exact_mod_cast cross_nonzero ht
  have b : axialSeparation z T ≠ 0 := by
    intro e
    have d := axial_separation_product (g:=T) z hz ht.2.1
    rw [e,zero_mul] at d
    exact mul_ne_zero three (pow_ne_zero _ m) d.symm
  rw [div_pow]
  apply (div_eq_div_iff b (pow_ne_zero _ a)).mpr
  rw [mul_comm _ (axialSeparation z T)]
  exact biaxial_separation_balance z hz hg.2.1

theorem axial_norm_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    axialNorm g * WholeSquareLineContentHeight.allRootSteps g =
      (∏ r : Fin 3, SixGaps.gap g r)^3 := by
  calc
    _ = ∏ r : Fin 3, ∏ j : Fin 3,
        (q (g (indexPair r).1 j) (g (indexPair r).2 j) * step g r j) := by
      rw [← axis_prod]
      simp only [axialNorm, Finset.prod_mul_distrib]
    _ = ∏ r : Fin 3, ∏ _j : Fin 3, SixGaps.gap g r := by
      apply Finset.prod_congr rfl
      intro r _
      apply Finset.prod_congr rfl
      intro j _
      rw [gap_at hg r j]
      unfold step MixedGapObstruction.quad
      ring
    _ = _ := by simp [← Finset.prod_pow]

/-- Every gap and step appears at its exact exponent. The cross-axis
comparison of the full phase separations reduces to these quantities. -/
theorem biaxial_gap_steps (z : K) (hz : z^2+z+1=0) {g : Grid ℤ} (hg : SortedRootGrid g) :
    axialSeparation z g * ((∏ r : Fin 3, SixGaps.gap g r : ℤ) : K)^6 *
      (WholeSquareLineContentHeight.allRootSteps (SixGaps.transpose g) : K)^2 =
    axialSeparation z (SixGaps.transpose g) *
      ((∏ r : Fin 3, SixGaps.gap (SixGaps.transpose g) r : ℤ) : K)^6 *
      (WholeSquareLineContentHeight.allRootSteps g : K)^2 := by
  have sq (f : Grid ℤ) (hf : SortedRootGrid f) :
      (axialNorm f : K)^2*(WholeSquareLineContentHeight.allRootSteps f : K)^2 =
        ((∏ r : Fin 3, SixGaps.gap f r : ℤ) : K)^6 := by
    have e : (axialNorm f)^2*(WholeSquareLineContentHeight.allRootSteps f)^2 =
        (∏ r : Fin 3, SixGaps.gap f r)^6 := by
      rw [← mul_pow, axial_norm_steps hf,← pow_mul]
    simpa only [Int.cast_mul,Int.cast_pow] using congrArg (fun x : ℤ => (x:K)) e
  rw [← sq g hg, ← sq (SixGaps.transpose g) (AxialSearch.transpose_grid hg)]
  calc
    _ = (axialSeparation z g * (axialNorm g : K)^2) *
        ((WholeSquareLineContentHeight.allRootSteps g : K)^2 *
         (WholeSquareLineContentHeight.allRootSteps (SixGaps.transpose g) : K)^2) := by ring
    _ = _ := by rw [biaxial_separation_balance z hz hg.2.1]; ring

#print axioms signed_phase_paired
#print axioms separation_norm
#print axioms axial_separation_product
#print axioms biaxial_separation_balance
#print axioms biaxial_separation_quotient
#print axioms biaxial_gap_steps

end Field

/-- The imbalance at each finite prime is also exact. Equal norm-product
valuations on both axes give valuation zero in this comparison. -/
theorem quotient_valuation {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g) :
    padicValRat p (((axialNorm (SixGaps.transpose g) : ℚ)/(axialNorm g : ℚ))^2) =
      2*((padicValInt p (axialNorm (SixGaps.transpose g)) : ℤ) - padicValInt p (axialNorm g)) := by
  have a : (axialNorm g : ℚ) ≠ 0 := by exact_mod_cast (axial_norm_pos hg.2.1).ne'
  have b : (axialNorm (SixGaps.transpose g) : ℚ) ≠ 0 := by
    exact_mod_cast (axial_norm_pos (AxialSearch.transpose_grid hg).2.1).ne'
  rw [padicValRat.pow,padicValRat.div b a,padicValRat.of_int,padicValRat.of_int]
  rfl

#print axioms quotient_valuation



private theorem conj_root (z : ℂ) (hz : z^2+z+1=0) :
    (starRingEnd ℂ) z = z^2 := by
  have h3 := (powers z hz).1
  have normz := Complex.norm_eq_one_of_pow_eq_one h3 (by decide)
  have nz : z ≠ 0 := by intro e; simp [e] at h3
  apply mul_left_cancel₀ nz
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,normz,one_pow,Complex.ofReal_one,← pow_succ',h3]

/-- The two embeddings have the same modulus, so signed products supply
zero archimedean logarithm for every choice of grid and of weights. -/
theorem signed_phase_complex (z : ℂ) (hz : z^2+z+1=0) {g : Grid ℤ}
    (hg : ∀ i j, 0<g i j) (w u : Fin 3 → Fin 3 → ℤ) :
    ‖signedPhase z g w u‖ = 1 := by
  have map : (starRingEnd ℂ) (signedPhase z g w u) = signedPhase ((starRingEnd ℂ) z) g w u := by
    simp only [signedPhase,phase,map_mul,map_prod,map_zpow₀,map_div₀,map_sub,map_pow,map_intCast]
  rw [conj_root z hz] at map
  have hh : ‖signedPhase z g w u‖ * ‖signedPhase z g w u‖ = 1 := by
    calc
      _ = ‖signedPhase z g w u‖ * ‖signedPhase (z^2) g w u‖ := by rw [← map,Complex.norm_conj]
      _ = ‖signedPhase z g w u * signedPhase (z^2) g w u‖ := (norm_mul _ _).symm
      _ = 1 := by rw [signed_phase_paired z hz hg,norm_one]
  nlinarith [norm_nonneg (signedPhase z g w u)]

#print axioms signed_phase_complex

end OMA.SemiMagicCubes.WholeSquarePhaseProductFormula
