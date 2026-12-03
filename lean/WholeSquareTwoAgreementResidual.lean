import WholeSquareTwoAgreements

/-! One cofactor after determinant, inert, and two-agreement split contributions. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoAgreementResidual

open ResearchClaims WholeSquareMixedResidualHeight WholeSquareMixedVandermonde
open WholeSquarePairContentHeight WholeSquareRectangleContent WholeSquareTwoAgreements
open scoped BigOperators

def Eligible (g : Grid ℤ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ (RowPattern g p ∨ RowPattern (SixGaps.transpose g) p)

noncomputable def multiplier (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  (Matrix.of g).det * (incidenceProduct g * budget g * DeterminantCredit.credit S g)

noncomputable def cofactor (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  residual g / (Int.gcd (residual g) (multiplier g S) : ℤ)

private theorem product_bounds {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) :
    0 < incidenceProduct g * budget g * DeterminantCredit.credit S g ∧
    (incidenceProduct g * budget g * DeterminantCredit.credit S g)^2 < SixGaps.gapProduct g := by
  have axis (f : Grid ℤ) (hf : SortedRootGrid f) : 0 < ∏ r, pairContent f r :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p hp =>
      pow_pos (by exact_mod_cast ((mem_pairPrimes hf _ _ p).mp hp).1.pos) _
  have ip : 0 < incidenceProduct g := mul_pos (axis g hg) (axis _ (AxialSearch.transpose_grid hg))
  have bp : 0 < budget g := by
    unfold budget blockProduct
    apply Finset.prod_pos
    intro q _
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast ((mem_blockPrimes hg q p).mp hp).1.pos) _
  have sp : 0 < DeterminantCredit.credit S g :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hs p hp).1.pos) _
  refine ⟨mul_pos (mul_pos ip bp) sp, ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (ResidualGapProduct.gapProduct_pos hg).le
  have ii : (incidenceProduct g)^4 ≤ (incidenceProduct g)^7 :=
    pow_le_pow_right₀ (by omega) (by decide)
  calc
    _ = (DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^4 * (budget g)^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ii (by positivity)) (by positivity)
    _ < _ := joint_delta hg S hs

/-- The new factors can all be removed while keeping the same Delta exponent. -/
theorem delta_lower {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    (2:ℤ)^12 * (SixGaps.gapProduct g)^4 < (cofactor g S)^18 := by
  let Δ := SixGaps.gapProduct g
  let X := incidenceProduct g * budget g * DeterminantCredit.credit S g
  let D := (Matrix.of g).det
  let A : ℤ := Int.gcd (residual g) (multiplier g S)
  let Y := cofactor g S
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have rp := residual_pos hg
  have detp : 0 < D := RootDeterminant.det_pos_int hg
  obtain ⟨xp,x2⟩ := product_bounds hg hs
  change 0 < X at xp
  change X^2 < Δ at x2
  have ap : 0 < A := by
    dsimp [A]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (multiplier g S) rp.ne'
  have le : A ≤ D*X := Int.le_of_dvd (mul_pos detp xp) (Int.gcd_dvd_right _ _)
  have x6 : X^6 < Δ^3 := by
    simpa only [← pow_mul] using pow_lt_pow_left₀ x2 (pow_nonneg xp.le 2) (by decide : 3 ≠ 0)
  have a6 : A^6 < Δ^4 := calc
    _ ≤ (D*X)^6 := pow_le_pow_left₀ ap.le le 6
    _ = D^6*X^6 := mul_pow _ _ _
    _ < Δ * Δ^3 := mul_lt_mul'' (WholeSquareUniformGap.det_sixth_lt_product hg) x6
      (pow_nonneg detp.le 6) (pow_nonneg xp.le 6)
    _ = _ := by ring
  have a18 : A^18 < Δ^12 := by
    simpa only [← pow_mul] using pow_lt_pow_left₀ a6 (pow_nonneg ap.le 6) (by decide : 3 ≠ 0)
  have eq : Y*A = residual g := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have yp : 0 < Y := pos_of_mul_pos_left (eq ▸ rp : 0 < Y*A) ap.le
  have lower := pow_lt_pow_left₀ (residual_ninth hg) (by positivity) (by decide : 2 ≠ 0)
  change (64*Δ^8)^2 < ((residual g)^9)^2 at lower
  rw [← eq] at lower
  apply lt_of_mul_lt_mul_right (a := Δ^12) _ (pow_nonneg dp.le 12)
  calc
    ((2:ℤ)^12 * Δ^4) * Δ^12 = (64*Δ^8)^2 := by ring
    _ < ((Y*A)^9)^2 := lower
    _ = Y^18 * A^18 := by ring
    _ < Y^18 * Δ^12 := mul_lt_mul_of_pos_left a18 (pow_pos yp 18)

theorem gap_lower {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    (2:ℤ)^20 * (minGap g)^24 < (cofactor g S)^18 := by
  have floor : 4*(minGap g)^6 ≤ SixGaps.gapProduct g := by
    apply WholeSquareUniformGap.product_floor (minGap_pos hg)
    intro r hr
    unfold minGap
    fin_cases r
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_left _ _)⟩
    · exact (hr rfl).elim
    · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  calc
    _ = (2:ℤ)^12*(4*(minGap g)^6)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) floor 4) (by decide)
    _ < _ := delta_lower hg hs

theorem selected_prime_absent {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {p : ℕ} (h : p ∈ S) : ¬ (p:ℤ) ∣ cofactor g S := by
  let _ : Fact p.Prime := ⟨(hs p h).1⟩
  let R := residual g
  let v := padicValInt p R
  have rp : 0 < R := residual_pos hg
  have d : (p:ℤ)^v ∣ R := padicValInt_dvd _
  have rd : R ∣ SixGaps.gapProduct g := by
    rw [residual_factor]
    exact dvd_mul_left _ _
  have le := ((padicValInt_dvd_iff _ _).mp (d.trans rd)).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'
  have dc : (p:ℤ)^v ∣ DeterminantCredit.credit S g :=
    (pow_dvd_pow _ le).trans (Finset.dvd_prod_of_mem _ h)
  have dm : (p:ℤ)^v ∣ multiplier g S :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dc _) _
  have da := Int.dvd_coe_gcd d dm
  intro bad
  have extra := mul_dvd_mul bad da
  change (p:ℤ)*(p:ℤ)^v ∣ (R / (Int.gcd R (multiplier g S):ℤ))*(Int.gcd R (multiplier g S):ℤ) at extra
  rw [Int.ediv_mul_cancel (Int.gcd_dvd_left _ _), ← pow_succ'] at extra
  have no := ((padicValInt_dvd_iff _ _).mp extra).resolve_left rp.ne'
  omega

/-- The prime set can depend on the grid. A single known C bounds every
root, even if different grids require different qualifying splits. -/
theorem gap_of_linear_cap {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {C : ℤ} (cap : cofactor g S ≤ C * minGap g) :
    (2:ℤ)^20 * (minGap g)^6 < C^18 := by
  have hp := minGap_pos hg
  have yn : 0 ≤ cofactor g S := Int.ediv_nonneg (residual_pos hg).le (by positivity)
  have upper := pow_le_pow_left₀ yn cap 18
  apply lt_of_mul_lt_mul_right (a := (minGap g)^18) _ (pow_nonneg hp.le 18)
  calc
    _ = (2:ℤ)^20 * (minGap g)^24 := by ring
    _ < _ := gap_lower hg hs
    _ ≤ _ := upper
    _ = _ := mul_pow _ _ _

theorem finite_of_linear_cap {C : ℤ} (hc : 0 ≤ C)
    (cap : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      ∃ S, Eligible g S ∧ cofactor g S ≤ C * minGap g) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  apply WholeSquarePrimitiveFiniteness.finite_iff_bounded_gap.mpr
  refine ⟨C^3, fun g hg => ⟨minGap g, minGap_axial g, ?_⟩⟩
  obtain ⟨S,hs,b⟩ := cap g hg
  have lo : (minGap g)^6 ≤ (2:ℤ)^20 * (minGap g)^6 :=
    le_mul_of_one_le_left (pow_nonneg (minGap_pos hg.1).le 6) (by decide)
  have ub := lo.trans_lt (gap_of_linear_cap hg.1 hs b)
  have s : (minGap g)^6 < (C^3)^6 := by simpa only [← pow_mul] using ub
  exact (lt_of_pow_lt_pow_left₀ 6 (pow_nonneg hc 3) s).le

#print axioms delta_lower
#print axioms gap_lower
#print axioms selected_prime_absent
#print axioms gap_of_linear_cap
#print axioms finite_of_linear_cap

end OMA.SemiMagicCubes.WholeSquareTwoAgreementResidual
