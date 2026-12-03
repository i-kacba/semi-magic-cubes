import WholeSquareHeronHabegger

/-! Dimensions and scalar stabilizers for quotients of anomalous directions. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronOffsetDescent

/-- At index six an offset anomaly would lift to one of the excluded types. -/
theorem rank_one_offset_open {j h d : ℕ} (positive : 0 < j) (base : j ≤ 2)
    (anomalous : 6+h+1 ≤ 7+j) (lift : j+1 ≤ d) (span : d < h+2)
    (noTwoInThree : d = 2 → h+2 ≠ 3) (noThreeInFour : d = 3 → h+2 ≠ 4) :
    False := by omega

/-- The two remaining offset anomalies at index five. The lift lies in
the proper positive-fibre locus, of dimension at most three. -/
theorem rank_two_offset_anomalies {j h d : ℕ} (positive : 0 < j) (base : j ≤ 2)
    (anomalous : 5+h+1 ≤ 7+j) (lift : j+1 ≤ d) (fibreLocus : d ≤ 3) (span : d < h+2)
    (noTwoInThree : d = 2 → h+2 ≠ 3) (noThreeInFour : d = 3 → h+2 ≠ 4) :
    (j = 1 ∧ h = 2 ∧ d = 2) ∨ (j = 2 ∧ h = 3 ∧ d = 3) := by
  omega

theorem offset_rank_strata {intersection imageRank : ℕ} (dimension : intersection+imageRank = 2) :
    (intersection = 2 ∧ imageRank = 0) ∨
      (intersection = 1 ∧ imageRank = 1) ∨ (intersection = 0 ∧ imageRank = 2) := by
  omega

/-- At index five the two surface exclusions eliminate every lifted anomaly.
The nonoccurrence of the indicated dimension pairs is geometric input. -/
theorem rank_two_offset_open {j h d : ℕ} (positive : 0 < j) (base : j ≤ 2)
    (anomalous : 5+h+1 ≤ 7+j) (lift : j+1 ≤ d) (fibreLocus : d ≤ 3) (span : d < h+2)
    (noTwoInThree : d = 2 → h+2 ≠ 3) (noThreeInFour : d = 3 → h+2 ≠ 4)
    (noTwoInFour : d = 2 → h+2 ≠ 4) (noThreeInFive : d = 3 → h+2 ≠ 5) : False := by
  have cases' := rank_two_offset_anomalies positive base anomalous lift fibreLocus span
    noTwoInThree noThreeInFour
  omega

/-- At index six the remaining anomalous dimensions describe curves only. -/
theorem rank_three_residual_curves {d h : ℕ} (positive : 0 < d) (span : d < h)
    (need : 6+h+1 ≤ 9+d) (dimension : d ≤ 3)
    (noTwoInThree : d = 2 → h ≠ 3) (noThreeInFour : d = 3 → h ≠ 4)
    (noTwoInFour : d = 2 → h ≠ 4) (noThreeInFive : d = 3 → h ≠ 5) :
    d=1 ∧ (h=2 ∨ h=3) := by
  rcases WholeSquareHeronHabegger.rank_three_dimensions positive span need dimension
      noTwoInThree noThreeInFour with done | a | b
  · exact done
  · simp only [Prod.mk.injEq] at a
    exact (noTwoInFour a.1 a.2).elim
  · simp only [Prod.mk.injEq] at b
    exact (noThreeInFive b.1 b.2).elim

theorem curve_anchor_index {h r : ℕ} (rank : r ≤ 2)
    (smallSpan : 5-r+h+1 ≤ 5+1) : h ≤ r := by omega

theorem full_span_projection {r h intersection imageRank imageSpan : ℕ} (full : r = h)
    (rankDim : imageRank+intersection = r) (spanDim : imageSpan+intersection = h) :
    imageRank = imageSpan := by omega

/-- Scalar stabilizers are trivial on the torsion-free CM vector space. -/
theorem scalar_stabilizer {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {a b : F} {v : M} (nz : v ≠ 0) (same : a • v = b • v) : a = b := by
  have zero : (a-b) • v = 0 := by rw [sub_smul, same, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nz)

theorem same_radical_character {L : Type*} [Field L] (σ : L ≃+* L)
    {a b : L} (an : a ≠ 0) (bn : b ≠ 0) (same : σ a/a = σ b/b) :
    σ (a/b) = a/b := by
  rw [map_div₀ σ]
  have cross := (div_eq_div_iff an bn).mp same
  exact (div_eq_div_iff ((map_ne_zero σ).2 bn) bn).mpr (by simpa only [mul_comm] using cross)

theorem inversion_fixed {M : Type*} [AddCommGroup M] {v : M} (fixed : -v = v) :
    (2 : ℕ) • v = 0 := by
  rw [two_nsmul]
  calc
    v+v = v+(-v) := congrArg (fun z => v+z) fixed.symm
    _ = 0 := add_neg_cancel _

theorem third_scalar_fixed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {u : R} {v : M} (root : u^2+u+1 = 0) (fixed : u • v = v) :
    (u-1) • v = 0 ∧ (3 : R) • v = 0 := by
  constructor
  · rw [sub_smul, one_smul, fixed, sub_self]
  · have eq : v+v+v = 0 := by
      calc
        v+v+v = (u^2+u+1) • v := by simp only [add_smul, pow_two, mul_smul, fixed, one_smul]
        _ = 0 := by rw [root, zero_smul]
    rw [show (3 : R) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
    exact eq

theorem sixth_scalar_fixed_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {u : R} {v : M} (root : u^2-u+1 = 0) (fixed : u • v = v) :
    v = 0 := by
  have eq : u*(1-u) = 1 := by linear_combination -root
  calc
    v = (u*(1-u)) • v := by simp [eq]
    _ = 0 := by rw [mul_smul, sub_smul, one_smul, fixed, sub_self, smul_zero]

#print axioms rank_one_offset_open
#print axioms rank_two_offset_anomalies
#print axioms rank_two_offset_open
#print axioms rank_three_residual_curves
#print axioms offset_rank_strata
#print axioms curve_anchor_index
#print axioms full_span_projection
#print axioms scalar_stabilizer
#print axioms same_radical_character
#print axioms inversion_fixed
#print axioms third_scalar_fixed
#print axioms sixth_scalar_fixed_zero

end OMA.SemiMagicCubes.WholeSquareHeronOffsetDescent
