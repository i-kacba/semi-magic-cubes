import WholeSquareCubicSlopeGrid

/-! Arithmetic and sign tests retained by the determinant estimate can
hold on an unbounded family of root arrays. The additive cube equations
are a separate restriction. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicSlopeDet

open ResearchClaims WholeSquareUncreditedGapNorm

open SixGapSharpness (indexPair)

private theorem pair0 : indexPair 0 = (0, 1) := rfl
private theorem pair1 : indexPair 1 = (0, 2) := rfl
private theorem pair2 : indexPair 2 = (1, 2) := rfl

@[local simp] private theorem f01 : (0 : Fin 3) ≠ 1 := by decide
@[local simp] private theorem f02 : (0 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem f10 : (1 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem f12 : (1 : Fin 3) ≠ 2 := by decide
@[local simp] private theorem f20 : (2 : Fin 3) ≠ 0 := by decide
@[local simp] private theorem f21 : (2 : Fin 3) ≠ 1 := by decide

private def slopeBase (i j : Fin 3) : ℤ :=
  if i = 0 then (if j = 0 then 158 else if j = 1 then 320 else 436)
  else if i = 1 then (if j = 0 then 275 else if j = 1 then 368 else 464)
  else (if j = 0 then 384 else if j = 1 then 441 else 514)

def relaxed (x : ℤ) (i j : Fin 3) : ℤ :=
  (x+100)*slopeBase i j + if i=j then 2 else 1

/-- All signed determinant tests used for the real upper estimate hold. -/
theorem relaxed_signs {x : ℤ} (hx : 0 ≤ x) :
    0 < (Matrix.of (relaxed x)).det ∧
    0 < WholeSquareMixedMinor.minor (relaxed x) ∧
    (∀ i, 0 < colAffine (relaxed x) i ∧ 0 < rowAffine (relaxed x) i) ∧
    (∀ i j, 0 < rectDelta (relaxed x) i j ∧ 0 < rectMinor (relaxed x) i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    norm_num [relaxed, slopeBase]
    ring_nf
    first | positivity | nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3]
  · norm_num [WholeSquareMixedMinor.minor, WholeSquareMixedMinor.m, relaxed, slopeBase,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    ring_nf
    first | positivity | nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3]
  · intro i
    rcases three_cases i with rfl | rfl | rfl <;> constructor <;>
      norm_num [rowAffine, colAffine, step, pair0, pair1, pair2, SixGaps.transpose,
        relaxed, slopeBase] <;> ring_nf <;> (first | positivity | nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3])
  · intro i j
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      constructor <;> norm_num [rectDelta, rectMinor, step, pair0, pair1, pair2,
        relaxed, slopeBase] <;> ring_nf <;> (first | positivity | nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3])

def lineModulus : ℤ := 116*189*57*109*121*28

private theorem unit_pair {a b k d : ℤ} (kdiv : b-a ∣ k)
    (u : d ∣ k*a+1) (v : d ∣ k*b+1) : d ∣ 1 := by
  have diff : d ∣ b-a := by
    have e := dvd_sub (dvd_mul_of_dvd_right u b) (dvd_mul_of_dvd_right v a)
    rw [show b*(k*a+1)-a*(k*b+1) = b-a by ring] at e
    exact e
  simpa only [add_sub_cancel_left] using dvd_sub u (dvd_mul_of_dvd_left (diff.trans kdiv) a)

theorem relaxed_contents {x : ℤ} (h : lineModulus ∣ x+100) (i : Fin 3) (d : ℤ) :
    ((∀ j, d ∣ relaxed x i j) → d ∣ 1) ∧ ((∀ j, d ∣ relaxed x j i) → d ∣ 1) := by
  rcases three_cases i with rfl | rfl | rfl <;> constructor <;> intro hd
  · exact unit_pair ((by decide : (436:ℤ)-320 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 1) (by simpa [relaxed, slopeBase] using hd 2)
  · exact unit_pair ((by decide : (384:ℤ)-275 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 1) (by simpa [relaxed, slopeBase] using hd 2)
  · exact unit_pair ((by decide : (464:ℤ)-275 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 0) (by simpa [relaxed, slopeBase] using hd 2)
  · exact unit_pair ((by decide : (441:ℤ)-320 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 0) (by simpa [relaxed, slopeBase] using hd 2)
  · exact unit_pair ((by decide : (441:ℤ)-384 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 0) (by simpa [relaxed, slopeBase] using hd 1)
  · exact unit_pair ((by decide : (464:ℤ)-436 ∣ lineModulus).trans h)
      (by simpa [relaxed, slopeBase] using hd 0) (by simpa [relaxed, slopeBase] using hd 1)

private theorem gcd_cap (g : Grid ℤ) (i : Fin 3) {a b C : ℤ}
    (eq : a * rawM g i - b * rawN g i = C) (cp : 0 < C) (cl : C ≤ 200) :
    stepGcd g i ≤ 200 :=
  (Int.le_of_dvd cp (eq ▸ dvd_sub
    (dvd_mul_of_dvd_right (Int.gcd_dvd_left (rawM g i) (rawN g i)) a)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right (rawM g i) (rawN g i)) b))).trans cl

/-- All six reduced denominators grow, since the raw widths grow and
their step gcds stay bounded. -/
theorem relaxed_widths {x : ℤ} (hx : 0 ≤ x) (i : Fin 3) :
    (x+100 ≤ rawN (relaxed x) i ∧ stepGcd (relaxed x) i ≤ 200) ∧
    (x+100 ≤ rawN (SixGaps.transpose (relaxed x)) i ∧
      stepGcd (SixGaps.transpose (relaxed x)) i ≤ 200) := by
  rcases three_cases i with rfl | rfl | rfl <;> constructor <;> constructor
  all_goals try (norm_num [rawN, SixGaps.transpose, relaxed, slopeBase] <;> linarith)
  · apply gcd_cap _ _ (a := -226) (b := -117) (C := 109) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring
  · apply gcd_cap _ _ (a := -278) (b := -162) (C := 116) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring
  · apply gcd_cap _ _ (a := 121) (b := 48) (C := 121) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring
  · apply gcd_cap _ _ (a := 189) (b := 93) (C := 189) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring
  · apply gcd_cap _ _ (a := -78) (b := -28) (C := 28) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring
  · apply gcd_cap _ _ (a := -130) (b := -57) (C := 57) _ (by decide) (by decide)
    norm_num [rawM, rawN, SixGaps.transpose, relaxed, slopeBase] <;> ring

theorem relaxed_reduced_widths {x : ℤ} (hx : 0 ≤ x) (i : Fin 3) :
    x+100 ≤ 200*reducedN (relaxed x) i ∧
      x+100 ≤ 200*reducedN (SixGaps.transpose (relaxed x)) i := by
  have one (q : Grid ℤ) (width : x+100 ≤ rawN q i) (cap : stepGcd q i ≤ 200) :
      x+100 ≤ 200*reducedN q i := by
    have p : 0 < rawN q i := by linarith
    have d : 0 ≤ stepGcd q i := by unfold stepGcd; positivity
    have r : 0 < reducedN q i := pos_of_mul_pos_right ((scaleN q i).symm ▸ p) d
    calc
      _ ≤ rawN q i := width
      _ = stepGcd q i*reducedN q i := (scaleN q i).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right cap r.le
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := relaxed_widths hx i
  exact ⟨one _ a b, one _ c d⟩

/-- The far rectangle exhibits an omitted cube equality. -/
theorem relaxed_corner {x : ℤ} (hx : 0 ≤ x) :
    (relaxed x 2 2)^3 - (relaxed x 2 0)^3 - (relaxed x 0 2)^3 + (relaxed x 0 0)^3 ≠ 0 := by
  apply ne_of_gt
  norm_num [relaxed, slopeBase]
  ring_nf
  positivity

#print axioms relaxed_signs
#print axioms relaxed_contents
#print axioms relaxed_widths
#print axioms relaxed_reduced_widths
#print axioms relaxed_corner

end OMA.SemiMagicCubes.WholeSquareCubicSlopeDet
