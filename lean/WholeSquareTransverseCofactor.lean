import WholeSquareDoubleLineCofactorAspect

/-! Integral root spacing on the far edge bounds the smaller perpendicular cube span. -/
namespace OMA.SemiMagicCubes.WholeSquareTransverseCofactor

open ResearchClaims WholeSquareMixedResidualHeight WholeSquareOuterSpanFloor
open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect

private theorem horizontal_spacing {g : Grid ℤ} (hg : SortedRootGrid g)
    {j k : Fin 3} (jk : j < k) :
    (verticalSpan g)^2 < (g 0 k^3 - g 0 j^3)^3 := by
  have vp : 0 < verticalSpan g := (minSpan_pos hg).trans_le (min_le_left _ _)
  have ik := (hg.2.2.1 2).monotone (Fin.zero_le k)
  have v : verticalSpan g ≤ (g 2 k)^3 := by
    unfold verticalSpan
    linarith only [(Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone ik,
      pow_pos (hg.2.1 0 0) 3]
  have e : (g 2 k)^2 < g 0 k^3 - g 0 j^3 := by
    linarith only [AxialSearch.square_lt_cube_gap (hg.2.1 2 j) (hg.2.2.1 2 jk),
      AxialSearch.rectangle hg 0 2 j k]
  calc
    _ ≤ ((g 2 k)^3)^2 := pow_le_pow_left₀ vp.le v 2
    _ = ((g 2 k)^2)^3 := by ring
    _ < _ := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) e

theorem transverse_spacing {g : Grid ℤ} (hg : SortedRootGrid g) :
    (minSpan g)^2 < (minGap g)^3 := by
  obtain ⟨j,k,jk,h | h⟩ := minGap_axial g
  · rw [h]
    exact (pow_le_pow_left₀ (minSpan_pos hg).le (min_le_left _ _) 2).trans_lt
      (horizontal_spacing hg jk)
  · rw [h]
    exact (pow_le_pow_left₀ (minSpan_pos hg).le (min_le_right _ _) 2).trans_lt
      (horizontal_spacing (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) jk)

private theorem outer_span_power {g : Grid ℤ} (hg : SortedRootGrid g) {Q : ℤ}
    (aspect : 2^12*(SixGaps.gapProduct g)^4*(maxSpan g)^18 < Q^18*(minSpan g)^18) :
    2^12*(maxSpan g)^64 < Q^54 := by
  let M := maxSpan g
  let m := minSpan g
  let H := minGap g
  let Δ := SixGaps.gapProduct g
  have hm : 0 < m := minSpan_pos hg
  have hM : 0 < M := hm.trans_le (minSpan_le_maxSpan g)
  have hH : 0 < H := minGap_pos hg
  have ord : H^2*M^2*m^2 ≤ 4*Δ := by
    dsimp only [H,M,m,Δ,maxSpan,minSpan]
    rcases le_total (verticalSpan g) (horizontalSpan g) with h | h
    · rw [max_eq_right h,min_eq_left h,mul_right_comm]
      exact gap_product_floor hg
    · rw [max_eq_left h,min_eq_right h]
      exact gap_product_floor hg
  have spacing : m^16 ≤ H^24 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg m) (transverse_spacing hg).le 8
  have ratio : m^14 ≤ M^14 := pow_le_pow_left₀ hm.le (minSpan_le_maxSpan g) 14
  apply lt_of_mul_lt_mul_right (a := m^54) _ (pow_nonneg hm.le 54)
  calc
    (2^12*M^64)*m^54 = (2^12*M^64*m^24)*(m^14*m^16) := by ring
    _ ≤ (2^12*M^64*m^24)*(M^14*H^24) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul ratio spacing (by positivity) (by positivity)) (by positivity)
    _ = 2^12*(H^2*M^2*m^2)^12*M^54 := by ring
    _ ≤ 2^12*(4*Δ)^12*M^54 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ord 12) (by decide)) (by positivity)
    _ = (2^12*Δ^4*M^18)^3 := by ring
    _ < (Q^18*m^18)^3 := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) aspect
    _ = Q^54*m^54 := by ring

/-- The aspect inequality alone implies this height bound for its positive right-hand factor. -/
theorem height_lower_of_aspect {g : Grid ℤ} {Q : ℤ} (hg : SortedRootGrid g) (qp : 0 < Q)
    (asp : 2^12*(SixGaps.gapProduct g)^4*(maxSpan g)^18 < Q^18*(minSpan g)^18) :
    (g 2 2)^32 < 2048*Q^9 := by
  let Z := g 2 2
  let a := g 0 0
  let M := maxSpan g
  let Δ := SixGaps.gapProduct g
  have hz : 0 < Z := hg.2.1 2 2
  have ha : 0 < a := hg.2.1 0 0
  have hM : 0 < M := (minSpan_pos hg).trans_le (minSpan_le_maxSpan g)
  rcases le_total (2*a) Z with deep | shallow
  · have acube : 8*a^3 ≤ Z^3 := by
      simpa only [mul_pow, show (2:ℤ)^3=8 by decide] using
        pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) deep 3
    have both : Z^3-a^3 = verticalSpan g + horizontalSpan g := span_sum hg
    have span : 7*Z^3 ≤ 16*M := by
      have v : verticalSpan g ≤ M := le_max_left _ _
      have h : horizontalSpan g ≤ M := le_max_right _ _
      linarith only [acube,both,v,h]
    have outer : 2^12*M^64 < Q^54 := outer_span_power hg asp
    apply lt_of_pow_lt_pow_left₀ 6 (by positivity : 0 ≤ 2048*Q^9)
    apply lt_of_mul_lt_mul_right (a := (7:ℤ)^64) _ (by norm_num)
    calc
      (Z^32)^6*7^64 = (7*Z^3)^64 := by ring
      _ ≤ (16*M)^64 := pow_le_pow_left₀ (by positivity) span 64
      _ ≤ (2048^6*7^64)*(2^12*M^64) := by
        rw [mul_pow]
        have c : (16:ℤ)^64 ≤ 2048^6*7^64*2^12 := by norm_num
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right c (pow_nonneg hM.le 64)
      _ < (2048^6*7^64)*Q^54 := mul_lt_mul_of_pos_left outer (by norm_num)
      _ = (2048*Q^9)^6*7^64 := by ring
  · have small : 2^10*a^16 < Δ := by
      have h := (WholeSquareMixedMinor.magnitude_int hg).1
      have k := (WholeSquareMixedDivisors.normalized_minor hg).2
      have le := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 243*a^16)
      dsimp only [Δ,a] at *
      nlinarith only [h,le,pow_nonneg (hg.2.1 0 0).le 16]
    have base := WholeSquareOuterSpanFloor.baseline hg asp.le
    have lower : 2^52*a^64 < Q^18 := calc
      _ = 2^12*(2^10*a^16)^4 := by ring
      _ < 2^12*Δ^4 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ small (by positivity) (by decide)) (by norm_num)
      _ ≤ _ := base
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity : 0 ≤ 2048*Q^9)
    calc
      (Z^32)^2 = Z^64 := by ring
      _ ≤ (2*a)^64 := pow_le_pow_left₀ hz.le shallow 64
      _ ≤ 2048^2*(2^52*a^64) := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ha.le 64)
      _ < 2048^2*Q^18 := mul_lt_mul_of_pos_left lower (by norm_num)
      _ = (2048*Q^9)^2 := by ring

/-- Apply the geometric bound once the full inert part has been removed. -/
theorem height_lower {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) :
    (g 2 2)^32 < 2048*(afterInert g S)^9 := by
  have low := height_lower_after_inert hg prim hs
  have qp : 0 < afterInert g S := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 27)).lt_iff_lt.mp
    (by simpa using (pow_pos (hg.2.1 2 2) 88).trans low : (0 : ℤ)^27 < (afterInert g S)^27)
  exact height_lower_of_aspect hg qp (aspect_lower_after_inert hg prim hs)

theorem cutoff_of_seven_halves {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {C : ℤ}
    (cap : (afterInert g S)^2 ≤ C*(g 2 2)^7) : g 2 2 < 2048^2*C^9 := by
  let Z := g 2 2
  let Q := afterInert g S
  have hz : 0 < Z := hg.2.1 2 2
  have low : Z^32 < 2048*Q^9 := height_lower hg prim hs
  apply lt_of_mul_lt_mul_right (a := Z^63) _ (pow_nonneg hz.le 63)
  calc
    Z*Z^63 = (Z^32)^2 := by ring
    _ < (2048*Q^9)^2 := pow_lt_pow_left₀ low (by positivity) (by decide)
    _ = 2048^2*(Q^2)^9 := by ring
    _ ≤ 2048^2*(C*Z^7)^9 := mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap) (by norm_num)
    _ = (2048^2*C^9)*Z^63 := by ring

#print axioms transverse_spacing
#print axioms height_lower_of_aspect
#print axioms height_lower
#print axioms cutoff_of_seven_halves

end OMA.SemiMagicCubes.WholeSquareTransverseCofactor
