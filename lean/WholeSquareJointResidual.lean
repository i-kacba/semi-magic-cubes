import WholeSquareCombinedPairResidual
import WholeSquareLineResidualSupport

/-! The part still missing after both the pair/line extraction and the root determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareJointResidual

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquareCombinedPairResidual

noncomputable def detPart (g : Grid ℤ) : ℤ := Int.gcd (remaining g) (Matrix.of g).det
noncomputable def beyond (g : Grid ℤ) : ℤ := remaining g / detPart g

theorem det_factor (g : Grid ℤ) : detPart g * beyond g = remaining g := by
  rw [beyond, mul_comm]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem remaining_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < remaining g := by
  have pos := residual_pos hg
  rw [← factor hg] at pos
  exact pos_of_mul_pos_right pos (extracted_pos hg).le

theorem detPart_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < detPart g := by
  unfold detPart
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (Matrix.of g).det (remaining_pos hg).ne'

theorem beyond_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < beyond g := by
  have pos := remaining_pos hg
  rw [← det_factor] at pos
  exact pos_of_mul_pos_right pos (detPart_pos hg).le

theorem factor_all {g : Grid ℤ} (hg : SortedRootGrid g) :
    detPart g * (extracted g * beyond g) = residual g := by
  rw [← factor hg, ← det_factor g]
  ring

/-- Keeping the same gap product in the lower bound on R and the upper bound on D
credits the determinant without paying a separate power of the root height. -/
theorem delta_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2:ℤ)^12*(SixGaps.gapProduct g)^13 < (extracted g*beyond g)^18 := by
  let Δ := SixGaps.gapProduct g
  let A := detPart g
  let V := extracted g*beyond g
  have hp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have ap : 0 < A := detPart_pos hg
  have vp : 0 < V := mul_pos (extracted_pos hg) (beyond_pos hg)
  have a : A ≤ (Matrix.of g).det :=
    Int.le_of_dvd (RootDeterminant.det_pos_int hg) (Int.gcd_dvd_right _ _)
  have six : A^6 < Δ := (pow_le_pow_left₀ ap.le a 6).trans_lt
    (WholeSquareUniformGap.det_sixth_lt_product hg)
  have eighteen : A^18 < Δ^3 := by
    simpa only [← pow_mul] using pow_lt_pow_left₀ six (pow_nonneg ap.le 6) (by decide : 3 ≠ 0)
  have r := pow_lt_pow_left₀ (residual_ninth hg)
    (mul_nonneg (by decide) (pow_nonneg hp.le 8)) (by decide : 2 ≠ 0)
  rw [← factor_all hg] at r
  have small : (2:ℤ)^12 * Δ^16 < A^18 * V^18 := by
    change ((64:ℤ)*Δ^8)^2 < ((A*V)^9)^2 at r
    simpa only [mul_pow, ← pow_mul, show (64:ℤ)^2=2^12 by decide] using r
  apply lt_of_mul_lt_mul_right (a := Δ^3) _ (pow_nonneg hp.le 3)
  calc
    (2^12*Δ^13)*Δ^3 = (2:ℤ)^12*Δ^16 := by ring
    _ < A^18*V^18 := small
    _ < Δ^3*V^18 := mul_lt_mul_of_pos_right eighteen (pow_pos vp 18)
    _ = V^18*Δ^3 := mul_comm _ _

private theorem floor_gap {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(minGap g)^6 ≤ SixGaps.gapProduct g := by
  apply WholeSquareUniformGap.product_floor (minGap_pos hg)
  intro j hj
  unfold minGap
  fin_cases j
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_left _ _)⟩
  · exact (hj rfl).elim
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩

/-- An unconditional lower bound after removing every prime power available in D. -/
theorem beyond_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2:ℤ)^266*(minGap g)^117 < (beyond g)^126 := by
  let H := minGap g
  let Δ := SixGaps.gapProduct g
  let L := extracted g
  let U := beyond g
  have hp : 0 < H := minGap_pos hg
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have lp : 0 < L := extracted_pos hg
  have up : 0 < U := beyond_pos hg
  have floor := pow_le_pow_left₀ (mul_nonneg (by decide) (pow_nonneg hp.le 6)) (floor_gap hg) 13
  have low : (2:ℤ)^38*H^78 < (L*U)^18 := by
    calc
      _ = (2:ℤ)^12*(4*H^6)^13 := by ring
      _ ≤ (2:ℤ)^12*Δ^13 := mul_le_mul_of_nonneg_left floor (by decide)
      _ < _ := delta_lower hg
  have power : (2:ℤ)^266*H^546 < L^126*U^126 := by
    have h := pow_lt_pow_left₀ low (mul_nonneg (by decide) (pow_nonneg hp.le 78)) (by decide : 7 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using h
  have size : L^126 < H^429 := by
    simpa only [← pow_mul] using pow_lt_pow_left₀ (extracted_height_sharp hg)
      (pow_nonneg lp.le 42) (by decide : 3 ≠ 0)
  apply lt_of_mul_lt_mul_right (a := H^429) _ (pow_nonneg hp.le 429)
  calc
    (2^266*H^117)*H^429 = (2:ℤ)^266*H^546 := by rw [mul_assoc, ← pow_add]
    _ < L^126*U^126 := power
    _ < H^429*U^126 := mul_lt_mul_of_pos_right size (pow_pos up 126)
    _ = U^126*H^429 := mul_comm _ _

private theorem remaining_dvd_gap {g : Grid ℤ} (hg : SortedRootGrid g) :
    remaining g ∣ SixGaps.gapProduct g := by
  rw [residual_factor g, ← factor hg]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem beyond_avoids_det_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (credit : (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det) :
    ¬ (p:ℤ) ∣ beyond g := by
  let : Fact p.Prime := ⟨hp⟩
  let v := padicValInt p (remaining g)
  have dv : (p:ℤ)^v ∣ remaining g := padicValInt_dvd _
  have small := ((padicValInt_dvd_iff _ _).mp (dv.trans (remaining_dvd_gap hg))).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'
  have dd : (p:ℤ)^v ∣ detPart g := Int.dvd_coe_gcd dv ((pow_dvd_pow _ small).trans credit)
  intro h
  have bad : (p:ℤ)^(v+1) ∣ remaining g := by rw [pow_succ, ← det_factor g]; exact mul_dvd_mul dd h
  have n : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp bad).resolve_left (remaining_pos hg).ne'
  omega

/-- A bound U^9 ≤ C H^8 on the remaining factors gives a searchable gap cutoff. -/
theorem gap_of_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : (beyond g)^9 ≤ C*(minGap g)^8) : (2:ℤ)^266*(minGap g)^5 < C^14 := by
  let H := minGap g
  have hp : 0 < H := minGap_pos hg
  have upper := pow_le_pow_left₀ (pow_nonneg (beyond_pos hg).le 9) cap 14
  have bound : (beyond g)^126 ≤ C^14*H^112 := by simpa only [mul_pow, ← pow_mul] using upper
  apply lt_of_mul_lt_mul_right (a := H^112) _ (pow_nonneg hp.le 112)
  calc
    (2^266*H^5)*H^112 = (2:ℤ)^266*H^117 := by rw [mul_assoc, ← pow_add]
    _ < (beyond g)^126 := beyond_lower hg
    _ ≤ _ := bound

/-- The certified minimum gap turns the power inequality into an absolute lower bound. -/
theorem beyond_large {g : Grid ℤ} (hg : SortedRootGrid g) : 10000000 < beyond g := by
  have f := WholeSquareLineResidualSupport.min_gap_floor hg
  have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 10000000) f 117
  have m := (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 2^266)).trans_lt (beyond_lower hg)
  by_contra! bad
  have impossible := m.trans_le (pow_le_pow_left₀ (beyond_pos hg).le bad 126)
  exact (by decide : ¬ (2:ℤ)^266 * 10000000^117 < 10000000^126) impossible

theorem beyond_dvd_residual {g : Grid ℤ} (hg : SortedRootGrid g) :
    beyond g ∣ residual g := by
  rw [← factor_all hg]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- Every grid needs a prime where both determinants fail to capture the full gap power,
outside the single-line and single-pair classes. -/
theorem escaping_prime {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ beyond g ∧ p ∉ extractedPrimes g ∧
      ¬ (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det := by
  have big := beyond_large hg
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show (beyond g).toNat ≠ 1 by omega)
  have hd : (p : ℤ) ∣ beyond g := by
    rw [← Int.toNat_of_nonneg (beyond_pos hg).le]
    exact_mod_cast pd
  have w : (p : ℤ) ∣ remaining g := by rw [← det_factor]; exact dvd_mul_of_dvd_right hd _
  exact ⟨p,hp,hd,fun h => remaining_avoids hg h w,fun h => beyond_avoids_det_credit hg hp h hd⟩

#print axioms det_factor
#print axioms detPart_pos
#print axioms beyond_pos
#print axioms factor_all
#print axioms delta_lower
#print axioms beyond_lower
#print axioms beyond_avoids_det_credit
#print axioms gap_of_cap
#print axioms beyond_large
#print axioms beyond_dvd_residual
#print axioms escaping_prime

end OMA.SemiMagicCubes.WholeSquareJointResidual
