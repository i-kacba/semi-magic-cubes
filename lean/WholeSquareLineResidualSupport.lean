import WholeSquareLineResidual
import WholeSquareThreeMixed
import WholeSquareIsolatedNonunits
import SparseGapCompletion

/-! Size and possible prime divisors after removing the single-line factors. -/

namespace OMA.SemiMagicCubes.WholeSquareLineResidualSupport

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight WholeSquareLineResidual

theorem min_gap_floor {g : Grid ℤ} (hg : SortedRootGrid g) : 10000000 ≤ minGap g := by
  obtain ⟨j,k,hjk,h|h⟩ := minGap_axial g
  · rw [h]; exact (SparseGapCompletion.axial_gap_ge hg 0 j k hjk).1
  · rw [h]; exact (SparseGapCompletion.axial_gap_ge hg 0 j k hjk).2

/-- Entire single-line contributions leave a cofactor greater than ten thousand minimum gaps. -/
theorem remaining_large {g : Grid ℤ} (hg : SortedRootGrid g) : 10000*minGap g < remaining g := by
  by_contra! h
  have cap := gap_of_linear_cap hg h
  have floor := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 10000000) (min_gap_floor hg) 30
  have scaled := mul_le_mul_of_nonneg_left floor (by decide : (0 : ℤ) ≤ 2^154)
  have impossible := scaled.trans_lt cap
  norm_num at impossible

def awayThree (g : Grid ℤ) : ℤ := remaining g / 3^padicValInt 3 (remaining g)

theorem factor_three (g : Grid ℤ) : 3^padicValInt 3 (remaining g)*awayThree g = remaining g := by
  rw [awayThree, mul_comm]
  exact Int.ediv_mul_cancel (padicValInt_dvd (p := 3) (remaining g))

theorem three_not_dvd {g : Grid ℤ} (hg : SortedRootGrid g) : ¬ (3 : ℤ) ∣ awayThree g := by
  intro hd
  let v := padicValInt 3 (remaining g)
  have h : (3 : ℤ)^(v+1) ∣ remaining g := by
    rw [pow_succ, ← factor_three g]
    exact mul_dvd_mul (dvd_refl _) hd
  have nz : remaining g ≠ 0 := (lt_trans (mul_pos (by decide) (minGap_pos hg)) (remaining_large hg)).ne'
  have impossible : v+1 ≤ v := ((padicValInt_dvd_iff (p := 3) (v+1) _).mp h).resolve_left nz
  omega

/-- If all roots are 3-adic units, the part away from 3 and from the six single lines is large. -/
theorem away_three_large {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ 3 ∣ g i j) :
    13*minGap g < awayThree g := by
  have more := remaining_large hg
  have wp := (mul_pos (by decide) (minGap_pos hg)).trans more
  have total := congrArg (padicValInt 3) (factor g)
  rw [padicValInt.mul (p := 3) (linePart_pos g).ne' wp.ne'] at total
  have budget := WholeSquareThreeMixed.residual_bound hg hu
  have v : padicValInt 3 (remaining g) ≤ 6 := by omega
  have power := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) v
  have tp : 0 < (3:ℤ)^padicValInt 3 (remaining g) := pow_pos (by decide) _
  have productPos : (0 : ℤ) < 3^padicValInt 3 (remaining g)*awayThree g := by
    rw [factor_three]
    exact wp
  have ap : 0 < awayThree g := pos_of_mul_pos_right productPos tp.le
  by_contra! h
  have bound := mul_le_mul power h ap.le (by decide : (0:ℤ) ≤ 3^6)
  rw [factor_three] at bound
  linarith only [bound, more, minGap_pos hg]

/-- At least one prime survives, distinct from 3 and from every single-line prime. -/
theorem required_prime {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ 3 ∣ g i j) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∉ linePrimes g ∧ (p : ℤ) ∣ residual g ∧
      (p % 3 = 2 →
        (∃ i k j, i ≠ k ∧ (p : ℤ) ∣ g i j ∧ (p : ℤ) ∣ g k j) ∨
        (∃ i j l, j ≠ l ∧ (p : ℤ) ∣ g i j ∧ (p : ℤ) ∣ g i l)) := by
  have h := away_three_large hg hu
  have hH := min_gap_floor hg
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show (awayThree g).toNat ≠ 1 by omega)
  have hd : (p : ℤ) ∣ awayThree g := by
    have e := Int.toNat_of_nonneg (show 0 ≤ awayThree g by omega)
    rw [← e]
    exact_mod_cast pd
  have w : (p : ℤ) ∣ remaining g := by
    rw [← factor_three g]
    exact dvd_mul_of_dvd_right hd _
  have r : (p : ℤ) ∣ residual g := by rw [← factor g]; exact dvd_mul_of_dvd_right w _
  refine ⟨p,hp,?_,fun mem => remaining_avoids hg mem w,r,?_⟩
  · rintro rfl
    exact three_not_dvd hg hd
  · intro hi
    exact WholeSquareIsolatedNonunits.residual_support hp hi hg (Or.inl r)

#print axioms min_gap_floor
#print axioms remaining_large
#print axioms factor_three
#print axioms three_not_dvd
#print axioms away_three_large
#print axioms required_prime

end OMA.SemiMagicCubes.WholeSquareLineResidualSupport
