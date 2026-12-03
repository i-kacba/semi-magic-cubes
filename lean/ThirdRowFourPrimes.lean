import ThirdRowThreeSplit
import RowThreeSplitLocalSieve

/-! Classification at scale 133 when at most three split primes divide the
common root denominator, and necessary conditions on every further base. -/

namespace OMA.SemiMagicCubes.ThirdRowFourPrimes

open ThirdRowDenominator

theorem compatible_iff_known {T : ℚ} {w : ℕ} (hd : T.den = 133*w^3)
    (few : (w.primeFactors.filter (fun p => p%3=1)).card ≤ 3) :
    Compatible T ↔ T=13824/133 ∨ T=1520875/3591 :=
  ThirdRowThreeSplit.compatible_iff_of_local RowThreeSplitLocalSieve.allowed_of_charts hd few

theorem four_split_primes {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) :
    ∃ w : ℕ, 0 < w ∧ T.den = 133*w^3 ∧
      4 ≤ (w.primeFactors.filter (fun p => p%3=1)).card := by
  obtain ⟨_, a, b, c, w, hw, _, hd, _, _⟩ := compatible_iff.mp h
  refine ⟨w, hw, hd, ?_⟩
  by_contra! less
  exact ((compatible_iff_known hd (by omega)).mp h).elim h₁ h₂

/-- The four smallest split primes are 7, 13, 19 and 31. -/
theorem root_den_lower {w : ℕ} (hw : 0 < w)
    (many : 4 ≤ (w.primeFactors.filter (fun p => p%3=1)).card) : 53599 ≤ w := by
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq many
  let f := s.orderEmbOfFin card
  have split (i : Fin 4) : (f i).Prime ∧ f i % 3 = 1 := by
    obtain ⟨mem, residue⟩ := Finset.mem_filter.mp (sub (s.orderEmbOfFin_mem card i))
    exact ⟨(Nat.mem_primeFactors.mp mem).1, residue⟩
  have small : ∀ p : Fin 31, p.val.Prime → p.val % 3 = 1 →
      p.val = 7 ∨ p.val = 13 ∨ p.val = 19 := by decide +kernel
  have candidates (i : Fin 4) : f i = 7 ∨ f i = 13 ∨ f i = 19 ∨ 31 ≤ f i := by
    by_cases h : f i < 31
    · have h' := small ⟨f i, h⟩ (split i).1 (split i).2
      simpa only [or_assoc] using h'.imp_right (fun e => e.imp_right Or.inl)
    · omega
  have h01 := f.strictMono (show (0 : Fin 4) < 1 by decide)
  have h12 := f.strictMono (show (1 : Fin 4) < 2 by decide)
  have h23 := f.strictMono (show (2 : Fin 4) < 3 by decide)
  have c0 := candidates 0
  have c1 := candidates 1
  have c2 := candidates 2
  have c3 := candidates 3
  have bounds : 7 ≤ f 0 ∧ 13 ≤ f 1 ∧ 19 ≤ f 2 ∧ 31 ≤ f 3 := by omega
  have sub' : s ⊆ w.primeFactors := sub.trans (Finset.filter_subset _ _)
  have dvd := (Finset.prod_dvd_prod_of_subset s w.primeFactors id sub').trans
    (Nat.prod_primeFactors_dvd w)
  have prod : ∏ i : Fin 4, f i = ∏ p ∈ s, p := by
    rw [← s.map_orderEmbOfFin_univ card, Finset.prod_map]
    rfl
  calc
    53599 = 7*13*19*31 := by decide
    _ ≤ f 0 * f 1 * f 2 * f 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bounds.1 bounds.2.1) bounds.2.2.1) bounds.2.2.2
    _ = ∏ p ∈ s, p := (Fin.prod_univ_four f).symm.trans prod
    _ ≤ w := Nat.le_of_dvd hw dvd

#print axioms root_den_lower
#print axioms compatible_iff_known
#print axioms four_split_primes

end OMA.SemiMagicCubes.ThirdRowFourPrimes
