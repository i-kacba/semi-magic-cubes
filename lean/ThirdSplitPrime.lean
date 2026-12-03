import Eisenstein1621
import ResearchClaims
import RowUnit1621
import SixGapProduct

/-! Applying the finite-field obstruction to the six gaps of an integer cube grid. -/
namespace OMA.SemiMagicCubes.ThirdSplitPrime

open ResearchClaims Eisenstein1621

private theorem axis_factor (f : Grid ℤ) {j k : Fin 3} (hn : j≠k) :
    f k 0 ^ 3 - f j 0 ^ 3 ∣ ∏ t, SixGaps.gap f t := by
  have gap (t : Fin 3) : SixGaps.gap f t ∣ ∏ t, SixGaps.gap f t :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  have neg (t : Fin 3) : -SixGaps.gap f t ∣ ∏ t, SixGaps.gap f t := by simpa using gap t
  fin_cases j <;> fin_cases k <;> first | contradiction | exact gap 0 | exact gap 1 | exact gap 2 |
    simpa [SixGaps.gap,indexPair] using neg 0 | simpa [SixGaps.gap,indexPair] using neg 1 |
    simpa [SixGaps.gap,indexPair] using neg 2

private theorem row_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) {j k : Fin 3} (hn : j≠k) :
    g i k ^ 3 - g i j ^ 3 ∣ SixGaps.gapProduct g := by
  have e : g i k ^ 3 - g i j ^ 3 = g 0 k ^ 3 - g 0 j ^ 3 := by
    linarith only [hg.2.2.2.2 i k,hg.2.2.2.2 i j]
  rw [e]
  exact dvd_mul_of_dvd_right (axis_factor (SixGaps.transpose g) hn) _

private theorem col_factor {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) {i k : Fin 3} (hn : i≠k) :
    g k j ^ 3 - g i j ^ 3 ∣ SixGaps.gapProduct g := by
  have e : g k j ^ 3 - g i j ^ 3 = g k 0 ^ 3 - g i 0 ^ 3 := by
    linarith only [hg.2.2.2.2 k j,hg.2.2.2.2 i j]
  rw [e]
  exact dvd_mul_of_dvd_left (axis_factor g hn) _

/-- All eighteen pairs satisfy the local test if the only split prime divisors are 7 and 13. -/
theorem reduction {g : Grid ℤ} (hg : SortedRootGrid g)
    (hs : ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ) ∣ SixGaps.gapProduct g → p=7 ∨ p=13) :
    let G : Grid F := fun i j => (g i j : F)
    let E (u v : F) := u^3 ≠ v^3 ∧ (u-z*v)^162=(u-z^2*v)^162
    (∀ i j, G i j^3 + G 0 0^3 = G i 0^3 + G 0 j^3) ∧
    (∀ i j k, j≠k → E (G i j) (G i k)) ∧ (∀ i j k, i≠k → E (G i j) (G k j)) := by
  have edge {u v : ℤ} (hu : 0<u) (hv : 0<v) (hd : v^3-u^3 ∣ SixGaps.gapProduct g) :
      (u:F)^3 ≠ (v:F)^3 ∧ ((u:F)-z*(v:F))^162=((u:F)-z^2*(v:F))^162 := by
    refine ⟨?_,edge_character hu hv (fun p prime h1 d => hs p prime h1 (d.trans hd))⟩
    intro same
    have eq : ((v^3-u^3 : ℤ) : F) = 0 := by push_cast; rw [same,sub_self]
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1621).mp eq
    have alt := hs 1621 (by norm_num) (by decide) (d.trans hd)
    omega
  refine ⟨fun i j => ?_,fun i j k hn => edge (hg.2.1 i j) (hg.2.1 i k) (row_factor hg i hn),
    fun i j k hn => edge (hg.2.1 i j) (hg.2.1 k j) (col_factor hg j hn)⟩
  simpa only [Int.cast_add, Int.cast_pow] using
    congrArg (fun n : ℤ => (n:F)) (hg.2.2.2.2 i j)

#print axioms reduction

/-- Some split prime other than 7 and 13 divides an axial gap. -/
theorem third_prime {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ) ∣ SixGaps.gapProduct g ∧ p≠7 ∧ p≠13 := by
  by_contra! h
  have only : ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ) ∣ SixGaps.gapProduct g → p=7 ∨ p=13 := by
    intro p hp hs hd
    by_cases h7 : p=7
    · exact Or.inl h7
    · exact Or.inr (h p hp hs hd h7)
  obtain ⟨hadd, hrow, hcol⟩ := reduction hg only
  exact RowUnit1621.no_allowed_grid (z := z) (by decide) _ hadd hrow hcol

/-- The forced primes 7 and 13 occur together with the additional split prime. -/
theorem three_split_divisors {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p≠7 ∧ p≠13 ∧
      (7:ℤ) ∣ SixGaps.gapProduct g ∧ (13:ℤ) ∣ SixGaps.gapProduct g ∧
      (p:ℤ) ∣ SixGaps.gapProduct g := by
  obtain ⟨p,hp,hs,hd,h7,h13⟩ := third_prime hg
  have base := SixGaps.six_gap_divisor (g := g) hg.2.2.2.2
  exact ⟨p,hp,hs,h7,h13,dvd_trans (by decide) base,dvd_trans (by decide) base,hd⟩

#print axioms third_prime
#print axioms three_split_divisors

end OMA.SemiMagicCubes.ThirdSplitPrime
