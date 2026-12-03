import CompatibleGapDeterminant
import SixGapBounds

/-! Combining determinant divisors at different primes with the real determinant bound. -/

namespace OMA.SemiMagicCubes.DeterminantCredit

open ResearchClaims

/-- Every selected prime contributes its entire part of the product of the six cube gaps. -/
def credit (S : Finset ℕ) (g : Grid ℤ) : ℤ :=
  ∏ p ∈ S, (p : ℤ) ^ padicValInt p (SixGaps.gapProduct g)

theorem inert_factor {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (hi : p % 3 = 2) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    (p : ℤ) ^ padicValInt p (SixGaps.gapProduct g) ∣ (Matrix.of g).det := by
  have pos (f : Fin 3 → ℤ) (hf : StrictMono f) (i k : Fin 3) (hik : i < k) :
      0 < f k ^ 3 - f i ^ 3 :=
    sub_pos.mpr ((Odd.strictMono_pow (by decide : Odd 3)) (hf hik))
  have v3 (a b c : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      padicValInt p (a*b*c) = padicValInt p a + padicValInt p b + padicValInt p c := by
    rw [padicValInt.mul (mul_pos ha hb).ne' hc.ne', padicValInt.mul ha.ne' hb.ne']
  have hr := pos _ (hg.2.2.2.1 0)
  have hc := pos _ (hg.2.2.1 0)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have vr := v3 _ _ _ (hr _ _ h01) (hr _ _ h02) (hr _ _ h12)
  have vc := v3 _ _ _ (hc _ _ h01) (hc _ _ h02) (hc _ _ h12)
  have both := padicValInt.mul (p := p)
    (mul_pos (mul_pos (hr _ _ h01) (hr _ _ h02)) (hr _ _ h12)).ne'
    (mul_pos (mul_pos (hc _ _ h01) (hc _ _ h02)) (hc _ _ h12)).ne'
  rw [SixGaps.gapProduct, Fin.prod_univ_three, Fin.prod_univ_three]
  change (p : ℤ) ^ padicValInt p
    ((g 1 0^3 - g 0 0^3) * (g 2 0^3 - g 0 0^3) * (g 2 0^3 - g 1 0^3) *
     ((g 0 1^3 - g 0 0^3) * (g 0 2^3 - g 0 0^3) * (g 0 2^3 - g 0 1^3))) ∣ _
  rw [both, vr, vc]
  exact CompatibleGap.inert_credit (X := Matrix.of g) hi hg.2.2.2.2 hu

/-- Primewise determinant divisors multiply over any finite set of distinct primes. -/
theorem combine_primes {S : Finset ℕ} {D : ℤ} (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hd : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    (∏ p ∈ S, (p : ℤ) ^ e p) ∣ D := by
  apply Finset.prod_dvd_of_coprime _ hd
  intro p hpS q hqS hpq
  exact ((Nat.coprime_primes (hp p hpS) (hp q hqS)).mpr hpq).isCoprime.pow

theorem inert_credit_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hi : ∀ p ∈ S, p % 3 = 2)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j) : credit S g ∣ (Matrix.of g).det := by
  apply combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  exact inert_factor hg (hi p h) (hu p h)

/-- Every positive determinant divisor gives a gap bound that also uses the universal 36. -/
theorem lcm_bound {g : Grid ℤ} (hg : SortedRootGrid g) {m : ℤ}
    (hm : m ∣ (Matrix.of g).det) :
    729 * g 0 0 ^ 15 * lcm 36 m ≤ 62 * SixGaps.gapProduct g := by
  have h := Int.le_of_dvd (RootDeterminant.det_pos_int hg)
    (lcm_dvd (RootDeterminant.sortedRootGrid_det hg) hm)
  have hpos : 0 ≤ 729 * g 0 0 ^ 15 := by have := hg.2.1 0 0; positivity
  exact (mul_le_mul_of_nonneg_left h hpos).trans (RootDeterminantUpper.det_upper_int hg)

theorem inert_gap_bound {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hi : ∀ p ∈ S, p % 3 = 2)
    (hu : ∀ p ∈ S, ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    729 * g 0 0 ^ 15 * lcm 36 (credit S g) ≤ 62 * SixGaps.gapProduct g :=
  lcm_bound hg (inert_credit_dvd hg S hp hi hu)

/-- All three row levels collide modulo `p`, and at least one of their gaps
survives modulo `p³`. The same predicate on the transpose concerns the columns. -/
def shallowAxis (p : ℕ) (g : Grid ℤ) : Prop :=
  (∀ i, (p : ℤ) ∣ g i 0 ^ 3 - g 0 0 ^ 3) ∧
    ∃ k, ¬ (p : ℤ) ^ 3 ∣ g k 0 ^ 3 - g 0 0 ^ 3

theorem units_of_shallow_axis {p : ℕ} (hp : p.Prime) {g : Grid ℤ}
    (hg : SixGaps.AdditiveCubes g) (hs : shallowAxis p g) :
    ∀ i j, ¬ (p : ℤ) ∣ g i j := by
  rintro r c hx
  obtain ⟨hrow, k, hk⟩ := hs
  have same (i j : Fin 3) : g i c ^ 3 - g j c ^ 3 =
      (g i 0 ^ 3 - g 0 0 ^ 3) - (g j 0 ^ 3 - g 0 0 ^ 3) := by
    linarith only [hg i c, hg j c]
  have units_fail (i : Fin 3) : (p : ℤ) ∣ g i c := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 3)
    have h : (p : ℤ) ∣ g i c ^ 3 - g r c ^ 3 := by
      rw [same]; exact dvd_sub (hrow i) (hrow r)
    simpa using dvd_add h (dvd_pow hx (by decide : 3 ≠ 0))
  apply hk
  have h := dvd_sub (pow_dvd_pow_of_dvd (units_fail k) 3)
    (pow_dvd_pow_of_dvd (units_fail 0) 3)
  simpa only [same, sub_self, sub_zero] using h

/-- A condition on the gaps alone ensures the determinant receives the full
selected prime parts, regardless of where the grid begins. -/
theorem bound_of_shallow_axes {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hi : ∀ p ∈ S, p % 3 = 2)
    (hs : ∀ p ∈ S, shallowAxis p g ∨ shallowAxis p (SixGaps.transpose g)) :
    729 * g 0 0 ^ 15 * lcm 36 (credit S g) ≤ 62 * SixGaps.gapProduct g := by
  apply inert_gap_bound hg S hp hi
  intro p h
  rcases hs p h with hr | hc
  · exact units_of_shallow_axis (hp p h) hg.2.2.2.2 hr
  · have ht : SixGaps.AdditiveCubes (SixGaps.transpose g) := fun i j => by
      simpa only [SixGaps.transpose, add_comm (g j 0 ^ 3) (g 0 i ^ 3)] using hg.2.2.2.2 j i
    exact fun i j => units_of_shallow_axis (hp p h) ht hc j i

#print axioms units_of_shallow_axis
#print axioms bound_of_shallow_axes
#print axioms inert_factor
#print axioms combine_primes
#print axioms inert_credit_dvd
#print axioms lcm_bound
#print axioms inert_gap_bound

end OMA.SemiMagicCubes.DeterminantCredit
