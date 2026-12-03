import WholeSquareRarityCount

/-! Exact principal-class bookkeeping for the cubic power sieve. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityPrincipalClass

open scoped BigOperators

variable {C P : Type*}

def excess (Q : Finset P) (c : P → ℝ) : ℝ :=
  max ((∑ p ∈ Q, c p) ^ 2 - ∑ p ∈ Q, (c p) ^ 2) 0

def dispersion (S : Finset C) (Q : Finset P) (w : C → ℕ) (c : C → P → ℝ) : ℝ :=
  ∑ k ∈ S, (w k : ℝ) * excess Q (c k)

def principalSignal (Q : Finset P) : ℝ := (Q.card : ℝ) * ((Q.card : ℝ) - 1)

theorem principal_excess (Q : Finset P) (c : P → ℝ)
    (h : ∀ p ∈ Q, c p = 1) : excess Q c = principalSignal Q := by
  have a : ∑ p ∈ Q, c p = (Q.card : ℝ) := by
    rw [Finset.sum_congr rfl fun p hp => h p hp]
    simp
  have b : ∑ p ∈ Q, (c p) ^ 2 = (Q.card : ℝ) := by
    rw [Finset.sum_congr rfl fun p hp => congrArg (fun x : ℝ => x ^ 2) (h p hp)]
    simp
  rw [excess, a, b]
  have zero : 0 ≤ (Q.card : ℝ) ^ 2 - (Q.card : ℝ) := by
    by_cases empty : Q.card = 0
    · simp [empty]
    · have one : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast (show 1 ≤ Q.card by omega)
      nlinarith
  rw [max_eq_left zero, principalSignal]
  ring

theorem integer_cube_excess (Q : Finset ℕ) {r : ℤ} (pos : 0 < r)
    (primes : ∀ p ∈ Q, p.Prime ∧ r < (p : ℤ)) :
    excess Q (WholeSquareRarityCount.cubeScore (r ^ 3)) = principalSignal Q :=
  principal_excess Q _ fun p hp =>
    WholeSquareRarityCount.cubeScore_on_cube (primes p hp).1 pos (primes p hp).2

theorem split_principal [DecidableEq C] (S : Finset C) (Q : Finset P) (w : C → ℕ)
    (c : C → P → ℝ) {k₀ : C} (mem : k₀ ∈ S) (h : ∀ p ∈ Q, c k₀ p = 1) :
    dispersion S Q w c = (w k₀ : ℝ) * principalSignal Q +
      dispersion (S.erase k₀) Q w c := by
  unfold dispersion
  rw [← Finset.sum_erase_add _ _ mem, principal_excess Q _ h, add_comm]

theorem dispersion_nonneg (S : Finset C) (Q : Finset P)
    (w : C → ℕ) (c : C → P → ℝ) : 0 ≤ dispersion S Q w c := by
  unfold dispersion excess
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

theorem nonprincipal_bound (S : Finset C) (Q : Finset P) (w : C → ℕ)
    (c : C → P → ℝ) {B : ℝ}
    (bound : ∀ k ∈ S, |∑ p ∈ Q, c k p| ≤ B) :
    dispersion S Q w c ≤ (∑ k ∈ S, (w k : ℝ)) * B ^ 2 := by
  unfold dispersion
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have a : (∑ p ∈ Q, c k p) ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound k hk) 2
  unfold excess
  apply max_le
  · have nonneg : 0 ≤ ∑ p ∈ Q, (c k p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · exact sq_nonneg _

theorem threshold_iff [DecidableEq C] (S : Finset C) (Q : Finset P) (w : C → ℕ)
    (c : C → P → ℝ) {k₀ : C} (mem : k₀ ∈ S) (h : ∀ p ∈ Q, c k₀ p = 1)
    (tail : dispersion (S.erase k₀) Q w c < principalSignal Q) :
    dispersion S Q w c < principalSignal Q ↔ w k₀ = 0 := by
  rw [split_principal S Q w c mem h]
  constructor
  · intro small
    by_contra nz
    have one : (1 : ℝ) ≤ (w k₀ : ℝ) := by exact_mod_cast (show 1 ≤ w k₀ by omega)
    have nonneg := dispersion_nonneg (S.erase k₀) Q w c
    have hp : 0 ≤ principalSignal Q := nonneg.trans tail.le
    have e := mul_le_mul_of_nonneg_right one hp
    linarith
  · intro zero
    simpa [zero] using tail

theorem eventual_iff [DecidableEq C] (S : ℕ → Finset C) (Q : ℕ → Finset P) (w : ℕ → C → ℕ)
    (c : ℕ → C → P → ℝ) (k₀ : C) (B : ℕ)
    (h : ∀ Z ≥ B, k₀ ∈ S Z ∧ (∀ p ∈ Q Z, c Z k₀ p = 1) ∧
       dispersion ((S Z).erase k₀) (Q Z) (w Z) (c Z) < principalSignal (Q Z)) :
    (∃ B', ∀ Z ≥ B', dispersion (S Z) (Q Z) (w Z) (c Z) < principalSignal (Q Z)) ↔
      (∃ B', ∀ Z ≥ B', w Z k₀ = 0) := by
  have iffPoint : ∀ Z ≥ B,
      dispersion (S Z) (Q Z) (w Z) (c Z) < principalSignal (Q Z) ↔ w Z k₀ = 0 := by
    intro Z hZ
    obtain ⟨mem, scores, tail⟩ := h Z hZ
    exact threshold_iff (S Z) (Q Z) (w Z) (c Z) mem scores tail
  constructor
  · rintro ⟨B', hh⟩
    exact ⟨max B B', fun Z hZ => (iffPoint Z ((le_max_left _ _).trans hZ)).mp
      (hh Z ((le_max_right _ _).trans hZ))⟩
  · rintro ⟨B', hh⟩
    exact ⟨max B B', fun Z hZ => (iffPoint Z ((le_max_left _ _).trans hZ)).mpr
      (hh Z ((le_max_right _ _).trans hZ))⟩

#print axioms principal_excess
#print axioms integer_cube_excess
#print axioms split_principal
#print axioms nonprincipal_bound
#print axioms threshold_iff
#print axioms eventual_iff

end OMA.SemiMagicCubes.WholeSquareRarityPrincipalClass
