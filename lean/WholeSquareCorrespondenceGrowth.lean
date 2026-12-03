import Mathlib

/-! Arithmetic and counting lemmas for WholeSquareCorrespondenceGrowth.md.
The geometry of finite covers, the height estimates and Siegel's theorem are
external inputs in that note. -/

namespace OMA.SemiMagicCubes.WholeSquareCorrespondenceGrowth

open scoped BigOperators

/-- Coordinatewise cubing is injective on the normalized rational chart. -/
theorem rational_lift_unique {ι : Type*} {x y : ι → ℚ}
    (h : ∀ i, x i ^ 3 = y i ^ 3) : x = y := by
  funext i
  exact (Odd.strictMono_pow (by decide : Odd (3 : ℕ))).injective (h i)

/-- A permutation preserves the common sum when the nine-cell total is three
times that sum. The cells may already be in the additive layout. -/
theorem same_level_of_permutation {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (x : ι → ℤ) {S T : ℤ}
    (hx : (∑ i, x i ^ 3) = 3 * S)
    (hy : (∑ i, x (e i) ^ 3) = 3 * T) : S = T := by
  have hp := Fintype.sum_equiv e (fun i => x (e i) ^ 3) (fun i => x i ^ 3)
    (fun _ => rfl)
  omega

private def chromaticQuotient (t : ℤ) : ℤ :=
  t * (t - 1)^2 + 3 * t * (t - 2)^3 + t * (t - 2) * (t - 3)^3

/-- The projectivized arrangement has Euler characteristic given by evaluating
the divided chromatic polynomial at one. -/
theorem arrangement_euler : chromaticQuotient 1 = 5 := by
  norm_num [chromaticQuotient]

/-- Multiplicativity of the Euler characteristic is an input to this equality. -/
theorem same_cover_degree {p q : ℤ}
    (h : p * (5 * 3^8) = q * (5 * 3^8)) : p = q := by
  norm_num at h
  omega

/-- Proportionality of the multiplicities and equality of the fourth
intersection powers force proportionality factor one. -/
theorem same_boundary_multiplicity {e f a b : ℕ}
    (hb : 0 < b) (hvol : a ^ 4 = b ^ 4) (hmul : b * f = a * e) : f = e := by
  have hab := Nat.pow_left_injective (by decide : (4 : ℕ) ≠ 0) hvol
  rw [hab] at hmul
  exact Nat.eq_of_mul_eq_mul_left hb hmul

/-- In a geometric Kummer component, the degree is the inertia order times the
number of points at infinity. Siegel supplies the bound on that number. -/
theorem siegel_kummer_degree {r e s : ℕ} (h : 3 ^ r = e * s)
    (he : e = 1 ∨ e = 3) (hs : s ≤ 2) :
    (r = 0 ∧ e = 1 ∧ s = 1) ∨ (r = 1 ∧ e = 3 ∧ s = 1) := by
  have hle : r ≤ 1 := by
    by_contra hn
    have hr : 2 ≤ r := by omega
    have hp : (3 : ℕ) ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
    rcases he with he | he <;> rw [h, he] at hp <;> omega
  interval_cases r <;> rcases he with he | he <;> simp_all <;> omega

/-- The projective degree comparison is the pullback of a hyperplane
through the cubing map. -/
theorem unipotent_degree_cases {δ e d : ℕ} (hδ : δ ≤ 4)
    (he : e = 1 ∨ e = 3) (hdeg : e * δ = 3 * d) :
    (e = 1 ∧ d ≤ 1) ∨ (e = 3 ∧ d ≤ 4) := by
  rcases he with rfl | rfl <;> omega

/-- Count actual edges between two finite layers, with an outgoing lower
bound at each source and an incoming upper bound at each target. -/
theorem layer_growth {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ x y, Decidable (R x y)] {b m : ℕ}
    (outgoing : ∀ x ∈ A, b ≤ (B.filter (R x)).card)
    (incoming : ∀ y ∈ B, (A.filter (fun x => R x y)).card ≤ m) :
    b * A.card ≤ m * B.card := by
  calc
    b * A.card = ∑ _x ∈ A, b := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ A, (B.filter (R x)).card := Finset.sum_le_sum outgoing
    _ = ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _y ∈ B, m := Finset.sum_le_sum incoming
    _ = m * B.card := by simp [Nat.mul_comm]

/-- Iteration needs a bound on incoming multiplicity at every step. -/
theorem iterated_growth (a : ℕ → ℕ) (b m : ℕ)
    (step : ∀ n, b * a n ≤ m * a (n + 1)) (n : ℕ) :
    b ^ n * a 0 ≤ m ^ n * a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      b ^ (n + 1) * a 0 = b * (b ^ n * a 0) := by rw [pow_succ]; ac_rfl
      _ ≤ b * (m ^ n * a n) := Nat.mul_le_mul_left b ih
      _ = m ^ n * (b * a n) := by ac_rfl
      _ ≤ m ^ n * (m * a (n + 1)) := Nat.mul_le_mul_left _ (step n)
      _ = m ^ (n + 1) * a (n + 1) := by rw [pow_succ, mul_assoc]

/-- Any available exponential upper rate strictly smaller than the net
branching rate contradicts the existence of a positive initial layer. -/
theorem growth_conflict (a : ℕ → ℝ) {r s C : ℝ}
    (h0 : 0 < a 0) (hs : 0 < s) (hrs : s < r)
    (lower : ∀ n, r ^ n * a 0 ≤ a n)
    (upper : ∀ n, a n ≤ C * s ^ n) : False := by
  have big : 1 < r / s := (lt_div_iff₀ hs).2 (by simpa using hrs)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / a 0) big
  have h := (lt_div_iff₀ (pow_pos hs n)).1 (by simpa only [div_pow] using hn)
  have hc := (div_mul_eq_mul_div C (a 0) (s ^ n))
  rw [hc, div_lt_iff₀ h0] at h
  exact (not_lt_of_ge ((lower n).trans (upper n))) (by simpa [mul_comm] using h)

/-- Exact integral comparisons at the exponent 4/9 for two arrows with no
incoming collision and an integer bound on the level multiplier. -/
theorem two_arrows_integer_threshold :
    (4 : ℕ) ^ 4 < 2 ^ 9 ∧ 2 ^ 9 ≤ (5 : ℕ) ^ 4 := by decide

#print axioms rational_lift_unique
#print axioms same_level_of_permutation
#print axioms arrangement_euler
#print axioms same_cover_degree
#print axioms same_boundary_multiplicity
#print axioms siegel_kummer_degree
#print axioms unipotent_degree_cases
#print axioms layer_growth
#print axioms iterated_growth
#print axioms growth_conflict
#print axioms two_arrows_integer_threshold

end OMA.SemiMagicCubes.WholeSquareCorrespondenceGrowth
