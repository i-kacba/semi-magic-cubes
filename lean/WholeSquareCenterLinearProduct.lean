import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The centre-to-border linear systems and their exact size threshold. -/
namespace OMA.SemiMagicCubes.WholeSquareCenterLinearProduct

open scoped BigOperators

def phases {K ι : Type*} [Field K] (ζ : ι → K) (x : K × (ι → K)) :
    K × (ι → K) :=
  (x.1, fun i => x.1 - ζ i * x.2 i)

/-- Every phase selection gives a basis, with the centre as its first form. -/
theorem phases_bijective {K ι : Type*} [Field K] (ζ : ι → K)
    (hn : ∀ i, ζ i ≠ 0) : Function.Bijective (phases ζ) := by
  let back (x : K × (ι → K)) : K × (ι → K) :=
    (x.1, fun i => (x.1 - x.2 i) / ζ i)
  have left : Function.LeftInverse back (phases ζ) := by
    intro x
    apply Prod.ext
    · rfl
    · funext i
      change (x.1 - (x.1 - ζ i * x.2 i)) / ζ i = x.2 i
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ (hn i)]
  have right : Function.RightInverse back (phases ζ) := by
    intro x
    apply Prod.ext
    · rfl
    · funext i
      change x.1 - ζ i * ((x.1 - x.2 i) / ζ i) = x.2 i
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hn i), sub_sub_cancel]
  exact ⟨left.injective, right.surjective⟩

theorem difference_factors {K : Type*} [Field K] (ζ c u : K)
    (hz : ζ^2+ζ+1=0) :
    (c-ζ*u)*(c-ζ^2*u)=c^2+c*u+u^2 ∧
      (c-u)*(c-ζ*u)*(c-ζ^2*u)=c^3-u^3 := by
  have one : ζ^3=1 := by linear_combination (ζ-1)*hz
  have pair : (c-ζ*u)*(c-ζ^2*u)=c^2+c*u+u^2 := by
    calc
      _ = c^2-(ζ^2+ζ)*c*u+ζ^3*u^2 := by ring
      _ = _ := by rw [one, show ζ^2+ζ = -1 by linear_combination hz]; ring
  refine ⟨pair,?_⟩
  rw [mul_assoc, pair]
  ring

theorem archimedean_min {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) {ζ : ℂ}
    (hz : ‖ζ‖=1) : |c-u| ≤ ‖(c : ℂ)-ζ*(u : ℂ)‖ := by
  have d := abs_norm_sub_norm_le (c : ℂ) (ζ*(u : ℂ))
  simpa only [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc,abs_of_nonneg hu] using d

/-- Every centre-to-border cubic gap is a sum of the two indicated
differences on the perimeter. -/
theorem center_gap {A : Type*} [AddCommGroup A] (y : Fin 3 → Fin 3 → A)
    (h : ∀ i j, y i j+y 0 0=y i 0+y 0 j) (i j : Fin 3) :
    y 1 1-y i j=(y 1 0-y i 0)+(y 0 1-y 0 j) := by
  have e := congrArg₂ (· - ·) (h 1 1) (h i j)
  simpa only [add_sub_add_right_eq_sub,add_sub_add_comm] using e

/-- At an unramified prime, at most one phase has additional depth.
Here d is the rational-difference depth and n the quadratic-norm depth
after removing the common content. -/
theorem unramified_max (m d n : ℕ) (exclusive : d=0 ∨ n=0) :
    max (m+d) (max (m+n) m)=m+d+n := by
  rcases exclusive with h | h <;> omega

private theorem product_gcd_dvd {c : ℕ} (cp : 0<c) (u : Fin 8 → ℕ)
    (prim : ∀ p : ℕ, p.Prime → p ∣ c → ∃ i, ¬p ∣ u i) :
    (∏ i, c.gcd (u i)) ∣ c^7 := by
  have gpos (i : Fin 8) := Nat.gcd_pos_of_pos_left (u i) cp
  have pp : 0 < ∏ i, c.gcd (u i) := Finset.prod_pos fun i _ => gpos i
  apply (Nat.factorization_le_iff_dvd pp.ne' (pow_ne_zero _ cp.ne')).mp
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => (gpos i).ne'),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have each (i : Fin 8) : (c.gcd (u i)).factorization p ≤ c.factorization p :=
    ((Nat.factorization_le_iff_dvd (gpos i).ne' cp.ne').mpr (Nat.gcd_dvd_left _ _)) p
  by_cases hp : p.Prime
  · by_cases pd : p ∣ c
    · obtain ⟨j,hj⟩ := prim p hp pd
      have zero : (c.gcd (u j)).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun h => hj (h.trans (Nat.gcd_dvd_right c (u j))))
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), zero, add_zero]
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase j, c.factorization p :=
          Finset.sum_le_sum fun i _ => each i
        _ = _ := by simp
    · have h := Nat.factorization_eq_zero_of_not_dvd pd
      have zs (i : Fin 8) : (c.gcd (u i)).factorization p = 0 :=
        Nat.eq_zero_of_le_zero (h ▸ each i)
      simp [h,zs]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Primitivity controls the product of the eight pairwise normalized
quadratic norms by the square of the maximum root. -/
theorem primitive_norm_budget {c : ℕ} (cp : 0<c) (u : Fin 8 → ℕ)
    (prim : ∀ p : ℕ, p.Prime → p ∣ c → ∃ i, ¬p ∣ u i)
    (j : Fin 8) :
    (max c (u j))^2 * (∏ i, c.gcd (u i))^2 ≤
      ∏ i, (c^2+c*u i+(u i)^2) := by
  have gd := product_gcd_dvd cp u prim
  have bd := Nat.le_of_dvd (pow_pos cp 7) gd
  have left : (max c (u j))^2 * (∏ i, c.gcd (u i))^2 ≤
      (max c (u j))^2 * (c^7)^2 := by gcongr
  apply left.trans
  have each (i : Fin 8) : c^2 ≤ c^2+c*u i+(u i)^2 := by omega
  have jm : (max c (u j))^2 ≤ c^2+c*u j+(u j)^2 := by
    rcases le_total c (u j) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      exact each j
  calc
    _ = (∏ _i ∈ Finset.univ.erase j, c^2)*(max c (u j))^2 := by
      have size : (Finset.univ.erase j).card = 7 := by simp
      rw [Finset.prod_const, size, pow_right_comm c 2 7, mul_comm]
    _ ≤ (∏ i ∈ Finset.univ.erase j, (c^2+c*u i+(u i)^2))*(c^2+c*u j+(u j)^2) :=
      Nat.mul_le_mul (Finset.prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => each i) jm
    _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ j)

/-- The product over all places including the possible ramified correction,
in its rational form. The correction at each pair is at most three. -/
theorem full_product_bound {c : ℕ} (cp : 0<c) (u : Fin 8 → ℕ)
    (prim : ∀ p : ℕ, p.Prime → p ∣ c → ∃ i, ¬p ∣ u i)
    (j : Fin 8) (e : Fin 8 → ℝ) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 3) :
    (∏ i, e i * ((c.gcd (u i) : ℕ) : ℝ)^2 /
      ((c^2+c*u i+(u i)^2 : ℕ) : ℝ)) * ((max c (u j) : ℕ) : ℝ)^2 ≤ 3^8 := by
  let G := ∏ i : Fin 8, c.gcd (u i)
  let N := ∏ i : Fin 8, (c^2+c*u i+(u i)^2)
  have np : 0 < N := by unfold N; exact Finset.prod_pos fun i _ => by positivity
  have ep : (∏ i, e i) ≤ (3:ℝ)^8 := calc
    _ ≤ ∏ _i : Fin 8, (3:ℝ) :=
      Finset.prod_le_prod (fun i _ => (he i).1) (fun i _ => (he i).2)
    _ = _ := by simp
  have h : ((max c (u j) : ℕ) : ℝ)^2 * (G : ℝ)^2 ≤ N := by
    exact_mod_cast primitive_norm_budget cp u prim j
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
    ←Nat.cast_prod, ←Nat.cast_prod]
  change ((∏ i, e i) * (G:ℝ)^2 / (N:ℝ)) * ((max c (u j) : ℕ) : ℝ)^2 ≤ _
  rw [div_mul_eq_mul_div₀, div_le_iff₀ (by exact_mod_cast np : (0:ℝ) < N)]
  calc
    _ = (∏ i, e i) * (((max c (u j) : ℕ) : ℝ)^2 * (G:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul ep h (by positivity) (by positivity)

/-- Threshold for the fixed-place product S = E/C, with exponent a/b. -/
theorem exact_threshold {E C Z : ℝ} (cp : 0<C) {a b : ℕ} :
    (E/C)^b * Z^a < 1 ↔ E^b * Z^a < C^b := by
  rw [div_pow, div_mul_eq_mul_div₀, div_lt_iff₀ (pow_pos cp b), one_mul]

theorem ridout_real_pair (a α : ℝ) {b : ℝ} (hb : 0 < b) :
    abs (a-α*b) * b = b^2 * abs (a/b-α) := by
  have e : a-α*b=(a/b-α)*b := by field_simp [hb.ne']
  rw [e,abs_mul,abs_of_pos hb]
  ring

#print axioms phases_bijective
#print axioms difference_factors
#print axioms archimedean_min
#print axioms center_gap
#print axioms unramified_max
#print axioms primitive_norm_budget
#print axioms full_product_bound
#print axioms exact_threshold
#print axioms ridout_real_pair

end OMA.SemiMagicCubes.WholeSquareCenterLinearProduct
