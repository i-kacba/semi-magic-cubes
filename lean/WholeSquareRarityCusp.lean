import InertGridScaling
import NonunitGapDeterminant

/-! How the spacing of the outer three roots truncates the real and inert-prime cusp. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCusp

open ResearchClaims PrimitiveRoots

/-- A common divisor of the two consecutive root gaps gives a height cost on the
    first row. The largest two rows may be arbitrarily far apart. -/
theorem spacing_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ}
    (left : d ∣ g 2 1 - g 2 0) (right : d ∣ g 2 2 - g 2 1) :
    2 * d * g 2 2 ^ 2 < g 0 2 ^ 3 - g 0 0 ^ 3 := by
  let x := g 2 0
  let z := g 2 2
  have hx : 0 < x := hg.2.1 2 0
  have hxz : x < z := hg.2.2.1 2 (by decide : (0 : Fin 3) < 2)
  have hz : 0 < z := hx.trans hxz
  have dl := Int.le_of_dvd (sub_pos.mpr (hg.2.2.1 2 (by decide : (0 : Fin 3) < 1))) left
  have dr := Int.le_of_dvd (sub_pos.mpr (hg.2.2.1 2 (by decide : (1 : Fin 3) < 2))) right
  have span : 2 * d ≤ z - x := by dsimp [z,x]; omega
  calc
    2 * d * z^2 ≤ (z-x) * z^2 := mul_le_mul_of_nonneg_right span (sq_nonneg _)
    _ < (z-x) * (z^2 + z*x + x^2) := by
      apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hxz)
      linarith only [mul_pos hz hx, sq_nonneg x]
    _ = z^3-x^3 := by ring
    _ = g 0 2^3-g 0 0^3 := by
      dsimp [x,z]; linarith only [AxialSearch.rectangle hg 2 0 2 0]

theorem real_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) :
    2 * g 2 2 ^ 2 < g 0 2 ^ 3 - g 0 0 ^ 3 := by
  simpa using spacing_cutoff hg (d := 1) (one_dvd _) (one_dvd _)

/-- If two rows vanish at p, every entry in the remaining row is a unit. -/
theorem outer_units {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p : ℕ} (hp : p.Prime) (small : ∀ i j : Fin 3, i < 2 → (p : ℤ) ∣ g i j)
    (j : Fin 3) : ¬ (p : ℤ) ∣ g 2 j := by
  intro dz
  apply prim p hp
  apply InertGridScaling.row_column_dvd hg (r := 0) (c := j)
  · exact fun a => small 0 a (by decide)
  · intro i
    fin_cases i
    · exact small 0 j (by decide)
    · exact small 1 j (by decide)
    · exact dz

/-- At each inert prime the full cubed modulus divides every outer root difference. -/
theorem inert_spacing {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p k : ℕ} (hp : p.Prime) (hi : p % 3 = 2) (hk : 0 < k)
    (small : ∀ i j : Fin 3, i < 2 → (p : ℤ)^k ∣ g i j) (j l : Fin 3) :
    (p : ℤ)^(3*k) ∣ g 2 l - g 2 j := by
  let : Fact p.Prime := ⟨hp⟩
  have unit := outer_units hg prim hp
    (fun i a h => (dvd_pow_self _ hk.ne').trans (small i a h)) j
  have hd : (p : ℤ)^(3*k) ∣ g 2 l^3 - g 2 j^3 := by
    rw [show g 2 l^3-g 2 j^3 = g 0 l^3-g 0 j^3 by
      linarith only [AxialSearch.rectangle hg 2 0 l j], Nat.mul_comm, pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd (small 0 l (by decide)) 3)
      (pow_dvd_pow_of_dvd (small 0 j (by decide)) 3)
  have hf : ¬ (p : ℤ) ∣ (g 2 l)^2 + (g 2 l)*(g 2 j) + (g 2 j)^2 :=
    fun h => unit (NonunitGapDeterminant.inert_form_dvd hi h).2
  apply (((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hf).pow_left
    (m := 3*k)).dvd_of_dvd_mul_right
  rw [show (g 2 l - g 2 j) * ((g 2 l)^2 + (g 2 l)*(g 2 j) + (g 2 j)^2) =
    g 2 l^3 - g 2 j^3 by ring]
  exact hd

/-- The different prime powers constrain the same real interval, so their product enters. -/
theorem joint_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (S : Finset ℕ) (k : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 2 ∧ 0 < k p)
    (small : ∀ p ∈ S, ∀ i j : Fin 3, i < 2 → (p : ℤ)^(k p) ∣ g i j) :
    2 * (∏ p ∈ S, (p : ℤ)^(3*k p)) * g 2 2 ^ 2 < g 0 2 ^ 3 - g 0 0 ^ 3 := by
  have pair (j l : Fin 3) : (∏ p ∈ S, (p : ℤ)^(3*k p)) ∣ g 2 l - g 2 j := by
    apply DeterminantCredit.combine_primes (fun p => 3*k p) (fun p h => (hs p h).1)
    exact fun p h => inert_spacing hg prim (hs p h).1 (hs p h).2.1 (hs p h).2.2 (small p h) j l
  exact spacing_cutoff hg (pair 0 1) (pair 1 2)

/-- Model mass of all dyadic shells, allowing the scale factor to grow linearly
    in the shell index (logarithmically in height). -/
theorem dyadic_model_tail (A L : ℝ) :
    HasSum (fun n : ℕ => (A + L*(n:ℝ)) * (1/8:ℝ)^n) (8*A/7 + 8*L/49) := by
  have g := hasSum_geometric_of_lt_one (r := (1/8:ℝ)) (by norm_num) (by norm_num)
  have w := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/8:ℝ)) (by norm_num)
  have total := (g.mul_left A).add (w.mul_left L)
  rw [show (fun n : ℕ => (A + L*(n:ℝ)) * (1/8:ℝ)^n) =
    (fun n : ℕ => A*(1/8:ℝ)^n + L*((n:ℝ)*(1/8:ℝ)^n)) by funext n; ring,
    show 8*A/7 + 8*L/49 = A*(1-1/8:ℝ)⁻¹ + L*((1/8:ℝ)/(1-1/8)^2) by ring]
  exact total

#print axioms dyadic_model_tail
#print axioms spacing_cutoff
#print axioms real_cutoff
#print axioms outer_units
#print axioms inert_spacing
#print axioms joint_cutoff

end OMA.SemiMagicCubes.WholeSquareRarityCusp
