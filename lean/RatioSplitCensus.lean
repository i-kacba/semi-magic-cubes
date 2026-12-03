import RatioSplitFamily

/-!
# The split census for `E(3, k³)`, `k ≤ 400`

Continues `RatioSplitFamily` for `m = 3`, `n = k³`, `3 ∤ k`, with `N(k) = k(9 − k⁶)`.

**Exact finite criterion for `Test9`.** `test9_iff`: `Test9 π ↔ π mod 9 ∈ pass9`, a proved table
of 45 residues out of 81.
* `Test9` depends only on `π mod 9`.
* The cubes of `ℤ[ζ]/9` are exactly the five residues `cubes9`.
* The kernel decides the resulting `81 · 15 · 5` cases.
* `pass9_assoc`: the table is closed under the six units and under conjugation.

**Members.** `splitMembers` lists the 19 values `k ≤ 400` that satisfy the single-split
criterion `SingleSplit`: some `π` of prime norm `q ∣ N(k)` passes `Test9`, and every other prime
factor of `N(k)` is `≡ 2 (mod 3)`. Each comes with an explicit factorization.
* `noPoint_splitMembers`: `E(3, k³)` has no positive point.
* `grid_splitMembers`: the ratios `3/k³` and `k³/3` are excluded in every sorted cube grid.
* `minimal_splitMembers`: `0, 3, k³, k³ + 3` is a minimal non-realizable rectangle.

**Completeness for `1 ≤ k ≤ 400`, `3 ∤ k`.**
* `inert_complete`: `Inert k ↔ k ∈ inertMembers` (16 values).
* `split_complete`: `SingleSplit k ↔ k ∈ splitKs` (19 values).

**Coverage.** `coverage` and `census_partition` file each of the 267 values in exactly one
certificate list:
* `inertMembers`;
* `splitMembers`;
* `failCerts` (223): a split prime `q ∣ N(k)` whose `π_q` fails the table;
* `multiCerts` (9): two distinct split primes dividing `N(k)`.

The 124 primes behind these certificates are proved prime by `norm_num`
(`witnessPrimes_prime`). The two criteria are refuted as follows:
* A `fail` certificate refutes `SingleSplit`: a `π` of norm `q` is an associate of `π_q` or of
  `π̄_q` (`assoc_of_znorm`), and the table is closed under both.
* A `multi` certificate refutes `SingleSplit`: the criterion allows only one split prime.
* `fail` and `multi` certificates both exhibit a split prime, which refutes `Inert`.

**Cubic residues, on a finite range only.** `cubic_match`: for each of the 124 witness primes
`q`, `Test9 π_q` holds iff `3` is not a cube in `ZMod q`.
* Non-residues are certified by Euler's criterion, residues by an explicit cube root.
* The general equivalence (cubic reciprocity) is not claimed here.

The data blocks (`pass9`, `splitMembers`, member factorizations, `failCerts`, `multiCerts`,
`witnessPrimes`, `cubicTable`) are output of
[ratio_split_census.py](ratio_split_census.py) `lean`. Lean re-checks all of them.
-/

namespace OMA.SemiMagicCubes.RatioSplitCensus

open RectangleQuotientRankDual RatioDescentFamily RatioSplitFamily NumberField
open RectangleQuotientRankFactorization (znorm_nonneg znorm_mod_three)

/-! ## The residue table for `Test9` -/

/-- Conjugation modulo 9. -/
def pconj (r : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 := (r.1 - r.2, -r.2)

/-- `ζ^i` modulo 9. -/
def pzeta : Fin 3 → ZMod 9 × ZMod 9 := ![(1, 0), (0, 1), (-1, -1)]

/-- `rep π` modulo 9, as a function of `π mod 9`. -/
def prep (r : ZMod 9 × ZMod 9) : Fin 5 → ZMod 9 × ZMod 9 :=
  ![(1, 0), r, pmul r r, pconj r, pmul (pconj r) (pconj r)]

/-- The five cubes of `ℤ[ζ]/9`. -/
def cubes9 : List (ZMod 9 × ZMod 9) := [(0, 0), (1, 0), (3, 6), (6, 3), (8, 0)]

/-- One case of `Test9`. -/
def Good (i : Fin 3) (a : Fin 5) (Q : ZMod 9 × ZMod 9) : Prop :=
  (3 * Q.1 ≠ 0 → 3 * (Q.2 - 2 * Q.1) ≠ 0) ∧ (3 * Q.1 ≠ 0 → Q.2 = 0 → i = 0 ∧ a = 0)

/-- `Test9` on residues: `15 · 5` cases instead of `15 · 81`. -/
def T9 (r : ZMod 9 × ZMod 9) : Prop :=
  ∀ (i : Fin 3) (a : Fin 5), ∀ c ∈ cubes9, Good i a (pmul (pmul (pzeta i) (prep r a)) c)

/-- The 45 residues `π mod 9` that pass `Test9`. -/
def pass9 : List (ZMod 9 × ZMod 9) :=
   [(0, 0), (0, 3), (0, 6), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 6), (2, 8), (3, 0),
    (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 1), (4, 3), (4, 6), (4, 7),
    (5, 2), (5, 3), (5, 6), (5, 8), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7),
    (6, 8), (7, 1), (7, 3), (7, 4), (7, 6), (8, 2), (8, 3), (8, 5), (8, 6)]

lemma pcube_mem : ∀ A B : ZMod 9, pcube (A, B) ∈ cubes9 := by decide +kernel

lemma cubes9_attained : ∀ c ∈ cubes9, ∃ A B : ZMod 9, pcube (A, B) = c := by decide +kernel

lemma cast9_zconj (x : ℤ × ℤ) : cast9 (zconj x) = pconj (cast9 x) := by
  simp only [cast9, zconj, pconj, Int.cast_sub, Int.cast_neg]

lemma cast9_zpowζ (i : Fin 3) : cast9 (zpowζ i) = pzeta i := by
  fin_cases i <;> decide +kernel

lemma cast9_rep (x : ℤ × ℤ) (a : Fin 5) : cast9 (rep x a) = prep (cast9 x) a := by
  fin_cases a
  · show cast9 (1, 0) = (1, 0)
    simp [cast9]
  · rfl
  · show cast9 (zmul x x) = pmul (cast9 x) (cast9 x)
    exact cast9_zmul x x
  · show cast9 (zconj x) = pconj (cast9 x)
    exact cast9_zconj x
  · show cast9 (zmul (zconj x) (zconj x)) = pmul (pconj (cast9 x)) (pconj (cast9 x))
    rw [cast9_zmul, cast9_zconj]

lemma cast9_unit_rep (x : ℤ × ℤ) (i : Fin 3) (a : Fin 5) :
    cast9 (zmul (zpowζ i) (rep x a)) = pmul (pzeta i) (prep (cast9 x) a) := by
  rw [cast9_zmul, cast9_zpowζ, cast9_rep]

theorem test9_iff_T9 (x : ℤ × ℤ) : Test9 x ↔ T9 (cast9 x) := by
  constructor
  · intro h i a c hc
    obtain ⟨A, B, rfl⟩ := cubes9_attained c hc
    rw [← cast9_unit_rep]
    exact h i a A B
  · intro h i a A B
    have h' := h i a _ (pcube_mem A B)
    rw [← cast9_unit_rep] at h'
    exact h'

instance (r : ZMod 9 × ZMod 9) : Decidable (T9 r) := by
  delta T9 Good; infer_instance

/-- The table, decided by the kernel over all 81 residues. -/
theorem T9_iff : ∀ r : ZMod 9 × ZMod 9, T9 r ↔ r ∈ pass9 := by
  decide +kernel

/-- **The exact finite criterion.** `Test9 π` holds iff `π mod 9` lies in the 45-element table
`pass9`. -/
theorem test9_iff (x : ℤ × ℤ) : Test9 x ↔ cast9 x ∈ pass9 :=
  (test9_iff_T9 x).trans (T9_iff _)

/-- The units `±1, ±ζ, ±ζ²` modulo 9. -/
def units9 : List (ZMod 9 × ZMod 9) := [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]

/-- The table is closed under units and conjugation. -/
theorem pass9_assoc : ∀ r : ZMod 9 × ZMod 9, ∀ u ∈ units9,
    (pmul r u ∈ pass9 → r ∈ pass9) ∧ (pmul (pconj r) u ∈ pass9 → r ∈ pass9) := by
  decide +kernel

/-! ## Elements of equal prime norm -/

/-- The units of `ℤ[ζ]` as pairs. -/
def unitsZ : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]

lemma cast9_unitsZ : ∀ u ∈ unitsZ, cast9 u ∈ units9 := by decide +kernel

lemma mem_unitsZ {c : ℤ × ℤ} (h : znorm c = 1) : c ∈ unitsZ := by
  obtain ⟨a, b⟩ := c
  simp only [znorm] at h
  have hb1 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
  have hb2 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg (2 * b - a)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  interval_cases a <;> interval_cases b <;> simp_all [unitsZ]

lemma zconj_zconj (x : ℤ × ℤ) : zconj (zconj x) = x := by
  obtain ⟨a, b⟩ := x
  simp [zconj]

lemma zconj_zmul (x y : ℤ × ℤ) : zconj (zmul x y) = zmul (zconj x) (zconj y) := by
  simp only [zconj, zmul, Prod.mk.injEq]; constructor <;> ring

lemma unit_of_eq {x y c : ℤ × ℤ} (hy : znorm y ≠ 0) (h : znorm x = znorm y)
    (hx : x = zmul y c) : c ∈ unitsZ := by
  apply mem_unitsZ
  have h1 := congrArg znorm hx
  rw [znorm_zmul, h] at h1
  have h2 : znorm y * (znorm c - 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 hy
  · linarith

section Eisenstein

open RectangleQuotientRankFactorization

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
lemma assoc_aux {x π : ℤ × ℤ} (hq : (znorm π).natAbs.Prime) (h : znorm x = znorm π) :
    ∃ u ∈ unitsZ, x = zmul π u ∨ x = zmul (zconj π) u := by
  have hq0 : znorm π ≠ 0 := by
    intro h0; rw [h0] at hq; exact Nat.not_prime_zero hq
  have pπ : Prime (ev (η : 𝓞 K) π) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_znorm hζ hq)
  have hdvd : ev (η : 𝓞 K) π ∣ ev η x * ev η (zconj x) := by
    rw [ev_mul_conj hζ, h, ← ev_mul_conj hζ π]
    exact dvd_mul_right _ _
  rcases pπ.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨c', rfl⟩ := ev_surj hζ c
    have hx : x = zmul π c' := ev_inj hζ (by rw [ev_zmul (eta_rel hζ)]; exact hc)
    exact ⟨c', unit_of_eq hq0 h hx, Or.inl hx⟩
  · obtain ⟨c', rfl⟩ := ev_surj hζ c
    have hx' : zconj x = zmul π c' := ev_inj hζ (by rw [ev_zmul (eta_rel hζ)]; exact hc)
    have hx : x = zmul (zconj π) (zconj c') := by
      rw [← zconj_zmul, ← hx', zconj_zconj]
    exact ⟨zconj c', unit_of_eq (by rwa [znorm_zconj]) (by rw [znorm_zconj]; exact h) hx,
      Or.inr hx⟩

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
/-- Two elements of `ℤ[ζ]` of the same prime norm are associate up to conjugation. -/
theorem assoc_of_znorm {x π : ℤ × ℤ} (hq : (znorm π).natAbs.Prime) (h : znorm x = znorm π) :
    ∃ u ∈ unitsZ, x = zmul π u ∨ x = zmul (zconj π) u :=
  assoc_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hq h

/-- `Test9` is a property of the prime `q = N(π)`: it does not depend on the choice of `π`. -/
theorem test9_of_znorm {x π : ℤ × ℤ} (hq : (znorm π).natAbs.Prime) (h : znorm x = znorm π)
    (ht : Test9 x) : Test9 π := by
  rw [test9_iff] at ht ⊢
  obtain ⟨u, hu, hx | hx⟩ := assoc_of_znorm hq h
  · rw [hx, cast9_zmul] at ht
    exact (pass9_assoc _ _ (cast9_unitsZ u hu)).1 ht
  · rw [hx, cast9_zmul, cast9_zconj] at ht
    exact (pass9_assoc _ _ (cast9_unitsZ u hu)).2 ht

/-! ## The two criteria -/

/-- The all-inert criterion: the hypothesis of `RatioDescentFamily.family_three_cube`. -/
def Inert (k : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2

/-- The single-split criterion: the hypotheses of `RatioSplitFamily.family_three_cube_split` for
some `π` whose prime norm divides `k(9 − k⁶)`. -/
def SingleSplit (k : ℤ) : Prop :=
  ∃ x : ℤ × ℤ, (znorm x).natAbs.Prime ∧ znorm x ∣ k * (9 - k ^ 6) ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2 ∨ (p : ℤ) = znorm x) ∧ Test9 x

theorem noPoint_of_singleSplit {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) (h : SingleSplit k) :
    ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  obtain ⟨x, hq, -, hs, ht⟩ := h
  exact family_three_cube_split k hk x hq hs ht

/-! ## The 19 single-split members -/

/-- `(k, π)`: the single-split members `k ≤ 400` with `π` of norm `q`. -/
def splitMembers : List (ℤ × (ℤ × ℤ)) :=
   [(7, (3, 1)), (13, (4, 1)), (26, (4, 1)), (28, (3, 1)), (31, (6, 1)), (35, (3, 1)), (37, (7, 3)),
    (62, (6, 1)), (74, (7, 3)), (86, (7, 1)), (97, (11, 3)), (109, (12, 5)), (163, (14, 3)),
    (208, (4, 1)), (224, (3, 1)), (343, (3, 1)), (373, (21, 4)), (377, (4, 1)), (395, (10, 3))]

def splitKs : List ℤ := splitMembers.map Prod.fst

theorem splitKs_eq :
    splitKs = [7, 13, 26, 28, 31, 35, 37, 62, 74, 86, 97, 109, 163, 208, 224, 343, 373, 377, 395] :=
  rfl

/-- Explicit factorizations of `k(9 − k⁶)`: every prime factor is `≡ 2 (mod 3)` or `q = N(π)`. -/
theorem splitMembers_cert : ∀ e ∈ splitMembers, ¬ (3 : ℤ) ∣ e.1 ∧ (znorm e.2).natAbs.Prime ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ e.1 * (9 - e.1 ^ 6) → p % 3 = 2 ∨ (p : ℤ) = znorm e.2 := by
  intro e he
  simp only [splitMembers] at he
  fin_cases he <;> refine ⟨by decide, by norm_num [znorm], fun p hp hd => ?_⟩
  · -- k = 7, q = 7
    exact split_of_factors [2, 2, 2, 5, 7, 17, 173]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 13, q = 13
    exact split_of_factors [2, 2, 2, 2, 5, 5, 11, 13, 1097]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 26, q = 13
    exact split_of_factors [2, 13, 17573, 17579]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 28, q = 7
    exact split_of_factors [2, 2, 5, 7, 47, 467, 4391]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 31, q = 31
    exact split_of_factors [2, 2, 2, 11, 31, 677, 14897]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 35, q = 7
    exact split_of_factors [2, 2, 2, 2, 5, 7, 11, 23, 233, 1949]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 37, q = 37
    exact split_of_factors [2, 2, 2, 2, 2, 2, 5, 5, 37, 1013, 1583]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 62, q = 31
    exact split_of_factors [2, 5, 5, 31, 9533, 238331]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 74, q = 37
    exact split_of_factors [2, 37, 405221, 405227]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 86, q = 43
    exact split_of_factors [2, 11, 43, 53, 1091, 636059]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 97, q = 97
    exact split_of_factors [2, 2, 2, 5, 11, 97, 401, 569, 8297]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 109, q = 109
    exact split_of_factors [2, 2, 2, 2, 17, 41, 109, 929, 161879]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 163, q = 163
    exact split_of_factors [2, 2, 2, 2, 5, 5, 5, 11, 17, 29, 163, 1019, 1697]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 208, q = 13
    exact split_of_factors [2, 2, 2, 2, 5, 13, 293, 30713, 1799783]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 224, q = 7
    exact split_of_factors [2, 2, 2, 2, 2, 7, 11239421, 11239427]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 343, q = 7
    exact split_of_factors [2, 2, 2, 5, 7, 7, 7, 11, 83, 121547, 366851]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 373, q = 373
    exact split_of_factors [2, 2, 2, 2, 2, 5, 373, 648689, 25947557]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 377, q = 13
    exact split_of_factors [2, 2, 2, 5, 13, 29, 5358263, 13395659]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd
  · -- k = 395, q = 79
    exact split_of_factors [2, 2, 2, 2, 2, 5, 29, 47, 79, 317, 419, 655637]
      (by intro r hr; fin_cases hr <;> norm_num [znorm]) (by norm_num) hp hd

/-- `q ∣ k(9 − k⁶)`, `q ≡ 1 (mod 3)`, and `π` passes the table. -/
theorem splitMembers_dec : ∀ e ∈ splitMembers, znorm e.2 ∣ e.1 * (9 - e.1 ^ 6) ∧
    znorm e.2 % 3 = 1 ∧ cast9 e.2 ∈ pass9 ∧ 2 ≤ e.1 := by
  decide +kernel

theorem splitMembers_singleSplit : ∀ e ∈ splitMembers, SingleSplit e.1 := by
  intro e he
  obtain ⟨-, hq, hs⟩ := splitMembers_cert e he
  obtain ⟨hd, -, hp, -⟩ := splitMembers_dec e he
  exact ⟨e.2, hq, hd, hs, (test9_iff e.2).mpr hp⟩

lemma two_le_of_mem {k : ℤ} (hk : k ∈ splitKs) : 2 ≤ k := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact (splitMembers_dec e he).2.2.2

/-- **The members have no positive point.** -/
theorem noPoint_splitMembers {k : ℤ} (hk : k ∈ splitKs) :
    ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact noPoint_of_singleSplit (splitMembers_cert e he).1 (splitMembers_singleSplit e he)

/-- **Grid exclusion.** For each member, ratios `3/k³` and `k³/3` are impossible in every sorted
rational cube grid. -/
theorem grid_splitMembers {k : ℤ} (hk : k ∈ splitKs) {x : ResearchClaims.Grid ℚ}
    (hx : ResearchClaims.SortedRootGrid x) {i k' j l : Fin 3} (hik : i < k') (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ 3 / (k : ℚ) ^ 3 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ (k : ℚ) ^ 3 / 3 := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show (0 : ℤ) < k by linarith [two_le_of_mem hk])
  exact RectangleGapRatio.excluded (by norm_num) (pow_pos hkpos 3) (noPoint_splitMembers hk)
    hx hik hjl

/-- **Minimal rectangles.** For each member, `0, 3, k³, k³ + 3` is a minimal non-realizable
offset set. -/
theorem minimal_splitMembers {k : ℤ} (hk : k ∈ splitKs) :
    ¬ ShapeTranslate.Realizable (RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3)) ∧
      ∀ s ⊂ RectangleProperSubsets.corners 0 3 ((k : ℚ) ^ 3), ShapeTranslate.Realizable s :=
  minimal_of_noPoint (two_le_of_mem hk) (noPoint_splitMembers hk)

/-! ## Certificates for every other `k ≤ 400` -/

/-- `(k, q, π)`: a split prime `q = N(π)` dividing `k(9 − k⁶)` with `π` outside the table. -/
def failCerts : List (ℤ × ℕ × (ℤ × ℤ)) :=
   [(4, 61, (9, 4)), (5, 61, (9, 4)), (8, 103, (11, 2)), (10, 997, (36, 13)), (14, 67, (9, 2)),
    (16, 4093, (68, 9)), (19, 73, (9, 1)), (20, 151, (14, 5)), (22, 10651, (119, 54)),
    (25, 73, (9, 1)), (29, 3049, (63, 23)), (32, 6553, (91, 27)), (34, 39301, (225, 76)),
    (38, 439, (23, 5)), (40, 63997, (292, 139)), (43, 4969, (80, 27)), (44, 103, (11, 2)),
    (47, 51913, (253, 64)), (49, 67, (9, 2)), (50, 523, (26, 9)), (52, 61, (9, 4)),
    (53, 67, (9, 2)), (55, 2029, (52, 25)), (56, 61, (9, 4)), (58, 499, (25, 7)),
    (59, 103, (11, 2)), (61, 61, (9, 4)), (64, 262147, (513, 2)), (65, 61, (9, 4)),
    (67, 67, (9, 2)), (68, 7669, (100, 37)), (70, 61, (9, 4)), (71, 67, (9, 2)), (73, 73, (9, 1)),
    (76, 438979, (763, 333)), (77, 643, (29, 11)), (79, 73, (9, 1)), (83, 71473, (299, 83)),
    (85, 67, (9, 2)), (88, 523, (26, 9)), (89, 352483, (621, 59)), (92, 73, (9, 1)),
    (94, 830587, (1046, 423)), (95, 103, (11, 2)), (98, 73, (9, 1)), (100, 757, (28, 1)),
    (101, 515149, (828, 383)), (103, 103, (11, 2)), (104, 48907, (233, 26)),
    (106, 1191013, (1228, 369)), (107, 367, (22, 9)), (110, 5179, (83, 38)),
    (112, 56197, (253, 36)), (113, 61, (9, 4)), (115, 151, (14, 5)), (116, 67, (9, 2)),
    (118, 61, (9, 4)), (119, 38299, (207, 25)), (121, 73, (9, 1)), (122, 61, (9, 4)),
    (124, 1906621, (1499, 279)), (125, 244141, (549, 140)), (127, 61, (9, 4)), (128, 2713, (56, 9)),
    (130, 67, (9, 2)), (131, 61, (9, 4)), (134, 67, (9, 2)), (136, 499, (25, 7)),
    (137, 15679, (143, 53)), (139, 103, (11, 2)), (140, 73, (9, 1)), (142, 2863291, (1946, 821)),
    (143, 1531, (45, 19)), (145, 193, (16, 7)), (146, 73, (9, 1)), (148, 67, (9, 2)),
    (149, 1653973, (1404, 283)), (151, 151, (14, 5)), (152, 67, (9, 2)), (154, 271, (19, 9)),
    (155, 116371, (386, 125)), (157, 2131, (50, 9)), (158, 788863, (954, 151)),
    (160, 14173, (121, 4)), (161, 3967, (67, 9)), (164, 991, (35, 9)), (166, 193, (16, 7)),
    (167, 787, (29, 2)), (169, 51349, (252, 65)), (170, 103, (11, 2)), (172, 193, (16, 7)),
    (175, 2269, (55, 27)), (176, 727, (31, 13)), (178, 61, (9, 4)), (179, 61, (9, 4)),
    (181, 370609, (657, 112)), (184, 6229501, (2749, 625)), (185, 54583, (238, 9)),
    (187, 61, (9, 4)), (188, 61, (9, 4)), (190, 6858997, (2732, 243)), (191, 42487, (238, 117)),
    (193, 193, (16, 7)), (194, 73, (9, 1)), (196, 727, (31, 13)), (197, 67, (9, 2)),
    (199, 1970149, (1620, 767)), (200, 73, (9, 1)), (202, 8242411, (3301, 1386)),
    (203, 643, (29, 11)), (205, 67, (9, 2)), (206, 103, (11, 2)), (209, 4564663, (2453, 999)),
    (211, 69073, (301, 117)), (212, 3049, (63, 23)), (214, 103, (11, 2)), (215, 67, (9, 2)),
    (218, 941839, (1098, 355)), (220, 193, (16, 7)), (221, 1249, (40, 13)),
    (223, 1108957, (1177, 324)), (226, 1093, (36, 7)), (229, 545863, (853, 414)),
    (230, 1759, (45, 7)), (232, 60913, (269, 53)), (233, 5227, (81, 23)), (235, 61, (9, 4)),
    (236, 29671, (194, 59)), (238, 73, (9, 1)), (239, 61, (9, 4)), (241, 193, (16, 7)),
    (242, 103, (11, 2)), (244, 61, (9, 4)), (245, 6709, (92, 27)), (248, 61, (9, 4)),
    (250, 67, (9, 2)), (251, 1021, (36, 11)), (253, 61, (9, 4)), (254, 67, (9, 2)),
    (256, 1549, (45, 17)), (260, 367, (22, 9)), (262, 3847, (63, 2)), (263, 96763, (353, 119)),
    (265, 103, (11, 2)), (268, 67, (9, 2)), (269, 2433139, (1687, 297)), (271, 271, (19, 9)),
    (272, 67, (9, 2)), (274, 20570821, (4540, 9)), (275, 2599609, (1703, 200)), (277, 613, (28, 9)),
    (278, 30649, (187, 27)), (280, 21951997, (4972, 639)), (281, 11094019, (3730, 1053)),
    (283, 2266519, (1577, 155)), (284, 2082391, (1490, 99)), (286, 67, (9, 2)), (287, 787, (29, 2)),
    (289, 50497, (239, 32)), (292, 73, (9, 1)), (295, 271, (19, 9)), (296, 61, (9, 4)),
    (298, 73, (9, 1)), (299, 619, (27, 5)), (302, 151, (14, 5)), (304, 547, (27, 13)),
    (305, 61, (9, 4)), (307, 307, (18, 1)), (308, 1399, (43, 18)), (310, 61, (9, 4)),
    (311, 73, (9, 1)), (313, 306643, (574, 43)), (314, 61, (9, 4)), (316, 31554493, (6484, 3091)),
    (317, 67, (9, 2)), (319, 8115439, (3222, 1037)), (320, 619, (27, 5)), (322, 151, (14, 5)),
    (323, 4212283, (2151, 214)), (325, 536377, (819, 227)), (326, 3733, (63, 4)),
    (328, 757, (28, 1)), (329, 577, (27, 8)), (331, 67, (9, 2)), (332, 3326761, (2051, 611)),
    (335, 67, (9, 2)), (337, 9568189, (3500, 1133)), (338, 151, (14, 5)), (340, 73, (9, 1)),
    (341, 19825909, (4860, 977)), (344, 12757, (124, 27)), (346, 73, (9, 1)),
    (347, 15361, (139, 40)), (349, 67, (9, 2)), (350, 2522059, (1665, 167)), (352, 439, (23, 5)),
    (353, 67, (9, 2)), (355, 9973, (108, 19)), (356, 446713, (769, 328)), (358, 151, (14, 5)),
    (359, 73, (9, 1)), (361, 61, (9, 4)), (362, 61, (9, 4)), (365, 73, (9, 1)), (367, 367, (22, 9)),
    (368, 103, (11, 2)), (370, 61, (9, 4)), (371, 61, (9, 4)), (374, 168211, (441, 71)),
    (376, 103, (11, 2)), (379, 13291, (131, 45)), (380, 20107, (153, 26)),
    (383, 137029, (425, 173)), (385, 523, (26, 9)), (386, 193, (16, 7)), (388, 67, (9, 2)),
    (389, 29431933, (5963, 1319)), (391, 563929, (823, 175)), (392, 1009, (35, 8)),
    (394, 61162987, (9018, 4097)), (397, 151, (14, 5)), (398, 67, (9, 2)), (400, 661, (29, 9))]

/-- `(k, p₁, p₂)`: two distinct split primes dividing `k(9 − k⁶)`. -/
def multiCerts : List (ℤ × ℕ × ℕ) :=
   [(91, 7, 13), (133, 7, 19), (182, 7, 13), (217, 7, 31), (247, 13, 19), (259, 7, 37),
    (266, 7, 19), (301, 7, 43), (364, 7, 13)]

def wp₁ : List ℕ :=
   [7, 37, 73, 109, 271, 439, 577, 661, 991, 1093, 1549, 2269, 3847, 5179, 7669, 13291, 20107,
    39301, 51349, 60913, 96763, 244141, 370609, 536377, 830587, 1653973, 2266519, 2863291, 6229501,
    9568189, 21951997]

def wp₂ : List ℕ :=
   [13, 43, 79, 151, 307, 499, 613, 727, 997, 1249, 1759, 2713, 3967, 5227, 9973, 14173, 29671,
    42487, 51913, 63997, 116371, 262147, 438979, 545863, 941839, 1906621, 2433139, 3326761, 6858997,
    11094019, 29431933]

def wp₃ : List ℕ :=
   [19, 61, 97, 163, 367, 523, 619, 757, 1009, 1399, 2029, 3049, 4093, 6553, 10651, 15361, 30649,
    48907, 54583, 69073, 137029, 306643, 446713, 563929, 1108957, 1970149, 2522059, 4212283,
    8115439, 19825909, 31554493]

def wp₄ : List ℕ :=
   [31, 67, 103, 193, 373, 547, 643, 787, 1021, 1531, 2131, 3733, 4969, 6709, 12757, 15679, 38299,
    50497, 56197, 71473, 168211, 352483, 515149, 788863, 1191013, 2082391, 2599609, 4564663,
    8242411, 20570821, 61162987]

/-- The 124 primes used by the census certificates. -/
def witnessPrimes : List ℕ := wp₁ ++ wp₂ ++ wp₃ ++ wp₄

lemma wp₁_prime : ∀ p ∈ wp₁, p.Prime := by
  intro p hp; simp only [wp₁] at hp; fin_cases hp <;> norm_num

lemma wp₂_prime : ∀ p ∈ wp₂, p.Prime := by
  intro p hp; simp only [wp₂] at hp; fin_cases hp <;> norm_num

lemma wp₃_prime : ∀ p ∈ wp₃, p.Prime := by
  intro p hp; simp only [wp₃] at hp; fin_cases hp <;> norm_num

lemma wp₄_prime : ∀ p ∈ wp₄, p.Prime := by
  intro p hp; simp only [wp₄] at hp; fin_cases hp <;> norm_num

theorem witnessPrimes_prime : ∀ p ∈ witnessPrimes, p.Prime := by
  intro p hp
  simp only [witnessPrimes, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  exacts [wp₁_prime p h, wp₂_prime p h, wp₃_prime p h, wp₄_prime p h]

theorem failCerts_ok : ∀ e ∈ failCerts, e.2.1 ∈ witnessPrimes ∧ e.2.1 % 3 = 1 ∧
    (e.2.1 : ℤ) ∣ e.1 * (9 - e.1 ^ 6) ∧ znorm e.2.2 = e.2.1 ∧ cast9 e.2.2 ∉ pass9 := by
  decide +kernel

theorem multiCerts_ok : ∀ e ∈ multiCerts, e.2.1 ∈ witnessPrimes ∧ e.2.2 ∈ witnessPrimes ∧
    e.2.1 ≠ e.2.2 ∧ e.2.1 % 3 = 1 ∧ e.2.2 % 3 = 1 ∧ (e.2.1 : ℤ) ∣ e.1 * (9 - e.1 ^ 6) ∧
    (e.2.2 : ℤ) ∣ e.1 * (9 - e.1 ^ 6) := by
  decide +kernel

/-- **Coverage.** Every `1 ≤ k ≤ 400` with `3 ∤ k` carries a certificate. -/
theorem coverage : ∀ n ∈ List.range 401, n % 3 ≠ 0 → n ≠ 0 →
    (n : ℤ) ∈ inertMembers ∨ (n : ℤ) ∈ splitKs ∨ (n : ℤ) ∈ failCerts.map Prod.fst ∨
      (n : ℤ) ∈ multiCerts.map Prod.fst := by
  decide +kernel

/-- The four certificate lists partition the 267 values: `16 + 19 + 223 + 9`, no repetitions. -/
theorem census_partition : inertMembers.length = 16 ∧ splitKs.length = 19 ∧
    failCerts.length = 223 ∧ multiCerts.length = 9 ∧
    (inertMembers ++ splitKs ++ failCerts.map Prod.fst ++ multiCerts.map Prod.fst).Nodup ∧
    ((List.range 401).filter (fun n => n % 3 != 0 && n != 0)).length = 267 := by
  decide +kernel

lemma cover {k : ℤ} (h1 : 1 ≤ k) (h400 : k ≤ 400) (h3 : ¬ (3 : ℤ) ∣ k) :
    k ∈ inertMembers ∨ k ∈ splitKs ∨ k ∈ failCerts.map Prod.fst ∨
      k ∈ multiCerts.map Prod.fst := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
  exact coverage n (List.mem_range.mpr (by omega)) (by omega) (by omega)

/-! ## Completeness -/

lemma splitPrime_of_not_inert {k : ℤ} (h1 : 1 ≤ k) (h400 : k ≤ 400) (h3 : ¬ (3 : ℤ) ∣ k)
    (hk : k ∉ inertMembers) : ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ (p : ℤ) ∣ k * (9 - k ^ 6) := by
  rcases cover h1 h400 h3 with hi | hs | hf | hm
  · exact absurd hi hk
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨-, hq, -⟩ := splitMembers_cert e he
    obtain ⟨hd, h31, -, -⟩ := splitMembers_dec e he
    have hn := Int.natAbs_of_nonneg (znorm_nonneg e.2)
    exact ⟨_, hq, by omega, by rw [hn]; exact hd⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hw, h31, hd, -, -⟩ := failCerts_ok e he
    exact ⟨_, witnessPrimes_prime _ hw, h31, hd⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hw, -, -, h31, -, hd, -⟩ := multiCerts_ok e he
    exact ⟨_, witnessPrimes_prime _ hw, h31, hd⟩

/-- **The inert list is complete.** For `1 ≤ k ≤ 400`, `3 ∤ k`: `Inert k ↔ k ∈ inertMembers`. -/
theorem inert_complete {k : ℤ} (h1 : 1 ≤ k) (h400 : k ≤ 400) (h3 : ¬ (3 : ℤ) ∣ k) :
    Inert k ↔ k ∈ inertMembers := by
  refine ⟨fun hI => ?_, fun hk => (inertMembers_cert k hk).2⟩
  by_contra hk
  obtain ⟨p, hp, hp1, hd⟩ := splitPrime_of_not_inert h1 h400 h3 hk
  have := hI p hp hd
  omega

theorem not_singleSplit_of_inert {k : ℤ} (hk : k ∈ inertMembers) : ¬ SingleSplit k := by
  rintro ⟨x, hq, hd, -, -⟩
  have hn := Int.natAbs_of_nonneg (znorm_nonneg x)
  have h2 := (inertMembers_cert k hk).2 _ hq (by rw [hn]; exact hd)
  exact znorm_mod_three x (by omega)

theorem not_singleSplit_of_fail {e : ℤ × ℕ × (ℤ × ℤ)} (he : e ∈ failCerts) :
    ¬ SingleSplit e.1 := by
  rintro ⟨x, -, -, hs, ht⟩
  obtain ⟨hw, h31, hd, hπ, hfail⟩ := failCerts_ok e he
  have hp := witnessPrimes_prime _ hw
  rcases hs _ hp hd with h | h
  · omega
  · have hq : (znorm e.2.2).natAbs.Prime := by rw [hπ]; simpa using hp
    exact hfail ((test9_iff _).mp (test9_of_znorm hq (by rw [hπ, h]) ht))

theorem not_singleSplit_of_multi {e : ℤ × ℕ × ℕ} (he : e ∈ multiCerts) : ¬ SingleSplit e.1 := by
  rintro ⟨x, -, -, hs, -⟩
  obtain ⟨hw1, hw2, hne, h1, h2, hd1, hd2⟩ := multiCerts_ok e he
  rcases hs _ (witnessPrimes_prime _ hw1) hd1 with h | h
  · omega
  rcases hs _ (witnessPrimes_prime _ hw2) hd2 with h' | h'
  · omega
  exact hne (by exact_mod_cast h.trans h'.symm)

/-- **The single-split list is complete.** For `1 ≤ k ≤ 400`, `3 ∤ k`:
`SingleSplit k ↔ k ∈ splitKs`. -/
theorem split_complete {k : ℤ} (h1 : 1 ≤ k) (h400 : k ≤ 400) (h3 : ¬ (3 : ℤ) ∣ k) :
    SingleSplit k ↔ k ∈ splitKs := by
  refine ⟨fun hS => ?_, fun hk => ?_⟩
  · rcases cover h1 h400 h3 with hi | hs | hf | hm
    · exact absurd hS (not_singleSplit_of_inert hi)
    · exact hs
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact absurd hS (not_singleSplit_of_fail he)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact absurd hS (not_singleSplit_of_multi he)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact splitMembers_singleSplit e he

/-! ## Cubic residues on the census primes (finite range) -/

/-- `(q, π, y)`: every witness prime `q = N(π)`, with `y³ ≡ 3 (mod q)` when `π` fails the table
(`y = 0` otherwise). -/
def cubicTable : List (ℕ × (ℤ × ℤ) × ℕ) :=
   [(7, (3, 1), 0), (13, (4, 1), 0), (19, (5, 2), 0), (31, (6, 1), 0), (37, (7, 3), 0),
    (43, (7, 1), 0), (61, (9, 4), 52), (67, (9, 2), 53), (73, (9, 1), 25), (79, (10, 3), 0),
    (97, (11, 3), 0), (103, (11, 2), 95), (109, (12, 5), 0), (151, (14, 5), 131), (163, (14, 3), 0),
    (193, (16, 7), 166), (271, (19, 9), 24), (307, (18, 1), 192), (367, (22, 9), 260),
    (373, (21, 4), 0), (439, (23, 5), 390), (499, (25, 7), 78), (523, (26, 9), 50),
    (547, (27, 13), 243), (577, (27, 8), 329), (613, (28, 9), 505), (619, (27, 5), 490),
    (643, (29, 11), 77), (661, (29, 9), 580), (727, (31, 13), 176), (757, (28, 1), 228),
    (787, (29, 2), 620), (991, (35, 9), 133), (997, (36, 13), 10), (1009, (35, 8), 706),
    (1021, (36, 11), 292), (1093, (36, 7), 243), (1249, (40, 13), 569), (1399, (43, 18), 194),
    (1531, (45, 19), 661), (1549, (45, 17), 854), (1759, (45, 7), 1529), (2029, (52, 25), 926),
    (2131, (50, 9), 1974), (2269, (55, 27), 2094), (2713, (56, 9), 367), (3049, (63, 23), 3020),
    (3733, (63, 4), 326), (3847, (63, 2), 297), (3967, (67, 9), 317), (4093, (68, 9), 2153),
    (4969, (80, 27), 1897), (5179, (83, 38), 4231), (5227, (81, 23), 4684), (6553, (91, 27), 3231),
    (6709, (92, 27), 5059), (7669, (100, 37), 68), (9973, (108, 19), 1493), (10651, (119, 54), 368),
    (12757, (124, 27), 2544), (13291, (131, 45), 379), (14173, (121, 4), 4680),
    (15361, (139, 40), 347), (15679, (143, 53), 15542), (20107, (153, 26), 19727),
    (29671, (194, 59), 236), (30649, (187, 27), 278), (38299, (207, 25), 25058),
    (39301, (225, 76), 32128), (42487, (238, 117), 14723), (48907, (233, 26), 104),
    (50497, (239, 32), 21512), (51349, (252, 65), 40424), (51913, (253, 64), 30198),
    (54583, (238, 9), 10957), (56197, (253, 36), 112), (60913, (269, 53), 232),
    (63997, (292, 139), 7871), (69073, (301, 117), 211), (71473, (299, 83), 216),
    (96763, (353, 119), 263), (116371, (386, 125), 18943), (137029, (425, 173), 23119),
    (168211, (441, 71), 11892), (244141, (549, 140), 244016), (262147, (513, 2), 262083),
    (306643, (574, 43), 124497), (352483, (621, 59), 89), (370609, (657, 112), 90405),
    (438979, (763, 333), 216368), (446713, (769, 328), 375058), (515149, (828, 383), 355207),
    (536377, (819, 227), 536052), (545863, (853, 414), 229), (563929, (823, 175), 563538),
    (788863, (954, 151), 16671), (830587, (1046, 423), 92149), (941839, (1098, 355), 218),
    (1108957, (1177, 324), 305431), (1191013, (1228, 369), 568318), (1653973, (1404, 283), 149),
    (1906621, (1499, 279), 1694108), (1970149, (1620, 767), 750265), (2082391, (1490, 99), 284),
    (2266519, (1577, 155), 2266236), (2433139, (1687, 297), 869921),
    (2522059, (1665, 167), 1461769), (2599609, (1703, 200), 976920),
    (2863291, (1946, 821), 2863149), (3326761, (2051, 611), 2892293), (4212283, (2151, 214), 323),
    (4564663, (2453, 999), 209), (6229501, (2749, 625), 5572291), (6858997, (2732, 243), 5026232),
    (8115439, (3222, 1037), 319), (8242411, (3301, 1386), 761685), (9568189, (3500, 1133), 9567852),
    (11094019, (3730, 1053), 9913033), (19825909, (4860, 977), 13759765),
    (20570821, (4540, 9), 18423118), (21951997, (4972, 639), 70606),
    (29431933, (5963, 1319), 4594889), (31554493, (6484, 3091), 24877467),
    (61162987, (9018, 4097), 12018491)]

theorem cubicTable_ok : ∀ e ∈ cubicTable, e.1 ∈ witnessPrimes ∧ znorm e.2.1 = e.1 ∧
    e.1 % 3 = 1 ∧ (cast9 e.2.1 ∈ pass9 → 3 ^ ((e.1 - 1) / 3) % e.1 ≠ 1) ∧
    (cast9 e.2.1 ∉ pass9 → e.2.2 ^ 3 % e.1 = 3) := by
  decide +kernel

theorem cubicTable_covers : ∀ p ∈ witnessPrimes, p ∈ cubicTable.map Prod.fst := by
  decide +kernel

/-- Euler's criterion, the easy half: if `3^((q−1)/3) ≢ 1`, then `3` is not a cube mod `q`. -/
lemma not_cube {q : ℕ} (hq : q.Prime) (h3 : q % 3 = 1) (h : 3 ^ ((q - 1) / 3) % q ≠ 1) :
    ¬ ∃ y : ZMod q, y ^ 3 = 3 := by
  have := Fact.mk hq
  have h2 := hq.two_le
  rintro ⟨y, hy⟩
  have hq3 : (3 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod q) = ((0 : ℕ) : ZMod q) := by push_cast; exact h0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 3 < q), Nat.zero_mod] at h0'
    omega
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hq3; rw [← hy]; ring
  have hf : y ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hc : ((3 ^ ((q - 1) / 3) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    rw [← hy, ← pow_mul, Nat.mul_div_cancel' (by omega : 3 ∣ q - 1), hf]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < q)] at hc
  exact h hc

lemma cubic_iff {q : ℕ} (hq : q.Prime) {π : ℤ × ℤ} {y : ℕ} (h3 : q % 3 = 1)
    (hpass : cast9 π ∈ pass9 → 3 ^ ((q - 1) / 3) % q ≠ 1)
    (hfail : cast9 π ∉ pass9 → y ^ 3 % q = 3) :
    Test9 π ↔ ¬ ∃ z : ZMod q, z ^ 3 = 3 := by
  have h2 := hq.two_le
  rw [test9_iff]
  refine ⟨fun hp => not_cube hq h3 (hpass hp), fun hn => ?_⟩
  by_contra hp
  apply hn
  refine ⟨(y : ZMod q), ?_⟩
  have hc : ((y ^ 3 : ℕ) : ZMod q) = ((3 : ℕ) : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', hfail hp, Nat.mod_eq_of_lt (by omega : 3 < q)]
  push_cast at hc
  exact hc

/-- **`Test9` is cubic non-residuosity of 3, on the 124 census primes.** For every witness prime
`q = N(π)`: `Test9 π ↔ 3` is not a cube modulo `q`. The general statement is not claimed. -/
theorem cubic_match : ∀ e ∈ cubicTable,
    znorm e.2.1 = e.1 ∧ (Test9 e.2.1 ↔ ¬ ∃ z : ZMod e.1, z ^ 3 = 3) := by
  intro e he
  obtain ⟨hw, hn, h3, hp, hf⟩ := cubicTable_ok e he
  exact ⟨hn, cubic_iff (witnessPrimes_prime _ hw) h3 hp hf⟩

end OMA.SemiMagicCubes.RatioSplitCensus

#print axioms OMA.SemiMagicCubes.RatioSplitCensus.test9_iff
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.pass9_assoc
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.assoc_of_znorm
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.test9_of_znorm
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.noPoint_of_singleSplit
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.splitKs_eq
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.splitMembers_cert
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.splitMembers_dec
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.splitMembers_singleSplit
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.noPoint_splitMembers
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.grid_splitMembers
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.minimal_splitMembers
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.witnessPrimes_prime
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.failCerts_ok
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.multiCerts_ok
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.coverage
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.census_partition
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.inert_complete
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.split_complete
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.cubicTable_ok
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.cubicTable_covers
#print axioms OMA.SemiMagicCubes.RatioSplitCensus.cubic_match
