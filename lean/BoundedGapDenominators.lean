import RationalGapDenominator

/-!
# Denominators of rational grids with fixed gaps and at most two split primes

`global_descent_mixed_differences.md`, "A denominator bound with at most two split primes".
Fix positive integer adjacent gaps `H₁, H₂` (along rows) and `V₁, V₂` (along columns), with
total cube span `T = H₁ + H₂ + V₁ + V₂`. Let `x` be nine distinct positive rationals with
`x i j ³ = x 0 0 ³ + a i + b j`, `a = (0, V₁, V₁+V₂)`, `b = (0, H₁, H₁+H₂)` (`FixedGapGrid`), and
`W = lcd x` the least common denominator of the nine roots. Split `W = I · S` with `S` built
from primes `≡ 1 (mod 3)` and `I` from the others, and put `c = 3` if `3 ∣ I`, `c = 1` otherwise.

* `inert_spacing`: `(8 I³)³ < c³ W³ T`. All nine scaled roots agree modulo `I³/c`.
* `split_spacing`: for every prime `p ≡ 1 (mod 3)` with `p^e ∣ W` (`e ≥ 1`),
  `(2 I³ p^(3e))³ < c³ W³ T`. Three of the nine scaled roots agree modulo `p^(3e)`.
* `two_split_bound`: if `W = I A B` with `A ≥ B`, each of `A, B` equal to `1` or to a power of a
  prime `≡ 1 (mod 3)`, then `64 W³ < c⁶ T²`. If moreover `A > 1`, then `(2 I² A)³ < c³ T`.

The real span: the scaled roots lie in `[y 0 0, y 2 2]` and `(y 2 2 - y 0 0)³ < W³ T`. The
residues: at primes `≢ 1 (mod 3)` other than 3 the norm form `Q` is a unit, at 3 it has
valuation one, and at a split prime the nine residues lie among the at most three cube roots
of one value, so three share a residue (pigeonhole) and then agree modulo `p^(3e)`.
-/

namespace OMA.SemiMagicCubes.BoundedGapDenominators

open OMA.SemiMagicCubes RationalGapDenominator

/-! ## Spacing of congruent integers -/

/-- Integers pairwise congruent modulo `K > 0` inside `[lo, hi]`: `(card - 1) K ≤ hi - lo`. -/
lemma spread {s : Finset ℤ} {K lo hi : ℤ} (hK : 0 < K) (hne : s.Nonempty)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, K ∣ x - y) (hrange : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi) :
    ((s.card : ℤ) - 1) * K ≤ hi - lo := by
  set m := s.min' hne with hm
  have hms : m ∈ s := s.min'_mem hne
  have hmle : ∀ x ∈ s, m ≤ x := fun x hx => s.min'_le x hx
  set N : ℕ := ((hi - lo) / K).toNat
  have hcard : s.card ≤ (Finset.range (N + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => ((x - m) / K).toNat)
    · intro x hx
      simp only [Finset.coe_range, Set.mem_Iio]
      have h1 : (x - m) / K ≤ (hi - lo) / K :=
        Int.ediv_le_ediv hK (by linarith [(hrange x hx).2, (hrange m hms).1])
      have h0 : 0 ≤ (x - m) / K := Int.ediv_nonneg (by linarith [hmle x hx]) hK.le
      omega
    · intro x hx y hy hxy
      simp only at hxy
      have hx0 : 0 ≤ (x - m) / K := Int.ediv_nonneg (by linarith [hmle x hx]) hK.le
      have hy0 : 0 ≤ (y - m) / K := Int.ediv_nonneg (by linarith [hmle y hy]) hK.le
      have heq : (x - m) / K = (y - m) / K := by omega
      have ex := Int.ediv_mul_cancel (hpair x hx m hms)
      have ey := Int.ediv_mul_cancel (hpair y hy m hms)
      have : x - m = y - m := by rw [← ex, ← ey, heq]
      linarith
  rw [Finset.card_range] at hcard
  have hN : ((N : ℕ) : ℤ) = (hi - lo) / K :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by
      obtain ⟨x, hx⟩ := hne; linarith [(hrange x hx).1, (hrange x hx).2]) hK.le)
  have h1 : (s.card : ℤ) - 1 ≤ (hi - lo) / K := by
    have : (s.card : ℤ) ≤ (N : ℤ) + 1 := by exact_mod_cast hcard
    linarith
  calc ((s.card : ℤ) - 1) * K ≤ (hi - lo) / K * K := mul_le_mul_of_nonneg_right h1 hK.le
    _ ≤ hi - lo := Int.ediv_mul_le _ hK.ne'

/-! ## The scaled numerator grid -/

/-- Offsets of the additive grid with adjacent gaps `g₁, g₂`. -/
def offs (g₁ g₂ : ℤ) : Fin 3 → ℤ := ![0, g₁, g₁ + g₂]

/-- Hypotheses on the integer numerator array `y = W x`. -/
structure Scaled (H₁ H₂ V₁ V₂ : ℤ) (W : ℕ) (y : Fin 3 → Fin 3 → ℤ) : Prop where
  hW : 0 < W
  gaps : 0 < H₁ ∧ 0 < H₂ ∧ 0 < V₁ ∧ 0 < V₂
  pos : ∀ i j, 0 < y i j
  inj : ∀ i j k l, y i j = y k l → i = k ∧ j = l
  cube : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + (W : ℤ) ^ 3 * (offs V₁ V₂ i + offs H₁ H₂ j)
  prim : ∀ q : ℕ, q.Prime → q ∣ W → ∃ i j, ¬ (q : ℤ) ∣ y i j

namespace Scaled

variable {H₁ H₂ V₁ V₂ : ℤ} {W : ℕ} {y : Fin 3 → Fin 3 → ℤ} (h : Scaled H₁ H₂ V₁ V₂ W y)
include h

lemma diff (i j k l : Fin 3) : y i j ^ 3 - y k l ^ 3 =
    (W : ℤ) ^ 3 * ((offs V₁ V₂ i + offs H₁ H₂ j) - (offs V₁ V₂ k + offs H₁ H₂ l)) := by
  rw [h.cube i j, h.cube k l]; ring

lemma units {q : ℕ} (hq : q.Prime) (hqW : q ∣ W) (i j : Fin 3) : ¬ (q : ℤ) ∣ y i j := by
  intro hqy
  obtain ⟨i0, j0, h0⟩ := h.prim q hq hqW
  apply h0
  apply prime_dvd_of_dvd_cube hq
  have hWq : (q : ℤ) ∣ (W : ℤ) ^ 3 := dvd_pow (Int.natCast_dvd_natCast.mpr hqW) (by norm_num)
  have e : y i0 j0 ^ 3 = y i j ^ 3 - (y i j ^ 3 - y i0 j0 ^ 3) := by ring
  rw [e, h.diff]
  exact dvd_sub (dvd_pow hqy (by norm_num)) (hWq.mul_right _)

lemma cube_dvd (i j k l : Fin 3) {D : ℤ} (hD : D ∣ (W : ℤ)) :
    D ^ 3 ∣ y i j ^ 3 - y k l ^ 3 := by
  rw [h.diff]; exact (pow_dvd_pow_of_dvd hD 3).mul_right _

/-- Every root lies between `y 0 0` and `y 2 2`, and the cube span is `W³ T`. -/
lemma bounds (i j : Fin 3) : y 0 0 ≤ y i j ∧ y i j ≤ y 2 2 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.gaps
  have mono : ∀ u v : ℤ, 0 < u → 0 < v → 0 ≤ v ^ 3 - u ^ 3 → u ≤ v := by
    intro u v hu hv hd
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hv.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hW3 : (0 : ℤ) ≤ (W : ℤ) ^ 3 := by positivity
  constructor
  · apply mono _ _ (h.pos 0 0) (h.pos i j)
    have e := h.diff i j 0 0
    rw [e]; apply mul_nonneg hW3
    fin_cases i <;> fin_cases j <;> simp [offs] <;> linarith
  · apply mono _ _ (h.pos i j) (h.pos 2 2)
    have e := h.diff 2 2 i j
    rw [e]; apply mul_nonneg hW3
    fin_cases i <;> fin_cases j <;> simp [offs] <;> linarith

lemma span : (y 2 2 - y 0 0) ^ 3 < (W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂) := by
  obtain ⟨g1, g2, g3, g4⟩ := h.gaps
  have e : y 2 2 ^ 3 - y 0 0 ^ 3 = (W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂) := by
    rw [h.diff]; congr 1; simp only [offs, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; ring
  have hW3 : (0 : ℤ) < (W : ℤ) ^ 3 := by have := h.hW; positivity
  have hlt : y 0 0 < y 2 2 := by
    rcases (h.bounds 2 2).1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := e; rw [← h1, sub_self] at this
      have : (0 : ℤ) < (W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂) := by positivity
      linarith
  have hpos := h.pos 0 0
  have key : (y 2 2 - y 0 0) ^ 3 = y 2 2 ^ 3 - y 0 0 ^ 3 - 3 * y 0 0 * y 2 2 * (y 2 2 - y 0 0) := by
    ring
  rw [key, e]
  have : 0 < 3 * y 0 0 * y 2 2 * (y 2 2 - y 0 0) := by
    have := sub_pos.mpr hlt; have := h.pos 2 2; positivity
  linarith

/-- All nine roots agree modulo `I³ / c` (`c M = I³`) for `I ∣ W` built from primes `≢ 1 (mod 3)`. -/
lemma inert_congr {I : ℕ} (hIW : I ∣ W) (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1)
    {c M : ℤ} (hcM : c * M = (I : ℤ) ^ 3) (hc : (c = 3 ∧ 3 ∣ I) ∨ (c = 1 ∧ ¬ 3 ∣ I))
    (i j k l : Fin 3) : M ∣ y i j - y k l := by
  set u := y i j; set v := y k l
  have hI3 : (I : ℤ) ^ 3 ∣ u ^ 3 - v ^ 3 := h.cube_dvd i j k l (by exact_mod_cast hIW)
  have fact : u ^ 3 - v ^ 3 = (u - v) * Q u v := by unfold Q; ring
  rw [fact] at hI3
  have loc : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (I : ℤ) ^ 3 →
      q ∣ I ∧ ¬ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ u - v ∧ (q % 3 = 2 ∨ q = 3) := by
    intro q hq hqI3
    have hqI : q ∣ I := by
      exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqI3
    have hqW := hqI.trans hIW
    have hu := h.units hq hqW i j
    have hv := h.units hq hqW k l
    have hcube : (q : ℤ) ∣ u ^ 3 - v ^ 3 :=
      (dvd_pow (Int.natCast_dvd_natCast.mpr hqW) (by norm_num)).trans
        (h.cube_dvd i j k l (D := (W : ℤ)) dvd_rfl)
    have hcls : q % 3 = 2 ∨ q = 3 := by
      have := hI q hq hqI
      rcases (by omega : q % 3 = 0 ∨ q % 3 = 2) with h0 | h2
      · right
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      · exact Or.inl h2
    refine ⟨hqI, hu, hv, ?_, hcls⟩
    rcases hcls with h2 | h3
    · exact root_congr hq h2 hv hcube
    · subst h3; exact root_congr_three hcube
  rcases hc with ⟨rfl, h3I⟩ | ⟨rfl, h3I⟩
  · -- c = 3
    have h3 : (3 : ℤ) ∣ (I : ℤ) ^ 3 := dvd_pow (by exact_mod_cast h3I) (by norm_num)
    obtain ⟨_, h3u, _, h3uv, _⟩ := loc 3 Nat.prime_three (by exact_mod_cast h3)
    obtain ⟨k, hk, hk3⟩ := Q_three h3u h3uv
    have hcop : IsCoprime ((I : ℤ) ^ 3) k := by
      apply isCoprime_of_primes
      intro q hq hqI3 hqk
      obtain ⟨_, hqu, _, hquv, hcls⟩ := loc q hq hqI3
      by_cases hq3 : q = 3
      · subst hq3; exact hk3 (by exact_mod_cast hqk)
      · apply Q_not_dvd hq hq3 hqu hquv
        rw [hk]; exact hqk.mul_left 3
    rw [hk, show (u - v) * (3 * k) = 3 * (u - v) * k by ring] at hI3
    have h1 := hcop.dvd_of_dvd_mul_right hI3
    rw [← hcM] at h1
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h1
  · -- c = 1
    have hcop : IsCoprime ((I : ℤ) ^ 3) (Q u v) := by
      apply isCoprime_of_primes
      intro q hq hqI3 hqQ
      obtain ⟨hqI, hqu, _, hquv, _⟩ := loc q hq hqI3
      have hq3 : q ≠ 3 := by rintro rfl; exact h3I hqI
      exact Q_not_dvd hq hq3 hqu hquv hqQ
    have h1 := hcop.dvd_of_dvd_mul_right hI3
    rw [← hcM, one_mul] at h1
    exact h1

/-- At a split prime with `p^e ∣ W`, three distinct cells agree modulo `p^(3e)`. -/
lemma split_class {p e : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1) (he : 1 ≤ e) (hpW : p ^ e ∣ W) :
    ∃ s t r : Fin 3 × Fin 3, s ≠ t ∧ s ≠ r ∧ t ≠ r ∧
      ∀ α ∈ ({s, t, r} : Finset (Fin 3 × Fin 3)), ∀ β ∈ ({s, t, r} : Finset (Fin 3 × Fin 3)),
        ((p : ℤ) ^ (3 * e)) ∣ y α.1 α.2 - y β.1 β.2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpW1 : p ∣ W := (dvd_pow_self p (by omega)).trans hpW
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hp1
  -- residues lie among the cube roots of `y 0 0 ^ 3`
  set c0 : ZMod p := (y 0 0 : ZMod p) ^ 3
  set S := (Polynomial.nthRoots 3 c0).toFinset
  have hS : S.card ≤ 3 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 c0)
  have hmaps : ∀ α ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (y α.1 α.2 : ZMod p) ∈ S := by
    intro α _
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((dvd_pow (Int.natCast_dvd_natCast.mpr hpW1) (by norm_num)).trans
        (h.cube_dvd α.1 α.2 0 0 (D := (W : ℤ)) dvd_rfl))
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨r0, -, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 2) hmaps
    (by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨s, hs, t, ht, r, hr, hst, hsr, htr⟩ := Finset.two_lt_card.mp hfib
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht hr
  refine ⟨s, t, r, hst, hsr, htr, fun α hα β hβ => ?_⟩
  have hres : ∀ γ ∈ ({s, t, r} : Finset (Fin 3 × Fin 3)), (y γ.1 γ.2 : ZMod p) = r0 := by
    intro γ hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl <;> assumption
  have hpd : (p : ℤ) ∣ y α.1 α.2 - y β.1 β.2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hres α hα, hres β hβ, sub_self]
  have hu := h.units hp hpW1 α.1 α.2
  have hcube : (p : ℤ) ^ (3 * e) ∣ y α.1 α.2 ^ 3 - y β.1 β.2 ^ 3 := by
    rw [pow_mul']
    exact h.cube_dvd α.1 α.2 β.1 β.2 (by exact_mod_cast Int.natCast_dvd_natCast.mpr hpW)
  rw [show y α.1 α.2 ^ 3 - y β.1 β.2 ^ 3 = (y α.1 α.2 - y β.1 β.2) * Q (y α.1 α.2) (y β.1 β.2) by
    unfold Q; ring] at hcube
  have hcop : IsCoprime ((p : ℤ) ^ (3 * e)) (Q (y α.1 α.2) (y β.1 β.2)) := by
    apply IsCoprime.pow_left
    apply isCoprime_of_primes
    intro q hq hqp
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp)
    subst this
    exact Q_not_dvd hq hp3 hu hpd
  exact hcop.dvd_of_dvd_mul_right hcube

end Scaled

/-! ## The two spacing inequalities -/

section Spacing

variable {H₁ H₂ V₁ V₂ : ℤ} {W : ℕ} {y : Fin 3 → Fin 3 → ℤ}

/-- `c` is `3` exactly when `3 ∣ I`. -/
def cOf (I : ℕ) : ℤ := if 3 ∣ I then 3 else 1

lemma cOf_spec (I : ℕ) (hI0 : 0 < I) :
    ∃ M : ℤ, 0 < M ∧ cOf I * M = (I : ℤ) ^ 3 ∧
      ((cOf I = 3 ∧ 3 ∣ I) ∨ (cOf I = 1 ∧ ¬ 3 ∣ I)) := by
  by_cases h3 : 3 ∣ I
  · obtain ⟨k, hk⟩ := h3
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
    refine ⟨9 * (k : ℤ) ^ 3, by positivity, ?_, Or.inl ⟨by simp [cOf, hk], ⟨k, hk⟩⟩⟩
    rw [show cOf I = 3 by simp [cOf, hk], hk]; push_cast; ring
  · exact ⟨(I : ℤ) ^ 3, by positivity, by simp [cOf, h3], Or.inr ⟨by simp [cOf, h3], h3⟩⟩

/-- **Inert spacing.** `(8 I³)³ < c³ W³ T`. -/
theorem inert_spacing (h : Scaled H₁ H₂ V₁ V₂ W y) {I : ℕ} (hIW : I ∣ W)
    (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) :
    (8 * (I : ℤ) ^ 3) ^ 3 < cOf I ^ 3 * ((W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂)) := by
  have hI0 : 0 < I := Nat.pos_of_dvd_of_pos hIW h.hW
  obtain ⟨M, hM0, hcM, hc⟩ := cOf_spec I hI0
  let s : Finset ℤ := Finset.univ.image fun α : Fin 3 × Fin 3 => y α.1 α.2
  have hs : s.card = 9 := by
    rw [Finset.card_image_of_injective _ (fun α β e => Prod.ext (h.inj _ _ _ _ e).1
      (h.inj _ _ _ _ e).2)]
    simp
  have hsp := spread (s := s) hM0 (by simp [s])
    (fun x hx z hz => by
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and] at hx hz
      obtain ⟨α, rfl⟩ := hx; obtain ⟨β, rfl⟩ := hz
      exact h.inert_congr hIW hI hcM hc α.1 α.2 β.1 β.2)
    (fun x hx => by
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨α, rfl⟩ := hx; exact h.bounds α.1 α.2)
  rw [hs] at hsp
  have h8 : 8 * M ≤ y 2 2 - y 0 0 := by push_cast at hsp; linarith
  have hspan := h.span
  have hc0 : 0 < cOf I := by unfold cOf; split_ifs <;> norm_num
  have hcube8 : (8 * M) ^ 3 < (W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂) :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h8 3) hspan
  have e : (8 * (I : ℤ) ^ 3) ^ 3 = cOf I ^ 3 * (8 * M) ^ 3 := by rw [← hcM]; ring
  rw [e]
  exact mul_lt_mul_of_pos_left hcube8 (by positivity)

/-- **Split spacing.** For a prime `p ≡ 1 (mod 3)` with `p^e ∣ W`, `e ≥ 1`:
`(2 I³ p^(3e))³ < c³ W³ T`. -/
theorem split_spacing (h : Scaled H₁ H₂ V₁ V₂ W y) {I : ℕ} (hIW : I ∣ W)
    (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) {p e : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (he : 1 ≤ e) (hpW : p ^ e ∣ W) :
    (2 * (I : ℤ) ^ 3 * (p : ℤ) ^ (3 * e)) ^ 3 <
      cOf I ^ 3 * ((W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂)) := by
  have hI0 : 0 < I := Nat.pos_of_dvd_of_pos hIW h.hW
  obtain ⟨M, hM0, hcM, hc⟩ := cOf_spec I hI0
  obtain ⟨s, t, r, hst, hsr, htr, hcong⟩ := h.split_class hp hp1 he hpW
  have hcop : IsCoprime M ((p : ℤ) ^ (3 * e)) := by
    apply IsCoprime.pow_right
    apply isCoprime_of_primes
    intro q hq hqM hqp
    have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp)
    subst hqp'
    have : (q : ℤ) ∣ (I : ℤ) ^ 3 := by rw [← hcM]; exact hqM.mul_left _
    have hqI : q ∣ I := by exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow this
    exact hI q hq hqI hp1
  set K : ℤ := M * (p : ℤ) ^ (3 * e)
  have hK0 : 0 < K := by have := hp.pos; positivity
  let sset : Finset ℤ := ({s, t, r} : Finset (Fin 3 × Fin 3)).image fun α => y α.1 α.2
  have hinj : Set.InjOn (fun α : Fin 3 × Fin 3 => y α.1 α.2) ({s, t, r} : Finset _) :=
    fun α _ β _ e => Prod.ext (h.inj _ _ _ _ e).1 (h.inj _ _ _ _ e).2
  have hcard : sset.card = 3 := by
    rw [Finset.card_image_of_injOn hinj]
    rw [Finset.card_insert_of_notMem (by simp [hst, hsr]),
      Finset.card_insert_of_notMem (by simp [htr]), Finset.card_singleton]
  have hsp := spread (s := sset) hK0 (by simp [sset])
    (fun x hx z hz => by
      simp only [sset, Finset.mem_image] at hx hz
      obtain ⟨α, hα, rfl⟩ := hx; obtain ⟨β, hβ, rfl⟩ := hz
      exact hcop.mul_dvd (h.inert_congr hIW hI hcM hc α.1 α.2 β.1 β.2) (hcong α hα β hβ))
    (fun x hx => by
      simp only [sset, Finset.mem_image] at hx
      obtain ⟨α, _, rfl⟩ := hx; exact h.bounds α.1 α.2)
  rw [hcard] at hsp
  have h2 : 2 * K ≤ y 2 2 - y 0 0 := by push_cast at hsp; linarith
  have hspan := h.span
  have hc0 : 0 < cOf I := by unfold cOf; split_ifs <;> norm_num
  have hcube2 : (2 * K) ^ 3 < (W : ℤ) ^ 3 * (H₁ + H₂ + V₁ + V₂) :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h2 3) hspan
  have e : (2 * (I : ℤ) ^ 3 * (p : ℤ) ^ (3 * e)) ^ 3 = cOf I ^ 3 * (2 * K) ^ 3 := by
    rw [← hcM]; ring
  rw [e]
  exact mul_lt_mul_of_pos_left hcube2 (by positivity)

/-- A split prime power: `1` or `p^e` with `p ≡ 1 (mod 3)`. -/
def SplitPower (A : ℕ) : Prop := A = 1 ∨ ∃ p e, p.Prime ∧ p % 3 = 1 ∧ 1 ≤ e ∧ A = p ^ e

/-- **At most two split primes.** If `W = I A B` with `A ≥ B` split prime powers, then
`64 W³ < c⁶ T²`; if `A > 1` also `(2 I² A)³ < c³ T`. -/
theorem two_split_bound (h : Scaled H₁ H₂ V₁ V₂ W y) {I A B : ℕ} (hW : W = I * A * B)
    (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) (hA : SplitPower A) (hB : SplitPower B)
    (hBA : B ≤ A) :
    64 * (W : ℤ) ^ 3 < cOf I ^ 6 * (H₁ + H₂ + V₁ + V₂) ^ 2 ∧
      (1 < A → (2 * (I : ℤ) ^ 2 * A) ^ 3 < cOf I ^ 3 * (H₁ + H₂ + V₁ + V₂)) := by
  obtain ⟨g1, g2, g3, g4⟩ := h.gaps
  set T := H₁ + H₂ + V₁ + V₂ with hT
  have hT4 : 4 ≤ T := by omega
  have hW0 := h.hW
  have hIW : I ∣ W := ⟨A * B, by rw [hW]; ring⟩
  have hI0 : 0 < I := Nat.pos_of_dvd_of_pos hIW hW0
  have hc1 : 1 ≤ cOf I := by unfold cOf; split_ifs <;> norm_num
  have hIz : (1 : ℤ) ≤ I := by exact_mod_cast hI0
  have hA0 : 0 < A := by rcases hA with rfl | ⟨p, e, hp, -, -, rfl⟩ <;> [norm_num; exact pow_pos hp.pos e]
  have hB0 : 0 < B := by rcases hB with rfl | ⟨p, e, hp, -, -, rfl⟩ <;> [norm_num; exact pow_pos hp.pos e]
  have hAz : (1 : ℤ) ≤ A := by exact_mod_cast hA0
  have hBz : (1 : ℤ) ≤ B := by exact_mod_cast hB0
  have hBAz : (B : ℤ) ≤ A := by exact_mod_cast hBA
  have hWz : (W : ℤ) = I * A * B := by rw [hW]; push_cast; ring
  -- the bound with a split prime power A > 1
  have big : 1 < A → (2 * (I : ℤ) ^ 2 * A) ^ 3 < cOf I ^ 3 * T := by
    intro hA1
    obtain ⟨p, e, hp, hp1, he, rfl⟩ := hA.resolve_left (by omega)
    have hpW : p ^ e ∣ W := ⟨I * B, by rw [hW]; ring⟩
    have hs := split_spacing h hIW hI hp hp1 he hpW
    rw [hWz] at hs
    push_cast at hs hBAz hAz ⊢
    set a : ℤ := (p : ℤ) ^ e with ha
    have hpe : (p : ℤ) ^ (3 * e) = a ^ 3 := by rw [ha, ← pow_mul, mul_comm]
    rw [hpe] at hs
    -- 8 I^9 a^9 < c³ I³ a³ B³ T  ⇒  8 I^6 a^6 < c³ B³ T ≤ c³ a³ T
    have hIa : (0 : ℤ) < (I : ℤ) ^ 3 * a ^ 3 := by positivity
    have h1 : (I : ℤ) ^ 3 * a ^ 3 * (8 * (I : ℤ) ^ 6 * a ^ 6) <
        (I : ℤ) ^ 3 * a ^ 3 * (cOf I ^ 3 * (B : ℤ) ^ 3 * T) := by
      have e1 : (2 * (I : ℤ) ^ 3 * a ^ 3) ^ 3 = (I : ℤ) ^ 3 * a ^ 3 * (8 * (I : ℤ) ^ 6 * a ^ 6) := by
        ring
      have e2 : cOf I ^ 3 * ((↑I * a * ↑B) ^ 3 * T) =
          (I : ℤ) ^ 3 * a ^ 3 * (cOf I ^ 3 * (B : ℤ) ^ 3 * T) := by ring
      rw [e1, e2] at hs; exact hs
    have h2 := lt_of_mul_lt_mul_left h1 hIa.le
    have hB3 : (B : ℤ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by positivity) hBAz 3
    have h3 : 8 * (I : ℤ) ^ 6 * a ^ 6 < cOf I ^ 3 * a ^ 3 * T := by
      have : cOf I ^ 3 * (B : ℤ) ^ 3 * T ≤ cOf I ^ 3 * a ^ 3 * T := by
        have : (0 : ℤ) ≤ cOf I ^ 3 * T := by positivity
        nlinarith
      linarith
    have ha3 : (0 : ℤ) < a ^ 3 := by positivity
    have h4 : a ^ 3 * (8 * (I : ℤ) ^ 6 * a ^ 3) < a ^ 3 * (cOf I ^ 3 * T) := by
      have e3 : a ^ 3 * (8 * (I : ℤ) ^ 6 * a ^ 3) = 8 * (I : ℤ) ^ 6 * a ^ 6 := by ring
      have e4 : a ^ 3 * (cOf I ^ 3 * T) = cOf I ^ 3 * a ^ 3 * T := by ring
      rw [e3, e4]; exact h3
    have h5 := lt_of_mul_lt_mul_left h4 ha3.le
    have e5 : (2 * (I : ℤ) ^ 2 * a) ^ 3 = 8 * (I : ℤ) ^ 6 * a ^ 3 := by ring
    rw [e5]; exact h5
  refine ⟨?_, big⟩
  have hc3 : (1 : ℤ) ≤ cOf I ^ 3 := one_le_pow₀ hc1
  have hT1 : (1 : ℤ) ≤ T := by omega
  have hcT : cOf I ^ 3 * T ≤ cOf I ^ 6 * T ^ 2 := by
    have e : cOf I ^ 6 * T ^ 2 = (cOf I ^ 3 * T) * (cOf I ^ 3 * T) := by ring
    rw [e]
    have h1 : (1 : ℤ) ≤ cOf I ^ 3 * T := by nlinarith
    nlinarith
  by_cases hA1 : 1 < A
  · have hb := big hA1
    have e8 : (2 * (I : ℤ) ^ 2 * A) ^ 3 = 8 * (I : ℤ) ^ 6 * (A : ℤ) ^ 3 := by ring
    rw [e8] at hb
    have hWle : (W : ℤ) ≤ (I : ℤ) * (A : ℤ) ^ 2 := by
      rw [hWz]
      have : (I : ℤ) * A * B ≤ (I : ℤ) * A * A :=
        mul_le_mul_of_nonneg_left hBAz (by positivity)
      nlinarith
    have hW3 : (W : ℤ) ^ 3 ≤ ((I : ℤ) * (A : ℤ) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hWle 3
    have hI3 : (I : ℤ) ^ 3 ≤ (I : ℤ) ^ 12 := pow_le_pow_right₀ hIz (by norm_num)
    have hstep : 64 * ((I : ℤ) * (A : ℤ) ^ 2) ^ 3 ≤ (8 * (I : ℤ) ^ 6 * (A : ℤ) ^ 3) ^ 2 := by
      have e1 : 64 * ((I : ℤ) * (A : ℤ) ^ 2) ^ 3 = 64 * (A : ℤ) ^ 6 * (I : ℤ) ^ 3 := by ring
      have e2 : (8 * (I : ℤ) ^ 6 * (A : ℤ) ^ 3) ^ 2 = 64 * (A : ℤ) ^ 6 * (I : ℤ) ^ 12 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hI3 (by positivity)
    have hsq : (8 * (I : ℤ) ^ 6 * (A : ℤ) ^ 3) ^ 2 < (cOf I ^ 3 * T) ^ 2 :=
      pow_lt_pow_left₀ hb (by positivity) (by norm_num)
    have e3 : (cOf I ^ 3 * T) ^ 2 = cOf I ^ 6 * T ^ 2 := by ring
    linarith
  · -- A = 1, so B = 1 and W = I
    have hA1' : A = 1 := by omega
    have hB1 : B = 1 := by omega
    have hWI : (W : ℤ) = I := by rw [hWz, hA1', hB1]; simp
    have hs := inert_spacing h hIW hI
    rw [hWI] at hs
    have hI3 : (0 : ℤ) < (I : ℤ) ^ 3 := by positivity
    have h1 : (I : ℤ) ^ 3 * (512 * (I : ℤ) ^ 6) < (I : ℤ) ^ 3 * (cOf I ^ 3 * T) := by
      have e1 : (8 * (I : ℤ) ^ 3) ^ 3 = (I : ℤ) ^ 3 * (512 * (I : ℤ) ^ 6) := by ring
      have e2 : cOf I ^ 3 * ((I : ℤ) ^ 3 * T) = (I : ℤ) ^ 3 * (cOf I ^ 3 * T) := by ring
      rw [e1, e2] at hs; exact hs
    have h2 := lt_of_mul_lt_mul_left h1 hI3.le
    have hI36 : (I : ℤ) ^ 3 ≤ (I : ℤ) ^ 6 := pow_le_pow_right₀ hIz (by norm_num)
    rw [hWI]
    linarith

end Spacing

/-! ## Rational grids -/

/-- Nine distinct positive rationals with additive cubes and the prescribed positive gaps. -/
structure FixedGapGrid (H₁ H₂ V₁ V₂ : ℤ) (x : Fin 3 → Fin 3 → ℚ) : Prop where
  gaps : 0 < H₁ ∧ 0 < H₂ ∧ 0 < V₁ ∧ 0 < V₂
  pos : ∀ i j, 0 < x i j
  inj : ∀ i j k l, x i j = x k l → i = k ∧ j = l
  cube : ∀ i j, x i j ^ 3 = x 0 0 ^ 3 + ((offs V₁ V₂ i + offs H₁ H₂ j : ℤ) : ℚ)

/-- The primitive numerator array `y = lcd(x) · x` satisfies `Scaled`. -/
theorem scaled_of_rational {H₁ H₂ V₁ V₂ : ℤ} {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid H₁ H₂ V₁ V₂ x) : ∃ y, Scaled H₁ H₂ V₁ V₂ (lcd x) y := by
  classical
  have spec := Nat.find_spec (exists_commonDen x)
  have hW : lcd x = Nat.find (exists_commonDen x) := by unfold lcd; congr
  rw [← hW] at spec
  choose y hy using spec.2
  refine ⟨y, ⟨spec.1, hx.gaps, fun i j => ?_, fun i j k l e => ?_, fun i j => ?_,
    fun q hq hqW => ?_⟩⟩
  · have : (0 : ℚ) < y i j := by rw [← hy]; exact mul_pos (by exact_mod_cast spec.1) (hx.pos i j)
    exact_mod_cast this
  · apply hx.inj
    have h1 : ((y i j : ℤ) : ℚ) = ((y k l : ℤ) : ℚ) := by rw [e]
    rw [← hy, ← hy] at h1
    exact mul_left_cancel₀ (by exact_mod_cast spec.1.ne') h1
  · have h := hx.cube i j
    have : ((y i j ^ 3 : ℤ) : ℚ) =
        ((y 0 0 ^ 3 + (lcd x : ℤ) ^ 3 * (offs V₁ V₂ i + offs H₁ H₂ j) : ℤ) : ℚ) := by
      push_cast
      rw [← hy, ← hy, mul_pow, mul_pow, h]
      push_cast; ring
    exact_mod_cast this
  · by_contra hall
    push Not at hall
    have hlt : lcd x / q < lcd x := Nat.div_lt_self spec.1 hq.one_lt
    have hcd : CommonDen x (lcd x / q) := by
      refine ⟨Nat.div_pos (Nat.le_of_dvd spec.1 hqW) hq.pos, fun i j => ?_⟩
      obtain ⟨z, hz⟩ := hall i j
      refine ⟨z, ?_⟩
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [Nat.cast_div hqW hq0, div_mul_eq_mul_div, hy, hz]
      push_cast; field_simp
    exact Nat.find_min (exists_commonDen x) (hW ▸ hlt) hcd

/-- **Rational form.** For a rational grid with fixed positive integer gaps and nine distinct
positive roots, the least common denominator `W = I A B` with at most two split prime powers
`A ≥ B` satisfies `64 W³ < c⁶ T²`, and `(2 I² A)³ < c³ T` when `A > 1`. -/
theorem rational_two_split_bound {H₁ H₂ V₁ V₂ : ℤ} {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid H₁ H₂ V₁ V₂ x) {I A B : ℕ} (hW : lcd x = I * A * B)
    (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) (hA : SplitPower A) (hB : SplitPower B)
    (hBA : B ≤ A) :
    64 * (lcd x : ℤ) ^ 3 < cOf I ^ 6 * (H₁ + H₂ + V₁ + V₂) ^ 2 ∧
      (1 < A → (2 * (I : ℤ) ^ 2 * A) ^ 3 < cOf I ^ 3 * (H₁ + H₂ + V₁ + V₂)) := by
  obtain ⟨y, hy⟩ := scaled_of_rational hx
  exact two_split_bound hy hW hI hA hB hBA

/-- The eight-cube gaps `(240597, 1147627)` and `(4118877, 231536907)`, `T = 237044008`:
a rational grid with these exact gaps and at most two split primes in its denominator has
`64 W³ < c⁶ · 237044008²`, so `W ≤ 861790` for `c = 3` and `W ≤ 95754` for `c = 1`. -/
theorem eight_cube_bound {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid 240597 1147627 4118877 231536907 x) {I A B : ℕ}
    (hW : lcd x = I * A * B) (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) (hA : SplitPower A)
    (hB : SplitPower B) (hBA : B ≤ A) :
    64 * (lcd x : ℤ) ^ 3 < cOf I ^ 6 * 237044008 ^ 2 := by
  have := (rational_two_split_bound hx hW hI hA hB hBA).1
  norm_num at this ⊢
  exact this

end OMA.SemiMagicCubes.BoundedGapDenominators

#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.spread
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.inert_spacing
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.split_spacing
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.two_split_bound
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.scaled_of_rational
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.rational_two_split_bound
#print axioms OMA.SemiMagicCubes.BoundedGapDenominators.eight_cube_bound
