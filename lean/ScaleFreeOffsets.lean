import NoCubeTranslate
import ResearchClaims

/-!
# Cube translates with a free scale

`NoCubeTranslate` fixes the absolute gaps. Here only their ratios are fixed. An integer grid has

```
y i j³ = y 0 0³ + M·A i + N·B j
```

with fixed nonnegative axis patterns `A`, `B`, arbitrary integer multipliers `M`, `N` and an
arbitrary base. Fixing all four gap ratios means `M = N = L`.

**Core step (`not_class`).** If `M ≡ c·u³` and `N ≡ m·u³ (mod p)` with `u ≢ 0`, then dividing by
`u` gives a cube translate of the offsets `c·A i + m·B j`. So a kernel certificate that this
offset list has no cube translate excludes the pair of classes. Covering all nonzero residues
by class representatives (`covers`) turns exclusions into divisibility (`dvd_of_classes`,
`dvd_of_pairs`).

**Eight-cube ratios.** These are the gaps `240597 : 1147627` along the rows and
`4118877 : 231536907` along the columns.

- `eight_scale`: if all four ratios are fixed, then the integer scale `L` is divisible by each
  of the 21 primes `31, …, 433`, hence by their product. At 17 further primes `L` is a cube or
  divisible by the prime. Modulo 7, `L ≢ 2, 5`.
- `sorted_common_scale`: for a sorted integer grid with a rational common scale `r`, the gcd
  of the four gaps is `1`, so `r` is an integer `L`. Then `L ≥ 1.44·10⁴⁸`.
- `sorted_axis_scales`: the two axis ratios may vary independently. The column pattern is
  made primitive, `(4118877, 231536907) = 3591·(1147, 64477)`. Then `19` divides one of the two
  integer axis scales, `73` divides one of them, and `1387 = 19·73` divides their product.
-/

namespace OMA.SemiMagicCubes.ScaleFreeOffsets

open OMA.SemiMagicCubes NoCubeTranslate BoundedGapDenominators ResearchClaims

/-! ## Class certificates -/

/-- One axis of offsets: `0, u, u + v`. -/
def ax (u v : ℕ) : Fin 3 → ℕ := ![0, u, u + v]

lemma ax_cast (u v : ℕ) (i : Fin 3) : ((ax u v i : ℕ) : ℤ) = offs (u : ℤ) (v : ℤ) i := by
  fin_cases i <;> rfl

/-- The nine offsets `c·A i + m·B j`. -/
def sums (A B : Fin 3 → ℕ) (c m : ℕ) : List ℕ :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => c * A i + m * B j

lemma of_mem_sums {A B : Fin 3 → ℕ} {c m o : ℕ} (h : o ∈ sums A B c m) :
    ∃ i j, o = c * A i + m * B j := by
  simp only [sums, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
  obtain ⟨i, j, rfl⟩ := h
  exact ⟨i, j, rfl⟩

/-- **Core step.** Multipliers in the classes `c·u³`, `m·u³` with `u ≠ 0` give a cube
translate of `sums A B c m`. -/
theorem not_class {p : ℕ} [Fact p.Prime] {A B : Fin 3 → ℕ} {M N : ℤ} {y : Fin 3 → Fin 3 → ℤ}
    (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + M * A i + N * B j) {c m : ℕ}
    (hc : noTranslate p (sums A B c m) = true) {u : ZMod p} (hu : u ≠ 0)
    (hM : (M : ZMod p) = c * u ^ 3) (hN : (N : ZMod p) = m * u ^ 3) : False := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨w, huw⟩ : ∃ w : ZMod p, u * w = 1 := ⟨u⁻¹, mul_inv_cancel₀ hu⟩
  obtain ⟨o, ho, hz⟩ := noTranslate_sound hc ((((y 0 0 : ℤ) : ZMod p) * w) ^ 3)
  obtain ⟨i, j, rfl⟩ := of_mem_sums ho
  apply hz (((y i j : ℤ) : ZMod p) * w)
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (hy i j)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hM, hN] at h
  push_cast
  calc (((y i j : ℤ) : ZMod p) * w) ^ 3 = ((y i j : ℤ) : ZMod p) ^ 3 * w ^ 3 := by ring
    _ = (((y 0 0 : ℤ) : ZMod p) ^ 3 + c * u ^ 3 * (A i : ZMod p) + m * u ^ 3 * (B j : ZMod p))
          * w ^ 3 := by rw [h]
    _ = (((y 0 0 : ℤ) : ZMod p) * w) ^ 3 + (c * (A i : ZMod p) + m * (B j : ZMod p)) *
          (u * w) ^ 3 := by ring
    _ = _ := by rw [huw]; ring

/-- The common-scale case `M = N = L`. -/
theorem common_not_class {p : ℕ} [Fact p.Prime] {A B : Fin 3 → ℕ} {L : ℤ}
    {y : Fin 3 → Fin 3 → ℤ} (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + L * ((A i : ℤ) + B j)) {c : ℕ}
    (hc : noTranslate p (sums A B c c) = true) {u : ZMod p} (hu : u ≠ 0)
    (hL : (L : ZMod p) = c * u ^ 3) : False :=
  not_class (fun i j => by rw [hy i j]; ring) hc hu hL hL

lemma foldl_bit (l : List ℕ) (m k : ℕ) (h : (l.foldl (fun m r => m ||| 2 ^ r) m).testBit k = true) :
    m.testBit k = true ∨ k ∈ l := by
  induction l generalizing m with
  | nil => exact Or.inl (by simpa using h)
  | cons a l ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h | h
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr (by simp)
    · exact Or.inr (List.mem_cons_of_mem _ h)

lemma mask_cube {p k : ℕ} (h : (cubeMask p).testBit k = true) : ∃ x < p, x ^ 3 % p = k := by
  unfold cubeMask at h
  rcases foldl_bit _ _ _ h with h | h
  · simp at h
  · simpa [List.mem_map, List.mem_range] using h

/-- Pairs `(c, c⁻¹)` whose classes `c·(ZMod p)ˣ³` cover all nonzero residues. -/
def covers (p : ℕ) (reps : List (ℕ × ℕ)) : Bool :=
  reps.all (fun cd => cd.1 * cd.2 % p == 1) &&
    (List.range p).all fun r => r == 0 || reps.any fun cd => (cubeMask p).testBit (r * cd.2 % p)

theorem covers_sound {p : ℕ} [Fact p.Prime] {reps : List (ℕ × ℕ)} (hcov : covers p reps = true)
    (x : ZMod p) (hx : x ≠ 0) : ∃ cd ∈ reps, ∃ u : ZMod p, u ≠ 0 ∧ x = cd.1 * u ^ 3 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨hinv, hall⟩ := hcov
  have hx' := hall x.val (List.mem_range.mpr (ZMod.val_lt x))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hx'
  rcases hx' with h0 | ⟨cd, hcd, hbit⟩
  · exact absurd ((ZMod.val_eq_zero x).mp h0) hx
  obtain ⟨z, -, hz⟩ := mask_cube hbit
  have key : ((z : ZMod p)) ^ 3 = x * cd.2 := by
    have e : ((z ^ 3 % p : ℕ) : ZMod p) = ((x.val * cd.2 % p : ℕ) : ZMod p) := by rw [hz]
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_zmod_val] using e
  have hcd1 : (cd.1 : ZMod p) * cd.2 = 1 := by
    have e : ((cd.1 * cd.2 % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [show cd.1 * cd.2 % p = 1 from by simpa using hinv cd hcd]
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using e
  have hx1 : x = cd.1 * (z : ZMod p) ^ 3 := by
    rw [key]
    calc x = x * ((cd.1 : ZMod p) * cd.2) := by rw [hcd1, mul_one]
      _ = _ := by ring
  refine ⟨cd, hcd, (z : ZMod p), fun hz0 => hx ?_, hx1⟩
  rw [hx1, hz0]; ring

/-- If every class of a cover is excluded, `p ∣ L`. -/
theorem dvd_of_classes {p : ℕ} [Fact p.Prime] {A B : Fin 3 → ℕ} {L : ℤ}
    {y : Fin 3 → Fin 3 → ℤ} (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + L * ((A i : ℤ) + B j))
    {reps : List (ℕ × ℕ)} (hcov : covers p reps = true)
    (hex : reps.all (fun cd => noTranslate p (sums A B cd.1 cd.1)) = true) : (p : ℤ) ∣ L := by
  by_contra hpL
  have hL : (L : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨cd, hcd, u, hu, hLu⟩ := covers_sound hcov _ hL
  exact common_not_class hy (List.all_eq_true.mp hex cd hcd) hu hLu

/-- If every class of a cover except the cubes is excluded, `L` is a cube modulo `p`. -/
theorem cube_of_classes {p : ℕ} [Fact p.Prime] {A B : Fin 3 → ℕ} {L : ℤ}
    {y : Fin 3 → Fin 3 → ℤ} (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + L * ((A i : ℤ) + B j))
    {reps : List (ℕ × ℕ)} (hcov : covers p ((1, 1) :: reps) = true)
    (hex : reps.all (fun cd => noTranslate p (sums A B cd.1 cd.1)) = true) :
    ∃ u : ZMod p, (L : ZMod p) = u ^ 3 := by
  by_cases hL : (L : ZMod p) = 0
  · exact ⟨0, by rw [hL]; ring⟩
  obtain ⟨cd, hcd, u, hu, hLu⟩ := covers_sound hcov _ hL
  rcases List.mem_cons.mp hcd with rfl | hcd
  · exact ⟨u, by rw [hLu]; simp⟩
  · exact (common_not_class hy (List.all_eq_true.mp hex cd hcd) hu hLu).elim

/-- Independent axis multipliers: if every class of `M` paired with every nonzero ratio is
excluded, then `p` divides `M` or `N`. -/
theorem dvd_of_pairs {p : ℕ} [Fact p.Prime] {A B : Fin 3 → ℕ} {M N : ℤ}
    {y : Fin 3 → Fin 3 → ℤ} (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + M * A i + N * B j)
    {reps : List (ℕ × ℕ)} (hcov : covers p reps = true)
    (hex : reps.all (fun cd => (List.range p).all fun m =>
      m == 0 || noTranslate p (sums A B cd.1 m)) = true) : (p : ℤ) ∣ M ∨ (p : ℤ) ∣ N := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra! h
  obtain ⟨hM, hN⟩ := h
  have hM0 : (M : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN0 : (N : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨cd, hcd, u, hu, hMu⟩ := covers_sound hcov _ hM0
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ((N : ZMod p) * (u ^ 3)⁻¹).val := ⟨_, rfl⟩
  have hmc : (m : ZMod p) = (N : ZMod p) * (u ^ 3)⁻¹ := by rw [hm, ZMod.natCast_zmod_val]
  have hNm : (N : ZMod p) = m * u ^ 3 := by rw [hmc, mul_assoc, inv_mul_cancel₀ hu3, mul_one]
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hN0 (by rw [hNm]; simp)
  have hm_lt : m < p := by rw [hm]; exact ZMod.val_lt _
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hex cd hcd) m (List.mem_range.mpr hm_lt)
  simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or] at hcheck
  exact not_class hy hcheck hu hMu hNm

/-! ## Transfer from exact gap ratios -/

lemma offs_eqs (u v : ℤ) : offs u v 0 = 0 ∧ offs u v 1 = u ∧ offs u v 2 = u + v :=
  ⟨rfl, rfl, rfl⟩

/-- One axis with ratio `H₁ : H₂` and `gcd(H₁, H₂) = 1`: the rational scale is an integer. -/
theorem axis_scale (f : Fin 3 → ℤ) {H₁ H₂ u₁ u₂ : ℤ} (hbez : u₁ * H₁ + u₂ * H₂ = 1) {r : ℚ}
    (h1 : ((f 1 ^ 3 - f 0 ^ 3 : ℤ) : ℚ) = r * H₁) (h2 : ((f 2 ^ 3 - f 1 ^ 3 : ℤ) : ℚ) = r * H₂) :
    ∃ N : ℤ, (N : ℚ) = r ∧ ∀ j, f j ^ 3 = f 0 ^ 3 + N * offs H₁ H₂ j := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = u₁ * (f 1 ^ 3 - f 0 ^ 3) + u₂ * (f 2 ^ 3 - f 1 ^ 3) := ⟨_, rfl⟩
  have hb : ((u₁ * H₁ + u₂ * H₂ : ℤ) : ℚ) = 1 := by rw [hbez]; simp
  push_cast at hb h1 h2
  have hNr : (N : ℚ) = r := by
    rw [hN]; push_cast; linear_combination (u₁ : ℚ) * h1 + (u₂ : ℚ) * h2 + r * hb
  have e1 : f 1 ^ 3 - f 0 ^ 3 = N * H₁ := by
    have : ((f 1 ^ 3 - f 0 ^ 3 : ℤ) : ℚ) = ((N * H₁ : ℤ) : ℚ) := by push_cast; rw [h1, hNr]
    exact_mod_cast this
  have e2 : f 2 ^ 3 - f 1 ^ 3 = N * H₂ := by
    have : ((f 2 ^ 3 - f 1 ^ 3 : ℤ) : ℚ) = ((N * H₂ : ℤ) : ℚ) := by push_cast; rw [h2, hNr]
    exact_mod_cast this
  refine ⟨N, hNr, fun j => ?_⟩
  obtain ⟨o0, o1, o2⟩ := offs_eqs H₁ H₂
  fin_cases j
  · show f 0 ^ 3 = f 0 ^ 3 + N * offs H₁ H₂ 0; rw [o0]; ring
  · show f 1 ^ 3 = f 0 ^ 3 + N * offs H₁ H₂ 1; rw [o1]; linear_combination e1
  · show f 2 ^ 3 = f 0 ^ 3 + N * offs H₁ H₂ 2; rw [o2]; linear_combination e1 + e2

/-- All four ratios fixed, `gcd(H₁, H₂, V₁, V₂) = 1`: the rational common scale is an
integer `L`, and the grid has offsets `L·(a i + b j)`. -/
theorem common_scale {g : Grid ℤ} (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    {H₁ H₂ V₁ V₂ u₁ u₂ u₃ u₄ : ℤ} (hbez : u₁ * H₁ + u₂ * H₂ + u₃ * V₁ + u₄ * V₂ = 1) {r : ℚ}
    (h1 : ((g 0 1 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = r * H₁)
    (h2 : ((g 0 2 ^ 3 - g 0 1 ^ 3 : ℤ) : ℚ) = r * H₂)
    (h3 : ((g 1 0 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = r * V₁)
    (h4 : ((g 2 0 ^ 3 - g 1 0 ^ 3 : ℤ) : ℚ) = r * V₂) :
    ∃ L : ℤ, (L : ℚ) = r ∧ ∀ i j, g i j ^ 3 = g 0 0 ^ 3 + L * (offs V₁ V₂ i + offs H₁ H₂ j) := by
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = u₁ * (g 0 1 ^ 3 - g 0 0 ^ 3) + u₂ * (g 0 2 ^ 3 - g 0 1 ^ 3) +
      u₃ * (g 1 0 ^ 3 - g 0 0 ^ 3) + u₄ * (g 2 0 ^ 3 - g 1 0 ^ 3) := ⟨_, rfl⟩
  have hb : ((u₁ * H₁ + u₂ * H₂ + u₃ * V₁ + u₄ * V₂ : ℤ) : ℚ) = 1 := by rw [hbez]; simp
  have hLr : (L : ℚ) = r := by
    rw [hL]; push_cast at hb h1 h2 h3 h4 ⊢
    linear_combination (u₁ : ℚ) * h1 + (u₂ : ℚ) * h2 + (u₃ : ℚ) * h3 + (u₄ : ℚ) * h4 + r * hb
  have row : ∀ j, g 0 j ^ 3 = g 0 0 ^ 3 + L * offs H₁ H₂ j := by
    have e1 : g 0 1 ^ 3 - g 0 0 ^ 3 = L * H₁ := by
      have : ((g 0 1 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = ((L * H₁ : ℤ) : ℚ) := by
        rw [h1]; push_cast; rw [hLr]
      exact_mod_cast this
    have e2 : g 0 2 ^ 3 - g 0 1 ^ 3 = L * H₂ := by
      have : ((g 0 2 ^ 3 - g 0 1 ^ 3 : ℤ) : ℚ) = ((L * H₂ : ℤ) : ℚ) := by
        rw [h2]; push_cast; rw [hLr]
      exact_mod_cast this
    obtain ⟨o0, o1, o2⟩ := offs_eqs H₁ H₂
    intro j; fin_cases j
    · show g 0 0 ^ 3 = g 0 0 ^ 3 + L * offs H₁ H₂ 0; rw [o0]; ring
    · show g 0 1 ^ 3 = g 0 0 ^ 3 + L * offs H₁ H₂ 1; rw [o1]; linear_combination e1
    · show g 0 2 ^ 3 = g 0 0 ^ 3 + L * offs H₁ H₂ 2; rw [o2]; linear_combination e1 + e2
  have col : ∀ i, g i 0 ^ 3 = g 0 0 ^ 3 + L * offs V₁ V₂ i := by
    have e1 : g 1 0 ^ 3 - g 0 0 ^ 3 = L * V₁ := by
      have : ((g 1 0 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = ((L * V₁ : ℤ) : ℚ) := by
        rw [h3]; push_cast; rw [hLr]
      exact_mod_cast this
    have e2 : g 2 0 ^ 3 - g 1 0 ^ 3 = L * V₂ := by
      have : ((g 2 0 ^ 3 - g 1 0 ^ 3 : ℤ) : ℚ) = ((L * V₂ : ℤ) : ℚ) := by
        rw [h4]; push_cast; rw [hLr]
      exact_mod_cast this
    obtain ⟨o0, o1, o2⟩ := offs_eqs V₁ V₂
    intro i; fin_cases i
    · show g 0 0 ^ 3 = g 0 0 ^ 3 + L * offs V₁ V₂ 0; rw [o0]; ring
    · show g 1 0 ^ 3 = g 0 0 ^ 3 + L * offs V₁ V₂ 1; rw [o1]; linear_combination e1
    · show g 2 0 ^ 3 = g 0 0 ^ 3 + L * offs V₁ V₂ 2; rw [o2]; linear_combination e1 + e2
  exact ⟨L, hLr, fun i j => by linear_combination hadd i j + col i + row j⟩

/-! ## The eight-cube ratios -/

/-- Column pattern `0, 4118877, 235655784` and row pattern `0, 240597, 1388224`. -/
def vAx : Fin 3 → ℕ := ax 4118877 231536907
def hAx : Fin 3 → ℕ := ax 240597 1147627
/-- The primitive column pattern `(4118877, 231536907) / 3591`. -/
def vAx' : Fin 3 → ℕ := ax 1147 64477

/-- Class representatives `(c, c⁻¹)` at the 21 primes where all three classes are excluded. -/
def fullTable : List (ℕ × List (ℕ × ℕ)) :=
  [(31, [(1, 1), (3, 21), (9, 7)]), (37, [(1, 1), (2, 19), (4, 28)]),
   (73, [(1, 1), (2, 37), (4, 55)]), (97, [(1, 1), (2, 49), (4, 73)]),
   (103, [(1, 1), (2, 52), (4, 26)]), (157, [(1, 1), (3, 105), (9, 35)]),
   (181, [(1, 1), (2, 91), (4, 136)]), (193, [(1, 1), (2, 97), (4, 145)]),
   (211, [(1, 1), (2, 106), (4, 53)]), (229, [(1, 1), (3, 153), (9, 51)]),
   (241, [(1, 1), (2, 121), (4, 181)]), (271, [(1, 1), (2, 136), (4, 68)]),
   (283, [(1, 1), (3, 189), (9, 63)]), (313, [(1, 1), (2, 157), (4, 235)]),
   (331, [(1, 1), (2, 166), (4, 83)]), (337, [(1, 1), (2, 169), (4, 253)]),
   (367, [(1, 1), (2, 184), (4, 92)]), (379, [(1, 1), (2, 190), (4, 95)]),
   (397, [(1, 1), (3, 265), (9, 353)]), (421, [(1, 1), (2, 211), (4, 316)]),
   (433, [(1, 1), (3, 289), (9, 385)])]

/-- The non-cube class representatives at the 17 primes where only the cube class survives. -/
def cubeTable : List (ℕ × List (ℕ × ℕ)) :=
  [(13, [(2, 7), (4, 10)]), (43, [(3, 29), (9, 24)]), (61, [(2, 31), (4, 46)]),
   (67, [(2, 34), (4, 17)]), (79, [(2, 40), (4, 20)]), (109, [(3, 73), (9, 97)]),
   (127, [(3, 85), (9, 113)]), (139, [(2, 70), (4, 35)]), (151, [(2, 76), (4, 38)]),
   (163, [(2, 82), (4, 41)]), (199, [(2, 100), (4, 50)]), (223, [(3, 149), (9, 124)]),
   (277, [(3, 185), (9, 154)]), (307, [(5, 123), (25, 86)]), (349, [(2, 175), (4, 262)]),
   (373, [(2, 187), (4, 280)]), (409, [(2, 205), (4, 307)])]

/-- Kernel certificate for the common scale. -/
theorem common_checks :
    (fullTable.all fun e => covers e.1 e.2 &&
      e.2.all fun cd => noTranslate e.1 (sums vAx hAx cd.1 cd.1)) = true ∧
    (cubeTable.all fun e => covers e.1 ((1, 1) :: e.2) &&
      e.2.all fun cd => noTranslate e.1 (sums vAx hAx cd.1 cd.1)) = true ∧
    noTranslate 7 (sums vAx hAx 2 2) = true := by
  decide +kernel

/-- Class representatives at the primes where every pair of axis classes is excluded. -/
def pairTable : List (ℕ × List (ℕ × ℕ)) :=
  [(19, [(1, 1), (2, 10), (4, 5)]), (73, [(1, 1), (2, 37), (4, 55)])]

/-- Kernel certificate for independent axis scales at `19` and `73`. -/
theorem pair_check :
    (pairTable.all fun e => covers e.1 e.2 && e.2.all fun cd => (List.range e.1).all fun m =>
      m == 0 || noTranslate e.1 (sums vAx' hAx cd.1 m)) = true := by
  decide +kernel

lemma fullTable_primes : fullTable.map Prod.fst = eightPrimes := by decide

def cubePrimes : List ℕ := cubeTable.map Prod.fst

lemma cubePrimes_prime : ∀ p ∈ cubePrimes, p.Prime := by
  intro p hp
  simp only [cubePrimes, cubeTable, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

/-- The product of the 21 primes. -/
def eightProd : ℕ := 1440089504613844538810842192961420432132281485001

lemma eightProd_dvd {n : ℕ} (h : ∀ p ∈ eightPrimes, p ∣ n) : eightProd ∣ n := by
  have hnd : eightPrimes.Nodup := by decide
  have e : (∏ p ∈ eightPrimes.toFinset, p) = eightProd := by
    rw [List.prod_toFinset _ hnd, List.map_id']; decide +kernel
  rw [← e]
  exact Finset.prod_primes_dvd _ (fun a ha => (eightPrimes_prime a (List.mem_toFinset.mp ha)).1.prime)
    (fun a ha => h a (List.mem_toFinset.mp ha))

/-- **Common scale.** An integer grid with offsets `L·(a i + b j)` for the eight-cube ratios,
with any base: the 21 primes divide `L`; at the 17 primes of `cubePrimes` the scale `L` is a
cube; modulo 7 it is neither `2` nor `5`. -/
theorem eight_scale {y : Fin 3 → Fin 3 → ℤ} {L : ℤ}
    (hy : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + L * (offs 4118877 231536907 i + offs 240597 1147627 j)) :
    (eightProd : ℤ) ∣ L ∧ (∀ p ∈ cubePrimes, ∃ u : ZMod p, (L : ZMod p) = u ^ 3) ∧
      (L : ZMod 7) ≠ 2 ∧ (L : ZMod 7) ≠ 5 := by
  have hy' : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + L * ((vAx i : ℤ) + hAx j) := by
    intro i j
    rw [hy i j, vAx, hAx, ax_cast, ax_cast]
    norm_num
  obtain ⟨hfull, hcube, h7⟩ := common_checks
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.ofNat_dvd_left]
    apply eightProd_dvd
    intro p hp
    rw [← fullTable_primes, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    have : Fact e.1.Prime := ⟨(eightPrimes_prime e.1 (by
      rw [← fullTable_primes]; exact List.mem_map.mpr ⟨e, he, rfl⟩)).1⟩
    have hc := List.all_eq_true.mp hfull e he
    simp only [Bool.and_eq_true] at hc
    exact Int.ofNat_dvd_left.mp (dvd_of_classes hy' hc.1 hc.2)
  · intro p hp
    have : Fact p.Prime := ⟨cubePrimes_prime p hp⟩
    rw [cubePrimes, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    have hc := List.all_eq_true.mp hcube e he
    simp only [Bool.and_eq_true] at hc
    exact cube_of_classes hy' hc.1 hc.2
  · have e1 : ((2 : ℕ) : ZMod 7) * 1 ^ 3 = 2 := by decide
    have e2 : ((2 : ℕ) : ZMod 7) * 3 ^ 3 = 5 := by decide
    have e3 : (3 : ZMod 7) ≠ 0 := by decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact ⟨fun h => common_not_class hy' h7 (u := 1) one_ne_zero (h.trans e1.symm),
      fun h => common_not_class hy' h7 e3 (h.trans e2.symm)⟩

/-- **Sorted grids with all four eight-cube ratios.** A rational common scale `r` is an
integer `L ≥ 1.44·10⁴⁸` with the restrictions of `eight_scale`. -/
theorem sorted_common_scale {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℚ}
    (h1 : ((g 0 1 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = r * 240597)
    (h2 : ((g 0 2 ^ 3 - g 0 1 ^ 3 : ℤ) : ℚ) = r * 1147627)
    (h3 : ((g 1 0 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = r * 4118877)
    (h4 : ((g 2 0 ^ 3 - g 1 0 ^ 3 : ℤ) : ℚ) = r * 231536907) :
    ∃ L : ℤ, (L : ℚ) = r ∧ (eightProd : ℤ) ≤ L ∧ (eightProd : ℤ) ∣ L ∧
      (∀ p ∈ cubePrimes, ∃ u : ZMod p, (L : ZMod p) = u ^ 3) ∧
      (L : ZMod 7) ≠ 2 ∧ (L : ZMod 7) ≠ 5 := by
  obtain ⟨-, hpos, hrow, -, hadd⟩ := hg
  have hbez : (-118146 : ℤ) * 240597 + 24769 * 1147627 + 0 * 4118877 + 0 * 231536907 = 1 := by
    norm_num
  obtain ⟨L, hLr, hy⟩ := common_scale hadd hbez (r := r) (by exact_mod_cast h1)
    (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)
  obtain ⟨hdvd, hcube, h7⟩ := eight_scale hy
  refine ⟨L, hLr, ?_, hdvd, hcube, h7⟩
  have hlt : g 0 0 ^ 3 < g 0 1 ^ 3 :=
    pow_lt_pow_left₀ (hrow 0 (show (0 : Fin 3) < 1 by decide)) (hpos 0 0).le (by norm_num)
  have hL : 0 < L := by
    have := hy 0 1
    rw [(offs_eqs 4118877 231536907).1, (offs_eqs 240597 1147627).2.1] at this
    linarith
  exact Int.le_of_dvd hL hdvd

/-- **Sorted grids with independent axis scales.** Only the two axis ratios
`240597 : 1147627` and `4118877 : 231536907 = 1147 : 64477` are fixed. The rational axis scales
are integers `N`, `M`; `19` divides one of them, `73` divides one of them, and `1387 ∣ M·N`. -/
theorem sorted_axis_scales {g : Grid ℤ} (hg : SortedRootGrid g) {r s : ℚ}
    (h1 : ((g 0 1 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = r * 240597)
    (h2 : ((g 0 2 ^ 3 - g 0 1 ^ 3 : ℤ) : ℚ) = r * 1147627)
    (h3 : ((g 1 0 ^ 3 - g 0 0 ^ 3 : ℤ) : ℚ) = s * 1147)
    (h4 : ((g 2 0 ^ 3 - g 1 0 ^ 3 : ℤ) : ℚ) = s * 64477) :
    ∃ M N : ℤ, (N : ℚ) = r ∧ (M : ℚ) = s ∧
      (∀ i j, g i j ^ 3 = g 0 0 ^ 3 + M * offs 1147 64477 i + N * offs 240597 1147627 j) ∧
      ((19 : ℤ) ∣ M ∨ (19 : ℤ) ∣ N) ∧ ((73 : ℤ) ∣ M ∨ (73 : ℤ) ∣ N) ∧ (1387 : ℤ) ∣ M * N := by
  obtain ⟨-, -, -, -, hadd⟩ := hg
  obtain ⟨N, hNr, hrow⟩ := axis_scale (g 0) (H₁ := 240597) (H₂ := 1147627) (u₁ := -118146)
    (u₂ := 24769) (r := r) (by norm_num) (by exact_mod_cast h1) (by exact_mod_cast h2)
  obtain ⟨M, hMs, hcol'⟩ := axis_scale (fun i => g i 0) (H₁ := 1147) (H₂ := 64477) (u₁ := -5790)
    (u₂ := 103) (r := s) (by norm_num) (by exact_mod_cast h3) (by exact_mod_cast h4)
  have hcol : ∀ i, g i 0 ^ 3 = g 0 0 ^ 3 + M * offs 1147 64477 i := hcol'
  have hy : ∀ i j, g i j ^ 3 = g 0 0 ^ 3 + M * offs 1147 64477 i + N * offs 240597 1147627 j :=
    fun i j => by linear_combination hadd i j + hcol i + hrow j
  refine ⟨M, N, hNr, hMs, hy, ?_⟩
  have hy' : ∀ i j, g i j ^ 3 = g 0 0 ^ 3 + M * (vAx' i : ℤ) + N * (hAx j : ℤ) := by
    intro i j
    rw [hy i j, vAx', hAx, ax_cast, ax_cast]
    norm_num
  have key : ∀ e ∈ pairTable, (e.1 : ℤ) ∣ M ∨ (e.1 : ℤ) ∣ N := by
    intro e he
    have : Fact e.1.Prime := ⟨by
      simp only [pairTable, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> norm_num⟩
    have hc := List.all_eq_true.mp pair_check e he
    simp only [Bool.and_eq_true] at hc
    exact dvd_of_pairs hy' hc.1 hc.2
  have h19 : (19 : ℤ) ∣ M ∨ (19 : ℤ) ∣ N := key (19, [(1, 1), (2, 10), (4, 5)]) (by decide)
  have h73 : (73 : ℤ) ∣ M ∨ (73 : ℤ) ∣ N := key (73, [(1, 1), (2, 37), (4, 55)]) (by decide)
  have d19 : (19 : ℤ) ∣ M * N :=
    h19.elim (fun h => dvd_mul_of_dvd_left h N) (fun h => dvd_mul_of_dvd_right h M)
  have d73 : (73 : ℤ) ∣ M * N :=
    h73.elim (fun h => dvd_mul_of_dvd_left h N) (fun h => dvd_mul_of_dvd_right h M)
  have hcop : IsCoprime (19 : ℤ) 73 := ⟨-23, 6, by norm_num⟩
  exact ⟨h19, h73, by simpa using hcop.mul_dvd d19 d73⟩

end OMA.SemiMagicCubes.ScaleFreeOffsets

#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.not_class
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.covers_sound
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.dvd_of_classes
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.cube_of_classes
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.dvd_of_pairs
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.axis_scale
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.common_scale
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.common_checks
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.pair_check
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.eight_scale
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.sorted_common_scale
#print axioms OMA.SemiMagicCubes.ScaleFreeOffsets.sorted_axis_scales
