import Mathlib

/-!
# Rectangle edge products at the prime 2

For a rectangle of roots with `a³ + d³ = b³ + c³` put `m = b+c-a-d`, `n = b²+c²-a²-d²` and
`P = (b-a)(c-a)(d-b)(d-c)`, so `m⁴ + 3n² = 12P`. Write `m = 2^μ m'`, `n = 2^ν n'` with odd
`m', n'`; the slope is `z = n/m² = 2^(ν-2μ) n'/m'²`.

* `rectangle_class27`: if `P = 27 t⁴` with rational `t` (written `t = 2^τ T / 2^σ S`, odd
  `S, T`), then `ν = 2μ` and `n'² ≡ m'⁴ (mod 64)`, i.e. `z ≡ ±1 (mod 32)` in `ℤ₂`.
* `rectangle_class9`: if `P = 9 t⁴`, then either `ν = 2μ` and `n'² ≡ 57 m'⁴ (mod 64)`
  (`z ≡ ±11 (mod 32)`), or `2μ - ν` is odd and at least 3 and `n'² ≡ 9 (mod 16)`.

These are the necessity halves of the slope criterion in `edge_product_two_adic.md`.

* `two_adic_controls` with `controls_cover`: every one of the 25 labelled 3-adic patterns
  occurs at 2. For each, a positive additive integer grid (nine distinct cells increasing
  along rows and columns) has 2-adic cube roots whose nine rectangle products lie in
  `D · ℚ₂^{*4}`, `D ∈ {9, 27}`, with the class-27 rectangles forming that pattern.
  `grid_realize` derives this from finite certificates (Hensel for cube roots and for
  fourth roots of `1 + 16 ℤ₂`), checked by `decide +kernel`.
-/

namespace OMA.SemiMagicCubes.TwoAdic

/-- `2^a u = 2^b w` with `u, w` odd forces `a = b` and `u = w`. -/
theorem two_pow_mul_odd_inj {a b : ℕ} {u w : ℤ} (hu : Odd u) (hw : Odd w)
    (h : (2 : ℤ) ^ a * u = 2 ^ b * w) : a = b ∧ u = w := by
  have key : ∀ {a b : ℕ} {u w : ℤ}, Odd u → (2 : ℤ) ^ a * u = 2 ^ b * w → a < b → False := by
    intro a b u w hu h hab
    obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have h2 : u = 2 * (2 ^ k * w) := by
      have : (2 : ℤ) ^ a * u = 2 ^ a * (2 * (2 ^ k * w)) := by rw [h]; ring
      exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) this
    exact (Int.not_even_iff_odd.mpr hu) ⟨2 ^ k * w, by rw [h2]; ring⟩
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (key hu h hab).elim
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h⟩
  · exact (key hw h.symm hab).elim

private lemma odd_cast {N : ℕ} {x : ℤ} (hx : Odd x) : ∃ k : ZMod N, (x : ZMod N) = 2 * k + 1 := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k, by push_cast; ring⟩

private lemma fourth16 : ∀ k : ZMod 16, (2 * k + 1) ^ 4 = 1 := by decide
private lemma sq16 : ∀ k : ZMod 16, (2 * k + 1) ^ 2 = 1 ∨ (2 * k + 1) ^ 2 = 9 := by decide

private lemma odd_fourth16 {x : ℤ} (hx : Odd x) : (x : ZMod 16) ^ 4 = 1 := by
  obtain ⟨k, hk⟩ := odd_cast (N := 16) hx; rw [hk]; exact fourth16 k

private lemma odd_sq16 {x : ℤ} (hx : Odd x) : (x : ZMod 16) ^ 2 = 1 ∨ (x : ZMod 16) ^ 2 = 9 := by
  obtain ⟨k, hk⟩ := odd_cast (N := 16) hx; rw [hk]; exact sq16 k

/-- Comparing 2-adic valuations in `(m⁴ + 3n²) s⁴ = 4 D t⁴` with odd `D`. -/
theorem slope_cases {μ ν σ τ : ℕ} {m n S T D : ℤ}
    (hm : Odd m) (hn : Odd n) (hS : Odd S) (hT : Odd T) (hD : Odd D)
    (h : (((2 : ℤ) ^ μ * m) ^ 4 + 3 * ((2 : ℤ) ^ ν * n) ^ 2) * ((2 : ℤ) ^ σ * S) ^ 4 =
      4 * D * ((2 : ℤ) ^ τ * T) ^ 4) :
    (∃ e : ℕ, 1 ≤ e ∧ 2 * μ = ν + e ∧ 2 * ν + 4 * σ = 2 + 4 * τ ∧
        ((4 : ℤ) ^ e * m ^ 4 + 3 * n ^ 2) * S ^ 4 = D * T ^ 4) ∨
      (ν = 2 * μ ∧ ∃ q : ℤ, m ^ 4 + 3 * n ^ 2 = 4 * q ∧ q * S ^ 4 = D * T ^ 4) := by
  have hR : 4 * D * ((2 : ℤ) ^ τ * T) ^ 4 = 2 ^ (2 + 4 * τ) * (D * T ^ 4) := by ring
  have hoR : Odd (D * T ^ 4) := hD.mul (hT.pow)
  have hS4 : Odd (S ^ 4) := hS.pow
  have h3n : Odd (3 * n ^ 2) := (by decide : Odd (3 : ℤ)).mul hn.pow
  rcases lt_trichotomy ν (2 * μ) with h1 | h2 | h3
  · obtain ⟨e, he⟩ : ∃ e, 2 * μ = ν + e := ⟨2 * μ - ν, by omega⟩
    have he1 : 1 ≤ e := by omega
    have hL : (((2 : ℤ) ^ μ * m) ^ 4 + 3 * ((2 : ℤ) ^ ν * n) ^ 2) * ((2 : ℤ) ^ σ * S) ^ 4 =
        2 ^ (2 * ν + 4 * σ) * (((4 : ℤ) ^ e * m ^ 4 + 3 * n ^ 2) * S ^ 4) := by
      have h4 : (4 : ℤ) ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
      have hp : ((2 : ℤ) ^ μ) ^ 4 = 2 ^ (2 * ν) * 4 ^ e := by
        rw [← pow_mul, show μ * 4 = 2 * ν + 2 * e by omega, pow_add, h4]
      rw [mul_pow, mul_pow, mul_pow, hp]; ring
    have hodd : Odd (((4 : ℤ) ^ e * m ^ 4 + 3 * n ^ 2) * S ^ 4) := by
      refine Odd.mul ?_ hS4
      refine Even.add_odd ?_ h3n
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      exact ⟨2 * 4 ^ f * m ^ 4, by ring⟩
    rw [hL, hR] at h
    obtain ⟨hx, hy⟩ := two_pow_mul_odd_inj hodd hoR h
    exact Or.inl ⟨e, he1, he, hx, hy⟩
  · obtain ⟨k, rfl⟩ := hm
    obtain ⟨l, rfl⟩ := hn
    set q : ℤ := 4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k + 3 * l ^ 2 + 3 * l + 1 with hq
    have hmn : (2 * k + 1) ^ 4 + 3 * (2 * l + 1) ^ 2 = 4 * q := by rw [hq]; ring
    have hoq : Odd q := by
      have : q = 2 * (2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k) + 3 * (l * (l + 1)) + 1 := by
        rw [hq]; ring
      rw [this]
      exact (Even.add_odd ((even_two_mul _).add ((Int.even_mul_succ_self l).mul_left 3))
        odd_one)
    have hL : (((2 : ℤ) ^ μ * (2 * k + 1)) ^ 4 + 3 * ((2 : ℤ) ^ ν * (2 * l + 1)) ^ 2) *
        ((2 : ℤ) ^ σ * S) ^ 4 = 2 ^ (2 + 4 * μ + 4 * σ) * (q * S ^ 4) := by
      rw [h2]; linear_combination ((2 : ℤ) ^ μ) ^ 4 * ((2 : ℤ) ^ σ) ^ 4 * S ^ 4 * hmn
    rw [hL, hR] at h
    exact Or.inr ⟨h2, q, hmn, (two_pow_mul_odd_inj (hoq.mul hS4) hoR h).2⟩
  · obtain ⟨e, he⟩ : ∃ e, ν = 2 * μ + (e + 1) := ⟨ν - 2 * μ - 1, by omega⟩
    have hL : (((2 : ℤ) ^ μ * m) ^ 4 + 3 * ((2 : ℤ) ^ ν * n) ^ 2) * ((2 : ℤ) ^ σ * S) ^ 4 =
        2 ^ (4 * μ + 4 * σ) * ((m ^ 4 + 3 * 2 ^ (2 * (e + 1)) * n ^ 2) * S ^ 4) := by
      rw [he]; ring
    have hodd : Odd ((m ^ 4 + 3 * 2 ^ (2 * (e + 1)) * n ^ 2) * S ^ 4) :=
      (Odd.add_even hm.pow
        (((Int.even_pow.mpr ⟨even_two, by omega⟩).mul_left 3).mul_right (n ^ 2))).mul hS4
    rw [hL, hR] at h
    have := (two_pow_mul_odd_inj hodd hoR h).1
    omega

private lemma q_mod64 {m n q c : ℤ} (hq : m ^ 4 + 3 * n ^ 2 = 4 * q) (hc : q % 16 = c % 16) :
    (m ^ 4 + 3 * n ^ 2) % 64 = (4 * c) % 64 := by
  rw [hq]; omega

private lemma fourth64 : ∀ k : ZMod 64, (2 * k + 1) ^ 4 = 1 ∨ (2 * k + 1) ^ 4 = 17 ∨
    (2 * k + 1) ^ 4 = 33 ∨ (2 * k + 1) ^ 4 = 49 := by decide

private lemma sq64 : ∀ l : ZMod 64, (2 * l + 1) ^ 2 = 1 ∨ (2 * l + 1) ^ 2 = 9 ∨
    (2 * l + 1) ^ 2 = 17 ∨ (2 * l + 1) ^ 2 = 25 ∨ (2 * l + 1) ^ 2 = 33 ∨
    (2 * l + 1) ^ 2 = 41 ∨ (2 * l + 1) ^ 2 = 49 ∨ (2 * l + 1) ^ 2 = 57 := by decide

/-- From `(m⁴ + 3n²) % 64 = r` for odd `m, n`, a congruence `n² ≡ f m⁴ (mod 64)`. -/
private lemma final64 {m n : ℤ} (hm : Odd m) (hn : Odd n) (r f : ℤ)
    (hrf : ∀ A B : ZMod 64, A = 1 ∨ A = 17 ∨ A = 33 ∨ A = 49 →
      B = 1 ∨ B = 9 ∨ B = 17 ∨ B = 25 ∨ B = 33 ∨ B = 41 ∨ B = 49 ∨ B = 57 →
      A + 3 * B = (r : ZMod 64) → B = (f : ZMod 64) * A)
    (h : (m ^ 4 + 3 * n ^ 2) % 64 = r % 64) : n ^ 2 ≡ f * m ^ 4 [ZMOD 64] := by
  have hc : ((m ^ 4 + 3 * n ^ 2 : ℤ) : ZMod 64) = ((r : ℤ) : ZMod 64) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 64).mpr (by exact_mod_cast h)
  obtain ⟨k, hk⟩ := odd_cast (N := 64) hm
  obtain ⟨l, hl⟩ := odd_cast (N := 64) hn
  have key : ((n ^ 2 : ℤ) : ZMod 64) = ((f * m ^ 4 : ℤ) : ZMod 64) := by
    push_cast at hc ⊢
    rw [hk, hl] at hc ⊢
    exact hrf _ _ (fourth64 k) (sq64 l) hc
  have := (ZMod.intCast_eq_intCast_iff' _ _ 64).mp key
  exact_mod_cast this

/-- Class 27: the slope `n/m²` is a 2-adic unit with square `≡ 1 (mod 64)`. -/
theorem class27_slope {μ ν σ τ : ℕ} {m n S T : ℤ}
    (hm : Odd m) (hn : Odd n) (hS : Odd S) (hT : Odd T)
    (h : (((2 : ℤ) ^ μ * m) ^ 4 + 3 * ((2 : ℤ) ^ ν * n) ^ 2) * ((2 : ℤ) ^ σ * S) ^ 4 =
      324 * ((2 : ℤ) ^ τ * T) ^ 4) :
    ν = 2 * μ ∧ n ^ 2 ≡ m ^ 4 [ZMOD 64] := by
  have h' := h.trans (by ring : (324 : ℤ) * ((2 : ℤ) ^ τ * T) ^ 4 = 4 * 81 * ((2 : ℤ) ^ τ * T) ^ 4)
  rcases slope_cases hm hn hS hT (by decide) h' with ⟨e, he1, -, -, hy⟩ | ⟨hν, q, hq, hy⟩
  · exfalso
    have c := congrArg (fun x : ℤ => (x : ZMod 16)) hy
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at c
    rw [odd_fourth16 hm, odd_fourth16 hS, odd_fourth16 hT] at c
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rcases f with _ | f
    · rcases odd_sq16 hn with h2 | h2 <;> rw [h2] at c <;> revert c <;> decide
    · have h0 : (4 : ZMod 16) ^ (f + 1 + 1) = 0 := by
        rw [pow_succ, pow_succ]; ring_nf; rw [show (16 : ZMod 16) = 0 by decide]; ring
      rw [h0] at c
      rcases odd_sq16 hn with h2 | h2 <;> rw [h2] at c <;> revert c <;> decide
  · refine ⟨hν, ?_⟩
    have c := congrArg (fun x : ℤ => (x : ZMod 16)) hy
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at c
    rw [odd_fourth16 hS, odd_fourth16 hT, mul_one, mul_one] at c
    have hq16 : q % 16 = 81 % 16 := (ZMod.intCast_eq_intCast_iff' q 81 16).mp (by exact_mod_cast c)
    have h64 := q_mod64 hq hq16
    simpa using final64 hm hn 324 1 (by intro A B hA hB; rcases hA with rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) h64

/-- Class 9: either the slope is a unit with square `≡ 57 (mod 64)`, or it has odd
valuation at most `-3` and odd part `≡ ±3 (mod 8)`. -/
theorem class9_slope {μ ν σ τ : ℕ} {m n S T : ℤ}
    (hm : Odd m) (hn : Odd n) (hS : Odd S) (hT : Odd T)
    (h : (((2 : ℤ) ^ μ * m) ^ 4 + 3 * ((2 : ℤ) ^ ν * n) ^ 2) * ((2 : ℤ) ^ σ * S) ^ 4 =
      108 * ((2 : ℤ) ^ τ * T) ^ 4) :
    (ν = 2 * μ ∧ n ^ 2 ≡ 57 * m ^ 4 [ZMOD 64]) ∨
      (ν + 3 ≤ 2 * μ ∧ Odd ν ∧ n ^ 2 ≡ 9 [ZMOD 16]) := by
  have h' := h.trans (by ring : (108 : ℤ) * ((2 : ℤ) ^ τ * T) ^ 4 = 4 * 27 * ((2 : ℤ) ^ τ * T) ^ 4)
  rcases slope_cases hm hn hS hT (by decide) h' with ⟨e, he1, he, hx, hy⟩ | ⟨hν, q, hq, hy⟩
  · right
    have c := congrArg (fun x : ℤ => (x : ZMod 16)) hy
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at c
    rw [odd_fourth16 hm, odd_fourth16 hS, odd_fourth16 hT] at c
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rcases f with _ | f
    · exfalso; rcases odd_sq16 hn with h2 | h2 <;> rw [h2] at c <;> revert c <;> decide
    · have h0 : (4 : ZMod 16) ^ (f + 1 + 1) = 0 := by
        rw [pow_succ, pow_succ]; ring_nf; rw [show (16 : ZMod 16) = 0 by decide]; ring
      rw [h0] at c
      have hνo : Odd ν := ⟨τ - σ, by omega⟩
      obtain ⟨t, ht⟩ := hνo
      refine ⟨by omega, ⟨t, ht⟩, ?_⟩
      have h9 : ((n ^ 2 : ℤ) : ZMod 16) = ((9 : ℤ) : ZMod 16) := by
        push_cast
        rcases odd_sq16 hn with h2 | h2
        · rw [h2] at c; exfalso; revert c; decide
        · exact h2
      have := (ZMod.intCast_eq_intCast_iff' _ _ 16).mp h9
      exact_mod_cast this
  · left
    refine ⟨hν, ?_⟩
    have c := congrArg (fun x : ℤ => (x : ZMod 16)) hy
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at c
    rw [odd_fourth16 hS, odd_fourth16 hT, mul_one, mul_one] at c
    have hq16 : q % 16 = 27 % 16 := (ZMod.intCast_eq_intCast_iff' q 27 16).mp (by exact_mod_cast c)
    have h64 := q_mod64 hq hq16
    exact final64 hm hn 108 57 (by intro A B hA hB; rcases hA with rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) h64

/-- The quartic identity of a cube rectangle (also in `CubeRectangle.lean`). -/
theorem edge_product_identity (a b c d : ℤ) (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    (b + c - a - d) ^ 4 + 3 * (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2) ^ 2 =
      12 * ((b - a) * (c - a) * (d - b) * (d - c)) := by
  linear_combination -4 * (b + c - a - d) * h

/-- A rational rectangle with `P = 27 (2^τ T / 2^σ S)⁴` has slope `≡ ±1 (mod 32)` at 2. -/
theorem rectangle_class27 {a b c d : ℤ} (hcube : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    {μ ν σ τ : ℕ} {m n S T : ℤ} (hm : Odd m) (hn : Odd n) (hS : Odd S) (hT : Odd T)
    (hdm : b + c - a - d = 2 ^ μ * m) (hdn : b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 = 2 ^ ν * n)
    (hP : (b - a) * (c - a) * (d - b) * (d - c) * ((2 : ℤ) ^ σ * S) ^ 4 =
      27 * ((2 : ℤ) ^ τ * T) ^ 4) :
    ν = 2 * μ ∧ n ^ 2 ≡ m ^ 4 [ZMOD 64] := by
  refine class27_slope (σ := σ) (τ := τ) hm hn hS hT ?_
  rw [← hdm, ← hdn, edge_product_identity a b c d hcube]
  linear_combination 12 * hP

/-- A rational rectangle with `P = 9 (2^τ T / 2^σ S)⁴`: slope `≡ ±11 (mod 32)`, or slope of
odd valuation at most `-3` with odd part `≡ ±3 (mod 8)`. -/
theorem rectangle_class9 {a b c d : ℤ} (hcube : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    {μ ν σ τ : ℕ} {m n S T : ℤ} (hm : Odd m) (hn : Odd n) (hS : Odd S) (hT : Odd T)
    (hdm : b + c - a - d = 2 ^ μ * m) (hdn : b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 = 2 ^ ν * n)
    (hP : (b - a) * (c - a) * (d - b) * (d - c) * ((2 : ℤ) ^ σ * S) ^ 4 =
      9 * ((2 : ℤ) ^ τ * T) ^ 4) :
    (ν = 2 * μ ∧ n ^ 2 ≡ 57 * m ^ 4 [ZMOD 64]) ∨
      (ν + 3 ≤ 2 * μ ∧ Odd ν ∧ n ^ 2 ≡ 9 [ZMOD 16]) := by
  refine class9_slope (σ := σ) (τ := τ) hm hn hS hT ?_
  rw [← hdm, ← hdn, edge_product_identity a b c d hcube]
  linear_combination 12 * hP


/-! ## From finite certificates to 2-adic grids

A certificate lists integer marks `r, c`, a precision `K`, and for every cell `r i - c j =
8^k u` an integer `w` with `w³ ≡ u (mod 2^K)`; for every rectangle edge of the approximate
roots `2^k w` a factorization `2^v o` with odd `o` and `v + 4 ≤ K`; and for every rectangle
`D³ ∏ edges = 2^(4e) (1 + 16 q)`. `grid_realize` turns it into nine roots in `ℤ₂` whose
rectangle products lie in `D · (ℚ₂^*)⁴`. -/

section Bridge

/-- Row or column pair number `0, 1, 2` in the order `01, 02, 12`. -/
def pairs : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- The four edges of rectangle `(R, C)`: top, bottom, left, right. -/
def edges {α : Type*} [Ring α] (x : Fin 3 → Fin 3 → α) (R C : Fin 3) : Fin 4 → α :=
  ![x (pairs R).1 (pairs C).2 - x (pairs R).1 (pairs C).1,
    x (pairs R).2 (pairs C).2 - x (pairs R).2 (pairs C).1,
    x (pairs R).2 (pairs C).1 - x (pairs R).1 (pairs C).1,
    x (pairs R).2 (pairs C).2 - x (pairs R).1 (pairs C).2]

/-- The product of the four edge increments of rectangle `(R, C)`. -/
def rectProd {α : Type*} [CommRing α] (x : Fin 3 → Fin 3 → α) (R C : Fin 3) : α :=
  ∏ t, edges x R C t

lemma isUnit_of_odd {z : ℤ} (hz : z % 2 = 1) : IsUnit (z : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := 2) z).mp h
  push_cast at this
  omega

lemma norm_le_of_dvd {x : ℤ_[2]} {n : ℕ} (h : (2 : ℤ_[2]) ^ n ∣ x) :
    ‖x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) x n).mpr
    (by rw [Ideal.mem_span_singleton]; exact_mod_cast h)
  exact_mod_cast this

lemma norm_two_pow (n : ℕ) : ‖(2 : ℤ_[2]) ^ n‖ = (2 : ℝ) ^ (-(n : ℤ)) := by
  have := PadicInt.norm_p_pow (p := 2) n
  exact_mod_cast this

lemma norm_unit {z : ℤ_[2]} (hz : IsUnit z) : ‖z‖ = 1 := PadicInt.isUnit_iff.mp hz

/-- Hensel: an approximate cube root of a 2-adic integer is close to a true cube root. -/
lemma cube_root {u w : ℤ_[2]} {K : ℕ} (hK : 1 ≤ K) (hw : IsUnit w)
    (h : (2 : ℤ_[2]) ^ K ∣ w ^ 3 - u) : ∃ ρ : ℤ_[2], ρ ^ 3 = u ∧ (2 : ℤ_[2]) ^ K ∣ ρ - w := by
  set F : Polynomial ℤ_[2] := Polynomial.X ^ 3 - Polynomial.C u with hFdef
  have hF : ∀ z : ℤ_[2], Polynomial.aeval z F = z ^ 3 - u := by intro z; simp [F]
  have hF' : ∀ z : ℤ_[2], Polynomial.aeval z (Polynomial.derivative F) = 3 * z ^ 2 := by
    intro z; simp [F]; left; norm_num
  have h3 : IsUnit (3 * w ^ 2) := (by exact_mod_cast isUnit_of_odd (z := 3) rfl : IsUnit (3 : ℤ_[2])).mul
    (hw.pow 2)
  have h2 : (2 : ℤ_[2]) ∣ w ^ 3 - u := (dvd_pow_self 2 (by omega)).trans h
  have hlt : ‖w ^ 3 - u‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (by exact_mod_cast h2)
  have hnorm : ‖Polynomial.aeval w F‖ < ‖Polynomial.aeval w (Polynomial.derivative F)‖ ^ 2 := by
    rw [hF, hF', norm_unit h3]; simpa using hlt
  obtain ⟨ρ, hρ, hρw, -, -⟩ := hensels_lemma hnorm
  rw [hF, sub_eq_zero] at hρ
  rw [hF', norm_unit h3] at hρw
  refine ⟨ρ, hρ, ?_⟩
  have hQ : IsUnit (ρ ^ 2 + ρ * w + w ^ 2) := by
    rw [PadicInt.isUnit_iff]
    have e : ρ ^ 2 + ρ * w + w ^ 2 = 3 * w ^ 2 + (ρ - w) * (ρ + 2 * w) := by ring
    have hsmall : ‖(ρ - w) * (ρ + 2 * w)‖ < 1 := by
      rw [norm_mul]
      calc ‖ρ - w‖ * ‖ρ + 2 * w‖ ≤ ‖ρ - w‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
        _ < 1 := by simpa using hρw
    rw [e, PadicInt.norm_add_eq_max_of_ne (by rw [norm_unit h3]; exact (ne_of_lt hsmall).symm),
      norm_unit h3]
    exact max_eq_left hsmall.le
  have hprod : (2 : ℤ_[2]) ^ K ∣ (ρ - w) * (ρ ^ 2 + ρ * w + w ^ 2) := by
    have : (ρ - w) * (ρ ^ 2 + ρ * w + w ^ 2) = -(w ^ 3 - u) := by rw [← hρ]; ring
    rw [this]; exact (dvd_neg).mpr h
  exact (hQ.dvd_mul_right).mp hprod

/-- Hensel: every element of `1 + 16 ℤ₂` is a fourth power. -/
lemma fourth_root (t : ℤ_[2]) : ∃ s : ℤ_[2], s ^ 4 = 1 + 16 * t := by
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range t
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨g, hg⟩ := hmem
  set F : Polynomial ℤ_[2] := Polynomial.X ^ 4 - Polynomial.C (1 + 16 * t) with hFdef
  have hF : ∀ z : ℤ_[2], Polynomial.aeval z F = z ^ 4 - (1 + 16 * t) := by intro z; simp [F]
  have hF' : ∀ z : ℤ_[2], Polynomial.aeval z (Polynomial.derivative F) = 4 * z ^ 3 := by
    intro z; simp [F]; left; norm_num
  have h4 : ‖(4 : ℤ_[2])‖ = (2 : ℝ) ^ (-(2 : ℤ)) := by
    rw [show (4 : ℤ_[2]) = 2 ^ 2 by norm_num, norm_two_pow]; norm_num
  have key : ∀ a : ℤ_[2], IsUnit a → (2 : ℤ_[2]) ^ 5 ∣ a ^ 4 - (1 + 16 * t) →
      ∃ s : ℤ_[2], s ^ 4 = 1 + 16 * t := by
    intro a ha hd
    have hnorm : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
      rw [hF, hF', norm_mul, h4, norm_unit (ha.pow 3)]
      exact lt_of_le_of_lt (norm_le_of_dvd hd) (by norm_num)
    obtain ⟨s, hs, -⟩ := hensels_lemma hnorm
    exact ⟨s, by rw [hF, sub_eq_zero] at hs; exact hs⟩
  interval_cases n
  · refine key 1 isUnit_one ⟨-g, ?_⟩
    push_cast at hg
    rw [sub_zero] at hg
    rw [hg]; ring
  · refine key 3 (by exact_mod_cast isUnit_of_odd (z := 3) rfl) ⟨2 - g, ?_⟩
    push_cast at hg
    linear_combination (-16 : ℤ_[2]) * hg

/-- An edge close to `2^v o` (odd `o`) differs from it by a factor in `1 + 16 ℤ₂`. -/
lemma edge_factor {δ : ℤ_[2]} {v K : ℕ} {o : ℤ} (ho : o % 2 = 1) (hv : v + 4 ≤ K)
    (h : (2 : ℤ_[2]) ^ K ∣ δ - 2 ^ v * o) : ∃ t : ℤ_[2], δ = 2 ^ v * o * (1 + 16 * t) := by
  obtain ⟨ε, hε⟩ := h
  have hu := isUnit_of_odd ho
  refine ⟨2 ^ (K - v - 4) * ε * ↑(hu.unit⁻¹), ?_⟩
  have hK : (2 : ℤ_[2]) ^ K = 2 ^ v * 16 * 2 ^ (K - v - 4) := by
    rw [show (16 : ℤ_[2]) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have hinv : (o : ℤ_[2]) * ↑(hu.unit⁻¹) = 1 := hu.mul_val_inv
  have e1 : δ = 2 ^ v * o + 2 ^ K * ε := by linear_combination hε
  rw [e1, hK]
  linear_combination (-(2 : ℤ_[2]) ^ v * 16 * 2 ^ (K - v - 4) * ε) * hinv

/-- One rectangle: close edges and an integer class certificate give the class in `ℚ₂`. -/
lemma rect_class {δ : Fin 4 → ℤ_[2]} {v : Fin 4 → ℕ} {o : Fin 4 → ℤ} {K e : ℕ} {D q : ℤ}
    (hD : D % 2 = 1) (ho : ∀ t, o t % 2 = 1) (hv : ∀ t, v t + 4 ≤ K)
    (hδ : ∀ t, (2 : ℤ_[2]) ^ K ∣ δ t - 2 ^ v t * o t)
    (hcert : D ^ 3 * ∏ t, (2 ^ v t * o t) = 2 ^ (4 * e) * (1 + 16 * q)) :
    ∃ s : ℚ_[2], s ≠ 0 ∧ ((∏ t, δ t : ℤ_[2]) : ℚ_[2]) = D * s ^ 4 := by
  choose τ hτ using fun t => edge_factor (ho t) (hv t) (hδ t)
  have hc : (D : ℤ_[2]) ^ 3 * ∏ t, (2 ^ v t * (o t : ℤ_[2])) = 2 ^ (4 * e) * (1 + 16 * q) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[2]) hcert
  set T := q + (τ 0 + τ 1 + τ 2 + τ 3 + 16 * (τ 0 * τ 1 + τ 0 * τ 2 + τ 0 * τ 3 + τ 1 * τ 2 +
    τ 1 * τ 3 + τ 2 * τ 3) + 256 * (τ 0 * τ 1 * τ 2 + τ 0 * τ 1 * τ 3 + τ 0 * τ 2 * τ 3 +
    τ 1 * τ 2 * τ 3) + 4096 * (τ 0 * τ 1 * τ 2 * τ 3)) * (1 + 16 * q) with hT
  obtain ⟨s0, hs0⟩ := fourth_root T
  have hmain : (D : ℤ_[2]) ^ 3 * ∏ t, δ t = (2 ^ e * s0) ^ 4 := by
    rw [Fin.prod_univ_four] at hc ⊢
    rw [hτ 0, hτ 1, hτ 2, hτ 3, mul_pow, hs0, hT, ← pow_mul, mul_comm e 4]
    linear_combination ((1 + 16 * τ 0) * (1 + 16 * τ 1) * (1 + 16 * τ 2) * (1 + 16 * τ 3)) * hc
  have hs0ne : s0 ≠ 0 := by
    intro h0
    rw [h0] at hs0
    have : (2 : ℤ_[2]) ∣ 1 := ⟨-8 * T, by linear_combination -hs0⟩
    have := (PadicInt.norm_lt_one_iff_dvd (p := 2) 1).mpr (by exact_mod_cast this)
    simp at this
  have hDne : (D : ℚ_[2]) ≠ 0 := by
    have : D ≠ 0 := by rintro rfl; simp at hD
    exact_mod_cast this
  refine ⟨(2 ^ e * (s0 : ℚ_[2])) / D, div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (by simpa using hs0ne)) hDne, ?_⟩
  have hq : (D : ℚ_[2]) ^ 3 * ((∏ t, δ t : ℤ_[2]) : ℚ_[2]) = (2 ^ e * (s0 : ℚ_[2])) ^ 4 := by
    exact_mod_cast congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hmain
  field_simp
  linear_combination hq

/-- Approximate root `2^k w` of a cell. -/
def approx (k : Fin 3 → Fin 3 → ℕ) (w : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ := 2 ^ k i j * w i j

lemma edges_cast (a : Fin 3 → Fin 3 → ℤ) (R C : Fin 3) (t : Fin 4) :
    ((edges a R C t : ℤ) : ℤ_[2]) = edges (fun i j => (a i j : ℤ_[2])) R C t := by
  fin_cases t <;> simp [edges]

lemma edges_close {x A : Fin 3 → Fin 3 → ℤ_[2]} {m : ℤ_[2]} (h : ∀ i j, m ∣ x i j - A i j)
    (R C : Fin 3) (t : Fin 4) : m ∣ edges x R C t - edges A R C t := by
  have key : ∀ a b c d : Fin 3, m ∣ (x a b - x c d) - (A a b - A c d) := fun a b c d => by
    have := dvd_sub (h a b) (h c d); convert this using 1; ring
  fin_cases t <;> exact key _ _ _ _

/-- A valid certificate yields nine 2-adic cube roots with the certified rectangle classes. -/
theorem grid_realize (r c : Fin 3 → ℤ) (K : ℕ) (k : Fin 3 → Fin 3 → ℕ) (u w : Fin 3 → Fin 3 → ℤ)
    (v : Fin 3 → Fin 3 → Fin 4 → ℕ) (o : Fin 3 → Fin 3 → Fin 4 → ℤ) (D q : Fin 3 → Fin 3 → ℤ)
    (e : Fin 3 → Fin 3 → ℕ) (hK : 1 ≤ K)
    (h1 : ∀ i j, r i - c j = 8 ^ k i j * u i j)
    (h2 : ∀ i j, w i j % 2 = 1)
    (h3 : ∀ i j, (w i j ^ 3 - u i j) % 2 ^ K = 0)
    (h4 : ∀ R C t, edges (approx k w) R C t = 2 ^ v R C t * o R C t)
    (h5 : ∀ R C t, o R C t % 2 = 1 ∧ v R C t + 4 ≤ K)
    (h6 : ∀ R C, D R C % 2 = 1 ∧
      D R C ^ 3 * ∏ t, edges (approx k w) R C t = 2 ^ (4 * e R C) * (1 + 16 * q R C)) :
    ∃ x : Fin 3 → Fin 3 → ℤ_[2], (∀ i j, x i j ^ 3 = ((r i - c j : ℤ) : ℤ_[2])) ∧
      ∀ R C, ∃ s : ℚ_[2], s ≠ 0 ∧ ((rectProd x R C : ℤ_[2]) : ℚ_[2]) = D R C * s ^ 4 := by
  have hρ : ∀ i j, ∃ ρ : ℤ_[2], ρ ^ 3 = (u i j : ℤ_[2]) ∧ (2 : ℤ_[2]) ^ K ∣ ρ - (w i j : ℤ_[2]) :=
    fun i j => cube_root hK (isUnit_of_odd (h2 i j)) (by
      have hd : (2 : ℤ) ^ K ∣ w i j ^ 3 - u i j := Int.dvd_of_emod_eq_zero (h3 i j)
      have := map_dvd (Int.castRingHom ℤ_[2]) hd
      simpa using this)
  choose ρ hρ3 hρw using hρ
  refine ⟨fun i j => 2 ^ k i j * ρ i j, fun i j => ?_, fun R C => ?_⟩
  · have h8 : ((2 : ℤ_[2]) ^ k i j) ^ 3 = 8 ^ k i j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hρ3, h8, h1]; push_cast; ring
  · have hclose : ∀ i j, (2 : ℤ_[2]) ^ K ∣ 2 ^ k i j * ρ i j - ((approx k w i j : ℤ) : ℤ_[2]) := by
      intro i j
      have : 2 ^ k i j * ρ i j - ((approx k w i j : ℤ) : ℤ_[2]) = 2 ^ k i j * (ρ i j - w i j) := by
        simp [approx]; ring
      rw [this]; exact Dvd.dvd.mul_left (hρw i j) _
    refine rect_class (v := v R C) (o := o R C) (K := K) (e := e R C) (q := q R C)
      (h6 R C).1 (fun t => (h5 R C t).1) (fun t => (h5 R C t).2) (fun t => ?_) ?_
    · have h4' := congrArg (Int.cast : ℤ → ℤ_[2]) (h4 R C t)
      rw [edges_cast] at h4'
      push_cast at h4'
      rw [← h4']
      exact edges_close hclose R C t
    · rw [← (h6 R C).2]; congr 1; exact Finset.prod_congr rfl fun t _ => (h4 R C t).symm

end Bridge

/-! ## The 25 positive controls

Each control is a positive integer additive grid `r i - c j`, increasing along rows and columns,
with its certificate. `two_adic_controls` gives nine 2-adic cube roots of the cells whose
nine rectangle products lie in `9 · ℚ₂^{*4}` or `27 · ℚ₂^{*4}` as listed in `D`, and
`controls_cover` shows the class-27 masks are exactly the 25 labelled patterns of
`edge_product_three_adic.md`. The data block is printed by
`python3 -B edge_product_two_adic.py --lean`. -/

section Controls

structure Control where
  r : Fin 3 → ℤ
  c : Fin 3 → ℤ
  K : ℕ
  k : Fin 3 → Fin 3 → ℕ
  u : Fin 3 → Fin 3 → ℤ
  w : Fin 3 → Fin 3 → ℤ
  v : Fin 3 → Fin 3 → Fin 4 → ℕ
  o : Fin 3 → Fin 3 → Fin 4 → ℤ
  D : Fin 3 → Fin 3 → ℤ
  e : Fin 3 → Fin 3 → ℕ
  q : Fin 3 → Fin 3 → ℤ

/-- Positive cells, strictly increasing along rows and columns and pairwise distinct, plus the
hypotheses of `grid_realize`. -/
def Control.Valid (X : Control) : Prop :=
  (∀ i j, 0 < X.r i - X.c j) ∧
  (∀ (i : Fin 3) (j : Fin 2), X.r i - X.c j.castSucc < X.r i - X.c j.succ) ∧
  (∀ (i : Fin 2) (j : Fin 3), X.r i.castSucc - X.c j < X.r i.succ - X.c j) ∧
  (∀ i j i' j', X.r i - X.c j = X.r i' - X.c j' → i = i' ∧ j = j') ∧
  1 ≤ X.K ∧
  (∀ i j, X.r i - X.c j = 8 ^ X.k i j * X.u i j) ∧
  (∀ i j, X.w i j % 2 = 1) ∧
  (∀ i j, (X.w i j ^ 3 - X.u i j) % 2 ^ X.K = 0) ∧
  (∀ R C t, edges (approx X.k X.w) R C t = 2 ^ X.v R C t * X.o R C t) ∧
  (∀ R C t, X.o R C t % 2 = 1 ∧ X.v R C t + 4 ≤ X.K) ∧
  (∀ R C, (X.D R C = 9 ∨ X.D R C = 27) ∧ X.D R C % 2 = 1 ∧
    X.D R C ^ 3 * (edges (approx X.k X.w) R C 0 * edges (approx X.k X.w) R C 1 *
      edges (approx X.k X.w) R C 2 * edges (approx X.k X.w) R C 3) =
      2 ^ (4 * X.e R C) * (1 + 16 * X.q R C))

instance (X : Control) : Decidable X.Valid := by unfold Control.Valid; infer_instance

def controls : List Control := [
  -- empty
  { r := ![412829, 453673, 493981], c := ![204800, 193212, 182396],
    K := 12, k := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
    u := ![![208029, 219617, 230433], ![248873, 260461, 271277], ![289181, 300769, 311585]],
    w := ![![3173, 1185, 3425], ![3193, 4053, 3733], ![869, 929, 3169]],
    v := ![![![2, 2, 2, 2], ![2, 2, 2, 2], ![6, 6, 2, 2]], ![![2, 2, 8, 8], ![2, 2, 8, 8], ![6, 6, 8, 8]], ![![2, 2, 2, 2], ![2, 2, 2, 2], ![6, 6, 2, 2]]],
    o := ![![![-497, 215, 5, 717], ![63, 135, 5, 77], ![35, -5, 717, 77]], ![![-497, 15, -9, -1], ![63, 575, -9, -1], ![35, 35, -1, -1]], ![![215, 15, -581, -781], ![135, 575, -581, -141], ![-5, 35, -781, -141]]],
    D := ![![9, 9, 9], ![9, 9, 9], ![9, 9, 9]], e := ![![2, 2, 4], ![5, 5, 7], ![2, 2, 4]],
    q := ![![-17453862661, 149190989, -440205511], ![-3057016, 14854514, 55814], ![66675215939, 289737296789, -878042911]] },
  -- block row0 col0
  { r := ![27055559488, 29531459584, 32268570624], c := ![13421772800, 12677067009, 12070027457],
    K := 20, k := ![![2, 0, 0], ![4, 0, 0], ![4, 0, 0]],
    u := ![![213027917, 14378492479, 14985532031], ![3933029, 16854392575, 17461432127], ![4601269, 19591503615, 20198543167]],
    w := ![![349301, 438463, 39807], ![787069, 799999, 622527], ![862573, 210175, 32703]],
    v := ![![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]], ![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]], ![![0, 0, 8, 16], ![0, 0, 8, 16], ![6, 6, 16, 16]]],
    o := ![![![-958741, -11793105, 2798975, 5649], ![-1357397, -11970577, 2798975, 9105], ![-6229, -2773, 5649, 9105]], ![![-958741, -13590993, 3100991, -3567], ![-1357397, -13768465, 3100991, -111], ![-6229, -2773, -3567, -111]], ![![-11793105, -13590993, 4719, -9], ![-11970577, -13768465, 4719, -9], ![-2773, -2773, -9, -9]]],
    D := ![![27, 27, 9], ![27, 27, 9], ![9, 9, 9]], e := ![![2, 2, 6], ![2, 2, 6], ![6, 6, 11]],
    q := ![![219923363723386114210629164, 509415610081852544634219164, 40478766602738999], ![-177307625530401864190868704, -7913838884214658773694576, 311603146361015], ![-310155428301955083571, -318933869428039387531, 28378687370]] },
  -- block row0 col1
  { r := ![27055559488, 29531459584, 32268570624], c := ![13482373377, 12616466432, 12070027457],
    K := 20, k := ![![0, 2, 0], ![0, 4, 0], ![0, 4, 0]],
    u := ![![13573186111, 225610829, 14985532031], ![16049086207, 4129637, 17461432127], ![18786197247, 4797877, 20198543167]],
    w := ![![438463, 349301, 39807], ![799999, 328317, 622527], ![210175, 403821, 32703]],
    v := ![![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]], ![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]], ![![0, 0, 16, 8], ![6, 6, 16, 16], ![0, 0, 8, 16]]],
    o := ![![![958741, 4453073, 5649, 963967], ![-6229, -2773, 5649, 9105], ![-1357397, -4630545, 963967, 9105]], ![![958741, 6250961, -3567, 1265983], ![-6229, -2773, -3567, -111], ![-1357397, -6428433, 1265983, -111]], ![![4453073, 6250961, -9, 4719], ![-2773, -2773, -9, -9], ![-4630545, -6428433, 4719, -9]]],
    D := ![![27, 9, 27], ![27, 9, 27], ![9, 9, 9]], e := ![![2, 6, 2], ![2, 6, 2], ![6, 11, 6]],
    q := ![![28600008753484620546197036, 40478766602738999, 67866026250718620760222364], ![-33292804649282437639470304, 311603146361015, -1508461288379239775828080], ![-53864996557882469683, 28378687370, -57601960280538515851]] },
  -- block row0 col2
  { r := ![27055559488, 29531459584, 32268570624], c := ![13482373377, 12875333825, 11811160064],
    K := 20, k := ![![0, 0, 2], ![0, 0, 4], ![0, 0, 4]],
    u := ![![13573186111, 14180225663, 238193741], ![16049086207, 16656125759, 4326245], ![18786197247, 19393236799, 4994485]],
    w := ![![438463, 39807, 349301], ![799999, 622527, 918141], ![210175, 32703, 993645]],
    v := ![![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]], ![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]], ![![6, 6, 16, 16], ![0, 0, 16, 8], ![0, 0, 16, 8]]],
    o := ![![![-6229, -2773, 5649, 9105], ![958741, 13890257, 5649, 3323263], ![1357397, 14067729, 9105, 3323263]], ![![-6229, -2773, -3567, -111], ![958741, 15688145, -3567, 3625279], ![1357397, 15865617, -111, 3625279]], ![![-2773, -2773, -9, -9], ![13890257, 15688145, -9, 4719], ![14067729, 15865617, -9, 4719]]],
    D := ![![9, 27, 27], ![9, 27, 27], ![9, 9, 9]], e := ![![6, 2, 2], ![6, 2, 2], ![11, 6, 6]],
    q := ![![40478766602738999, 307552440916624822401173036, 710799069782447991993133724], ![311603146361015, -239270275314120533239381216, -10661040054639290631370864], ![28378687370, -421678936954396683571, -431897800195746204043]] },
  -- block row1 col0
  { r := ![26847105024, 29739914048, 32268570624], c := ![13421772800, 12677067009, 12070027457],
    K := 20, k := ![![4, 0, 0], ![2, 0, 0], ![4, 0, 0]],
    u := ![![3277669, 14170038015, 14777077567], ![254970957, 17062847039, 17669886591], ![4601269, 19591503615, 20198543167]],
    w := ![![918141, 799999, 622527], ![349301, 438463, 39807], ![862573, 210175, 32703]],
    v := ![![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]], ![![0, 0, 8, 16], ![0, 0, 8, 16], ![6, 6, 16, 16]], ![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]]],
    o := ![![![-13890257, -958741, -3323263, -5649], ![-14067729, -1357397, -3323263, -9105], ![-2773, -6229, -5649, -9105]], ![![-13890257, -13590993, -3473, -9], ![-14067729, -13768465, -3473, -9], ![-2773, -2773, -9, -9]], ![![-958741, -13590993, 3100991, -3567], ![-1357397, -13768465, 3100991, -111], ![-6229, -2773, -3567, -111]]],
    D := ![![27, 27, 9], ![9, 9, 9], ![27, 27, 9]], e := ![![2, 2, 6], ![6, 6, 11], ![2, 2, 6]],
    q := ![![307552440916624822401173036, 710799069782447991993133724, 40478766602738999], ![268853879982596641997, 275844517624904087669, 28378687370], ![-177307625530401864190868704, -7913838884214658773694576, 311603146361015]] },
  -- block row1 col1
  { r := ![26847105024, 29739914048, 32268570624], c := ![13482373377, 12616466432, 12070027457],
    K := 20, k := ![![0, 4, 0], ![0, 2, 0], ![0, 4, 0]],
    u := ![![13364731647, 3474277, 14777077567], ![16257540671, 267553869, 17669886591], ![18786197247, 4797877, 20198543167]],
    w := ![![799999, 459389, 622527], ![438463, 349301, 39807], ![210175, 403821, 32703]],
    v := ![![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]], ![![0, 0, 16, 8], ![6, 6, 16, 16], ![0, 0, 8, 16]], ![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]]],
    o := ![![![6550225, 958741, -5649, -1488255], ![-2773, -6229, -5649, -9105], ![-6727697, -1357397, -1488255, -9105]], ![![6550225, 6250961, -9, -3473], ![-2773, -2773, -9, -9], ![-6727697, -6428433, -3473, -9]], ![![958741, 6250961, -3567, 1265983], ![-6229, -2773, -3567, -111], ![-1357397, -6428433, 1265983, -111]]],
    D := ![![27, 9, 27], ![9, 9, 9], ![27, 9, 27]], e := ![![2, 6, 2], ![6, 11, 6], ![2, 6, 2]],
    q := ![![64949790299419335402309164, 40478766602738999, 152230585897558449504823964], ![58311987750728848589, 28378687370, 61592294597930055797], ![-33292804649282437639470304, 311603146361015, -1508461288379239775828080]] },
  -- block row1 col2
  { r := ![26847105024, 29739914048, 32268570624], c := ![13482373377, 12875333825, 11811160064],
    K := 20, k := ![![0, 0, 4], ![0, 0, 2], ![0, 0, 4]],
    u := ![![13364731647, 13971771199, 3670885], ![16257540671, 16864580223, 280136781], ![18786197247, 19393236799, 4994485]],
    w := ![![799999, 622527, 637], ![438463, 39807, 349301], ![210175, 32703, 993645]],
    v := ![![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]], ![![6, 6, 16, 16], ![0, 0, 16, 8], ![0, 0, 16, 8]], ![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]]],
    o := ![![![-2773, -6229, -5649, -9105], ![-789807, 958741, -5649, 346753], ![-612335, 1357397, -9105, 346753]], ![![-2773, -2773, -9, -9], ![-789807, 15688145, -9, 62063], ![-612335, 15865617, -9, 62063]], ![![-6229, -2773, -3567, -111], ![958741, 15688145, -3567, 3625279], ![1357397, 15865617, -111, 3625279]]],
    D := ![![9, 27, 27], ![9, 9, 9], ![9, 27, 27]], e := ![![6, 2, 2], ![11, 6, 6], ![6, 2, 2]],
    q := ![![40478766602738999, 1824674447777825073956396, 3228252200813572166609564], ![28378687370, 315337335041508066509, 247245769612623276149], ![311603146361015, -239270275314120533239381216, -10661040054639290631370864]] },
  -- block row2 col0
  { r := ![26847105024, 29584216064, 32424268608], c := ![13421772800, 12677067009, 12070027457],
    K := 20, k := ![![4, 0, 0], ![4, 0, 0], ![2, 0, 0]],
    u := ![![3277669, 14170038015, 14777077567], ![3945909, 16907149055, 17514188607], ![296913997, 19747201599, 20354241151]],
    w := ![![918141, 799999, 622527], ![993645, 210175, 32703], ![349301, 438463, 39807]],
    v := ![![![0, 0, 8, 16], ![0, 0, 8, 16], ![6, 6, 16, 16]], ![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]], ![![0, 0, 2, 6], ![0, 0, 2, 6], ![6, 6, 6, 6]]],
    o := ![![![-13890257, -15688145, 4719, -9], ![-14067729, -15865617, 4719, -9], ![-2773, -2773, -9, -9]], ![![-13890257, -958741, -3323263, -5649], ![-14067729, -1357397, -3323263, -9105], ![-2773, -6229, -5649, -9105]], ![![-15688145, -958741, -3625279, 3567], ![-15865617, -1357397, -3625279, 111], ![-2773, -6229, 3567, 111]]],
    D := ![![9, 9, 9], ![27, 27, 9], ![27, 27, 9]], e := ![![6, 6, 11], ![2, 2, 6], ![2, 2, 6]],
    q := ![![-421678936954396683571, -431897800195746204043, 28378687370], ![307552440916624822401173036, 710799069782447991993133724, 40478766602738999], ![-239270275314120533239381216, -10661040054639290631370864, 311603146361015]] },
  -- block row2 col1
  { r := ![26847105024, 29584216064, 32424268608], c := ![13482373377, 12616466432, 12070027457],
    K := 20, k := ![![0, 4, 0], ![0, 4, 0], ![0, 2, 0]],
    u := ![![13364731647, 3474277, 14777077567], ![16101842687, 4142517, 17514188607], ![18941895231, 309496909, 20354241151]],
    w := ![![799999, 459389, 622527], ![210175, 534893, 32703], ![438463, 349301, 39807]],
    v := ![![![0, 0, 16, 8], ![6, 6, 16, 16], ![0, 0, 8, 16]], ![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]], ![![0, 0, 6, 2], ![6, 6, 6, 6], ![0, 0, 2, 6]]],
    o := ![![![6550225, 8348113, -9, 4719], ![-2773, -2773, -9, -9], ![-6727697, -8525585, 4719, -9]], ![![6550225, 958741, -5649, -1488255], ![-2773, -6229, -5649, -9105], ![-6727697, -1357397, -1488255, -9105]], ![![8348113, 958741, 3567, -1790271], ![-2773, -6229, 3567, 111], ![-8525585, -1357397, -1790271, 111]]],
    D := ![![9, 9, 9], ![27, 9, 27], ![27, 9, 27]], e := ![![6, 11, 6], ![2, 6, 2], ![2, 6, 2]],
    q := ![![-105814350303891631411, 28378687370, -110991736141812894091], ![64949790299419335402309164, 40478766602738999, 152230585897558449504823964], ![-62875697383269588857584864, 311603146361015, -2829072902959074965059696]] },
  -- block row2 col2
  { r := ![26847105024, 29584216064, 32424268608], c := ![13482373377, 12875333825, 11811160064],
    K := 20, k := ![![0, 0, 4], ![0, 0, 4], ![0, 0, 2]],
    u := ![![13364731647, 13971771199, 3670885], ![16101842687, 16708882239, 4339125], ![18941895231, 19548934783, 322079821]],
    w := ![![799999, 622527, 637], ![210175, 32703, 76141], ![438463, 39807, 349301]],
    v := ![![![6, 6, 16, 16], ![0, 0, 16, 8], ![0, 0, 16, 8]], ![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]], ![![6, 6, 6, 6], ![0, 0, 6, 2], ![0, 0, 6, 2]]],
    o := ![![![-2773, -2773, -9, -9], ![-789807, 1008081, -9, 4719], ![-612335, 1185553, -9, 4719]], ![![-2773, -6229, -5649, -9105], ![-789807, 958741, -5649, 346753], ![-612335, 1357397, -9105, 346753]], ![![-2773, -6229, 3567, 111], ![1008081, 958741, 3567, 44737], ![1185553, 1357397, 111, 44737]]],
    D := ![![9, 9, 9], ![9, 27, 27], ![9, 27, 27]], e := ![![11, 6, 6], ![6, 2, 2], ![6, 2, 2]],
    q := ![![28378687370, 1540694174099886797, 1404785739606881909], ![40478766602738999, 1824674447777825073956396, 3228252200813572166609564], ![311603146361015, 189730873521043117818656, 9830803264352361695120]] },
  -- two columns through col0
  { r := ![230584300921369395200, 254565335073740521472, 278664874779855552512], c := ![115731219739171618816, 108383728068027113321, 103532156209259235223],
    K := 31, k := ![![9, 0, 0], ![5, 0, 0], ![15, 0, 0]],
    u := ![![855722138153, 122200572853342281879, 127052144712110159977], ![4236880961137967, 146181607005713408151, 151033178864481286249], ![4630853, 170281146711828439191, 175132718570596317289]],
    w := ![![26233, 18103239, 2140481337], ![2146803727, 219069383, 1418700601], ![945421853, 1762933703, 1737828153]],
    v := ![![![0, 0, 5, 15], ![0, 0, 5, 15], ![1, 1, 15, 15]], ![![0, 0, 9, 27], ![0, 0, 9, 27], ![1, 1, 27, 27]], ![![0, 0, 5, 15], ![0, 0, 5, 15], ![1, 1, 15, 15]]],
    o := ![![![4671943, -68478649881, 2146383999, 6133], ![2127050041, -67279018663, 2146383999, -22027], ![1061189049, 599815609, 6133, -22027]], ![![4671943, -30977820345401, 60506972359, 13], ![2127050041, -30977845450951, 60506972359, -3], ![1061189049, -12552775, 13, -3]], ![![-68478649881, -30977820345401, 965965173745, 47115], ![-67279018663, -30977845450951, 965965173745, 9739], ![599815609, -12552775, 47115, 9739]]],
    D := ![![27, 27, 9], ![27, 27, 9], ![27, 27, 9]], e := ![![5, 5, 8], ![9, 9, 14], ![5, 5, 8]],
    q := ![![-5180890594698077932861944514023379, 8323221246077649970894710126987464081, -3917837194644118548257373100], ![-140045280164376451390847282655023014, 14713869599088096890360002611515475605, 23670348752614567514], ![118767610851213952122435478814536235831714564, 24120038768066620317699107643211838906004584, -157412281894818789504785836]] },
  -- two columns through col1
  { r := ![230584300921369395200, 254565335073740521472, 278664874779855552512], c := ![115301257095668195177, 108813690711530536960, 103532156209259235223],
    K := 31, k := ![![0, 9, 0], ![0, 5, 0], ![0, 15, 0]],
    u := ![![115283043825701200023, 907261745705, 127052144712110159977], ![139264077978072326295, 4447987193670959, 151033178864481286249], ![163363617684187357335, 4827461, 175132718570596317289]],
    w := ![![18103239, 26233, 2140481337], ![219069383, 2146803727, 1418700601], ![1762933703, 1263730205, 1737828153]],
    v := ![![![0, 0, 15, 5], ![1, 1, 15, 15], ![0, 0, 5, 15]], ![![0, 0, 27, 9], ![1, 1, 27, 27], ![0, 0, 9, 27]], ![![0, 0, 15, 5], ![1, 1, 15, 15], ![0, 0, 5, 15]]],
    o := ![![![-4671943, 68478649881, 6133, 2146383999], ![1061189049, 599815609, 6133, -22027], ![2127050041, -67279018663, 2146383999, -22027]], ![![-4671943, 41408148423737, 13, 80878706887], ![1061189049, -12552775, 13, -3], ![2127050041, -41408173529287, 80878706887, -3]], ![![68478649881, 41408148423737, 47115, 1291912926193], ![599815609, -12552775, 47115, 9739], ![-67279018663, -41408173529287, 1291912926193, 9739]]],
    D := ![![27, 9, 27], ![27, 9, 27], ![27, 9, 27]], e := ![![5, 8, 5], ![9, 14, 9], ![5, 8, 5]],
    q := ![![-5180890594698077932861944514023379, -3917837194644118548257373100, 8323221246077649970894710126987464081], ![-250225870061012393830082271930240934, 23670348752614567514, 26289997538434718768402917438980343445], ![212326768189142524763135291973173181365543684, -157412281894818789504785836, 43120584796150056291141039956470203550626920]] },
  -- two columns through col2
  { r := ![230584300921369395200, 254565335073740521472, 278664874779855552512], c := ![115301257095668195177, 110449685236900317079, 101896161683889455104],
    K := 31, k := ![![0, 0, 9], ![0, 0, 5], ![0, 0, 15]],
    u := ![![115283043825701200023, 120134615684469078121, 958801353257], ![139264077978072326295, 144115649836840204393, 4659093426203951], ![163363617684187357335, 168215189542955235433, 5024069]],
    w := ![![18103239, 2140481337, 26233], ![219069383, 1418700601, 2146803727], ![1762933703, 1737828153, 1582038557]],
    v := ![![![1, 1, 15, 15], ![0, 0, 15, 5], ![0, 0, 15, 5]], ![![1, 1, 27, 27], ![0, 0, 27, 9], ![0, 0, 27, 9]], ![![1, 1, 15, 15], ![0, 0, 15, 5], ![0, 0, 15, 5]]],
    o := ![![![1061189049, 599815609, 6133, -22027], ![-4671943, 68478649881, 6133, 2146383999], ![-2127050041, 67279018663, -22027, 2146383999]], ![![1061189049, -12552775, 13, -3], ![-4671943, 51838476502073, 13, 101250441415], ![-2127050041, 51838501607623, -3, 101250441415]], ![![599815609, -12552775, 47115, 9739], ![68478649881, 51838476502073, 47115, 1617860678641], ![67279018663, 51838501607623, 9739, 1617860678641]]],
    D := ![![9, 27, 27], ![9, 27, 27], ![9, 27, 27]], e := ![![8, 5, 5], ![14, 9, 9], ![8, 5, 5]],
    q := ![![-3917837194644118548257373100, -5180890594698077932861944514023379, 8323221246077649970894710126987464081], ![23670348752614567514, -392158246805673748164459029802274726, 41202127034154832680485064070560990869], ![-157412281894818789504785836, 332873363052546322796882741262574003046245124, 67601897063080490977358935138931251829634152]] },
  -- two rows through row0
  { r := ![232451074652096167936, 255939467387736531095, 276931940311000266857], c := ![115292150460684697600, 109757860382023122944, 101799221740403949568],
    K := 31, k := ![![9, 5, 15], ![0, 0, 0], ![0, 0, 0]],
    u := ![![872902007337, 3744299751894319, 3713349], ![140647316927051833495, 146181607005713408151, 154140245647332581527], ![161639789850315569257, 167174079928977143913, 175132718570596317289]],
    w := ![![26233, 2146803727, 1607466525], ![18103239, 219069383, 1762933703], ![2140481337, 1418700601, 1737828153]],
    v := ![![![5, 15, 0, 0], ![9, 27, 0, 0], ![5, 15, 0, 0]], ![![5, 15, 0, 0], ![9, 27, 0, 0], ![5, 15, 0, 0]], ![![15, 15, 1, 1], ![27, 27, 1, 1], ![15, 15, 1, 1]]],
    o := ![![![2146383999, 6133, 4671943, -68478649881], ![102877831367, 13, 4671943, -52671700157497], ![1643898917873, 47115, -68478649881, -52671700157497]], ![![2146383999, -22027, 2127050041, -67279018663], ![102877831367, -3, 2127050041, -52671725263047], ![1643898917873, 9739, -67279018663, -52671725263047]], ![![6133, -22027, 1061189049, 599815609], ![13, -3, 1061189049, -12552775], ![47115, 9739, 599815609, -12552775]]],
    D := ![![27, 27, 27], ![27, 27, 27], ![9, 9, 9]], e := ![![5, 9, 5], ![5, 9, 5], ![8, 14, 8]],
    q := ![![-5180890594698077932861944514023379, -404866026575563398598431946300739494, 343667244681119779705208367847180368349684484], ![8323221246077649970894710126987464081, 42537270264892543757478017370398639765, 69793982035224966127168229928359404364461160], ![-3917837194644118548257373100, 23670348752614567514, -157412281894818789504785836]] },
  -- two rows through row1
  { r := ![232881037295599591575, 255509504744233107456, 276931940311000266857], c := ![115292150460684697600, 109757860382023122944, 101799221740403949568],
    K := 31, k := ![![0, 0, 0], ![9, 5, 15], ![0, 0, 0]],
    u := ![![117588886834914893975, 123123176913576468631, 131081815555195642007], ![1044700699177, 4447987193670959, 4368709], ![161639789850315569257, 167174079928977143913, 175132718570596317289]],
    w := ![![18103239, 219069383, 1762933703], ![26233, 2146803727, 521010717], ![2140481337, 1418700601, 1737828153]],
    v := ![![![15, 5, 0, 0], ![27, 9, 0, 0], ![15, 5, 0, 0]], ![![15, 15, 1, 1], ![27, 27, 1, 1], ![15, 15, 1, 1]], ![![5, 15, 0, 0], ![9, 27, 0, 0], ![5, 15, 0, 0]]],
    o := ![![![6133, 2146383999, -4671943, 68478649881], ![13, 33344659655, -4671943, 17070716240953], ![47115, 531368170481, 68478649881, 17070716240953]], ![![6133, -22027, 1061189049, 599815609], ![13, -3, 1061189049, -12552775], ![47115, 9739, 599815609, -12552775]], ![![2146383999, -22027, 2127050041, -67279018663], ![33344659655, -3, 2127050041, -17070741346503], ![531368170481, 9739, -67279018663, -17070741346503]]],
    D := ![![27, 27, 27], ![9, 9, 9], ![27, 27, 27]], e := ![![5, 9, 5], ![8, 14, 8], ![5, 9, 5]],
    q := ![![-5180890594698077932861944514023379, -42529495399123613308754492549779366, 36002526106937316990687606361986338015077124], ![-3917837194644118548257373100, 23670348752614567514, -157412281894818789504785836], ![8323221246077649970894710126987464081, 4468368100984699772586032314631308949, 7311613768828481461872473466515971699995752]] },
  -- two rows through row2
  { r := ![232881037295599591575, 253873510218863327337, 278567934836370046976], c := ![115292150460684697600, 109757860382023122944, 101799221740403949568],
    K := 31, k := ![![0, 0, 0], ![0, 0, 0], ![9, 5, 15]],
    u := ![![117588886834914893975, 123123176913576468631, 131081815555195642007], ![138581359758178629737, 144115649836840204393, 152074288478459377769], ![1216499391017, 5151674635447599, 5024069]],
    w := ![![18103239, 219069383, 1762933703], ![2140481337, 1418700601, 1737828153], ![26233, 2146803727, 1582038557]],
    v := ![![![15, 15, 1, 1], ![27, 27, 1, 1], ![15, 15, 1, 1]], ![![15, 5, 0, 0], ![27, 9, 0, 0], ![15, 5, 0, 0]], ![![15, 5, 0, 0], ![27, 9, 0, 0], ![15, 5, 0, 0]]],
    o := ![![![6133, -22027, 1061189049, 599815609], ![13, -3, 1061189049, -12552775], ![47115, 9739, 599815609, -12552775]], ![![6133, 2146383999, -4671943, 68478649881], ![13, 101250441415, -4671943, 51838476502073], ![47115, 1617860678641, 68478649881, 51838476502073]], ![![-22027, 2146383999, -2127050041, 67279018663], ![-3, 101250441415, -2127050041, 51838501607623], ![9739, 1617860678641, 67279018663, 51838501607623]]],
    D := ![![9, 9, 9], ![27, 27, 27], ![27, 27, 27]], e := ![![8, 14, 8], ![5, 9, 5], ![5, 9, 5]],
    q := ![![-3917837194644118548257373100, 23670348752614567514, -157412281894818789504785836], ![-5180890594698077932861944514023379, -392158246805673748164459029802274726, 332873363052546322796882741262574003046245124], ![8323221246077649970894710126987464081, 41202127034154832680485064070560990869, 67601897063080490977358935138931251829634152]] },
  -- all but one, row0 col0
  { r := ![1896130858250842133483520, 2080673185714128686153728, 2284217412983065153634304], c := ![944473296573929042739200, 893247525478029836320631, 836160349786750555521024],
    K := 40, k := ![![4, 0, 4], ![17, 0, 8], ![12, 0, 8]],
    u := ![![232338271893777610045, 1002883332772812297162889, 258781862417991107901], ![504574111, 1187425660236098849833097, 74178745503865369], ![19495842809689, 1390969887505035317313673, 86310926866311705]],
    w := ![![1097374733893, 606285164185, 1079705355845], ![641748860639, 48857775769, 1098330704841], ![549827627401, 255016205977, 809518283721]],
    v := ![![![0, 0, 4, 12], ![16, 8, 4, 4], ![0, 0, 12, 4]], ![![0, 0, 4, 12], ![16, 8, 4, 4], ![0, 0, 12, 4]], ![![0, 0, 12, 36], ![8, 8, 12, 20], ![0, 0, 36, 20]]],
    o := ![![![-16951710578103, -84115257803899239, 5256109291620795, -136090671], ![-4313813, -327477085942327, 5256109291620795, 16493585921611], ![16669000529335, 281123802663527, -136090671, 16493585921611]], ![![-16951710578103, -2251838945628519, 139658497880763, -85759023], ![-4313813, -7987723754695, 139658497880763, 11872587183691], ![16669000529335, 206981664426599, -85759023, 11872587183691]], ![![-84115257803899239, -2251838945628519, -19986135913047, 3], ![-327477085942327, -7987723754695, -19986135913047, -70510845], ![281123802663527, 206981664426599, 3, -70510845]]],
    D := ![![27, 27, 27], ![27, 27, 27], ![27, 27, 9]], e := ![![4, 8, 4], ![4, 8, 4], ![12, 12, 14]],
    q := ![![-1254736008246804312971592102020137931334157367309892312556, 150658283871405411481622949537543254397916993497699599, -12939632186757409246088312998439794601141531677908721], ![-562431137291417295319786441075316613567914909009474620, 70285930002563936538018070097764015014668303267054, -4321534030954644187680721621367558533036667663470321], ![-13971193489513019194136319453203479902638588468464, 4534819648094485615822699410888009854511423543427589, -560808016918290155683440990582388689631]] },
  -- all but one, row0 col1
  { r := ![1896130858250842133483520, 2080673185714128686153728, 2284217412983065153634304], c := ![949915923272465578884983, 887804898779493300174848, 836160349786750555521024],
    K := 40, k := ![![0, 4, 4], ![0, 17, 8], ![0, 12, 8]],
    u := ![![946214934978376554598537, 246173329949059773757, 258781862417991107901], ![1130757262441663107268745, 529739935, 74178745503865369], ![1334301489710599574749321, 20320476530521, 86310926866311705]],
    w := ![![606285164185, 1097374733893, 1079705355845], ![48857775769, 1075012075231, 1098330704841], ![255016205977, 824705534345, 809518283721]],
    v := ![![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]], ![![0, 0, 36, 12], ![0, 0, 36, 20], ![8, 8, 12, 20]]],
    o := ![![![16951710578103, 140903933866901863, -136090671, 8805401545558459], ![16669000529335, 281123802663527, -136090671, 16493585921611], ![-4313813, -549307851813431, 8805401545558459, 16493585921611]], ![![16951710578103, 3377738852471143, -85759023, 210027242058427], ![16669000529335, 206981664426599, -85759023, 11872587183691], ![-4313813, -12385770265799, 210027242058427, 11872587183691]], ![![140903933866901863, 3377738852471143, 3, -33575680873047], ![281123802663527, 206981664426599, 3, -70510845], ![-549307851813431, -12385770265799, -33575680873047, -70510845]]],
    D := ![![27, 27, 27], ![27, 27, 27], ![27, 9, 27]], e := ![![4, 4, 8], ![4, 4, 8], ![12, 14, 12]],
    q := ![![-3521157715552836773600189105261547718041173024504966536684, -12939632186757409246088312998439794601141531677908721, 423362789787628777254688999104597745445751774850684175], ![-1268721683436740639013628736715485615972845518235399228, -4321534030954644187680721621367558533036667663470321, 163899127633503161943361975167675167154504840967406], ![-58974814093741681429523820951371610833835587181808, -560808016918290155683440990582388689631, 19814854365137052924167427995634195522178132261323269]] },
  -- all but one, row0 col2
  { r := ![1896130858250842133483520, 2080673185714128686153728, 2284217412983065153634304], c := ![949915923272465578884983, 892828747581186298085376, 831136500985057557610496],
    K := 40, k := ![![0, 4, 4], ![0, 8, 17], ![0, 8, 12]],
    u := ![![946214934978376554598537, 244946804362708944189, 260008388004341937469], ![1130757262441663107268745, 70801045783337497, 554905759], ![1334301489710599574749321, 82933227145783833, 21145110251353]],
    w := ![![606285164185, 1079705355845, 1097374733893], ![48857775769, 1098330704841, 408763662047], ![255016205977, 809518283721, 71813513]],
    v := ![![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]], ![![0, 0, 36, 20], ![0, 0, 36, 12], ![8, 8, 20, 12]]],
    o := ![![![16669000529335, 281123802663527, -136090671, 16493585921611], ![16951710578103, 53577421854048615, -136090671, 3347494544755131], ![4313813, 208188664263223, 16493585921611, 3347494544755131]], ![![16669000529335, 206981664426599, -85759023, 11872587183691], ![16951710578103, 39131943271, -85759023, -1078990474565], ![4313813, -808369267513, 11872587183691, -1078990474565]], ![![281123802663527, 206981664426599, 3, -70510845], ![53577421854048615, 39131943271, 3, -13080365371991], ![208188664263223, -808369267513, -70510845, -13080365371991]]],
    D := ![![27, 27, 27], ![27, 27, 27], ![9, 27, 27]], e := ![![4, 4, 8], ![4, 4, 8], ![14, 12, 12]],
    q := ![![-12939632186757409246088312998439794601141531677908721, -508996602628051448296846751707553621127135847571535945196, 60999274347060011395050044217494609956822581384156431], ![-4321534030954644187680721621367558533036667663470321, 75511602937030192587065102198813774511190805444, 54954770310836185626784198069425267173380781294], ![-560808016918290155683440990582388689631, -101210522420154816775927737133580537506733296, -190947500269778110039523716559796015093499218771451]] },
  -- all but one, row1 col0
  { r := ![1891778526399342877605888, 2085025517565627942031360, 2284217412983065153634304], c := ![944473296573929042739200, 893247525478029836320631, 836160349786750555521024],
    K := 40, k := ![![17, 0, 8], ![4, 0, 4], ![12, 0, 8]],
    u := ![![420688031, 998531000921313041285257, 62919746435439129], ![278455132078051489085, 1191777992087598105710729, 304898722602264986941], ![19495842809689, 1390969887505035317313673, 86310926866311705]],
    w := ![![1030057524959, 48857775769, 1098330704841], ![1097374733893, 606285164185, 1079705355845], ![549827627401, 255016205977, 809518283721]],
    v := ![![![0, 0, 4, 12], ![8, 16, 4, 4], ![0, 0, 12, 4]], ![![0, 0, 12, 36], ![8, 8, 12, 20], ![0, 0, 36, 20]], ![![0, 0, 4, 12], ![16, 8, 4, 4], ![0, 0, 12, 4]]],
    o := ![![![-135011651053650279, -16951710578103, -8437133869730235, 136090671], ![-526291122074167, -4313813, -8437133869730235, -16493585921611], ![281123802663527, 16669000529335, 136090671, -16493585921611]], ![![-135011651053650279, -2251838945628519, -32412013171287, 3], ![-526291122074167, -7987723754695, -32412013171287, -70510845], ![281123802663527, 206981664426599, 3, -70510845]], ![![-16951710578103, -2251838945628519, 139658497880763, -85759023], ![-4313813, -7987723754695, 139658497880763, 11872587183691], ![16669000529335, 206981664426599, -85759023, 11872587183691]]],
    D := ![![27, 27, 27], ![27, 27, 9], ![27, 27, 27]], e := ![![4, 8, 4], ![12, 12, 14], ![4, 8, 4]],
    q := ![![-3232804056576657868278507139323010816698205108439889993196, 388658970502298276328366623678875082937053807344719119, -12939632186757409246088312998439794601141531677908721], ![-36366972281055424657226703025518857538745879665904, 11819043111200346365847524925836447391422724036739589, -560808016918290155683440990582388689631], ![-562431137291417295319786441075316613567914909009474620, 70285930002563936538018070097764015014668303267054, -4321534030954644187680721621367558533036667663470321]] },
  -- all but one, row1 col1
  { r := ![1891778526399342877605888, 2085025517565627942031360, 2284217412983065153634304], c := ![949915923272465578884983, 887804898779493300174848, 836160349786750555521024],
    K := 40, k := ![![0, 17, 8], ![0, 4, 4], ![0, 12, 8]],
    u := ![![941862603126877298720905, 445853855, 62919746435439129], ![1135109594293162363146377, 292290190133333652797, 304898722602264986941], ![1334301489710599574749321, 20320476530521, 86310926866311705]],
    w := ![![48857775769, 363809111775, 1098330704841], ![606285164185, 1097374733893, 1079705355845], ![255016205977, 824705534345, 809518283721]],
    v := ![![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]], ![![0, 0, 36, 12], ![0, 0, 36, 20], ![8, 8, 12, 20]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]]],
    o := ![![![47685139040797031, 16951710578103, 136090671, -2979226868926907], ![281123802663527, 16669000529335, 136090671, -16493585921611], ![-185171934523959, -4313813, -2979226868926907, -16493585921611]], ![![47685139040797031, 3377738852471143, 3, -10817186042455], ![281123802663527, 206981664426599, 3, -70510845], ![-185171934523959, -12385770265799, -10817186042455, -70510845]], ![![16951710578103, 3377738852471143, -85759023, 210027242058427], ![16669000529335, 206981664426599, -85759023, 11872587183691], ![-4313813, -12385770265799, 210027242058427, 11872587183691]]],
    D := ![![27, 27, 27], ![27, 9, 27], ![27, 27, 27]], e := ![![4, 4, 8], ![12, 14, 12], ![4, 4, 8]],
    q := ![![-403180782620902912360111186396597243385383517120261512684, -12939632186757409246088312998439794601141531677908721, 48286580570824249041569990680872868849700200544834831], ![-6430074226570032680905915388159675374871980973296, -560808016918290155683440990582388689631, 2151987341145119619274921949082463999802534647939589], ![-1268721683436740639013628736715485615972845518235399228, -4321534030954644187680721621367558533036667663470321, 163899127633503161943361975167675167154504840967406]] },
  -- all but one, row1 col2
  { r := ![1891778526399342877605888, 2085025517565627942031360, 2284217412983065153634304], c := ![949915923272465578884983, 892828747581186298085376, 831136500985057557610496],
    K := 40, k := ![![0, 8, 17], ![0, 4, 4], ![0, 8, 12]],
    u := ![![941862603126877298720905, 59542046714911257, 471019679], ![1135109594293162363146377, 291063664546982823229, 306125248188615816509], ![1334301489710599574749321, 82933227145783833, 21145110251353]],
    w := ![![48857775769, 1098330704841, 797072326367], ![606285164185, 1079705355845, 1097374733893], ![255016205977, 809518283721, 71813513]],
    v := ![![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]], ![![0, 0, 36, 20], ![0, 0, 36, 12], ![8, 8, 20, 12]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![16, 8, 4, 4]]],
    o := ![![![281123802663527, 16669000529335, 136090671, -16493585921611], ![104473815103799655, 16951710578103, 136090671, -6528519122864571], ![407002700395063, 4313813, -16493585921611, -6528519122864571]], ![![281123802663527, 206981664426599, 3, -70510845], ![104473815103799655, 39131943271, 3, -25506242630231], ![407002700395063, -808369267513, -70510845, -25506242630231]], ![![16669000529335, 206981664426599, -85759023, 11872587183691], ![16951710578103, 39131943271, -85759023, -1078990474565], ![4313813, -808369267513, 11872587183691, -1078990474565]]],
    D := ![![27, 27, 27], ![9, 27, 27], ![27, 27, 27]], e := ![![4, 4, 8], ![14, 12, 12], ![4, 4, 8]],
    q := ![![-12939632186757409246088312998439794601141531677908721, -1935687871733955917967007198924002230226924682526980824556, 232573207910214977714952094402888372642974799987840271], ![-560808016918290155683440990582388689631, -384837974963383920614054625491380929988566256, -727915220823427349176844758691085705321294305312251], ![-4321534030954644187680721621367558533036667663470321, 75511602937030192587065102198813774511190805444, 54954770310836185626784198069425267173380781294]] },
  -- all but one, row2 col0
  { r := ![1891778526399342877605888, 2095322753668279345086464, 2273920176880413750579200], c := ![944473296573929042739200, 893247525478029836320631, 836160349786750555521024],
    K := 40, k := ![![17, 0, 8], ![12, 0, 8], ![4, 0, 4]],
    u := ![![420688031, 998531000921313041285257, 62919746435439129], ![16747063740249, 1202075228190249508765833, 75051927797885465], ![324571992262325368125, 1380672651402383914258569, 351015582786538865981]],
    w := ![![1030057524959, 48857775769, 1098330704841], ![71813513, 255016205977, 809518283721], ![1097374733893, 606285164185, 1079705355845]],
    v := ![![![0, 0, 12, 36], ![8, 8, 12, 20], ![0, 0, 36, 20]], ![![0, 0, 4, 12], ![8, 16, 4, 4], ![0, 0, 12, 4]], ![![0, 0, 4, 12], ![8, 16, 4, 4], ![0, 0, 12, 4]]],
    o := ![![![-135011651053650279, -39131943271, -32961768985175, 3], ![-526291122074167, 808369267513, -32961768985175, -70510845], ![281123802663527, 206981664426599, 3, -70510845]], ![![-135011651053650279, -16951710578103, -8437133869730235, 136090671], ![-526291122074167, -4313813, -8437133869730235, -16493585921611], ![281123802663527, 16669000529335, 136090671, -16493585921611]], ![![-39131943271, -16951710578103, 1078990474565, 85759023], ![808369267513, -4313813, 1078990474565, -11872587183691], ![206981664426599, 16669000529335, 85759023, -11872587183691]]],
    D := ![![27, 27, 9], ![27, 27, 27], ![27, 27, 27]], e := ![![12, 12, 14], ![4, 8, 4], ![4, 8, 4]],
    q := ![![-642696210712472064621408273474250297089105136, -1216392065557173141876494546927812704623931094089211, -560808016918290155683440990582388689631], ![-3232804056576657868278507139323010816698205108439889993196, 388658970502298276328366623678875082937053807344719119, -12939632186757409246088312998439794601141531677908721], ![75511602937030192587065102198813774511190805444, 54954770310836185626784198069425267173380781294, -4321534030954644187680721621367558533036667663470321]] },
  -- all but one, row2 col1
  { r := ![1891778526399342877605888, 2095322753668279345086464, 2273920176880413750579200], c := ![949915923272465578884983, 887804898779493300174848, 836160349786750555521024],
    K := 40, k := ![![0, 17, 8], ![0, 12, 8], ![0, 4, 4]],
    u := ![![941862603126877298720905, 445853855, 62919746435439129], ![1145406830395813766201481, 17571697461081, 75051927797885465], ![1324004253607948171694217, 338407050317607531837, 351015582786538865981]],
    w := ![![48857775769, 363809111775, 1098330704841], ![255016205977, 274949720457, 809518283721], ![606285164185, 1097374733893, 1079705355845]],
    v := ![![![0, 0, 36, 12], ![0, 0, 36, 20], ![8, 8, 12, 20]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]]],
    o := ![![![47685139040797031, 1125939038785895, 3, -11366941856343], ![281123802663527, 206981664426599, 3, -70510845], ![-185171934523959, -3589677243591, -11366941856343, -70510845]], ![![47685139040797031, 16951710578103, 136090671, -2979226868926907], ![281123802663527, 16669000529335, 136090671, -16493585921611], ![-185171934523959, -4313813, -2979226868926907, -16493585921611]], ![![1125939038785895, 16951710578103, 85759023, -69289753703099], ![206981664426599, 16669000529335, 85759023, -11872587183691], ![-3589677243591, -4313813, -69289753703099, -11872587183691]]],
    D := ![![27, 9, 27], ![27, 27, 27], ![27, 27, 27]], e := ![![12, 14, 12], ![4, 4, 8], ![4, 4, 8]],
    q := ![![-2252340954372722824740703073117638029329278606576, -560808016918290155683440990582388689631, 655392448741246494433137863741559571938906142523909], ![-403180782620902912360111186396597243385383517120261512684, -12939632186757409246088312998439794601141531677908721, 48286580570824249041569990680872868849700200544834831], ![-139523884308636103305179333148454008639041565867406396, -4321534030954644187680721621367558533036667663470321, 15671205714833161285439673107895434385557816538350]] },
  -- all but one, row2 col2
  { r := ![1891778526399342877605888, 2095322753668279345086464, 2273920176880413750579200], c := ![949915923272465578884983, 892828747581186298085376, 831136500985057557610496],
    K := 40, k := ![![0, 8, 17], ![0, 8, 12], ![0, 4, 4]],
    u := ![![941862603126877298720905, 59542046714911257, 471019679], ![1145406830395813766201481, 71674228077357593, 18396331181913], ![1324004253607948171694217, 337180524731256702269, 352242108372889695549]],
    w := ![![48857775769, 1098330704841, 797072326367], ![255016205977, 809518283721, 549827627401], ![606285164185, 1079705355845, 1097374733893]],
    v := ![![![0, 0, 36, 20], ![0, 0, 36, 12], ![8, 8, 20, 12]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]], ![![0, 0, 12, 4], ![0, 0, 12, 4], ![8, 16, 4, 4]]],
    o := ![![![281123802663527, 206981664426599, 3, -70510845], ![104473815103799655, 2251838945628519, 3, -24956486816343], ![407002700395063, 7987723754695, -70510845, -24956486816343]], ![![281123802663527, 16669000529335, 136090671, -16493585921611], ![104473815103799655, 16951710578103, 136090671, -6528519122864571], ![407002700395063, 4313813, -16493585921611, -6528519122864571]], ![![206981664426599, 16669000529335, 85759023, -11872587183691], ![2251838945628519, 16951710578103, 85759023, -139658497880763], ![7987723754695, 4313813, -11872587183691, -139658497880763]]],
    D := ![![9, 27, 27], ![27, 27, 27], ![27, 27, 27]], e := ![![14, 12, 12], ![4, 4, 8], ![4, 4, 8]],
    q := ![![-560808016918290155683440990582388689631, -21668098115781200580939249754831867107686878452976, 7037704138996152172429551982599539187090869049475589], ![-12939632186757409246088312998439794601141531677908721, -1935687871733955917967007198924002230226924682526980824556, 232573207910214977714952094402888372642974799987840271], ![-4321534030954644187680721621367558533036667663470321, -562431137291417295319786441075316613567914909009474620, 70285930002563936538018070097764015014668303267054]] }
]


theorem controls_valid : ∀ X ∈ controls, X.Valid := by decide +kernel

/-- Bit `3R + C` set when rectangle `(R, C)` is listed in class 27. -/
def mask (D : Fin 3 → Fin 3 → ℤ) : ℕ :=
  ((List.finRange 3).flatMap fun R => (List.finRange 3).map fun C =>
    if D R C = 27 then 2 ^ (3 * R.val + C.val) else 0).sum

def bitsOf (f : Fin 3 → Fin 3 → Bool) : ℕ :=
  ((List.finRange 3).flatMap fun R => (List.finRange 3).map fun C =>
    if f R C then 2 ^ (3 * R.val + C.val) else 0).sum

/-- Pair number `R` contains index `i`. -/
def through (i R : Fin 3) : Bool := (pairs R).1 == i || (pairs R).2 == i

/-- The labelled 3-adic patterns: empty; rectangles through a fixed cell (a block); through a
fixed row or a fixed column (two full lines); through a fixed row or a fixed column (all but
one). -/
def threeAdicPatterns : List ℕ :=
  bitsOf (fun _ _ => false) ::
  ((List.finRange 3).flatMap fun i => (List.finRange 3).flatMap fun j =>
      [bitsOf (fun R C => through i R && through j C),
       bitsOf (fun R C => through i R || through j C)]) ++
  ((List.finRange 3).flatMap fun i =>
      [bitsOf (fun R _ => through i R), bitsOf (fun _ C => through i C)])

theorem controls_cover : threeAdicPatterns.Nodup ∧ threeAdicPatterns.length = 25 ∧
    ∀ m ∈ threeAdicPatterns, ∃ X ∈ controls, mask X.D = m := by decide +kernel

/-- **2 removes none of the 25 patterns.** For each control: a positive additive grid of nine
distinct integers, increasing along rows and columns, whose cells have 2-adic cube roots
with every rectangle edge product in `D · ℚ₂^{*4}`, `D ∈ {9, 27}`. -/
theorem two_adic_controls : ∀ X ∈ controls,
    (∀ i j, 0 < X.r i - X.c j) ∧
    (∀ i j i' j', X.r i - X.c j = X.r i' - X.c j' → i = i' ∧ j = j') ∧
    ∃ x : Fin 3 → Fin 3 → ℤ_[2], (∀ i j, x i j ^ 3 = ((X.r i - X.c j : ℤ) : ℤ_[2])) ∧
      ∀ R C, (X.D R C = 9 ∨ X.D R C = 27) ∧
        ∃ s : ℚ_[2], s ≠ 0 ∧ ((rectProd x R C : ℤ_[2]) : ℚ_[2]) = X.D R C * s ^ 4 := by
  intro X hX
  obtain ⟨hpos, -, -, hdist, hK, h1, h2, h3, h4, h5, h6⟩ := controls_valid X hX
  obtain ⟨x, hx, hcls⟩ := grid_realize X.r X.c X.K X.k X.u X.w X.v X.o X.D X.q X.e hK h1 h2 h3
    h4 h5 (fun R C => ⟨(h6 R C).2.1, by rw [Fin.prod_univ_four]; exact (h6 R C).2.2⟩)
  exact ⟨hpos, hdist, x, hx, fun R C => ⟨(h6 R C).1, hcls R C⟩⟩

end Controls

end OMA.SemiMagicCubes.TwoAdic

#print axioms OMA.SemiMagicCubes.TwoAdic.two_pow_mul_odd_inj
#print axioms OMA.SemiMagicCubes.TwoAdic.slope_cases
#print axioms OMA.SemiMagicCubes.TwoAdic.class27_slope
#print axioms OMA.SemiMagicCubes.TwoAdic.class9_slope
#print axioms OMA.SemiMagicCubes.TwoAdic.rectangle_class27
#print axioms OMA.SemiMagicCubes.TwoAdic.rectangle_class9
#print axioms OMA.SemiMagicCubes.TwoAdic.grid_realize
#print axioms OMA.SemiMagicCubes.TwoAdic.controls_valid
#print axioms OMA.SemiMagicCubes.TwoAdic.controls_cover
#print axioms OMA.SemiMagicCubes.TwoAdic.two_adic_controls
