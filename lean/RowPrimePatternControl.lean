import Mathlib

/-! # Simultaneous local control of the four row residue patterns

The four residue patterns of `ThirdRowExclusivePatterns.third_row_patterns` do not
conflict between rows and columns of a `3 × 3` grid merely because the grid has nine
entries. For `w = 7 · 13 · 19 · 31` and any integral shifts `d i j`, at each of the four
primes there are nine `p`-adic cube roots `y i j` of `1 + w³ d i j` whose reductions
are `ζ^(α i + α j)`, with `ζ` a nontrivial cube root of unity mod `p` and

* `p = 7`:  `α = (0,0,1)`, so every row and every column has only `u₀ = u₁`;
* `p = 13`: `α = (0,1,1)`, only `u₁ = u₂`;
* `p = 19`: `α = (0,1,0)`, only `u₀ = u₂`;
* `p = 31`: `α = (0,1,2)`, all three residues distinct.

The equality relation of the residues in every row and every column is exactly that
of `α` (`four_prime_control`). The grid values `y i j / w` have cubes `w⁻³ + d i j`
(`translate_cubes`), so semi-magic shifts give a local semi-magic grid of cubes
(`translate_sums`). This is local control only: no rational witness is constructed and
nothing is claimed about which actual rows realize these patterns. -/

namespace OMA.SemiMagicCubes.RowPrimePatternControl

/-- Equality pattern of three residues, in the index order of `Row.Pattern`:
only `u₀ = u₁`, only `u₁ = u₂`, only `u₀ = u₂`, or all distinct. -/
def EqPattern {β : Type*} (u : Fin 3 → β) : Fin 4 → Prop :=
  ![u 0 = u 1 ∧ u 1 ≠ u 2, u 1 = u 2 ∧ u 0 ≠ u 1, u 0 = u 2 ∧ u 0 ≠ u 1,
    u 0 ≠ u 1 ∧ u 1 ≠ u 2 ∧ u 0 ≠ u 2]

/-- Local control at one prime: nine `p`-adic cube roots of `1 + W³ d i j` reducing to
`ζ^(α i + α j)`, whose residue equality relation along every row and every column is
that of `α`, so every row and every column has pattern `k`. -/
def Control (p : ℕ) [Fact p.Prime] (W ζ : ℤ) (α : Fin 3 → ℕ) (k : Fin 4)
    (d : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∃ y : Fin 3 → Fin 3 → ℤ_[p],
    (∀ i j, y i j ^ 3 = ((1 + W ^ 3 * d i j : ℤ) : ℤ_[p])) ∧
    (∀ i j, PadicInt.toZMod (y i j) = (ζ : ZMod p) ^ (α i + α j)) ∧
    (∀ i j j', PadicInt.toZMod (y i j) = PadicInt.toZMod (y i j') ↔ α j = α j') ∧
    (∀ j i i', PadicInt.toZMod (y i j) = PadicInt.toZMod (y i' j) ↔ α i = α i') ∧
    (∀ i, EqPattern (fun j => PadicInt.toZMod (y i j)) k) ∧
    (∀ j, EqPattern (fun i => PadicInt.toZMod (y i j)) k)

theorem pattern_congr {β γ : Type*} {u : Fin 3 → β} {v : Fin 3 → γ}
    (h : ∀ j j', u j = u j' ↔ v j = v j') (k : Fin 4) : EqPattern u k ↔ EqPattern v k := by
  fin_cases k <;> simp [EqPattern, h]

/-- Hensel for `X³ - u`, keeping the root near the approximation. -/
theorem hensel_cube_near {p : ℕ} [Fact p.Prime] {u a : ℤ_[p]}
    (h : ‖a ^ 3 - u‖ < ‖3 * a ^ 2‖ ^ 2) : ∃ ρ : ℤ_[p], ρ ^ 3 = u ∧ ‖ρ - a‖ < ‖3 * a ^ 2‖ := by
  set F : Polynomial ℤ_[p] := Polynomial.X ^ 3 - Polynomial.C u with hF
  have hev : ∀ z : ℤ_[p], Polynomial.aeval z F = z ^ 3 - u := by intro z; simp [F]
  have hder : ∀ z : ℤ_[p], Polynomial.aeval z (Polynomial.derivative F) = 3 * z ^ 2 := by
    intro z; simp [F]; left; norm_num
  have hnorm : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
    rw [hev, hder]; exact h
  obtain ⟨ρ, hρ, hclose, -⟩ := hensels_lemma hnorm
  rw [hder] at hclose
  exact ⟨ρ, by rw [hev, sub_eq_zero] at hρ; exact hρ, hclose⟩

/-- An integer `A` with `3A² ≢ 0` and `A³ ≡ u` mod `p` lifts to a `p`-adic cube root of `u`
with reduction `A`. -/
theorem root_near {p : ℕ} [Fact p.Prime] {u A : ℤ} (h3 : ((3 * A ^ 2 : ℤ) : ZMod p) ≠ 0)
    (hd : ((A ^ 3 - u : ℤ) : ZMod p) = 0) :
    ∃ ρ : ℤ_[p], ρ ^ 3 = u ∧ PadicInt.toZMod ρ = A := by
  have h1 : ‖((3 * A ^ 2 : ℤ) : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h =>
      h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)))
  have h2 : ‖((A ^ 3 - u : ℤ) : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_int_lt_one_iff_dvd _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd)
  push_cast at h1 h2
  obtain ⟨ρ, hρ, hclose⟩ :=
    hensel_cube_near (u := (u : ℤ_[p])) (a := (A : ℤ_[p])) (by rw [h1, one_pow]; exact h2)
  rw [h1] at hclose
  obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hclose
  refine ⟨ρ, hρ, ?_⟩
  have e := congrArg PadicInt.toZMod ht
  rw [map_sub, map_intCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    sub_eq_zero] at e
  exact e

/-- The control at one prime, from finitely many residue facts mod `p`. -/
theorem control {p : ℕ} [Fact p.Prime] {W ζ : ℤ} {α : Fin 3 → ℕ} {k : Fin 4}
    (hW : (W : ZMod p) = 0)
    (hA : ∀ i j, (3 : ZMod p) * ((ζ : ZMod p) ^ (α i + α j)) ^ 2 ≠ 0 ∧
      ((ζ : ZMod p) ^ (α i + α j)) ^ 3 = 1)
    (sharp : ∀ i j j', (ζ : ZMod p) ^ (α i + α j) = (ζ : ZMod p) ^ (α i + α j') ↔ α j = α j')
    (pat : EqPattern α k) (d : Fin 3 → Fin 3 → ℤ) : Control p W ζ α k d := by
  have root (i j : Fin 3) : ∃ ρ : ℤ_[p], ρ ^ 3 = ((1 + W ^ 3 * d i j : ℤ) : ℤ_[p]) ∧
      PadicInt.toZMod ρ = (ζ : ZMod p) ^ (α i + α j) := by
    obtain ⟨ρ, h1, h2⟩ := root_near (p := p) (u := 1 + W ^ 3 * d i j) (A := ζ ^ (α i + α j))
      (by push_cast; exact (hA i j).1) (by push_cast; rw [(hA i j).2, hW]; ring)
    exact ⟨ρ, h1, by rw [h2, Int.cast_pow]⟩
  choose y hy hr using root
  have row (i j j' : Fin 3) :
      PadicInt.toZMod (y i j) = PadicInt.toZMod (y i j') ↔ α j = α j' := by
    rw [hr, hr]; exact sharp i j j'
  have col (j i i' : Fin 3) :
      PadicInt.toZMod (y i j) = PadicInt.toZMod (y i' j) ↔ α i = α i' := by
    rw [hr, hr, add_comm (α i), add_comm (α i')]; exact sharp j i i'
  exact ⟨y, hy, hr, row, col, fun i => (pattern_congr (row i) k).mpr pat,
    fun j => (pattern_congr (col j) k).mpr pat⟩

/-- The integral grid values `y i j / W` cube to the integral translate `W⁻³ + d i j`. -/
theorem translate_cubes {p : ℕ} [Fact p.Prime] {W : ℤ} (hW0 : W ≠ 0)
    {d : Fin 3 → Fin 3 → ℤ} {y : Fin 3 → Fin 3 → ℤ_[p]}
    (hy : ∀ i j, y i j ^ 3 = ((1 + W ^ 3 * d i j : ℤ) : ℤ_[p])) (i j : Fin 3) :
    ((y i j : ℚ_[p]) / W) ^ 3 = ((W : ℚ_[p])⁻¹) ^ 3 + d i j := by
  have hv : (y i j : ℚ_[p]) ^ 3 = 1 + (W : ℚ_[p]) ^ 3 * d i j := by
    have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hy i j)
    simpa using h
  have hn : (W : ℚ_[p]) ≠ 0 := by exact_mod_cast hW0
  rw [div_pow, hv]
  field_simp

/-- Semi-magic integral shifts give a local semi-magic grid of cubes. -/
theorem translate_sums {p : ℕ} [Fact p.Prime] {W s : ℤ} (hW0 : W ≠ 0)
    {d : Fin 3 → Fin 3 → ℤ} {y : Fin 3 → Fin 3 → ℤ_[p]}
    (hy : ∀ i j, y i j ^ 3 = ((1 + W ^ 3 * d i j : ℤ) : ℤ_[p]))
    (hrow : ∀ i, ∑ j, d i j = s) (hcol : ∀ j, ∑ i, d i j = s) :
    (∀ i, ∑ j, ((y i j : ℚ_[p]) / W) ^ 3 = 3 * ((W : ℚ_[p])⁻¹) ^ 3 + s) ∧
      (∀ j, ∑ i, ((y i j : ℚ_[p]) / W) ^ 3 = 3 * ((W : ℚ_[p])⁻¹) ^ 3 + s) := by
  constructor
  · intro i
    simp only [translate_cubes hW0 hy, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← hrow i]
    push_cast
    ring
  · intro j
    simp only [translate_cubes hW0 hy, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← hcol j]
    push_cast
    ring

/-- `w = 7 · 13 · 19 · 31`. -/
def w : ℤ := 7 * 13 * 19 * 31

instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩
instance prime_thirtyone : Fact (Nat.Prime 31) := ⟨by norm_num⟩

theorem control_seven (d : Fin 3 → Fin 3 → ℤ) : Control 7 w 2 ![0, 0, 1] 0 d :=
  control (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [EqPattern]) d

theorem control_thirteen (d : Fin 3 → Fin 3 → ℤ) : Control 13 w 3 ![0, 1, 1] 1 d :=
  control (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [EqPattern]) d

theorem control_nineteen (d : Fin 3 → Fin 3 → ℤ) : Control 19 w 7 ![0, 1, 0] 2 d :=
  control (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [EqPattern]) d

theorem control_thirtyone (d : Fin 3 → Fin 3 → ℤ) : Control 31 w 5 ![0, 1, 2] 3 d :=
  control (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [EqPattern]) d

/-- For any integral shifts, all four row patterns hold at once, each at its own prime of
`w`, in every row and every column of the grid. -/
theorem four_prime_control (d : Fin 3 → Fin 3 → ℤ) :
    Control 7 w 2 ![0, 0, 1] 0 d ∧ Control 13 w 3 ![0, 1, 1] 1 d ∧
      Control 19 w 7 ![0, 1, 0] 2 d ∧ Control 31 w 5 ![0, 1, 2] 3 d :=
  ⟨control_seven d, control_thirteen d, control_nineteen d, control_thirtyone d⟩

end OMA.SemiMagicCubes.RowPrimePatternControl

#print axioms OMA.SemiMagicCubes.RowPrimePatternControl.four_prime_control
#print axioms OMA.SemiMagicCubes.RowPrimePatternControl.translate_sums
