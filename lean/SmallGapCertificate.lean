import Mathlib

/-!
# Small axial gaps: three increasing starts below 3367

The finite numerical part of the axial gap bound, stated over the interface

    ∃ x y : Fin 3 → ℕ, StrictMono x ∧ ∀ i, 0 < x i ∧ x i < y i ∧ (y i)^3 = (x i)^3 + D

(the body of `OMA.SemiMagicCubes.AxialSearch.ThreeStarts D`, repeated verbatim here so this
file is self-contained).  Build from the publication repository with `lake build +SmallGapCertificate`.

* `no_three_starts_below` : no `D < 3367` has three representations `y³ = x³ + D` with
  `0 < x < y` and pairwise distinct, increasing starts.
* `three_starts_3367` : `3367 = 15³ − 2³ = 16³ − 9³ = 34³ − 33³`, the positive control; its six
  roots are pairwise distinct, so disjointness of the pairs does not move the threshold.
* `least_three_starts` : `3367` is the least `D` with three starts, so this interface cannot
  certify any axial gap bound beyond `3367`.  Anything larger needs the completion step
  (no third column), which this file does not formalize.

The search is a kernel `decide` over all roots below the bounds of `pair_bound`; no list
produced by an external program is trusted.
-/

namespace OMA.SemiMagicCubes.SmallGapCertificate

/-- A pair `x < y` with `y³ = x³ + D`, `D < 3367`, has `x ≤ 32` and increment `y − x ≤ 14`:
`D ≥ 3x² + 3x + 1` and `D ≥ (y − x)³`. -/
theorem pair_bound {x y D : ℕ} (hD : D < 3367) (hxy : x < y) (h : y ^ 3 = x ^ 3 + D) :
    x < 33 ∧ ∃ k < 15, y = x + k := by
  obtain ⟨k, rfl⟩ : ∃ k, y = x + k := ⟨y - x, by omega⟩
  have e : (x + k) ^ 3 = x ^ 3 + k ^ 3 + 3 * x * k * (x + k) := by ring
  have h1 : (x + 1) ^ 3 ≤ (x + k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine ⟨by nlinarith, k, lt_of_pow_lt_pow_left₀ 3 (by positivity) (by omega), rfl⟩

-- The larger instance size only lets the nested `Nat.decidableBallLT` instance be synthesized.
set_option synthInstance.maxSize 65536 in
/-- The exhaustive search over starts `a < 33` and increments `h < 15`: among pairs
`(a, a + h)` with `0 < a`, `0 < h` and `(a + h)³ − a³ < 3367`, no common difference has three
distinct starts `a < c < e`.  Kernel-only evaluation (about 10 s). -/
theorem finite_search :
    ∀ a < 33, ∀ h < 15, 0 < a → 0 < h → (a + h) ^ 3 < a ^ 3 + 3367 →
      ∀ c < 33, a < c → ∀ k < 15, (a + h) ^ 3 + c ^ 3 = (c + k) ^ 3 + a ^ 3 →
        ∀ e < 33, c < e → ∀ m < 15, (a + h) ^ 3 + e ^ 3 ≠ (e + m) ^ 3 + a ^ 3 := by
  decide +kernel

theorem no_three_starts_below (D : ℕ) (hD : D < 3367) :
    ¬ ∃ x y : Fin 3 → ℕ, StrictMono x ∧ ∀ i, 0 < x i ∧ x i < y i ∧ (y i) ^ 3 = (x i) ^ 3 + D := by
  rintro ⟨x, y, hx, h⟩
  obtain ⟨p0, l0, e0⟩ := h 0
  obtain ⟨-, l1, e1⟩ := h 1
  obtain ⟨-, l2, e2⟩ := h 2
  obtain ⟨a0, k0, b0, r0⟩ := pair_bound hD l0 e0
  obtain ⟨a1, k1, b1, r1⟩ := pair_bound hD l1 e1
  obtain ⟨a2, k2, b2, r2⟩ := pair_bound hD l2 e2
  rw [r0] at e0 l0
  rw [r1] at e1
  rw [r2] at e2
  have s01 : x 0 < x 1 := hx (by decide)
  have s12 : x 1 < x 2 := hx (by decide)
  exact finite_search (x 0) a0 k0 b0 p0 (by omega) (by omega) (x 1) a1 s01 k1 b1 (by omega)
    (x 2) a2 s12 k2 b2 (by omega)

theorem three_starts_3367 :
    ∃ x y : Fin 3 → ℕ, (StrictMono x ∧ ∀ i, 0 < x i ∧ x i < y i ∧ (y i) ^ 3 = (x i) ^ 3 + 3367) ∧
      StrictMono y ∧ ∀ i j, x i ≠ y j := by
  refine ⟨![2, 9, 33], ![15, 16, 34], ⟨?_, by decide⟩, ?_, by decide⟩ <;>
    exact Fin.strictMono_iff_lt_succ.2 (by decide)

theorem least_three_starts :
    IsLeast {D : ℕ | ∃ x y : Fin 3 → ℕ, StrictMono x ∧
      ∀ i, 0 < x i ∧ x i < y i ∧ (y i) ^ 3 = (x i) ^ 3 + D} 3367 := by
  refine ⟨three_starts_3367.elim fun x h => h.elim fun y h => ⟨x, y, h.1⟩, fun D hD => ?_⟩
  by_contra hlt
  exact no_three_starts_below D (by omega) hD

#print axioms pair_bound
#print axioms finite_search
#print axioms no_three_starts_below
#print axioms three_starts_3367
#print axioms least_three_starts

end OMA.SemiMagicCubes.SmallGapCertificate

/-! ## Status (2026-11-30)

Original check (Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53):
exit 0, about 16 s wall, kernel `decide` 9.3 s, peak RSS about 1.1 GiB above a bare
`import Mathlib` file.  No `sorry`, `native_decide` or new axioms; the reports above list only
`propext`, `Classical.choice` and `Quot.sound` (`finite_search`: `propext` only).

Scope.  Proved: for every natural `D < 3367` the bare `ThreeStarts D` body fails (`D = 0`
included; the pairs need not be disjoint).  `3367` itself has three starts with six pairwise
distinct roots, and `least_three_starts` makes `3367` exact for this interface.  Hence a grid
argument through `ThreeStarts` alone gives every axial gap `≥ 3367`; the README's `10^13` claim
additionally needs the third-column completion for the 19,553 gaps with three pairs, which is
not formalized here and is not assumed.
-/
