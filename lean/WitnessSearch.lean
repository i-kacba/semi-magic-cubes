import FormalConjectures.Wikipedia.MagicSquares

/-!
# Witness search: the rectangle-product family

Statements behind `witness_search_rectangle_product.py`; the search and its scope are described
in `witness_search.md`.  Build from the publication repository with `lake build +WitnessSearch`.

Contents.

1. `rectangle_completion`: a `3 × 3` array of roots whose upper-left block is a cube rectangle
   `x1³ + y1³ = x2³ + y2³` is an additive cube grid iff the new row lies on `Y³ − X³ = D`,
   the new column on `Y³ − X³ = H` and the ninth root satisfies `Z³ = u³ + s³ − x1³`.
2. `weierstrass_of_pair`, `pair_of_weierstrass`: the maps between `Y³ − X³ = D` and
   `B² = A³ − 432 D²` used by the script.
3. `ninth_of_*`, `trivial_not_injective`: the four points removed before sieving repeat a
   cell, and their ninth value is always a cube (this is what the positive control checks).
4. `not_rat_cube_of_zmod`, `sieve_step_sound`, `sieve_exhaustive`: the modular test never
   discards a rational cube.  `sieve_exhaustive` is the conditional exhaustiveness statement
   for a finite list of points: its hypotheses `hU`, `hS` (computed residues are the
   reductions of the listed rationals) and `hfail` (the computation) are exactly what the
   script supplies.  Two inputs stay open and are *not* formalized here:
   * reduction modulo a good prime is a group homomorphism `E(ℚ) → E(𝔽_p)`, so the residues
     computed by the modular group law satisfy `hU`, `hS`;
   * the PARI bases (ellrank, ellsaturation at primes ≤ 50) generate the full Mordell–Weil
     groups, so the listed points are all points of canonical height `≤ T`.
   The sieve over the 4017 rectangles with roots ≤ 4000 and 2519 seed rectangles is
   therefore a bounded observation pending formalization, not a theorem of this file.
5. Certificates for `1³ + 12³ = 9³ + 10³`: four positive eight-cube grids of the family with
   kernel-checked proofs that no rational ninth root exists; `dependent_marked_pair`, an exact
   dependent marked pair (data for hypothesis (R)).
6. `official_of_rat_grid`: a grid of nine distinct positive rational cubes with the rectangle
   identities proves the upstream statement (the bridge for any witness the search finds).
7. The conic family `F*` of the curve pilot: `fS_eight_cube`, `fS_ninth`, `fS_degenerate`,
   the bounded exclusions `fS_no_cube_box` (height ≤ 20, all signs) and
   `fS_no_cube_interval` (positive interval, denominator ≤ 200) with completeness by kernel
   reflection, the saved positive case `fS_case_19_20`, and the exact open goal
   `FStarOpenGoal`.  The pilot's run counts are observations, not theorems of this file.
-/

namespace OMA.WitnessSearch

open Function

/- ## 1. The rectangle-product family -/

section Completion

variable {R : Type*} [CommRing R]

/-- An array of roots whose cubes are additive: `r a b³ + r 0 0³ = r a 0³ + r 0 b³`. -/
def CubeAdditive (r : Fin 3 → Fin 3 → R) : Prop :=
  ∀ a b, r a b ^ 3 + r 0 0 ^ 3 = r a 0 ^ 3 + r 0 b ^ 3

/-- The rectangle `x1 x2 / y2 y1` with new row `u u2`, new column `s s2` and ninth root `Z`. -/
def rectGrid (x1 x2 y2 y1 u u2 s s2 Z : R) : Fin 3 → Fin 3 → R :=
  ![![x1, x2, s], ![y2, y1, s2], ![u, u2, Z]]

/-- Completing a cube rectangle: new row on `E_D`, new column on `E_H`, ninth `Z³ = N`. -/
theorem rectangle_completion {x1 x2 y2 y1 u u2 s s2 Z : R}
    (h : x1 ^ 3 + y1 ^ 3 = x2 ^ 3 + y2 ^ 3) :
    CubeAdditive (rectGrid x1 x2 y2 y1 u u2 s s2 Z) ↔
      (u2 ^ 3 - u ^ 3 = x2 ^ 3 - x1 ^ 3 ∧ s2 ^ 3 - s ^ 3 = y2 ^ 3 - x1 ^ 3 ∧
        Z ^ 3 = u ^ 3 + s ^ 3 - x1 ^ 3) := by
  constructor
  · intro hA
    have h21 := hA 2 1
    have h12 := hA 1 2
    have h22 := hA 2 2
    simp [rectGrid] at h21 h12 h22
    exact ⟨by linear_combination h21, by linear_combination h12, by linear_combination h22⟩
  · rintro ⟨h1, h2, h3⟩ a b
    fin_cases a <;> fin_cases b <;> simp [rectGrid] <;>
      first
        | ring1
        | linear_combination h
        | linear_combination h1
        | linear_combination h2
        | linear_combination h3

omit [CommRing R] in
/-- Every array is the rectangle completion of its upper-left block (cell bookkeeping). -/
theorem eq_rectGrid (r : Fin 3 → Fin 3 → R) :
    r = rectGrid (r 0 0) (r 0 1) (r 1 0) (r 1 1) (r 2 0) (r 2 1) (r 0 2) (r 1 2) (r 2 2) := by
  funext a b
  fin_cases a <;> fin_cases b <;> rfl

/- ## 3. The trivial points -/

/-- New row equal to row 0: the ninth value is the cube `s³`. -/
theorem ninth_of_row0 {u s x1 : R} (hu : u = x1) : u ^ 3 + s ^ 3 - x1 ^ 3 = s ^ 3 := by
  subst hu; ring

/-- New row equal to row 1: the ninth value is the cube `s2³`. -/
theorem ninth_of_row1 {u s s2 x1 y2 : R} (hu : u = y2) (hs : s2 ^ 3 - s ^ 3 = y2 ^ 3 - x1 ^ 3) :
    u ^ 3 + s ^ 3 - x1 ^ 3 = s2 ^ 3 := by
  subst hu; linear_combination (-1 : R) * hs

/-- New column equal to column 0: the ninth value is the cube `u³`. -/
theorem ninth_of_col0 {u s x1 : R} (hs : s = x1) : u ^ 3 + s ^ 3 - x1 ^ 3 = u ^ 3 := by
  subst hs; ring

/-- New column equal to column 1: the ninth value is the cube `u2³`. -/
theorem ninth_of_col1 {u u2 s x1 x2 : R} (hs : s = x2) (hu : u2 ^ 3 - u ^ 3 = x2 ^ 3 - x1 ^ 3) :
    u ^ 3 + s ^ 3 - x1 ^ 3 = u2 ^ 3 := by
  subst hs; linear_combination (-1 : R) * hu

/-- The four trivial points repeat a cell, so they never give nine distinct cubes. -/
theorem trivial_not_injective {x1 x2 y2 y1 u u2 s s2 Z : R}
    (h : u = x1 ∨ u = y2 ∨ s = x1 ∨ s = x2) :
    ¬ Injective2 fun i j => rectGrid x1 x2 y2 y1 u u2 s s2 Z i j ^ 3 := by
  intro hinj
  rcases h with h | h | h | h
  · have := @hinj 2 0 0 0 (by simp [rectGrid, h]); simp at this
  · have := @hinj 2 1 0 0 (by simp [rectGrid, h]); simp at this
  · have := @hinj 0 0 2 0 (by simp [rectGrid, h]); simp at this
  · have := @hinj 0 0 2 1 (by simp [rectGrid, h]); simp at this

end Completion

/- ## 2. The Weierstrass model `B² = A³ − 432 D²` -/

section Weierstrass

variable {K : Type*} [Field K]

/-- `(x, y) ↦ (12 D/(y−x), −36 D (x+y)/(y−x))` with `D = y³ − x³` lands on the model. -/
theorem weierstrass_of_pair {x y : K} (hxy : y - x ≠ 0) :
    (-36 * (y ^ 3 - x ^ 3) * (x + y) / (y - x)) ^ 2 =
      (12 * (y ^ 3 - x ^ 3) / (y - x)) ^ 3 - 432 * (y ^ 3 - x ^ 3) ^ 2 := by
  field_simp
  ring

/-- The inverse map used by the sieve: `u = (−B − 36D)/(6A)`, `u2 = (36D − B)/(6A)`. -/
theorem pair_of_weierstrass {A B D : K} (h6 : (6 : K) ≠ 0) (hA : A ≠ 0)
    (hB : B ^ 2 = A ^ 3 - 432 * D ^ 2) :
    ((36 * D - B) / (6 * A)) ^ 3 - ((-B - 36 * D) / (6 * A)) ^ 3 = D := by
  field_simp
  linear_combination (216 * D) * hB

end Weierstrass

/- ## 4. Soundness of the modular test -/

section Sieve

/-- An integer that is a rational cube is an integer cube. -/
theorem int_cube_of_rat_cube {M : ℤ} {r : ℚ} (h : (M : ℚ) = r ^ 3) : ∃ k : ℤ, M = k ^ 3 := by
  have hden : r.den ^ 3 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h1 | h1
    · exact h1
    · omega
  refine ⟨r.num, ?_⟩
  have hr : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one h1
  have hM : (M : ℚ) = (r.num : ℚ) ^ 3 := by rw [hr]; exact h
  exact_mod_cast hM

/-- A non-cube residue modulo any `p` certifies that an integer is not a rational cube. -/
theorem not_rat_cube_of_zmod {p : ℕ} {M : ℤ} (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3 := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := int_cube_of_rat_cube hr
  exact hnc k (by push_cast; ring)

/-- Clearing a cube denominator does not change whether a rational is a cube. -/
theorem not_cube_of_scaled {N c : ℚ} {M : ℤ} (hM : N * c ^ 3 = M)
    (hnot : ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3) : ¬ ∃ t : ℚ, N = t ^ 3 := by
  rintro ⟨t, rfl⟩
  exact hnot ⟨t * c, by rw [← hM]; ring⟩

lemma cast_ne_zero_of_dvd {p a b : ℕ} (hab : a ∣ b) (hb : (b : ZMod p) ≠ 0) :
    (a : ZMod p) ≠ 0 := by
  rintro ha
  obtain ⟨c, rfl⟩ := hab
  apply hb
  push_cast
  rw [ha, zero_mul]

/-- One step of the sieve: if `u³ + s³ − x1³ = Z³` over `ℚ` and `p` divides neither
denominator, the reductions satisfy the same cube relation in `ZMod p`. -/
theorem sieve_step_sound {p : ℕ} [Fact p.Prime] {x1 : ℤ} {u s Z : ℚ}
    (hu : (u.den : ZMod p) ≠ 0) (hs : (s.den : ZMod p) ≠ 0)
    (hZ : u ^ 3 + s ^ 3 - x1 ^ 3 = Z ^ 3) :
    (u : ZMod p) ^ 3 + (s : ZMod p) ^ 3 - (x1 : ZMod p) ^ 3 = (Z : ZMod p) ^ 3 := by
  have hu3 : ((u ^ 3).den : ZMod p) ≠ 0 := by
    rw [Rat.den_pow]; push_cast; exact pow_ne_zero _ hu
  have hs3 : ((s ^ 3).den : ZMod p) ≠ 0 := by
    rw [Rat.den_pow]; push_cast; exact pow_ne_zero _ hs
  have hus : ((u ^ 3 + s ^ 3).den : ZMod p) ≠ 0 :=
    cast_ne_zero_of_dvd (Rat.add_den_dvd _ _) (by push_cast; exact mul_ne_zero hu3 hs3)
  have hx : ((((x1 : ℚ) ^ 3)).den : ZMod p) ≠ 0 := by
    rw [Rat.den_pow, Rat.den_intCast]; simp
  have key : ((u ^ 3 + s ^ 3 - x1 ^ 3 : ℚ) : ZMod p) = ((Z ^ 3 : ℚ) : ZMod p) := by rw [hZ]
  rw [Rat.cast_sub_of_ne_zero hus hx, Rat.cast_add_of_ne_zero hu3 hs3] at key
  simpa [Rat.cast_pow] using key

/-- A residue `a` of a rational `q` modulo `p`: `p ∤ den q` and `num q ≡ a · den q`. -/
def IsResidue (p : ℕ) (q : ℚ) (a : ℕ) : Prop :=
  (q.den : ZMod p) ≠ 0 ∧ (q.num : ZMod p) = (a : ZMod p) * (q.den : ZMod p)

theorem cast_eq_of_isResidue {p : ℕ} [Fact p.Prime] {q : ℚ} {a : ℕ} (h : IsResidue p q a) :
    (q : ZMod p) = a := by
  rw [Rat.cast_def, h.2, mul_div_assoc, div_self h.1, mul_one]

/-- Conditional exhaustiveness of the sieve over finite point lists.  `resU i p = some a`
means the script computed the residue `a` of the new-row root `u i` at the prime `p`
(`none` = reduction at infinity, a wildcard).  `hU`, `hS` say the residues are correct;
`hfail` is the computation.  Then no listed pair has a rational ninth root. -/
theorem sieve_exhaustive {ι κ : Type*} (primes : List ℕ) (hprime : ∀ p ∈ primes, p.Prime)
    (x1 : ℤ) (u : ι → ℚ) (s : κ → ℚ) (resU : ι → ℕ → Option ℕ) (resS : κ → ℕ → Option ℕ)
    (hU : ∀ i p, p ∈ primes → ∀ a, resU i p = some a → IsResidue p (u i) a)
    (hS : ∀ j p, p ∈ primes → ∀ b, resS j p = some b → IsResidue p (s j) b)
    (hfail : ∀ i j, ∃ p ∈ primes, ∃ a b, resU i p = some a ∧ resS j p = some b ∧
      ∀ z : ZMod p, (a : ZMod p) ^ 3 + (b : ZMod p) ^ 3 - (x1 : ZMod p) ^ 3 ≠ z ^ 3) :
    ∀ i j, ¬ ∃ Z : ℚ, u i ^ 3 + s j ^ 3 - x1 ^ 3 = Z ^ 3 := by
  rintro i j ⟨Z, hZ⟩
  obtain ⟨p, hp, a, b, ha, hb, hnc⟩ := hfail i j
  have : Fact p.Prime := ⟨hprime p hp⟩
  have hua := hU i p hp a ha
  have hsb := hS j p hp b hb
  have key := sieve_step_sound (x1 := x1) hua.1 hsb.1 hZ
  rw [cast_eq_of_isResidue hua, cast_eq_of_isResidue hsb] at key
  exact hnc _ key

end Sieve

/- ## 5. Certificates for the rectangle `1³ + 12³ = 9³ + 10³`

Each grid has the rectangle `1 9 / 10 12`, a new row on `Y³ − X³ = 728` and a new column on
`Y³ − X³ = 999`, all eight roots positive and distinct.  The ninth value `N` times `c³` is an
integer `M` that is not a cube modulo a small prime, so no rational ninth root exists. -/

section Certificates

theorem rect1729 : (1 : ℚ) ^ 3 + 12 ^ 3 = 9 ^ 3 + 10 ^ 3 := by norm_num

/-- Certificate shape: eight-cube grid, positive roots, and no rational completion. -/
def NoCompletion (u u2 s s2 : ℚ) : Prop :=
  u2 ^ 3 - u ^ 3 = 9 ^ 3 - 1 ^ 3 ∧ s2 ^ 3 - s ^ 3 = 10 ^ 3 - 1 ^ 3 ∧
    0 < u ∧ 0 < u2 ∧ 0 < s ∧ 0 < s2 ∧
    ¬ ∃ Z : ℚ, CubeAdditive (rectGrid (1 : ℚ) 9 10 12 u u2 s s2 Z)

theorem noCompletion_of {u u2 s s2 c : ℚ} {M : ℤ} {p : ℕ}
    (hrow : u2 ^ 3 - u ^ 3 = 9 ^ 3 - 1 ^ 3) (hcol : s2 ^ 3 - s ^ 3 = 10 ^ 3 - 1 ^ 3)
    (hpos : 0 < u ∧ 0 < u2 ∧ 0 < s ∧ 0 < s2)
    (hM : (u ^ 3 + s ^ 3 - 1 ^ 3) * c ^ 3 = M) (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    NoCompletion u u2 s s2 := by
  refine ⟨hrow, hcol, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2, ?_⟩
  rintro ⟨Z, hZ⟩
  have h := ((rectangle_completion rect1729).mp hZ).2.2
  exact not_cube_of_scaled hM (not_rat_cube_of_zmod hnc) ⟨Z, h.symm⟩

theorem cert_1 : NoCompletion (316/57) (550/57) (183/14) (207/14) :=
  noCompletion_of (c := 798) (M := 1221030260423) (p := 73)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem cert_2 : NoCompletion (316/57) (550/57) (99/310) (3099/310) :=
  noCompletion_of (c := 17670) (M := 934702598255707) (p := 73)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem cert_3 : NoCompletion (930/37) (944/37) (183/14) (207/14) :=
  noCompletion_of (c := 518) (M := 2517442868179) (p := 31)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem cert_4 : NoCompletion (930/37) (944/37) (99/310) (3099/310) :=
  noCompletion_of (c := 11470) (M := 23961139532032247) (p := 61)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

/-- Positive control: the trivial new row `u = y2 = 10` completes every column point, but the
grid repeats a cell. -/
theorem control_trivial_row :
    CubeAdditive (rectGrid (1 : ℚ) 9 10 12 10 12 (183/14) (207/14) (207/14)) ∧
      ¬ Injective2 fun i j => rectGrid (1 : ℚ) 9 10 12 10 12 (183/14) (207/14) (207/14) i j ^ 3 :=
  ⟨(rectangle_completion rect1729).mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    trivial_not_injective (Or.inr (Or.inl rfl))⟩

/- Data for hypothesis (R) of `axial_marked_rank.md`: among the 4017 primitive rectangles with
roots ≤ 4000, six have one dependent marked pair and none has two
(`witness_search_rectangle_dependence.log`; the independence of the other pairs is a numerical
height-matrix observation, not formalized).  One dependent pair, exactly: on the column-pair
curve of `5 248 / 252 315` the row-0 point is twice the row-1 point. -/

/-- The tangent construction (doubling) on `B² = A³ + k`. -/
def tangentDouble (A B : ℚ) : ℚ × ℚ :=
  (((3 * A ^ 2) / (2 * B)) ^ 2 - 2 * A,
    (3 * A ^ 2) / (2 * B) * (A - (((3 * A ^ 2) / (2 * B)) ^ 2 - 2 * A)) - B)

theorem dependent_marked_pair :
    (5 : ℚ) ^ 3 + 315 ^ 3 = 248 ^ 3 + 252 ^ 3 ∧
      -- `M0 = (5, 248)` and `M1 = (252, 315)` on `Y³ − X³ = 15252867`, in Weierstrass form
      (12 * 15252867 / (248 - 5) : ℚ) = 753228 ∧
      (-36 * 15252867 * (5 + 248) / (248 - 5) : ℚ) = -571700052 ∧
      (12 * 15252867 / (315 - 252) : ℚ) = 2905308 ∧
      (-36 * 15252867 * (252 + 315) / (315 - 252) : ℚ) = -4941928908 ∧
      (-571700052 : ℚ) ^ 2 = 753228 ^ 3 - 432 * 15252867 ^ 2 ∧
      (-4941928908 : ℚ) ^ 2 = 2905308 ^ 3 - 432 * 15252867 ^ 2 ∧
      tangentDouble 2905308 (-4941928908) = (753228, -571700052) := by
  norm_num [tangentDouble]

end Certificates

/- ## 6. From a rational grid to the upstream statement -/

section Bridge

/-- The semi-magic square read off an additive grid (base index `1 − i − j`, shift `i − j + 2`
in `ZMod 3`; the same arrangement as `AdditiveGrid.lean`). -/
def toSquare (g : Fin 3 → Fin 3 → ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![g 1 2, g 0 1, g 2 0], ![g 0 0, g 2 2, g 1 1], ![g 2 1, g 1 0, g 0 2]]

theorem official_of_nat_grid (g : Fin 3 → Fin 3 → ℕ) (hinj : g.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ g i j = n ^ 3)
    (hadd : ∀ a b, g a b + g 0 0 = g a 0 + g 0 b) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  have h11 := hadd 1 1; have h12 := hadd 1 2; have h21 := hadd 2 1; have h22 := hadd 2 2
  -- `toSquare g` lists every cell of `g` exactly once.
  let e : Fin 3 × Fin 3 → Fin 3 × Fin 3 :=
    ![![(1, 2), (0, 1), (2, 0)], ![(0, 0), (2, 2), (1, 1)], ![(2, 1), (1, 0), (0, 2)]].uncurry
  have he : Injective e := by decide
  have hsq : ∀ i j, toSquare g i j = g (e (i, j)).1 (e (i, j)).2 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨toSquare g, toSquare g 0 0 + toSquare g 0 1 + toSquare g 0 2, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ j₁ j₂ h
    rw [hsq, hsq] at h
    have := he (Prod.ext_iff.mpr (hinj h))
    simpa using this
  · intro i j
    rw [hsq]
    exact hcube _ _
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, toSquare] <;> omega
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_three, toSquare] <;> omega

/-- Clearing denominators: a rational additive grid of nine distinct positive cubes proves the
upstream statement. -/
theorem official_of_rat_grid (r : Fin 3 → Fin 3 → ℚ) (hpos : ∀ i j, 0 < r i j)
    (hinj : Injective2 fun i j => r i j ^ 3) (hadd : CubeAdditive r) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  set L : ℕ := ∏ i, ∏ j, (r i j).den with hL
  have hden : ∀ i j, (r i j).den ∣ L := fun i j =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (r i j).den) (Finset.mem_univ i))
  have hLpos : 0 < L := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (r i j).den_pos
  -- `n i j = L * r i j` is a positive integer.
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → Fin 3 → ℕ, ∀ i j, (n i j : ℚ) = L * r i j := by
    refine ⟨fun i j => (r i j).num.toNat * (L / (r i j).den), fun i j => ?_⟩
    have hnum : 0 < (r i j).num := Rat.num_pos.mpr (hpos i j)
    obtain ⟨k, hk⟩ := hden i j
    have hdiv : L / (r i j).den = k := by
      rw [hk, Nat.mul_div_cancel_left _ (r i j).den_pos]
    have htn : (((r i j).num.toNat : ℕ) : ℚ) = ((r i j).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum.le
    have hmul := Rat.mul_den_eq_num (r i j)
    simp only [hdiv]
    push_cast
    rw [htn, ← hmul, hk]
    push_cast
    ring
  have hnpos : ∀ i j, 0 < n i j := by
    intro i j
    have : (0 : ℚ) < n i j := by rw [hn]; exact mul_pos (by exact_mod_cast hLpos) (hpos i j)
    exact_mod_cast this
  have hcast : ∀ i j, ((n i j ^ 3 : ℕ) : ℚ) = (L : ℚ) ^ 3 * r i j ^ 3 := by
    intro i j; push_cast; rw [hn]; ring
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hLpos.ne')
  apply official_of_nat_grid (fun i j => n i j ^ 3)
  · intro a₁ a₂ b₁ b₂ h
    have h' : ((n a₁ b₁ ^ 3 : ℕ) : ℚ) = ((n a₂ b₂ ^ 3 : ℕ) : ℚ) := congrArg Nat.cast h
    rw [hcast, hcast] at h'
    exact hinj (mul_left_cancel₀ hL0 h')
  · exact fun i j => ⟨n i j, hnpos i j, rfl⟩
  · intro a b
    have := hadd a b
    have h' : ((n a b ^ 3 + n 0 0 ^ 3 : ℕ) : ℚ) = ((n a 0 ^ 3 + n 0 b ^ 3 : ℕ) : ℚ) := by
      push_cast
      simp only [hn]
      linear_combination (L : ℚ) ^ 3 * this
    exact_mod_cast h'

end Bridge

/- ## 7. A conic family in Euler's plane (`witness_search_parametric_curves.py`)

`F*` is the positive conic pair with the fewest branch points in the curve pilot: Euler's
rectangle `[[a, c], [d, b]]` at `p = 2 + t`, `q = 1 − t − 2t²`, new row `M0 + M1`, new column
`M1' − M0'`.  Script observations, not proved here: the cover `y³ = fS t` has genus 31, and
the real `t` where all nine values are positive form the interval `(−1, −0.94411…)`. -/

section ConicFamily

/-- Euler's two-parameter solution of `a³ + b³ = c³ + d³`. -/
theorem euler_identity {R : Type*} [CommRing R] (p q : R) :
    (1 - (p - 3 * q) * (p ^ 2 + 3 * q ^ 2)) ^ 3 + (-1 + (p + 3 * q) * (p ^ 2 + 3 * q ^ 2)) ^ 3 =
      ((p + 3 * q) - (p ^ 2 + 3 * q ^ 2) ^ 2) ^ 3 + (-(p - 3 * q) + (p ^ 2 + 3 * q ^ 2) ^ 2) ^ 3 := by
  ring

def pS (t : ℚ) : ℚ := 2 + t
def qS (t : ℚ) : ℚ := 1 - t - 2 * t ^ 2
def aS (t : ℚ) : ℚ := 1 - (pS t - 3 * qS t) * (pS t ^ 2 + 3 * qS t ^ 2)
def bS (t : ℚ) : ℚ := -1 + (pS t + 3 * qS t) * (pS t ^ 2 + 3 * qS t ^ 2)
def cS (t : ℚ) : ℚ := (pS t + 3 * qS t) - (pS t ^ 2 + 3 * qS t ^ 2) ^ 2
def dS (t : ℚ) : ℚ := -(pS t - 3 * qS t) + (pS t ^ 2 + 3 * qS t ^ 2) ^ 2
def uNum (t : ℚ) : ℚ :=
  864 * t ^ 11 + 1728 * t ^ 10 - 864 * t ^ 9 - 2160 * t ^ 8 + 2232 * t ^ 7 + 2088 * t ^ 6 -
    2056 * t ^ 5 - 404 * t ^ 4 + 1190 * t ^ 3 - 220 * t ^ 2 - 206 * t + 128
def u2Num (t : ℚ) : ℚ :=
  864 * t ^ 11 + 1728 * t ^ 10 - 864 * t ^ 9 - 2160 * t ^ 8 + 2232 * t ^ 7 + 2088 * t ^ 6 -
    2344 * t ^ 5 - 548 * t ^ 4 + 1550 * t ^ 3 - 184 * t ^ 2 - 350 * t + 164
/-- New row `M0 + M1` on `E_D`, column-0 and column-1 roots. -/
def uS (t : ℚ) : ℚ := uNum t / (6 * t - 3)
def u2S (t : ℚ) : ℚ := u2Num t / (6 * t - 3)
/-- New column `M1' − M0'` on `E_H`, row-0 and row-1 roots. -/
def sS (t : ℚ) : ℚ := 24 * t ^ 5 + 72 * t ^ 4 + 32 * t ^ 3 - 36 * t ^ 2 + 6 * t + 29
def s2S (t : ℚ) : ℚ :=
  144 * t ^ 8 + 288 * t ^ 7 - 48 * t ^ 6 - 240 * t ^ 5 + 184 * t ^ 4 + 200 * t ^ 3 - 108 * t ^ 2 -
    26 * t + 53
/-- Numerator of the ninth value: `u³ + s³ − a³ = fS t / (27 (2t − 1)³)`. -/
def fS (t : ℚ) : ℚ := 1452473 + (-6821484) * t + 3864576 * t ^ 2 + 66565048 * t ^ 3 + (-193153776) * t ^ 4 + (-64841064) * t ^ 5 + 1195046792 * t ^ 6 + (-1421330040) * t ^ 7 + (-3012399648) * t ^ 8 + 8402767928 * t ^ 9 + 885034128 * t ^ 10 + (-23866994688) * t ^ 11 + 17463114976 * t ^ 12 + 39983353248 * t ^ 13 + (-61841707584) * t ^ 14 + (-34798313728) * t ^ 15 + 121714306560 * t ^ 16 + (-7427227392) * t ^ 17 + (-163462862592) * t ^ 18 + 73544205312 * t ^ 19 + 161816320512 * t ^ 20 + (-122843340288) * t ^ 21 + (-120531483648) * t ^ 22 + 130018701312 * t ^ 23 + 72613158912 * t ^ 24 + (-96414437376) * t ^ 25 + (-35607859200) * t ^ 26 + 54894329856 * t ^ 27 + 18865446912 * t ^ 28 + (-20155392000) * t ^ 29 + (-7417184256) * t ^ 30 + 5804752896 * t ^ 31 + 3869835264 * t ^ 32 + 644972544 * t ^ 33
/-- Its homogenization, evaluated by the kernel below. -/
def fSh (m n : ℤ) : ℤ := 1452473 * n ^ 33 + (-6821484) * m ^ 1 * n ^ 32 + 3864576 * m ^ 2 * n ^ 31 + 66565048 * m ^ 3 * n ^ 30 + (-193153776) * m ^ 4 * n ^ 29 + (-64841064) * m ^ 5 * n ^ 28 + 1195046792 * m ^ 6 * n ^ 27 + (-1421330040) * m ^ 7 * n ^ 26 + (-3012399648) * m ^ 8 * n ^ 25 + 8402767928 * m ^ 9 * n ^ 24 + 885034128 * m ^ 10 * n ^ 23 + (-23866994688) * m ^ 11 * n ^ 22 + 17463114976 * m ^ 12 * n ^ 21 + 39983353248 * m ^ 13 * n ^ 20 + (-61841707584) * m ^ 14 * n ^ 19 + (-34798313728) * m ^ 15 * n ^ 18 + 121714306560 * m ^ 16 * n ^ 17 + (-7427227392) * m ^ 17 * n ^ 16 + (-163462862592) * m ^ 18 * n ^ 15 + 73544205312 * m ^ 19 * n ^ 14 + 161816320512 * m ^ 20 * n ^ 13 + (-122843340288) * m ^ 21 * n ^ 12 + (-120531483648) * m ^ 22 * n ^ 11 + 130018701312 * m ^ 23 * n ^ 10 + 72613158912 * m ^ 24 * n ^ 9 + (-96414437376) * m ^ 25 * n ^ 8 + (-35607859200) * m ^ 26 * n ^ 7 + 54894329856 * m ^ 27 * n ^ 6 + 18865446912 * m ^ 28 * n ^ 5 + (-20155392000) * m ^ 29 * n ^ 4 + (-7417184256) * m ^ 30 * n ^ 3 + 5804752896 * m ^ 31 * n ^ 2 + 3869835264 * m ^ 32 * n ^ 1 + 644972544 * m ^ 33

theorem fS_rect (t : ℚ) : aS t ^ 3 + bS t ^ 3 = cS t ^ 3 + dS t ^ 3 := by
  simp only [aS, bS, cS, dS]
  exact euler_identity _ _

lemma two_t_sub_one_ne {t : ℚ} (ht : t ≠ 1 / 2) : 2 * t - 1 ≠ 0 := by
  intro h
  apply ht
  linarith

/-- `F*` is an eight-cube family: rectangle, new row on `E_D`, new column on `E_H`. -/
theorem fS_eight_cube {t : ℚ} (ht : t ≠ 1 / 2) :
    aS t ^ 3 + bS t ^ 3 = cS t ^ 3 + dS t ^ 3 ∧ u2S t ^ 3 - uS t ^ 3 = cS t ^ 3 - aS t ^ 3 ∧
      s2S t ^ 3 - sS t ^ 3 = dS t ^ 3 - aS t ^ 3 := by
  have h : 6 * t - 3 ≠ 0 := by
    intro h'
    exact two_t_sub_one_ne ht (by linarith)
  refine ⟨fS_rect t, ?_, ?_⟩
  · rw [uS, u2S, div_pow, div_pow, div_sub_div_same, div_eq_iff (pow_ne_zero 3 h)]
    simp only [uNum, u2Num, cS, aS, pS, qS]
    ring
  · simp only [s2S, sS, dS, aS, pS, qS]
    ring

/-- The ninth value of `F*`. -/
theorem fS_ninth {t : ℚ} (ht : t ≠ 1 / 2) :
    uS t ^ 3 + sS t ^ 3 - aS t ^ 3 = fS t / (27 * (2 * t - 1) ^ 3) := by
  have h2 := two_t_sub_one_ne ht
  have h : 6 * t - 3 ≠ 0 := by
    intro h'
    exact h2 (by linarith)
  have hK : (27 : ℚ) * (2 * t - 1) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 h2)
  have hu : uS t ^ 3 * (27 * (2 * t - 1) ^ 3) = uNum t ^ 3 := by
    rw [uS, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 h)]
    ring
  rw [eq_div_iff hK, show (uS t ^ 3 + sS t ^ 3 - aS t ^ 3) * (27 * (2 * t - 1) ^ 3) =
      uS t ^ 3 * (27 * (2 * t - 1) ^ 3) + (sS t ^ 3 - aS t ^ 3) * (27 * (2 * t - 1) ^ 3) by ring,
    hu]
  simp only [uNum, sS, aS, pS, qS, fS]
  ring

theorem fS_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    fS ((m : ℚ) / n) * (n : ℚ) ^ 33 = (fSh m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [fS, fSh]
  push_cast
  field_simp

/-- `t = −1` is a full additive grid of cubes with two zero cells (`a = u = 0`, ninth root 3):
a rational point of the cover, so no congruence condition excludes `F*`. -/
theorem fS_degenerate :
    aS (-1) = 0 ∧ uS (-1) = 0 ∧
      CubeAdditive (rectGrid (aS (-1)) (cS (-1)) (dS (-1)) (bS (-1)) (uS (-1)) (u2S (-1))
        (sS (-1)) (s2S (-1)) 3) := by
  have h8 := fS_eight_cube (t := -1) (by norm_num)
  refine ⟨by norm_num [aS, pS, qS], by norm_num [uS, uNum], ?_⟩
  rw [rectangle_completion (fS_rect (-1))]
  exact ⟨h8.2.1, h8.2.2, by norm_num [uS, uNum, sS, aS, pS, qS]⟩

/- Kernel-checked certificates.  `certified v` finds a prime `p ≡ 1 (mod 3)` below 200 at
which `v` is a nonzero non-cube; `checkBox` and `checkInterval` run it over every point of the
two boxes (proof by reflection, `decide +kernel`, no `native_decide`). -/

def primesL : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]

def nonCubeRes (p r : ℕ) : Bool := (List.range p).all fun x => x * x * x % p != r

def certified (v : ℤ) : Bool :=
  primesL.any fun p => (v % (p : ℤ)).toNat != 0 && nonCubeRes p (v % (p : ℤ)).toNat

def checkBox (H : ℕ) : Bool :=
  (List.range (2 * H + 1)).all fun i => (List.range H).all fun j =>
    (Int.gcd ((i : ℤ) - H) ((j : ℤ) + 1) != 1) || ((i : ℤ) - H == -1 && (j : ℤ) + 1 == 1) ||
      (2 * ((i : ℤ) - H) == (j : ℤ) + 1) || certified (fSh ((i : ℤ) - H) ((j : ℤ) + 1))

/-- Numerators `m` with `−n < m` and `1000 m < −944 n` are `−(n − 1) + i`, `i < cnt n`. -/
def cnt (n : ℕ) : ℕ := n - (944 * n + 1000) / 1000

def checkInterval (H : ℕ) : Bool :=
  (List.range H).all fun j => (List.range (cnt (j + 1))).all fun i =>
    (Int.gcd (-((j : ℤ)) + i) ((j : ℤ) + 1) != 1) || certified (fSh (-((j : ℤ)) + i) ((j : ℤ) + 1))

theorem checkBox_20 : checkBox 20 = true := by decide +kernel

theorem checkInterval_200 : checkInterval 200 = true := by decide +kernel

theorem certified_spec {v : ℤ} (h : certified v = true) : ¬ ∃ r : ℚ, (v : ℚ) = r ^ 3 := by
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpv
  obtain ⟨-, hres⟩ := hpv
  have hp0 : 0 < p := by
    simp only [primesL, List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have : NeZero p := ⟨hp0.ne'⟩
  have hvp : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hvlt : v % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
  apply not_rat_cube_of_zmod (p := p)
  intro x hx
  have hval := List.all_eq_true.mp hres x.val (List.mem_range.mpr (ZMod.val_lt x))
  simp only [bne_iff_ne, ne_eq] at hval
  apply hval
  have key : ((x.val * x.val * x.val : ℕ) : ZMod p) = (((v % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : ((((v % (p : ℤ)).toNat : ℕ) : ℤ) : ZMod p) = ((v % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hvp]
    rw [Int.cast_natCast] at e
    rw [e, ZMod.intCast_mod, ← hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [key, Nat.mod_eq_of_lt (by omega)]

/-- From `fS t = Z³` with `t = m/n` in lowest terms, the integer `fSh m n` is a rational cube. -/
lemma fSh_cube {t Z : ℚ} (hZ : fS t = Z ^ 3) :
    ((fSh t.num t.den : ℤ) : ℚ) = (Z * (t.den : ℚ) ^ 11) ^ 3 := by
  have hhom := fS_hom t.num t.den_nz
  rw [Rat.num_div_den] at hhom
  rw [← hhom, hZ]
  ring

lemma gcd_num_den (t : ℚ) : Int.gcd t.num t.den = 1 := by
  simpa [Int.gcd, Int.natAbs_natCast] using t.reduced

/-- **Bounded exclusion, all signs.** `fS t` is not a rational cube for every rational
`t ≠ −1, 1/2` whose numerator and denominator are at most 20 in absolute value. -/
theorem fS_no_cube_box (t : ℚ) (h1 : t ≠ -1) (h2 : t ≠ 1 / 2) (hnum : t.num.natAbs ≤ 20)
    (hden : t.den ≤ 20) : ¬ ∃ Z : ℚ, fS t = Z ^ 3 := by
  rintro ⟨Z, hZ⟩
  have hn := t.den_pos
  have hrow := List.all_eq_true.mp checkBox_20 (t.num + 20).toNat
    (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow (t.den - 1) (List.mem_range.mpr (by omega))
  have e1 : (((t.num + 20).toNat : ℕ) : ℤ) - (20 : ℕ) = t.num := by omega
  have e2 : (((t.den - 1 : ℕ) : ℕ) : ℤ) + 1 = (t.den : ℤ) := by omega
  simp only [e1, e2, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hcell
  have ht : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
  rcases hcell with ((hg | ⟨hm, hd⟩) | h2m) | hc
  · exact hg (gcd_num_den t)
  · apply h1
    rw [ht, hm]
    have : (t.den : ℚ) = 1 := by exact_mod_cast hd
    rw [this]
    norm_num
  · apply h2
    have hd : (t.den : ℚ) = 2 * (t.num : ℚ) := by exact_mod_cast h2m.symm
    have hnum0 : (t.num : ℚ) ≠ 0 := by
      intro h0
      have : (t.den : ℚ) = 0 := by rw [hd, h0]; ring
      exact t.den_nz (by exact_mod_cast this)
    rw [ht, hd]
    field_simp
  · exact certified_spec hc ⟨_, fSh_cube hZ⟩

/-- **Bounded exclusion on the positive interval.** `fS t` is not a rational cube for every
rational `t` with `−1 < t < −0.944` and denominator at most 200. -/
theorem fS_no_cube_interval (t : ℚ) (hlo : -1 < t) (hhi : t < -944 / 1000) (hden : t.den ≤ 200) :
    ¬ ∃ Z : ℚ, fS t = Z ^ 3 := by
  rintro ⟨Z, hZ⟩
  have hn := t.den_pos
  have hnq : (0 : ℚ) < t.den := by exact_mod_cast hn
  have ht : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
  have hlo' : -(t.den : ℤ) < t.num := by
    have : -(t.den : ℚ) < t.num := by
      rw [ht, lt_div_iff₀ hnq] at hlo
      linarith
    exact_mod_cast this
  have hhi' : 1000 * t.num < -944 * (t.den : ℤ) := by
    have : 1000 * (t.num : ℚ) < -944 * t.den := by
      rw [ht, div_lt_iff₀ hnq] at hhi
      linarith
    exact_mod_cast this
  have hrow := List.all_eq_true.mp checkInterval_200 (t.den - 1) (List.mem_range.mpr (by omega))
  have hj : t.den - 1 + 1 = t.den := by omega
  rw [hj] at hrow
  have hcell := List.all_eq_true.mp hrow (t.num + (t.den - 1 : ℕ)).toNat
    (List.mem_range.mpr (by simp only [cnt]; omega))
  have e1 : -((((t.den - 1 : ℕ)) : ℤ)) + (((t.num + (t.den - 1 : ℕ)).toNat : ℕ) : ℤ) = t.num := by
    omega
  have e2 : ((t.den - 1 : ℕ) : ℤ) + 1 = (t.den : ℤ) := by omega
  simp only [e1, e2, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcell
  rcases hcell with hg | hc
  · exact hg (gcd_num_den t)
  · exact certified_spec hc ⟨_, fSh_cube hZ⟩

/-- Grid form of the two exclusions. -/
theorem fS_no_grid {t : ℚ} (ht : t ≠ 1 / 2) (hnot : ¬ ∃ Z : ℚ, fS t = Z ^ 3) :
    ¬ ∃ Z : ℚ, CubeAdditive (rectGrid (aS t) (cS t) (dS t) (bS t) (uS t) (u2S t) (sS t) (s2S t) Z) := by
  rintro ⟨Z, hZ⟩
  have h := ((rectangle_completion (fS_rect t)).mp hZ).2.2
  rw [fS_ninth ht] at h
  have h2 := two_t_sub_one_ne ht
  refine hnot ⟨3 * (2 * t - 1) * Z, ?_⟩
  have h3 : fS t = 27 * (2 * t - 1) ^ 3 * Z ^ 3 := by
    rw [h]
    field_simp
  rw [h3]
  ring

/-- A saved positive eight-cube case of `F*` at `t = −19/20`: all eight roots and the ninth
value are positive, and no rational ninth root exists. -/
theorem fS_case_19_20 :
    0 < aS (-19 / 20) ∧ 0 < cS (-19 / 20) ∧ 0 < dS (-19 / 20) ∧ 0 < bS (-19 / 20) ∧
      0 < uS (-19 / 20) ∧ 0 < u2S (-19 / 20) ∧ 0 < sS (-19 / 20) ∧ 0 < s2S (-19 / 20) ∧
      0 < uS (-19 / 20) ^ 3 + sS (-19 / 20) ^ 3 - aS (-19 / 20) ^ 3 ∧
      ¬ ∃ Z : ℚ, CubeAdditive (rectGrid (aS (-19 / 20)) (cS (-19 / 20)) (dS (-19 / 20))
        (bS (-19 / 20)) (uS (-19 / 20)) (u2S (-19 / 20)) (sS (-19 / 20)) (s2S (-19 / 20)) Z) := by
  refine ⟨by norm_num [aS, pS, qS], by norm_num [cS, pS, qS], by norm_num [dS, pS, qS],
    by norm_num [bS, pS, qS], by norm_num [uS, uNum], by norm_num [u2S, u2Num], by norm_num [sS],
    by norm_num [s2S], by norm_num [uS, uNum, sS, aS, pS, qS], ?_⟩
  exact fS_no_grid (by norm_num)
    (fS_no_cube_interval _ (by norm_num) (by norm_num) (by decide +kernel))

/-- **Exact open goal** (not proved): no rational `t` in the positive interval of `F*` makes
the ninth value a cube.  The two bounded theorems above are the proved cases. -/
def FStarOpenGoal : Prop :=
  ∀ t : ℚ, -1 < t → t < -944 / 1000 → ¬ ∃ Z : ℚ, fS t = Z ^ 3

/-- Any positive distinct completion in `F*` would prove the upstream statement. -/
theorem fS_witness_proves_target {t Z : ℚ}
    (hpos : ∀ i j, 0 < rectGrid (aS t) (cS t) (dS t) (bS t) (uS t) (u2S t) (sS t) (s2S t) Z i j)
    (hinj : Injective2 fun i j =>
      rectGrid (aS t) (cS t) (dS t) (bS t) (uS t) (u2S t) (sS t) (s2S t) Z i j ^ 3)
    (hadd : CubeAdditive (rectGrid (aS t) (cS t) (dS t) (bS t) (uS t) (u2S t) (sS t) (s2S t) Z)) :
    type_of% @MagicSquares.exists_semi_magic_square_cubes :=
  official_of_rat_grid _ hpos hinj hadd

end ConicFamily

end OMA.WitnessSearch

#print axioms OMA.WitnessSearch.rectangle_completion
#print axioms OMA.WitnessSearch.eq_rectGrid
#print axioms OMA.WitnessSearch.weierstrass_of_pair
#print axioms OMA.WitnessSearch.pair_of_weierstrass
#print axioms OMA.WitnessSearch.trivial_not_injective
#print axioms OMA.WitnessSearch.sieve_step_sound
#print axioms OMA.WitnessSearch.sieve_exhaustive
#print axioms OMA.WitnessSearch.cert_1
#print axioms OMA.WitnessSearch.cert_2
#print axioms OMA.WitnessSearch.cert_3
#print axioms OMA.WitnessSearch.cert_4
#print axioms OMA.WitnessSearch.control_trivial_row
#print axioms OMA.WitnessSearch.dependent_marked_pair
#print axioms OMA.WitnessSearch.official_of_nat_grid
#print axioms OMA.WitnessSearch.official_of_rat_grid
#print axioms OMA.WitnessSearch.euler_identity
#print axioms OMA.WitnessSearch.fS_eight_cube
#print axioms OMA.WitnessSearch.fS_ninth
#print axioms OMA.WitnessSearch.fS_hom
#print axioms OMA.WitnessSearch.fS_degenerate
#print axioms OMA.WitnessSearch.checkBox_20
#print axioms OMA.WitnessSearch.checkInterval_200
#print axioms OMA.WitnessSearch.certified_spec
#print axioms OMA.WitnessSearch.fS_no_cube_box
#print axioms OMA.WitnessSearch.fS_no_cube_interval
#print axioms OMA.WitnessSearch.fS_no_grid
#print axioms OMA.WitnessSearch.fS_case_19_20
#print axioms OMA.WitnessSearch.fS_witness_proves_target
