import AxialGapSearch

/-!
# Third-column completion of an axial gap

Columns `j < k` of a sorted root grid hold three pairs `x t < y t` with one axial gap `D`.  The
third column `z` has the same perpendicular gaps as column `j`:
`z₁³ − z₀³ = x₁³ − x₀³` and `z₂³ − z₀³ = x₂³ − x₀³` (`grid_columns`).  So `(z₀, z₁)` is one of the
finitely many pairs with gap `x₁³ − x₀³`, which `reps` lists through
`AxialSearch.divisor_square_iff`, and `z₀³ + (x₂³ − x₀³)` must be a cube.  `thirdExcluded`
checks that each listed pair repeats a row-0 entry `x₀` or `y₀`, or leaves a non-cube strictly
between consecutive cubes.  All square and cube roots come from an untrusted bisection whose
result is accepted only through a checked bracket.

`gapExcluded D` runs this test on every three listed pairs of `D` itself, and
`no_grid_of_gapExcluded` turns it into the exclusion of `D` as an axial gap on both axes.
`exceptional_gaps` applies it to `1147627`, `4118877` and `9181016`.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims AxialGapSearch ThirdColumnCompletion`.
-/

namespace OMA.SemiMagicCubes.ThirdColumn

open ResearchClaims AxialSearch

/-! ## Roots through checked brackets -/

/-- Bisection for the largest `r` in `[lo, hi)` with `r ^ k ≤ m`.  The result is never trusted. -/
def bisect (k m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ k ≤ m then bisect k m n ((lo + hi) / 2) hi
    else bisect k m n lo ((lo + hi) / 2)

def root (k m : ℕ) : ℕ := bisect k m 128 0 (m + 1)

theorem eq_of_bracket {k m r w : ℕ} (hk : k ≠ 0) (h1 : r ^ k ≤ m) (h2 : m < (r + 1) ^ k)
    (hw : w ^ k = m) : w = r := by
  rcases lt_trichotomy w r with h | h | h
  · have : w ^ k < r ^ k := Nat.pow_lt_pow_left h hk
    omega
  · exact h
  · have : (r + 1) ^ k ≤ w ^ k := Nat.pow_le_pow_left h k
    omega

/-- `some (some s)` if `t = s²`, `some none` if `t` is not a square, `none` if the bracket for the
proposed root `r` fails. -/
def classifySquare (t r : ℕ) : Option (Option ℕ) :=
  if r ^ 2 ≤ t ∧ t < (r + 1) ^ 2 then some (if r ^ 2 = t then some r else none) else none

theorem classifySquare_spec {t r : ℕ} {o : Option ℕ} (ho : classifySquare t r = some o) {s : ℕ}
    (hs : s ^ 2 = t) : o = some s := by
  unfold classifySquare at ho
  split_ifs at ho with hb ht
  · obtain rfl := eq_of_bracket (by decide) hb.1 hb.2 hs
    exact (Option.some.inj ho).symm
  · exact absurd (eq_of_bracket (by decide) hb.1 hb.2 hs ▸ hs) ht

/-- `m` lies strictly between two consecutive cubes. -/
def notCube (m : ℕ) : Bool := decide (root 3 m ^ 3 < m ∧ m < (root 3 m + 1) ^ 3)

theorem notCube_spec {m : ℕ} (h : notCube m = true) (w : ℕ) : w ^ 3 ≠ m := by
  intro hw
  have ⟨h1, h2⟩ := of_decide_eq_true h
  have := eq_of_bracket (by decide) h1.le h2 hw
  subst this
  omega

/-! ## All pairs with a given gap -/

theorem cube_lt_of_pair {u h P : ℕ} (hu : 0 < u) (hh : 0 < h) (he : (u + h) ^ 3 = u ^ 3 + P) :
    h ^ 3 < P := by
  nlinarith [Nat.mul_pos (Nat.mul_pos hu hh) hh, Nat.mul_pos (Nat.mul_pos hu hh) hu]

/-- The pair with step `h` and gap `P`, if any: `some (some (u, h))`, `some none`, or `none` if a
bracket fails. -/
def stepRep (P h : ℕ) : Option (Option (ℕ × ℕ)) :=
  if P % h = 0 ∧ (4 * (P / h) - h ^ 2) % 3 = 0 then
    (classifySquare ((4 * (P / h) - h ^ 2) / 3) (root 2 ((4 * (P / h) - h ^ 2) / 3))).map
      fun o => o.bind fun s => if h < s ∧ (s - h) % 2 = 0 then some ((s - h) / 2, h) else none
  else some none

theorem stepRep_spec {P h u : ℕ} {o : Option (ℕ × ℕ)} (ho : stepRep P h = some o) (hu : 0 < u)
    (hh : 0 < h) (he : (u + h) ^ 3 = u ^ 3 + P) : o = some (u, h) := by
  obtain ⟨hdvd, hsq⟩ := (divisor_square_iff hh).mp he
  have hq : 4 * (P / h) - h ^ 2 = 3 * (2 * u + h) ^ 2 := by omega
  unfold stepRep at ho
  rw [if_pos ⟨Nat.mod_eq_zero_of_dvd hdvd, by rw [hq]; simp⟩] at ho
  obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp ho
  have ht : (4 * (P / h) - h ^ 2) / 3 = (2 * u + h) ^ 2 := by rw [hq]; simp
  rw [classifySquare_spec ho' ht.symm]
  simp only [Option.bind_some]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2
  omega

/-- Pairs `(u, h)` with gap `P` over the steps `h ≥ h₀` with `h³ < P`. -/
def repsFrom (P : ℕ) : ℕ → ℕ → Option (List (ℕ × ℕ))
  | 0, _ => none
  | n + 1, h =>
    if P ≤ h ^ 3 then some []
    else
      match stepRep P h, repsFrom P n (h + 1) with
      | some o, some rest => some (o.toList ++ rest)
      | _, _ => none

/-- All pairs `(u, h)`, `u, h > 0`, with `(u + h)³ = u³ + P`. -/
def reps (P : ℕ) : Option (List (ℕ × ℕ)) := repsFrom P P 1

theorem mem_repsFrom {P : ℕ} : ∀ {n h₀ : ℕ} {l}, repsFrom P n h₀ = some l →
    ∀ {u h : ℕ}, 0 < u → 0 < h → h₀ ≤ h → (u + h) ^ 3 = u ^ 3 + P → (u, h) ∈ l := by
  intro n
  induction n with
  | zero => intro h₀ l hl; simp [repsFrom] at hl
  | succ n ih =>
    intro h₀ l hl u h hu hh hle he
    simp only [repsFrom] at hl
    split_ifs at hl with c
    · have := cube_lt_of_pair hu hh he
      have : h₀ ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left hle 3
      omega
    · split at hl
      · next o rest ho hr =>
        obtain rfl := Option.some.inj hl
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [stepRep_spec ho hu hh he]
          simp
        · exact List.mem_append_right _ (ih hr hu hh hlt he)
      · contradiction

theorem mem_reps {P : ℕ} {l} (hl : reps P = some l) {u h : ℕ} (hu : 0 < u) (hh : 0 < h)
    (he : (u + h) ^ 3 = u ^ 3 + P) : (u, h) ∈ l :=
  mem_repsFrom hl hu hh hh he

/-- A computed list of genuine pairs is the exact list of pairs. -/
theorem pair_iff_mem {P : ℕ} {l : List (ℕ × ℕ)} (hl : reps P = some l)
    (hg : ∀ p ∈ l, (p.1 + p.2) ^ 3 = p.1 ^ 3 + P) {u h : ℕ} (hu : 0 < u) (hh : 0 < h) :
    (u + h) ^ 3 = u ^ 3 + P ↔ (u, h) ∈ l :=
  ⟨mem_reps hl hu hh, fun hm => hg _ hm⟩

/-! ## The third column -/

/-- Every third column through starts `x₀ < x₁ < x₂`, with `y₀` the other row-0 entry, is
excluded: each pair `(z₀, z₁)` with gap `x₁³ − x₀³` repeats `x₀` or `y₀`, or `z₀³ + (x₂³ − x₀³)`
is not a cube. -/
def thirdExcluded (x0 y0 x1 x2 : ℕ) : Bool :=
  match reps (x1 ^ 3 - x0 ^ 3) with
  | some zs => zs.all fun z => z.1 == x0 || z.1 == y0 || notCube (z.1 ^ 3 + (x2 ^ 3 - x0 ^ 3))
  | none => false

theorem thirdExcluded_spec {x0 y0 x1 x2 : ℕ} (h : thirdExcluded x0 y0 x1 x2 = true)
    {z0 z1 z2 : ℕ} (hz0 : 0 < z0) (hz : z0 < z1) (e1 : z1 ^ 3 = z0 ^ 3 + (x1 ^ 3 - x0 ^ 3))
    (e2 : z2 ^ 3 = z0 ^ 3 + (x2 ^ 3 - x0 ^ 3)) : z0 = x0 ∨ z0 = y0 := by
  unfold thirdExcluded at h
  split at h
  · next zs hzs =>
    have hm := mem_reps hzs hz0 (Nat.sub_pos_of_lt hz) (by rwa [Nat.add_sub_cancel' hz.le])
    have := List.all_eq_true.mp h _ hm
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd e2 (notCube_spec h1 z2)
  · contradiction

/-- Columns `j < k` of a sorted root grid: starts `x`, ends `y` of the axial gap, the
perpendicular three-start property, and the third column `z`. -/
theorem grid_columns {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    ∃ x y z : Fin 3 → ℕ, StrictMono x ∧
      (∀ t, 0 < x t ∧ x t < y t ∧ (y t) ^ 3 = (x t) ^ 3 + ((g i k) ^ 3 - (g i j) ^ 3).toNat) ∧
      (∀ r s, r < s → ThreeStarts ((x s) ^ 3 - (x r) ^ 3)) ∧
      0 < z 0 ∧ z 0 < z 1 ∧ z 0 ≠ x 0 ∧ z 0 ≠ y 0 ∧
      (z 1) ^ 3 = (z 0) ^ 3 + ((x 1) ^ 3 - (x 0) ^ 3) ∧
      (z 2) ^ 3 = (z 0) ^ 3 + ((x 2) ^ 3 - (x 0) ^ 3) := by
  obtain ⟨l, hlj, hlk⟩ : ∃ l : Fin 3, l ≠ j ∧ l ≠ k := by
    revert j k
    decide
  have inj := hg.1
  have pos := hg.2.1
  have col := hg.2.2.2.1
  have hn (t c : Fin 3) : (((g t c).toNat : ℕ) : ℤ) = g t c := Int.toNat_of_nonneg (pos t c).le
  obtain ⟨mono, pairs⟩ := column_pairs hg i j k hjk
  have cube (t : Fin 3) : (g t l).toNat ^ 3 + (g 0 j).toNat ^ 3 =
      (g 0 l).toNat ^ 3 + (g t j).toNat ^ 3 := by
    have e := rectangle hg t 0 l j
    rw [← hn t l, ← hn 0 j, ← hn 0 l, ← hn t j] at e
    exact_mod_cast e
  have le (t : Fin 3) : (g 0 j).toNat ^ 3 ≤ (g t j).toNat ^ 3 :=
    Nat.pow_le_pow_left (mono.monotone (Fin.zero_le t)) 3
  refine ⟨fun t => (g t j).toNat, fun t => (g t k).toNat, fun t => (g t l).toNat, mono, pairs,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s hrs
    have h := three_starts_of_grid (transpose_grid hg) j r s hrs
    change ThreeStarts ((g s j) ^ 3 - (g r j) ^ 3).toNat at h
    rw [← hn s j, ← hn r j] at h
    simpa only [← Nat.cast_pow, Int.toNat_sub', Int.toNat_natCast] using h
  · have := pos 0 l
    simp only
    omega
  · have : g 0 l < g 1 l := col l (show (0 : Fin 3) < 1 by decide)
    have := pos 0 l
    simp only
    omega
  · intro h
    apply hlj
    have := pos 0 l
    have := pos 0 j
    have : g 0 l = g 0 j := by simp only at h; omega
    exact (inj this).2
  · intro h
    apply hlk
    have := pos 0 l
    have := pos 0 k
    have : g 0 l = g 0 k := by simp only at h; omega
    exact (inj this).2
  · have := cube 1
    have := le 1
    simp only
    omega
  · have := cube 2
    have := le 2
    simp only
    omega

/-! ## Excluding one gap -/

/-- Every three pairs of `D` with increasing starts pass `thirdExcluded`. -/
def gapExcluded (D : ℕ) : Bool :=
  match reps D with
  | some xs => xs.all fun a => xs.all fun b => !decide (a.1 < b.1) || xs.all fun c =>
      !decide (b.1 < c.1) || thirdExcluded a.1 (a.1 + a.2) b.1 c.1
  | none => false

theorem no_grid_of_gapExcluded {D : ℕ} (hD : gapExcluded D = true) {g : Grid ℤ}
    (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    g i k ^ 3 - g i j ^ 3 ≠ D ∧ g k i ^ 3 - g j i ^ 3 ≠ D := by
  have oneAxis {f : Grid ℤ} (hf : SortedRootGrid f) : f i k ^ 3 - f i j ^ 3 ≠ D := by
    intro hfD
    obtain ⟨x, y, z, hx, pairs, -, z0, z01, zx, zy, e1, e2⟩ := grid_columns hf i j k hjk
    rw [hfD, Int.toNat_natCast] at pairs
    unfold gapExcluded at hD
    split at hD
    · next xs hxs =>
      have mem (t : Fin 3) : (x t, y t - x t) ∈ xs := by
        obtain ⟨p, l, e⟩ := pairs t
        exact mem_reps hxs p (by omega) (by rwa [Nat.add_sub_cancel' l.le])
      have h01 := hx (show (0 : Fin 3) < 1 by decide)
      have h12 := hx (show (1 : Fin 3) < 2 by decide)
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hD
      rcases hD _ (mem 0) _ (mem 1) with h | h
      · exact h h01
      rcases h _ (mem 2) with h | h
      · exact h h12
      have hy := (pairs 0).2.1
      rcases thirdExcluded_spec h z0 z01 e1 e2 with h | h
      · exact zx h
      · exact zy (by simp only at h; omega)
    · contradiction
  exact ⟨oneAxis hg, oneAxis (transpose_grid hg)⟩

/-- The exact pairs `(start, step)` of the three gaps; `4118877` has four. -/
theorem exceptional_pairs {u h : ℕ} (hu : 0 < u) (hh : 0 < h) :
    ((u + h) ^ 3 = u ^ 3 + 1147627 ↔ (u, h) ∈ [(618, 1), (165, 13), (72, 43)]) ∧
    ((u + h) ^ 3 = u ^ 3 + 4118877 ↔ (u, h) ∈ [(675, 3), (115, 63), (72, 93), (51, 111)]) ∧
    ((u + h) ^ 3 = u ^ 3 + 9181016 ↔ (u, h) ∈ [(1236, 2), (330, 26), (144, 86)]) := by
  have r : reps 1147627 = some [(618, 1), (165, 13), (72, 43)] ∧
      reps 4118877 = some [(675, 3), (115, 63), (72, 93), (51, 111)] ∧
      reps 9181016 = some [(1236, 2), (330, 26), (144, 86)] := by
    decide +kernel
  exact ⟨pair_iff_mem r.1 (by decide) hu hh, pair_iff_mem r.2.1 (by decide) hu hh,
    pair_iff_mem r.2.2 (by decide) hu hh⟩

theorem exceptional_gapExcluded :
    gapExcluded 1147627 = true ∧ gapExcluded 4118877 = true ∧ gapExcluded 9181016 = true := by
  decide +kernel

/-- `1147627`, `4118877` and `9181016` are not axial gaps of any sorted root grid, on either
axis. -/
theorem exceptional_gaps {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    ∀ D ∈ ({1147627, 4118877, 9181016} : Finset ℕ),
      g i k ^ 3 - g i j ^ 3 ≠ D ∧ g k i ^ 3 - g j i ^ 3 ≠ D := by
  obtain ⟨h1, h2, h3⟩ := exceptional_gapExcluded
  intro D hD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl
  · exact no_grid_of_gapExcluded h1 hg i j k hjk
  · exact no_grid_of_gapExcluded h2 hg i j k hjk
  · exact no_grid_of_gapExcluded h3 hg i j k hjk

#print axioms thirdExcluded_spec
#print axioms grid_columns
#print axioms no_grid_of_gapExcluded
#print axioms exceptional_pairs
#print axioms exceptional_gapExcluded
#print axioms exceptional_gaps

end OMA.SemiMagicCubes.ThirdColumn

/-! ## Status (2026-11-30)

Checked with the README module recipe (Lean 4.33.1, formal-conjectures 9097e2f9,
AxialGapSearch.lean sha256 63ab773e…): exit 0 in about 6 s, axiom reports limited to `propext`,
`Classical.choice` and `Quot.sound`; no `sorry`, `native_decide` or new axioms.

Proved: `exceptional_pairs` (the exact pairs of the three gaps; `4118877` has four) and
`exceptional_gaps` (none of the three is an axial gap, on either axis), through the general
`grid_columns`, `thirdExcluded_spec` and `no_grid_of_gapExcluded`.  `SparseGapCompletion` uses
`thirdExcluded` for its uniform bound.  Nothing here is computational outside the kernel.
-/
