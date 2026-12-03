import SparseGapCompletion
import CubeRectangle

/-!
# Root increments at the corners of a rectangle

`corner_increment` proves a finite form of `ResearchClaims.PerpendicularIncrementBound`: at every
corner of every rectangle of a sorted root grid, one of the two incident root increments exceeds
`K = 100`.  This bounds root *increments*; the axial *gaps* (cube differences) are bounded in
`SparseGapCompletion`.

Method.  For rows `r < s` and columns `p < q`, write the rectangle as `a = g r p`, `b = g r q`,
`c = g s p`, `d = g s q`.  The mixed difference `b + c − a − d` is a positive multiple of six,
`6n` (`CubeRectangle`), and the row and column steps shrink by exactly `6n` from the least to the
greatest entry.  So every corner's increments are at least the steps `α = d − c`, `β = d − b` at
the greatest entry, and transposition gives `α ≤ β`.  The cube equation becomes
`(6nd − αβ − 6n(α + β) − 18n²)² = αβ(α + 6n)(β + 6n) − 108n⁴` (`key_identity`): the right side
must be a square, and `d` is linear in its root.  For `α ≤ β ≤ K` the kernel scans `n` upward
until the right side turns negative (`prodW_lt_of_le` shows it stays negative), tests squares
by residues mod 64, 63, 65 and a bracketed root, rebuilds each candidate rectangle and excludes
it: one of its axial gaps is below `10^7` (`SparseGapCompletion.axial_gap_ge`) or fails
`ThirdColumn.gapExcluded`.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims AxialGapSearch ThirdColumnCompletion SparseGapCompletion CubeRectangle
CornerIncrementCertificate`.
-/

namespace OMA.SemiMagicCubes.CornerIncrement

open ResearchClaims AxialSearch ThirdColumn

/-! ## Squares -/

def sqMod (q mask W : ℕ) : Bool := Nat.testBit mask (W % q)

theorem sqMod_sq {q mask : ℕ} (hq : 0 < q) (h : ∀ r < q, Nat.testBit mask (r * r % q) = true)
    (t : ℕ) : sqMod q mask (t ^ 2) = true := by
  unfold sqMod
  rw [pow_two, Nat.mul_mod]
  exact h _ (Nat.mod_lt _ hq)

/-- Bit `r` is set exactly for the squares `r` modulo 64, 63 and 65. -/
def mask64 : ℕ := 144680414395695635
def mask63 : ℕ := 288872697407275667
def mask65 : ℕ := 20863489977805260307

theorem mask64_ok : ∀ r < 64, Nat.testBit mask64 (r * r % 64) = true := by decide
theorem mask63_ok : ∀ r < 63, Nat.testBit mask63 (r * r % 63) = true := by decide
theorem mask65_ok : ∀ r < 65, Nat.testBit mask65 (r * r % 65) = true := by decide

/-- `some (some t)` if `W = t²`, `some none` if `W` is not a square, `none` if a bracket fails. -/
def sqClass (W : ℕ) : Option (Option ℕ) :=
  if sqMod 64 mask64 W && sqMod 63 mask63 W && sqMod 65 mask65 W then
    classifySquare W (root 2 W)
  else some none

theorem sqClass_spec {W : ℕ} {o : Option ℕ} (h : sqClass W = some o) {t : ℕ} (ht : t ^ 2 = W) :
    o = some t := by
  unfold sqClass at h
  split_ifs at h with hf
  · exact classifySquare_spec h ht
  · subst ht
    simp [sqMod_sq (by decide) mask64_ok, sqMod_sq (by decide) mask63_ok,
      sqMod_sq (by decide) mask65_ok] at hf

/-! ## The rectangle equation -/

theorem key_identity {a b c d n : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    (hn : b + c - a - d = 6 * n) :
    (6 * n * d - (d - c) * (d - b) - 6 * n * ((d - c) + (d - b)) - 18 * n ^ 2) ^ 2 =
      (d - c) * (d - b) * ((d - c) + 6 * n) * ((d - b) + 6 * n) - 108 * n ^ 4 := by
  obtain rfl : a = b + c - d - 6 * n := by linarith
  linear_combination (-2 * n) * h

def prodW (α β n : ℕ) : ℕ := α * β * (α + 6 * n) * (β + 6 * n)

/-- Once `αβ(α + 6n)(β + 6n) < 108n⁴`, it stays so for larger `n`. -/
theorem prodW_lt_of_le {α β n₀ n : ℕ} (h0 : 0 < n₀) (hn : n₀ ≤ n)
    (h : prodW α β n₀ < 108 * n₀ ^ 4) : prodW α β n < 108 * n ^ 4 := by
  unfold prodW at *
  have e1 : (α + 6 * n) * n₀ ^ 2 ≤ (α + 6 * n₀) * n ^ 2 := by
    have : n₀ ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    nlinarith [Nat.mul_le_mul_left (n * n₀) hn]
  have e2 : (β + 6 * n) * n₀ ^ 2 ≤ (β + 6 * n₀) * n ^ 2 := by
    have : n₀ ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    nlinarith [Nat.mul_le_mul_left (n * n₀) hn]
  have e3 : α * β * (α + 6 * n) * (β + 6 * n) * n₀ ^ 4 ≤
      α * β * (α + 6 * n₀) * (β + 6 * n₀) * n ^ 4 := by
    calc α * β * (α + 6 * n) * (β + 6 * n) * n₀ ^ 4
        = α * β * ((α + 6 * n) * n₀ ^ 2) * ((β + 6 * n) * n₀ ^ 2) := by ring
      _ ≤ α * β * ((α + 6 * n₀) * n ^ 2) * ((β + 6 * n₀) * n ^ 2) := by gcongr
      _ = α * β * (α + 6 * n₀) * (β + 6 * n₀) * n ^ 4 := by ring
  have e4 : α * β * (α + 6 * n₀) * (β + 6 * n₀) * n ^ 4 < 108 * n₀ ^ 4 * n ^ 4 :=
    Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) 4)
  have : α * β * (α + 6 * n) * (β + 6 * n) * n₀ ^ 4 < 108 * n ^ 4 * n₀ ^ 4 := by
    rw [show 108 * n ^ 4 * n₀ ^ 4 = 108 * n₀ ^ 4 * n ^ 4 by ring]
    omega
  exact Nat.lt_of_mul_lt_mul_right this

/-! ## The scan -/

/-- One of the two axial gaps of the rectangle `a < b`, `a < c` is below `10^7`, or excluded as a
single gap. -/
def rectExcluded (a b c : ℕ) : Bool :=
  decide (b ^ 3 - a ^ 3 < 10000000) || decide (c ^ 3 - a ^ 3 < 10000000) ||
    gapExcluded (b ^ 3 - a ^ 3) || gapExcluded (c ^ 3 - a ^ 3)

/-- The rectangle with greatest entry `X / 6n`, if `X` gives a positive integral one. -/
def cand (α β n X : ℕ) : Bool :=
  if 0 < X ∧ X % (6 * n) = 0 ∧ α + β + 6 * n < X / (6 * n) then
    rectExcluded (X / (6 * n) - α - β - 6 * n) (X / (6 * n) - β) (X / (6 * n) - α)
  else true

def nCheck (α β n : ℕ) : Bool :=
  match sqClass (prodW α β n - 108 * n ^ 4) with
  | some none => true
  | some (some t) =>
    cand α β n (α * β + 6 * n * (α + β) + 18 * n ^ 2 + t) &&
      cand α β n (α * β + 6 * n * (α + β) + 18 * n ^ 2 - t)
  | none => false

/-- Check `n, n + 1, …` until `prodW` drops below `108n⁴`; `false` if the fuel runs out. -/
def scanN (α β : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if prodW α β n < 108 * n ^ 4 then true else nCheck α β n && scanN α β f (n + 1)

/-- All `a₀ ≤ α < a₁` and `α ≤ β ≤ K`. -/
def cornerCheck (K a₀ a₁ : ℕ) : Bool :=
  (List.range' a₀ (a₁ - a₀)).all fun α =>
    (List.range' α (K + 1 - α)).all fun β => scanN α β K 1

theorem scanN_spec {α β : ℕ} : ∀ {f n₀ : ℕ}, scanN α β f n₀ = true → 0 < n₀ →
    ∀ n, n₀ ≤ n → 108 * n ^ 4 ≤ prodW α β n → nCheck α β n = true := by
  intro f
  induction f with
  | zero => intro n₀ h; simp [scanN] at h
  | succ f ih =>
    intro n₀ h h0 n hn hW
    simp only [scanN] at h
    split_ifs at h with c
    · have := prodW_lt_of_le h0 hn c
      omega
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact h.1
      · exact ih h.2 (by omega) n hlt hW

theorem cornerCheck_spec {K a₀ a₁ : ℕ} (h : cornerCheck K a₀ a₁ = true) {α β : ℕ} (h0 : a₀ ≤ α)
    (h1 : α < a₁) (hαβ : α ≤ β) (hβ : β ≤ K) : scanN α β K 1 = true := by
  unfold cornerCheck at h
  rw [List.all_eq_true] at h
  have := h α (List.mem_range'_1.mpr ⟨h0, by omega⟩)
  rw [List.all_eq_true] at this
  exact this β (List.mem_range'_1.mpr ⟨hαβ, by omega⟩)

/-- The scan covers the rectangle with steps `α, β`, mixed difference `6n` and greatest entry
`d`, whose cube equation gives the square root `w`. -/
theorem nCheck_spec {α β n d : ℕ} (hc : nCheck α β n = true) (hn : 0 < n)
    (hd : α + β + 6 * n < d) {w : ℤ}
    (hw : w ^ 2 = (prodW α β n : ℤ) - 108 * n ^ 4)
    (hwd : 6 * n * (d : ℤ) = α * β + 6 * n * (α + β) + 18 * n ^ 2 + w) :
    rectExcluded (d - α - β - 6 * n) (d - β) (d - α) = true := by
  obtain ⟨t, htw⟩ : ∃ t : ℕ, (t : ℤ) = w ∨ (t : ℤ) = -w := by
    rcases Int.natAbs_eq w with h | h
    · exact ⟨_, Or.inl h.symm⟩
    · exact ⟨_, Or.inr (by linarith)⟩
  have hW : 108 * n ^ 4 ≤ prodW α β n := by
    have : (0 : ℤ) ≤ w ^ 2 := sq_nonneg w
    have : ((108 * n ^ 4 : ℕ) : ℤ) ≤ prodW α β n := by push_cast; linarith
    exact_mod_cast this
  have ht : t ^ 2 = prodW α β n - 108 * n ^ 4 := by
    have h2 : (t : ℤ) ^ 2 = w ^ 2 := by rcases htw with h | h <;> rw [h]; ring
    have : ((t ^ 2 : ℕ) : ℤ) = ((prodW α β n - 108 * n ^ 4 : ℕ) : ℤ) := by
      push_cast [hW]
      rw [h2, hw]
    exact_mod_cast this
  unfold nCheck at hc
  split at hc
  · next hs => exact absurd (sqClass_spec hs ht) (by simp)
  · next t' hs =>
    obtain rfl : t = t' := (Option.some.inj (sqClass_spec hs ht)).symm
    rw [Bool.and_eq_true] at hc
    have h6 : 0 < 6 * n := by omega
    have key (X : ℕ) (hX : X = 6 * n * d) (hcand : cand α β n X = true) :
        rectExcluded (d - α - β - 6 * n) (d - β) (d - α) = true := by
      have hdiv : X / (6 * n) = d := by rw [hX, Nat.mul_div_cancel_left _ h6]
      unfold cand at hcand
      rw [if_pos ⟨by rw [hX]; exact Nat.mul_pos h6 (by omega), by rw [hX]; simp,
        by rw [hdiv]; exact hd⟩, hdiv] at hcand
      exact hcand
    rcases htw with h | h
    · exact key _ (by zify; rw [hwd, h]) hc.1
    · have hle : t ≤ α * β + 6 * n * (α + β) + 18 * n ^ 2 := by
        have : (0 : ℤ) ≤ 6 * n * d := by positivity
        zify
        linarith
      exact key _ (by zify [hle]; linarith) hc.2
  · next hs => exact absurd hc (by simp)

/-! ## From a grid to the scan -/

theorem rectExcluded_false {g : Grid ℤ} (hg : SortedRootGrid g) {r s p q : Fin 3} (hrs : r < s)
    (hpq : p < q)
    (h : rectExcluded (g r p).toNat (g r q).toNat (g s p).toNat = true) : False := by
  have pos := hg.2.1
  have hn (t c : Fin 3) : (((g t c).toNat : ℕ) : ℤ) = g t c := Int.toNat_of_nonneg (pos t c).le
  have hab : (g r p).toNat ^ 3 ≤ (g r q).toNat ^ 3 :=
    Nat.pow_le_pow_left (by have := hg.2.2.1 r hpq; omega) 3
  have hac : (g r p).toNat ^ 3 ≤ (g s p).toNat ^ 3 :=
    Nat.pow_le_pow_left (by have : g r p < g s p := hg.2.2.2.1 p hrs; omega) 3
  have eb : (((g r q).toNat ^ 3 - (g r p).toNat ^ 3 : ℕ) : ℤ) = g r q ^ 3 - g r p ^ 3 := by
    push_cast [hab]; rw [hn, hn]
  have ec : (((g s p).toNat ^ 3 - (g r p).toNat ^ 3 : ℕ) : ℤ) = g s p ^ 3 - g r p ^ 3 := by
    push_cast [hac]; rw [hn, hn]
  have gb := (SparseGapCompletion.axial_gap_ge hg r p q hpq).1
  have gc := (SparseGapCompletion.axial_gap_ge hg p r s hrs).2
  simp only [rectExcluded, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · have := congrArg (fun z : ℕ => (z : ℤ)) (rfl : (g r q).toNat ^ 3 - (g r p).toNat ^ 3 = _)
    have : (((g r q).toNat ^ 3 - (g r p).toNat ^ 3 : ℕ) : ℤ) < 10000000 := by exact_mod_cast h
    omega
  · have : (((g s p).toNat ^ 3 - (g r p).toNat ^ 3 : ℕ) : ℤ) < 10000000 := by exact_mod_cast h
    omega
  · exact (no_grid_of_gapExcluded h hg r p q hpq).1 eb.symm
  · exact (no_grid_of_gapExcluded h hg p r s hrs).2 ec.symm

/-- Greatest-entry steps `α ≤ β ≤ K` are impossible once the scan for `K` passes. -/
theorem core {K : ℕ} (hscan : ∀ α β, 1 ≤ α → α ≤ β → β ≤ K → scanN α β K 1 = true)
    {g : Grid ℤ} (hg : SortedRootGrid g) {r s p q : Fin 3} (hrs : r < s) (hpq : p < q)
    (hαβ : g s q - g s p ≤ g s q - g r q) (hβ : g s q - g r q ≤ K) : False := by
  have pos := hg.2.1
  have hAB : g r p < g r q := hg.2.2.1 r hpq
  have hCD : g s p < g s q := hg.2.2.1 s hpq
  have hAC : g r p < g s p := hg.2.2.2.1 p hrs
  have hBD : g r q < g s q := hg.2.2.2.1 q hrs
  have heq : g r p ^ 3 + g s q ^ 3 = g r q ^ 3 + g s p ^ 3 := by
    have := rectangle hg r s p q
    linarith
  have hμ := mixed_difference_pos _ _ _ _ (pos r p) hAB hAC heq
  obtain ⟨n', hn'⟩ := six_dvd_mixed_difference _ _ _ _ heq
  have hnpos : 0 < n' := by omega
  have key := key_identity heq hn'
  have hn (t c : Fin 3) : (((g t c).toNat : ℕ) : ℤ) = g t c := Int.toNat_of_nonneg (pos t c).le
  -- natural data
  set α := (g s q - g s p).toNat with hα
  set β := (g s q - g r q).toNat with hβdef
  set n := n'.toNat with hndef
  set d := (g s q).toNat with hddef
  have cα : (α : ℤ) = g s q - g s p := Int.toNat_of_nonneg (by omega)
  have cβ : (β : ℤ) = g s q - g r q := Int.toNat_of_nonneg (by omega)
  have cn : (n : ℤ) = n' := Int.toNat_of_nonneg (by omega)
  have cd : (d : ℤ) = g s q := hn s q
  have hdgt : α + β + 6 * n < d := by
    have := pos r p
    zify
    rw [cα, cβ, cn, cd]
    omega
  have hcheck := scanN_spec (hscan α β (by zify; rw [cα]; omega) (by zify; rw [cα, cβ]; omega)
    (by zify; rw [cβ]; omega)) Nat.one_pos n (by zify; rw [cn]; omega)
  · have hw : (6 * n' * g s q - (g s q - g s p) * (g s q - g r q) -
        6 * n' * ((g s q - g s p) + (g s q - g r q)) - 18 * n' ^ 2) ^ 2 =
        ((prodW α β n : ℕ) : ℤ) - 108 * n ^ 4 := by
      rw [key]; unfold prodW; push_cast; rw [cα, cβ, cn]
    have hex := nCheck_spec (hcheck ?_) (by omega) hdgt hw (by rw [cd, cα, cβ, cn]; ring)
    · have ea : d - α - β - 6 * n = (g r p).toNat := by zify [hdgt.le]; omega
      have eb : d - β = (g r q).toNat := by zify; omega
      have ec : d - α = (g s p).toNat := by zify; omega
      rw [ea, eb, ec] at hex
      exact rectExcluded_false hg hrs hpq hex
    · have : (0 : ℤ) ≤ ((prodW α β n : ℕ) : ℤ) - 108 * n ^ 4 := hw ▸ sq_nonneg _
      have : ((108 * n ^ 4 : ℕ) : ℤ) ≤ prodW α β n := by push_cast; linarith
      exact_mod_cast this

/-- If some corner has both increments at most `K`, so do the greatest entry's steps, by
positivity of the mixed difference. -/
theorem core_corner {K : ℕ} (hscan : ∀ α β, 1 ≤ α → α ≤ β → β ≤ K → scanN α β K 1 = true)
    {g : Grid ℤ} (hg : SortedRootGrid g) {r s p q : Fin 3} (hrs : r < s) (hpq : p < q)
    (hα : g s q - g s p ≤ K) (hβ : g s q - g r q ≤ K) : False := by
  rcases le_total (g s q - g s p) (g s q - g r q) with h | h
  · exact core hscan hg hrs hpq h hβ
  · exact core hscan (transpose_grid hg) hpq hrs h hα

theorem corner_of_scan {K : ℕ} (hscan : ∀ α β, 1 ≤ α → α ≤ β → β ≤ K → scanN α β K 1 = true)
    {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) (hik : i ≠ k) (hjl : j ≠ l) :
    (K : ℤ) < |g i j - g k j| ∨ (K : ℤ) < |g i j - g i l| := by
  by_contra hc
  push Not at hc
  obtain ⟨hv, hh⟩ := hc
  have mixed {r s p q : Fin 3} (hrs : r < s) (hpq : p < q) :
      0 < g r q + g s p - g r p - g s q := by
    have heq : g r p ^ 3 + g s q ^ 3 = g r q ^ 3 + g s p ^ 3 := by
      have := rectangle hg r s p q
      linarith
    exact mixed_difference_pos _ _ _ _ (hg.2.1 r p) (hg.2.2.1 r hpq) (hg.2.2.2.1 p hrs) heq
  have row := hg.2.2.1
  have col := hg.2.2.2.1
  rcases lt_or_gt_of_ne hik with hik | hik <;> rcases lt_or_gt_of_ne hjl with hjl | hjl
  · have := mixed hik hjl
    have := row i hjl; have := row k hjl; have c1 := col j hik; have c2 := col l hik
    dsimp only at c1 c2
    exact core_corner hscan hg hik hjl (by rw [abs_of_neg (by omega)] at hh; omega)
      (by rw [abs_of_neg (by omega)] at hv; omega)
  · have := mixed hik hjl
    have := row i hjl; have := row k hjl; have c1 := col j hik; have c2 := col l hik
    dsimp only at c1 c2
    exact core_corner hscan hg hik hjl (by rw [abs_of_pos (by omega)] at hh; omega)
      (by rw [abs_of_neg (by omega)] at hv; omega)
  · have := mixed hik hjl
    have := row i hjl; have := row k hjl; have c1 := col j hik; have c2 := col l hik
    dsimp only at c1 c2
    exact core_corner hscan hg hik hjl (by rw [abs_of_neg (by omega)] at hh; omega)
      (by rw [abs_of_pos (by omega)] at hv; omega)
  · have := mixed hik hjl
    have := row i hjl; have := row k hjl; have c1 := col j hik; have c2 := col l hik
    dsimp only at c1 c2
    exact core_corner hscan hg hik hjl (by rw [abs_of_pos (by omega)] at hh; omega)
      (by rw [abs_of_pos (by omega)] at hv; omega)

/-- Two adjacent ranges of `α` combine. -/
theorem cornerCheck_append {K a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : cornerCheck K a b = true) (h2 : cornerCheck K b c = true) : cornerCheck K a c = true := by
  unfold cornerCheck at *
  rw [List.all_eq_true] at *
  intro α hα
  rw [List.mem_range'_1] at hα
  rcases Nat.lt_or_ge α b with h | h
  · exact h1 α (List.mem_range'_1.mpr ⟨hα.1, by omega⟩)
  · exact h2 α (List.mem_range'_1.mpr ⟨h, by omega⟩)

/-! ## The cutoff `K = 100`

The scan is split by ranges of `α` into separately checked declarations, processed one at a
time so that the kernel memory of one piece is freed before the next. -/

set_option Elab.async false

theorem scan0 : cornerCheck 100 1 18 = true := by
  decide +kernel

theorem scan1 : cornerCheck 100 18 29 = true := by
  decide +kernel

theorem scan2 : cornerCheck 100 29 39 = true := by
  decide +kernel

theorem scan3 : cornerCheck 100 39 48 = true := by
  decide +kernel

theorem scan4 : cornerCheck 100 48 57 = true := by
  decide +kernel

theorem scan5 : cornerCheck 100 57 65 = true := by
  decide +kernel

theorem scan6 : cornerCheck 100 65 77 = true := by
  decide +kernel

theorem scan7 : cornerCheck 100 77 101 = true := by
  decide +kernel

theorem scan100 : cornerCheck 100 1 101 = true :=
  cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (cornerCheck_append (by decide) (by decide) (scan0) scan1) scan2) scan3) scan4) scan5) scan6) scan7

/-- At every corner of every rectangle of a sorted root grid, one of the two incident root
increments exceeds `100`. -/
theorem corner_increment {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) (hik : i ≠ k)
    (hjl : j ≠ l) : 100 < |g i j - g k j| ∨ 100 < |g i j - g i l| :=
  corner_of_scan (K := 100) (fun _ _ h1 h2 h3 => cornerCheck_spec scan100 h1 (by omega) h2 h3)
    hg i k j l hik hjl

#print axioms key_identity
#print axioms nCheck_spec
#print axioms core
#print axioms corner_of_scan
#print axioms scan100
#print axioms corner_increment

end OMA.SemiMagicCubes.CornerIncrement

/-! ## Status (2026-11-30)

Checked with the README module recipe (Lean 4.33.1, formal-conjectures 9097e2f9;
AxialGapSearch.lean sha256 63ab773e…, CubeRectangle.lean 919c58a6…): exit 0, this module about
200 s wall for the eight sequential `scan` pieces, peak RSS about 2.5 GiB above a bare
`import Mathlib` file.  No `sorry`, `native_decide` or new axioms; the reports list only
`propext`, `Classical.choice` and `Quot.sound`.

Proved: `corner_increment`, the statement of `ResearchClaims.PerpendicularIncrementBound` with
`100` in place of `10000`.  It uses the axial gap bound `SparseGapCompletion.axial_gap_ge`
(`10^7`) and `ThirdColumn.no_grid_of_gapExcluded`; it is a bound on root increments, not on gaps.
The bound `10000` itself remains open here.

Numerical exploration, not a theorem (`corner_increment_certificate.log`): the scan meets 273
rectangles with greatest-entry steps `α ≤ β ≤ 100`; 75 of them have both axial gaps at least
`10^7` and are excluded through `gapExcluded`.
-/
