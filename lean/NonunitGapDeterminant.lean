import ResidualGapProduct

/-!
# Determinant credit at inert primes dividing a root

At a prime `p ≡ 2 (mod 3)` the form `x² + xy + y²` has valuation exactly `2 · min(v x, v y)`
(`form_val`), so a root difference along a gap of valuation `e` has valuation
`e − 2 · min(v x, v y)` (`diff_val`): at least `e − 2⌊e/3⌋`, and all of `e` when one of the two
roots is a unit.  For a sorted grid with roots divisible by `p` this gives:

* `rows_dvd`, `cols_dvd`: after subtracting rows `π 0, π 1, π 2` in sequence, `v_p(det)` is at
  least the least sum over the six permutation terms of the known entry valuations
  (`permMin (rowV p g π)`); columns via the transpose.
* `dd_dvd`: the same after subtracting both rows and columns.  A mixed second difference
  carries `e + e'` when its four roots are units (`mixed_dvd`), else the larger of its two
  first-difference bounds.
* `nonunitCredit p g`, the best of these over all orders, divides the determinant
  (`nonunitCredit_dvd`); it is at least `fgap e₁ + fgap e₂` for two adjacent row gaps or two
  adjacent column gaps, `fgap e = e − 2⌊e/3⌋` (`gap_rows_dvd`, `gap_cols_dvd`).
* `inertBonus g = ∏_{p ∣ Δ, p ≠ 3} p ^ inertCredit p g` collects these credits at inert primes
  dividing a root, capped by `v_p(Δ)`.  The credited product `M · inertBonus` still divides the
  determinant (`improved_dvd`), `inertBonus ∣ Δ / M` (`inertBonus_dvd_residual`), and the
  remaining residual exceeds `5 · 10²⁵` (`improved_residual`).
-/

namespace OMA.SemiMagicCubes.NonunitGapDeterminant

open ResearchClaims SplitGap AllGapDeterminant ResidualGapProduct
open scoped Matrix

-- The inert valuation identity

section Valuation

variable {p : ℕ} [hp : Fact p.Prime]

theorem form_pos {x y : ℤ} (hx : x ≠ 0) : 0 < x ^ 2 + x * y + y ^ 2 := by
  have : 0 < x ^ 2 := by positivity
  nlinarith [sq_nonneg (x + y), sq_nonneg y]

/-- At `p ≡ 2 (mod 3)`, `p ∣ x² + xy + y²` only when `p` divides both. -/
theorem inert_form_dvd (h2 : p % 3 = 2) {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  by_cases hy : (p : ℤ) ∣ y
  · refine ⟨pp.dvd_of_dvd_pow (n := 2) ?_, hy⟩
    have e : x ^ 2 = (x ^ 2 + x * y + y ^ 2) - y * (x + y) := by ring
    rw [e]
    exact dvd_sub h (dvd_mul_of_dvd_left hy _)
  · exfalso
    have hxy : (p : ℤ) ∣ x - y := by
      refine cube_inj_inert h2 hy ?_
      have e : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
      rw [e]
      exact dvd_mul_of_dvd_right h _
    have h3 : (p : ℤ) ∣ 3 * y ^ 2 := by
      have e : 3 * y ^ 2 = (x ^ 2 + x * y + y ^ 2) - (x - y) * (x + 2 * y) := by ring
      rw [e]
      exact dvd_sub h (dvd_mul_of_dvd_left hxy _)
    rcases pp.dvd_or_dvd h3 with h3 | h3
    · have : p ∣ 3 := by exact_mod_cast h3
      rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h <;> omega
    · exact hy (pp.dvd_of_dvd_pow h3)

theorem form_val (h2 : p % 3 = 2) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (x ^ 2 + x * y + y ^ 2) = 2 * min (padicValInt p x) (padicValInt p y) := by
  obtain ⟨m, hm⟩ : ∃ m, m = min (padicValInt p x) (padicValInt p y) := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨x', hx'⟩ := (pow_dvd_pow (p : ℤ) (hm ▸ min_le_left _ _ : m ≤ _)).trans (padicValInt_dvd x)
  obtain ⟨y', hy'⟩ := (pow_dvd_pow (p : ℤ) (hm ▸ min_le_right _ _ : m ≤ _)).trans (padicValInt_dvd y)
  have hQ : ¬ (p : ℤ) ∣ x' ^ 2 + x' * y' + y' ^ 2 := by
    intro hd
    obtain ⟨dx, dy⟩ := inert_form_dvd h2 hd
    have ex : (p : ℤ) ^ (m + 1) ∣ x := by rw [hx', pow_succ]; exact mul_dvd_mul_left _ dx
    have ey : (p : ℤ) ^ (m + 1) ∣ y := by rw [hy', pow_succ]; exact mul_dvd_mul_left _ dy
    have h1 := ((padicValInt_dvd_iff (m + 1) x).mp ex).resolve_left hx
    have h2 := ((padicValInt_dvd_iff (m + 1) y).mp ey).resolve_left hy
    omega
  have hQ0 : x' ^ 2 + x' * y' + y' ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hQ
    exact hQ (dvd_zero _)
  have e : x ^ 2 + x * y + y ^ 2 = (p : ℤ) ^ (2 * m) * (x' ^ 2 + x' * y' + y' ^ 2) := by
    rw [hx', hy']
    ring
  rw [e, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) hQ0,
    padicValInt.eq_zero_of_not_dvd hQ, add_zero, ← Nat.cast_pow, padicValInt.of_nat,
    padicValNat.prime_pow]

/-- At `p ≡ 2 (mod 3)`: `v(y − x) + 2 · min(v x, v y) = v(y³ − x³)`. -/
theorem diff_val (h2 : p % 3 = 2) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    padicValInt p (y - x) + 2 * min (padicValInt p x) (padicValInt p y) =
      padicValInt p (y ^ 3 - x ^ 3) := by
  have e : y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) := by ring
  rw [e, padicValInt.mul (sub_ne_zero.mpr hxy.symm) (form_pos hx).ne', form_val h2 hx hy]

theorem min_le_diff {x y : ℤ} (hxy : x ≠ y) :
    min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (y - x) :=
  ((padicValInt_dvd_iff _ _).mp
    (dvd_sub ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd y))
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd x)))).resolve_left
    (sub_ne_zero.mpr hxy.symm)

omit hp in
theorem max_pow_dvd {a b : ℕ} {z : ℤ} (ha : (p : ℤ) ^ a ∣ z) (hb : (p : ℤ) ^ b ∣ z) :
    (p : ℤ) ^ max a b ∣ z := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

omit hp in
theorem min_pow_dvd {a b : ℕ} {x y : ℤ} (ha : (p : ℤ) ^ a ∣ x) (hb : (p : ℤ) ^ b ∣ y) :
    (p : ℤ) ^ min a b ∣ x - y :=
  dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans ha) ((pow_dvd_pow _ (min_le_right _ _)).trans hb)

end Valuation

-- Grid valuations

section Grid

variable (p : ℕ) (g : Grid ℤ)

def rootVal (i j : Fin 3) : ℕ := padicValInt p (g i j)

/-- The valuation of the row gap of rows `i, k`. -/
def rowGapVal (i k : Fin 3) : ℕ := padicValInt p (g k 0 ^ 3 - g i 0 ^ 3)

/-- The valuation of the column gap of columns `j, l`. -/
def colGapVal (j l : Fin 3) : ℕ := padicValInt p (g 0 l ^ 3 - g 0 j ^ 3)

/-- The valuation of `g k j − g i j` at an inert prime (`row_diff_dvd`). -/
def rowDiffVal (i k j : Fin 3) : ℕ :=
  rowGapVal p g i k - 2 * min (rootVal p g i j) (rootVal p g k j)

/-- The valuation of `g i l − g i j` at an inert prime (`col_diff_dvd`). -/
def colDiffVal (j l i : Fin 3) : ℕ :=
  colGapVal p g j l - 2 * min (rootVal p g i j) (rootVal p g i l)

open Classical in
/-- A bound for the mixed difference `g k l − g k j − g i l + g i j` (`mixed_dvd`). -/
noncomputable def mixedVal (i k j l : Fin 3) : ℕ :=
  if ¬ (p : ℤ) ∣ g i j ∧ ¬ (p : ℤ) ∣ g k j ∧ ¬ (p : ℤ) ∣ g i l ∧ ¬ (p : ℤ) ∣ g k l then
    rowGapVal p g i k + colGapVal p g j l
  else
    max (min (rowDiffVal p g i k j) (rowDiffVal p g i k l))
      (min (colDiffVal p g j l i) (colDiffVal p g j l k))

variable {p g}

theorem row_diff_eq (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {i k : Fin 3}
    (hik : i ≠ k) (j : Fin 3) :
    padicValInt p (g k j - g i j) + 2 * min (rootVal p g i j) (rootVal p g k j) =
      rowGapVal p g i k := by
  have hne : g i j ≠ g k j := fun h => hik (hg.1 h).1
  have gap : g k j ^ 3 - g i j ^ 3 = g k 0 ^ 3 - g i 0 ^ 3 := by
    have := hg.2.2.2.2 k j
    have := hg.2.2.2.2 i j
    linarith
  have e := diff_val h2 (hg.2.1 i j).ne' (hg.2.1 k j).ne' hne
  rw [gap] at e
  exact e

theorem col_diff_eq (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {j l : Fin 3}
    (hjl : j ≠ l) (i : Fin 3) :
    padicValInt p (g i l - g i j) + 2 * min (rootVal p g i j) (rootVal p g i l) =
      colGapVal p g j l := by
  have hne : g i j ≠ g i l := fun h => hjl (hg.1 h).2
  have gap : g i l ^ 3 - g i j ^ 3 = g 0 l ^ 3 - g 0 j ^ 3 := by
    have := hg.2.2.2.2 i l
    have := hg.2.2.2.2 i j
    linarith
  have e := diff_val h2 (hg.2.1 i j).ne' (hg.2.1 i l).ne' hne
  rw [gap] at e
  exact e

theorem row_diff_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {i k : Fin 3}
    (hik : i ≠ k) (j : Fin 3) : (p : ℤ) ^ rowDiffVal p g i k j ∣ g k j - g i j := by
  have e := row_diff_eq h2 hg hik j
  have : rowDiffVal p g i k j = padicValInt p (g k j - g i j) := by
    unfold rowDiffVal
    omega
  rw [this]
  exact padicValInt_dvd _

theorem col_diff_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {j l : Fin 3}
    (hjl : j ≠ l) (i : Fin 3) : (p : ℤ) ^ colDiffVal p g j l i ∣ g i l - g i j := by
  have e := col_diff_eq h2 hg hjl i
  have : colDiffVal p g j l i = padicValInt p (g i l - g i j) := by
    unfold colDiffVal
    omega
  rw [this]
  exact padicValInt_dvd _

/-- The mixed second difference at four cells. -/
theorem mixed_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {i k j l : Fin 3}
    (hik : i ≠ k) (hjl : j ≠ l) :
    (p : ℤ) ^ mixedVal p g i k j l ∣ g k l - g k j - g i l + g i j := by
  unfold mixedVal
  split_ifs with hu
  · obtain ⟨u1, u2, u3, u4⟩ := hu
    have v1 : rootVal p g i j = 0 := padicValInt.eq_zero_of_not_dvd u1
    have v2 : rootVal p g k j = 0 := padicValInt.eq_zero_of_not_dvd u2
    have r : (p : ℤ) ^ rowGapVal p g i k ∣ g k j - g i j := by
      have := row_diff_dvd h2 hg hik j
      unfold rowDiffVal at this
      rwa [v1, Nat.zero_min, mul_zero, Nat.sub_zero] at this
    have c1 : (p : ℤ) ^ colGapVal p g j l ∣ g k l - g k j := by
      have := col_diff_dvd h2 hg hjl k
      unfold colDiffVal at this
      rwa [v2, Nat.zero_min, mul_zero, Nat.sub_zero] at this
    have c2 : (p : ℤ) ^ colGapVal p g j l ∣ g i l - g i j := by
      have := col_diff_dvd h2 hg hjl i
      unfold colDiffVal at this
      rwa [v1, Nat.zero_min, mul_zero, Nat.sub_zero] at this
    have rowEq : g k l ^ 3 - g i l ^ 3 = g k j ^ 3 - g i j ^ 3 := by
      have := hg.2.2.2.2 k l
      have := hg.2.2.2.2 i l
      have := hg.2.2.2.2 k j
      have := hg.2.2.2.2 i j
      linarith
    have iden : (g k l - g k j - g i l + g i j) * (g k l ^ 2 + g k l * g i l + g i l ^ 2) =
        -((g k j - g i j) * ((g k l - g k j) * (g k j + g i l + g k l) +
          (g i l - g i j) * (g i j + g k j + g i l))) := by
      linear_combination rowEq
    have hq : IsCoprime ((p : ℤ) ^ (rowGapVal p g i k + colGapVal p g j l))
        (g k l ^ 2 + g k l * g i l + g i l ^ 2) := by
      apply IsCoprime.pow_left
      rw [Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Fact.out)]
      intro hd
      exact u4 (inert_form_dvd h2 hd).1
    apply hq.dvd_of_dvd_mul_right
    rw [iden, pow_add, dvd_neg]
    exact mul_dvd_mul r (dvd_add (dvd_mul_of_dvd_left c1 _) (dvd_mul_of_dvd_left c2 _))
  · refine max_pow_dvd ?_ ?_
    · have := min_pow_dvd (row_diff_dvd h2 hg hik l) (row_diff_dvd h2 hg hik j)
      rwa [show g k l - g i l - (g k j - g i j) = g k l - g k j - g i l + g i j by ring,
        min_comm] at this
    · have := min_pow_dvd (col_diff_dvd h2 hg hjl k) (col_diff_dvd h2 hg hjl i)
      rwa [show g k l - g k j - (g i l - g i j) = g k l - g k j - g i l + g i j by ring,
        min_comm] at this

theorem rowDiffVal_ge (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) {i k : Fin 3}
    (hik : i ≠ k) (j : Fin 3) : rowGapVal p g i k - 2 * (rowGapVal p g i k / 3) ≤
      rowDiffVal p g i k j := by
  have e := row_diff_eq h2 hg hik j
  have hmin : min (rootVal p g i j) (rootVal p g k j) ≤ padicValInt p (g k j - g i j) :=
    min_le_diff fun h => hik (hg.1 h).1
  unfold rowDiffVal
  omega

end Grid

-- Determinants

/-- `v_p(det)` is at least the least valuation sum over the permutation terms. -/
theorem det_dvd_of_bounds {p : ℕ} (M : Matrix (Fin 3) (Fin 3) ℤ) (V : Matrix (Fin 3) (Fin 3) ℕ)
    (hV : ∀ i j, (p : ℤ) ^ V i j ∣ M i j) {n : ℕ}
    (hn : ∀ σ : Equiv.Perm (Fin 3), n ≤ ∑ i, V (σ i) i) : (p : ℤ) ^ n ∣ M.det := by
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => Dvd.dvd.mul_left ?_ _
  refine (pow_dvd_pow _ (hn σ)).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hV (σ i) i

/-- The least valuation sum over the six permutation terms. -/
def permMin (V : Matrix (Fin 3) (Fin 3) ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin 3) => ∑ i, V (σ i) i

theorem permMin_le (V : Matrix (Fin 3) (Fin 3) ℕ) (σ : Equiv.Perm (Fin 3)) :
    permMin V ≤ ∑ i, V (σ i) i :=
  Finset.inf'_le _ (Finset.mem_univ σ)

/-- Rows replaced by successive differences. -/
def rowDiffMat (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![A 0 0, A 0 1, A 0 2;
    A 1 0 - A 0 0, A 1 1 - A 0 1, A 1 2 - A 0 2;
    A 2 0 - A 1 0, A 2 1 - A 1 1, A 2 2 - A 1 2]

/-- Rows and columns replaced by successive differences. -/
def ddMat (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![A 0 0, A 0 1 - A 0 0, A 0 2 - A 0 1;
    A 1 0 - A 0 0, A 1 1 - A 1 0 - A 0 1 + A 0 0, A 1 2 - A 1 1 - A 0 2 + A 0 1;
    A 2 0 - A 1 0, A 2 1 - A 2 0 - A 1 1 + A 1 0, A 2 2 - A 2 1 - A 1 2 + A 1 1]

theorem det_rowDiffMat (A : Matrix (Fin 3) (Fin 3) ℤ) : (rowDiffMat A).det = A.det := by
  simp [rowDiffMat, Matrix.det_fin_three]
  ring

theorem det_ddMat (A : Matrix (Fin 3) (Fin 3) ℤ) : (ddMat A).det = A.det := by
  simp [ddMat, Matrix.det_fin_three]
  ring

/-- The grid with rows and columns reordered. -/
def regrid (g : Grid ℤ) (π ρ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun a b => g (π a) (ρ b)

theorem dvd_of_dvd_regrid {g : Grid ℤ} {π ρ : Equiv.Perm (Fin 3)} {n : ℤ}
    (h : n ∣ (regrid g π ρ).det) : n ∣ (Matrix.of g).det := by
  rw [show regrid g π ρ = (((Matrix.of g).submatrix π id).submatrix id ρ) from rfl,
    Matrix.det_permute', Matrix.det_permute] at h
  simpa [Units.dvd_mul_left] using h

section Credit

variable (p : ℕ) (g : Grid ℤ)

/-- Entry bounds after subtracting rows in the order `π`. -/
def rowV (π : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℕ :=
  !![rootVal p g (π 0) 0, rootVal p g (π 0) 1, rootVal p g (π 0) 2;
    rowDiffVal p g (π 0) (π 1) 0, rowDiffVal p g (π 0) (π 1) 1, rowDiffVal p g (π 0) (π 1) 2;
    rowDiffVal p g (π 1) (π 2) 0, rowDiffVal p g (π 1) (π 2) 1, rowDiffVal p g (π 1) (π 2) 2]

/-- Entry bounds after subtracting rows in the order `π` and columns in the order `ρ`. -/
noncomputable def ddV (π ρ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℕ :=
  !![rootVal p g (π 0) (ρ 0), colDiffVal p g (ρ 0) (ρ 1) (π 0),
      colDiffVal p g (ρ 1) (ρ 2) (π 0);
    rowDiffVal p g (π 0) (π 1) (ρ 0), mixedVal p g (π 0) (π 1) (ρ 0) (ρ 1),
      mixedVal p g (π 0) (π 1) (ρ 1) (ρ 2);
    rowDiffVal p g (π 1) (π 2) (ρ 0), mixedVal p g (π 1) (π 2) (ρ 0) (ρ 1),
      mixedVal p g (π 1) (π 2) (ρ 1) (ρ 2)]

/-- The best of the row, column and double-difference bounds over all orders. -/
noncomputable def nonunitCredit : ℕ :=
  Finset.univ.sup fun πρ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
    max (max (permMin (rowV p g πρ.1)) (permMin (rowV p (fun i j => g j i) πρ.1)))
      (permMin (ddV p g πρ.1 πρ.2))

variable {p g}

theorem rows_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π : Equiv.Perm (Fin 3)) : (p : ℤ) ^ permMin (rowV p g π) ∣ (Matrix.of g).det := by
  apply dvd_of_dvd_regrid (π := π) (ρ := Equiv.refl _)
  rw [← det_rowDiffMat]
  refine det_dvd_of_bounds _ (rowV p g π) ?_ (fun σ => permMin_le _ σ)
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  intro a b
  fin_cases a <;> fin_cases b
  exacts [padicValInt_dvd _, padicValInt_dvd _, padicValInt_dvd _,
    row_diff_dvd h2 hg h01 0, row_diff_dvd h2 hg h01 1, row_diff_dvd h2 hg h01 2,
    row_diff_dvd h2 hg h12 0, row_diff_dvd h2 hg h12 1, row_diff_dvd h2 hg h12 2]

theorem cols_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π : Equiv.Perm (Fin 3)) :
    (p : ℤ) ^ permMin (rowV p (fun i j => g j i) π) ∣ (Matrix.of g).det := by
  have h := rows_dvd h2 (AxialSearch.transpose_grid hg) π
  rwa [show Matrix.of (fun i j => g j i) = (Matrix.of g)ᵀ from rfl, Matrix.det_transpose] at h

theorem dd_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π ρ : Equiv.Perm (Fin 3)) : (p : ℤ) ^ permMin (ddV p g π ρ) ∣ (Matrix.of g).det := by
  apply dvd_of_dvd_regrid (π := π) (ρ := ρ)
  rw [← det_ddMat]
  refine det_dvd_of_bounds _ (ddV p g π ρ) ?_ (fun σ => permMin_le _ σ)
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  have k01 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
  have k12 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  intro a b
  fin_cases a <;> fin_cases b
  exacts [padicValInt_dvd _, col_diff_dvd h2 hg k01 _, col_diff_dvd h2 hg k12 _,
    row_diff_dvd h2 hg h01 _, mixed_dvd h2 hg h01 k01, mixed_dvd h2 hg h01 k12,
    row_diff_dvd h2 hg h12 _, mixed_dvd h2 hg h12 k01, mixed_dvd h2 hg h12 k12]

theorem pow_sup_dvd {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℕ) {D : ℤ}
    (h : ∀ x, (p : ℤ) ^ f x ∣ D) : (p : ℤ) ^ s.sup f ∣ D := by
  obtain ⟨x, -, hx⟩ := s.exists_mem_eq_sup hs f
  rw [hx]
  exact h x

theorem nonunitCredit_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g) :
    (p : ℤ) ^ nonunitCredit p g ∣ (Matrix.of g).det :=
  pow_sup_dvd Finset.univ_nonempty _ fun πρ =>
    max_pow_dvd (max_pow_dvd (rows_dvd h2 hg πρ.1) (cols_dvd h2 hg πρ.1)) (dd_dvd h2 hg πρ.1 πρ.2)

/-- The gap-only part of the row bound: `fgap e = e − 2⌊e/3⌋` per adjacent gap. -/
theorem gap_le_permMin (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π : Equiv.Perm (Fin 3)) :
    rowGapVal p g (π 0) (π 1) - 2 * (rowGapVal p g (π 0) (π 1) / 3) +
      (rowGapVal p g (π 1) (π 2) - 2 * (rowGapVal p g (π 1) (π 2) / 3)) ≤
      permMin (rowV p g π) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  apply Finset.le_inf'
  intro σ _
  let r : Fin 3 → ℕ := ![0, rowGapVal p g (π 0) (π 1) - 2 * (rowGapVal p g (π 0) (π 1) / 3),
    rowGapVal p g (π 1) (π 2) - 2 * (rowGapVal p g (π 1) (π 2) / 3)]
  have hr : ∀ a b, r a ≤ rowV p g π a b := by
    intro a b
    fin_cases a <;> fin_cases b
    exacts [Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      rowDiffVal_ge h2 hg h01 0, rowDiffVal_ge h2 hg h01 1, rowDiffVal_ge h2 hg h01 2,
      rowDiffVal_ge h2 hg h12 0, rowDiffVal_ge h2 hg h12 1, rowDiffVal_ge h2 hg h12 2]
  calc _ = ∑ a, r a := by simp [r, Fin.sum_univ_three]
    _ = ∑ i, r (σ i) := (Equiv.sum_comp σ r).symm
    _ ≤ ∑ i, rowV p g π (σ i) i := Finset.sum_le_sum fun i _ => hr _ _

theorem permMin_le_nonunitCredit (π : Equiv.Perm (Fin 3)) :
    permMin (rowV p g π) ≤ nonunitCredit p g ∧
      permMin (rowV p (fun i j => g j i) π) ≤ nonunitCredit p g := by
  have h := Finset.le_sup (f := fun πρ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
    max (max (permMin (rowV p g πρ.1)) (permMin (rowV p (fun i j => g j i) πρ.1)))
      (permMin (ddV p g πρ.1 πρ.2))) (Finset.mem_univ (π, Equiv.refl _))
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h),
    (le_max_right _ _).trans ((le_max_left _ _).trans h)⟩

/-- Gap-only row credit at an inert prime, with no unit hypothesis. -/
theorem gap_rows_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π : Equiv.Perm (Fin 3)) :
    (p : ℤ) ^ (rowGapVal p g (π 0) (π 1) - 2 * (rowGapVal p g (π 0) (π 1) / 3) +
      (rowGapVal p g (π 1) (π 2) - 2 * (rowGapVal p g (π 1) (π 2) / 3))) ∣ (Matrix.of g).det :=
  (pow_dvd_pow _ (gap_le_permMin h2 hg π)).trans (rows_dvd h2 hg π)

/-- Gap-only column credit at an inert prime, with no unit hypothesis. -/
theorem gap_cols_dvd (h2 : p % 3 = 2) [Fact p.Prime] (hg : SortedRootGrid g)
    (π : Equiv.Perm (Fin 3)) :
    (p : ℤ) ^ (colGapVal p g (π 0) (π 1) - 2 * (colGapVal p g (π 0) (π 1) / 3) +
      (colGapVal p g (π 1) (π 2) - 2 * (colGapVal p g (π 1) (π 2) / 3))) ∣ (Matrix.of g).det :=
  (pow_dvd_pow _ (gap_le_permMin h2 (AxialSearch.transpose_grid hg) π)).trans (cols_dvd h2 hg π)

end Credit

-- The credited product with inert nonunit primes

open Classical in
/-- The credit at an inert prime dividing a root, capped by `v_p(Δ)`. -/
noncomputable def inertCredit (p : ℕ) (g : Grid ℤ) : ℕ :=
  if p % 3 = 2 ∧ ¬ ∀ i j, ¬ (p : ℤ) ∣ g i j then
    min (nonunitCredit p g) (padicValInt p (SixGaps.gapProduct g))
  else 0

noncomputable def inertBonus (g : Grid ℤ) : ℤ := ∏ p ∈ awayPrimes g, (p : ℤ) ^ inertCredit p g

theorem inertCredit_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ inertCredit p g ∣ (Matrix.of g).det := by
  have : Fact p.Prime := ⟨hp⟩
  unfold inertCredit
  split_ifs with h
  · exact (pow_dvd_pow _ (min_le_left _ _)).trans (nonunitCredit_dvd h.1 hg)
  · simp

theorem inertBonus_pos (g : Grid ℤ) : 0 < inertBonus g :=
  Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (prime_of_away hp).pos) _

/-- `M · inertBonus` divides the determinant. -/
theorem improved_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    creditProduct g * inertBonus g ∣ (Matrix.of g).det := by
  have key : creditProduct g * inertBonus g =
      (∏ p ∈ awayPrimes g, (p : ℤ) ^ (primeCredit p g + inertCredit p g)) * 3 ^ threeCredit g := by
    unfold creditProduct creditAway inertBonus
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    simp_rw [← pow_add]
  rw [key]
  refine IsCoprime.mul_dvd ?_ ?_ (three_dvd hg)
  · apply IsCoprime.prod_left
    intro p hp
    have hcop : IsCoprime (p : ℤ) 3 := by
      have := ((Nat.coprime_primes (prime_of_away hp) Nat.prime_three).mpr
        (Finset.ne_of_mem_erase hp)).isCoprime
      simpa using this
    exact hcop.pow
  · refine DeterminantCredit.combine_primes _ (fun p hp => prime_of_away hp) ?_
    intro p hp
    have pp := prime_of_away hp
    have : Fact p.Prime := ⟨pp⟩
    by_cases hu : ∀ i j, ¬ (p : ℤ) ∣ g i j
    · have h0 : inertCredit p g = 0 := by
        unfold inertCredit
        rw [if_neg fun h => h.2 hu]
      rw [h0, add_zero]
      unfold primeCredit
      rw [if_pos hu]
      exact split_credit (Finset.ne_of_mem_erase hp)
        (RootDeterminant.additiveCubes_of_sortedRootGrid hg) (by simpa using hu)
    · have h0 : primeCredit p g = 0 := by
        unfold primeCredit
        rw [if_neg hu]
      rw [h0, zero_add]
      exact inertCredit_dvd hg pp

/-- The inert credit is taken out of the residual `Δ / M`. -/
theorem inertBonus_dvd_residual {g : Grid ℤ} : inertBonus g ∣ ResidualGapProduct.residual g := by
  unfold ResidualGapProduct.residual awayResidual inertBonus
  refine dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ ?_) _
  unfold inertCredit
  split_ifs with h
  · have hn : primeCredit p g = 0 := by
      unfold primeCredit
      rw [if_neg h.2]
    rw [hn]
    omega
  · exact Nat.zero_le _

/-- After removing the inert nonunit credit, the residual still exceeds `5 · 10²⁵`. -/
theorem improved_residual {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ r : ℤ, ResidualGapProduct.residual g = inertBonus g * r ∧ 5 * 10 ^ 25 < r := by
  obtain ⟨r, hr⟩ := inertBonus_dvd_residual (g := g)
  refine ⟨r, hr, ?_⟩
  have h := RootHeightCredit.uniform_residual_bound hg (improved_dvd hg)
  rw [gapProduct_eq hg, hr] at h
  have hpos : 0 < creditProduct g * inertBonus g :=
    mul_pos (creditProduct_pos g) (inertBonus_pos g)
  have h' : 5 * 10 ^ 25 * (creditProduct g * inertBonus g) < r * (creditProduct g * inertBonus g) :=
    h.trans_eq (by ring)
  exact lt_of_mul_lt_mul_right h' hpos.le

/-- The inert credit is at least the gap-only row and column credits, capped by `v_p(Δ)`. -/
theorem gap_le_inertCredit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (h2 : p % 3 = 2) (hn : ∃ i j, (p : ℤ) ∣ g i j) (π : Equiv.Perm (Fin 3)) :
    min (rowGapVal p g (π 0) (π 1) - 2 * (rowGapVal p g (π 0) (π 1) / 3) +
        (rowGapVal p g (π 1) (π 2) - 2 * (rowGapVal p g (π 1) (π 2) / 3)))
      (padicValInt p (SixGaps.gapProduct g)) ≤ inertCredit p g ∧
    min (colGapVal p g (π 0) (π 1) - 2 * (colGapVal p g (π 0) (π 1) / 3) +
        (colGapVal p g (π 1) (π 2) - 2 * (colGapVal p g (π 1) (π 2) / 3)))
      (padicValInt p (SixGaps.gapProduct g)) ≤ inertCredit p g := by
  obtain ⟨i, j, hij⟩ := hn
  unfold inertCredit
  rw [if_pos ⟨h2, fun hu => hu i j hij⟩]
  have hm := permMin_le_nonunitCredit (g := g) (p := p) π
  exact ⟨min_le_min_right _ ((gap_le_permMin h2 hg π).trans hm.1),
    min_le_min_right _ ((gap_le_permMin h2 (AxialSearch.transpose_grid hg) π).trans hm.2)⟩

theorem one_le_of_pair {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (h2 : p % 3 = 2) (hn : ∃ i j, (p : ℤ) ∣ g i j)
    (hΔ : 1 ≤ padicValInt p (SixGaps.gapProduct g)) (π : Equiv.Perm (Fin 3))
    (h1 : 1 ≤ rowGapVal p g (π 0) (π 1) ∨ 1 ≤ colGapVal p g (π 0) (π 1)) :
    1 ≤ inertCredit p g := by
  have h := gap_le_inertCredit hg h2 hn π
  rcases h1 with h1 | h1 <;> omega

/-- At every inert prime dividing `Δ` and a root, at least one factor `p` is credited. -/
theorem one_le_inertCredit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (h2 : p % 3 = 2) (hn : ∃ i j, (p : ℤ) ∣ g i j) (hd : (p : ℤ) ∣ SixGaps.gapProduct g) :
    1 ≤ inertCredit p g := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have one {z : ℤ} (hz : z ≠ 0) (h : (p : ℤ) ∣ z) : 1 ≤ padicValInt p z :=
    ((padicValInt_dvd_iff 1 z).mp (by simpa using h)).resolve_left hz
  have hΔ := one (gapProduct_pos hg).ne' hd
  have q01 : (Equiv.refl (Fin 3)) 0 = 0 ∧ (Equiv.refl (Fin 3)) 1 = 1 := ⟨rfl, rfl⟩
  have q02 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have q12 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
  unfold SixGaps.gapProduct at hd
  rcases pp.dvd_or_dvd hd with hr | hc
  · obtain ⟨s, -, hs⟩ := (Prime.dvd_finsetProd_iff pp _).mp hr
    have hv := one (gap_pos hg s).1.ne' hs
    fin_cases s
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.refl _) (Or.inl (by rw [q01.1, q01.2]; exact hv))
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.swap 1 2) (Or.inl (by rw [q02.1, q02.2]; exact hv))
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.swap 0 1 * Equiv.swap 1 2)
        (Or.inl (by rw [q12.1, q12.2]; exact hv))
  · obtain ⟨s, -, hs⟩ := (Prime.dvd_finsetProd_iff pp _).mp hc
    have hv := one (gap_pos hg s).2.ne' hs
    fin_cases s
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.refl _) (Or.inr (by rw [q01.1, q01.2]; exact hv))
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.swap 1 2) (Or.inr (by rw [q02.1, q02.2]; exact hv))
    · exact one_le_of_pair hg h2 hn hΔ (Equiv.swap 0 1 * Equiv.swap 1 2)
        (Or.inr (by rw [q12.1, q12.2]; exact hv))

#print axioms diff_val
#print axioms mixed_dvd
#print axioms rows_dvd
#print axioms cols_dvd
#print axioms dd_dvd
#print axioms nonunitCredit_dvd
#print axioms gap_rows_dvd
#print axioms gap_cols_dvd
#print axioms improved_dvd
#print axioms inertBonus_dvd_residual
#print axioms improved_residual
#print axioms gap_le_inertCredit
#print axioms one_le_inertCredit

end OMA.SemiMagicCubes.NonunitGapDeterminant

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) against the README import order
extended by `SplitGapDeterminant ThreeGapDeterminant AllGapDeterminant SparseGapCompletion
RootHeightCredit ResidualGapProduct NonunitGapDeterminant`: exit 0, no warnings; every axiom
report lists only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `native_decide`
or new axioms.

Proved for every sorted integer root grid and every prime `p ≡ 2 (mod 3)`, with no unit
hypothesis: the valuation identity `diff_val`, the permutation bounds `rows_dvd`, `cols_dvd`,
`dd_dvd` and `nonunitCredit_dvd`, the gap-only bounds `gap_rows_dvd` and `gap_cols_dvd`, and at
least one credited factor at every such prime dividing `Δ` and a root (`one_le_inertCredit`).
Globally: `M · inertBonus ∣ D`, `inertBonus ∣ Δ / M`, and the residual after both exceeds
`5 · 10²⁵`.  Primes `p ≡ 1 (mod 3)` dividing a root still get no credit.
-/
