import RootDeterminantDivisibility

/-!
# Credited gap factors in the root determinant

`global_descent_determinant.md` ("Divisor from compatible roots of unity") credits, at a prime
`p ≠ 3` with unit roots, the full `p`-power of every colliding row gap and every colliding column
gap, and claims that their product divides `D = det X`.  Write `Aᵢ = x_i0³`, `Bⱼ = x_0j³ − x_00³`,
so `x_ij³ = Aᵢ + Bⱼ`, and `vdm` for the product of the three differences of a triple.

Power grids (all collision patterns at once):

* `det_power_grid`: `vdm A · vdm B ∣ det ((Aᵢ + Bⱼ)^E)` over `ℤ`, for every `E`: the row
  divided differences of `T^E` (`dd₁`, `dd₂`) and then the column divided differences of three
  integer polynomials (`vdm_dvd_det_eval`).
* `credit_of_power`: if `c · xᵢⱼ ≡ d · (Aᵢ + Bⱼ)^E (mod p^N)` with `c` a `p`-unit, every power
  `p^v ≤ p^N` dividing `vdm A · vdm B` divides `det X`.
* `inert_credit`: at `p ≡ 2 (mod 3)` with all nine roots `p`-units, `p` to the sum of the six gap
  valuations divides `det X` (`3E ≡ 1 mod φ(p^N)` gives `x ≡ (x³)^E`).  Gaps prime to `p` have
  `v_p = 0`, so this is the note's credited product `M` at `p`, with no pattern excluded.
* `common_residue_credit`: the same at any prime `p ≠ 3` when all nine roots are congruent to one
  `p`-unit (`one_add_cube_root`, exponent inverse to 3 modulo `p^(N−1)` on `1 + pℤ`);
  `twisted_common_residue_credit` after twisting rows and columns by cube roots of unity modulo
  `p^N`, as for proportional rows and columns at a split prime.

Weighted Newton reduction (partial patterns at split primes):

* `row_identity`: over any commutative ring, `(∏ⱼ Qⱼ) · det X = G₁ G₂ (G₁ − G₂) · det N` for
  `Qⱼ = q(x₀ⱼ,x₁ⱼ) q(x₀ⱼ,x₂ⱼ) q(x₁ⱼ,x₂ⱼ)`, `q(a,b) = a² + ab + b²`.
* `row_credit_mod`, `row_col_credit_mod` (exact cases `row_credit`, `row_col_credit`,
  `col_row_credit`) and `twisted_row_credit`, `twisted_row_col_credit`: all row pairs, plus one
  column pair, credited when `p` divides none of the `q`s; `q_not_dvd_of_congr` and
  `q_not_dvd_of_gap` supply that hypothesis once colliding pairs are congruent.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims RootDeterminantDivisibility CompatibleGapDeterminant`.
-/

namespace OMA.SemiMagicCubes.CompatibleGap

open Matrix RootDeterminant

/-! ## The row identity -/

section Ring

variable {R : Type*} [CommRing R]

/-- `a² + ab + b²`, so that `(a − b) q(a, b) = a³ − b³`. -/
def q (a b : R) : R := a ^ 2 + a * b + b ^ 2

theorem q_comm (a b : R) : q a b = q b a := by unfold q; ring

theorem sub_mul_q (a b : R) : (a - b) * q a b = a ^ 3 - b ^ 3 := by unfold q; ring

/-- `q(x₀ⱼ,x₁ⱼ) q(x₀ⱼ,x₂ⱼ) q(x₁ⱼ,x₂ⱼ)`. -/
def colWeight (X : Matrix (Fin 3) (Fin 3) R) (j : Fin 3) : R :=
  q (X 0 j) (X 1 j) * q (X 0 j) (X 2 j) * q (X 1 j) (X 2 j)

/-- Rows after the Newton steps, with the column weights cleared. -/
def newtonRows (X : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r j =>
    ![colWeight X j * X 0 j, q (X 0 j) (X 2 j) * q (X 1 j) (X 2 j), X 0 j + X 1 j + X 2 j] r

/-- Replacing row `k` by `(row k + c · row i) / p`, over any commutative ring. -/
theorem det_row_op' {X : Matrix (Fin 3) (Fin 3) R} {i k : Fin 3} (hik : k ≠ i) {c p : R}
    {T : Fin 3 → R} (hT : ∀ m, X k m + c * X i m = p * T m) :
    X.det = p * (X.updateRow k T).det := by
  have e : X k + c • X i = p • T := funext fun m => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hT m
  rw [← det_updateRow_smul, ← e, det_updateRow_add_smul_self X hik c]

theorem row_identity (X : Matrix (Fin 3) (Fin 3) R) {G₁ G₂ : R}
    (h₁ : ∀ j, X 1 j ^ 3 - X 0 j ^ 3 = G₁) (h₂ : ∀ j, X 2 j ^ 3 - X 0 j ^ 3 = G₂) :
    (∏ j, colWeight X j) * X.det = G₁ * G₂ * (G₁ - G₂) * (newtonRows X).det := by
  set Y : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => colWeight X j * X i j with hY
  have e0 : Y.det = (∏ j, colWeight X j) * X.det := det_mul_row _ _
  rw [← e0]
  have s1 := det_row_op' (X := Y) (i := 0) (k := 1) (by decide) (c := -1) (p := G₁)
    (T := fun j => q (X 0 j) (X 2 j) * q (X 1 j) (X 2 j)) (fun m => by
      simp only [hY, of_apply, colWeight, q]
      linear_combination (X 0 m ^ 2 + X 0 m * X 2 m + X 2 m ^ 2) *
        (X 1 m ^ 2 + X 1 m * X 2 m + X 2 m ^ 2) * h₁ m)
  set Y₁ := Y.updateRow 1 (fun j => q (X 0 j) (X 2 j) * q (X 1 j) (X 2 j)) with hY₁
  have s2 := det_row_op' (X := Y₁) (i := 0) (k := 2) (by decide) (c := -1) (p := G₂)
    (T := fun j => q (X 0 j) (X 1 j) * q (X 1 j) (X 2 j)) (fun m => by
      rw [hY₁, updateRow_ne (show (2 : Fin 3) ≠ 1 by decide),
        updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
      simp only [hY, of_apply, colWeight, q]
      linear_combination (X 0 m ^ 2 + X 0 m * X 1 m + X 1 m ^ 2) *
        (X 1 m ^ 2 + X 1 m * X 2 m + X 2 m ^ 2) * h₂ m)
  set Y₂ := Y₁.updateRow 2 (fun j => q (X 0 j) (X 1 j) * q (X 1 j) (X 2 j)) with hY₂
  have s3 := det_row_op' (X := Y₂) (i := 1) (k := 2) (by decide) (c := -1) (p := G₁ - G₂)
    (T := fun j => X 0 j + X 1 j + X 2 j) (fun m => by
      rw [hY₂, updateRow_self, updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hY₁,
        updateRow_self]
      simp only [q]
      linear_combination (X 0 m + X 1 m + X 2 m) * h₁ m - (X 0 m + X 1 m + X 2 m) * h₂ m)
  have r0 (j : Fin 3) : Y₂.updateRow 2 (fun j => X 0 j + X 1 j + X 2 j) 0 j =
      newtonRows X 0 j := by
    rw [updateRow_ne (show (0 : Fin 3) ≠ 2 by decide), hY₂,
      updateRow_ne (show (0 : Fin 3) ≠ 2 by decide), hY₁,
      updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
    simp [hY, newtonRows]
  have r1 (j : Fin 3) : Y₂.updateRow 2 (fun j => X 0 j + X 1 j + X 2 j) 1 j =
      newtonRows X 1 j := by
    rw [updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hY₂,
      updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hY₁, updateRow_self]
    simp [newtonRows]
  have r2 (j : Fin 3) : Y₂.updateRow 2 (fun j => X 0 j + X 1 j + X 2 j) 2 j =
      newtonRows X 2 j := by
    rw [updateRow_self]
    simp [newtonRows]
  have hN : Y₂.updateRow 2 (fun j => X 0 j + X 1 j + X 2 j) = newtonRows X := by
    ext r j
    fin_cases r
    exacts [r0 j, r1 j, r2 j]
  rw [s1, s2, s3, hN]
  ring

end Ring

/-! ## Credit at a prime -/

variable {X : Matrix (Fin 3) (Fin 3) ℤ}

theorem isCoprime_prod {p : ℤ} (hp : Prime p) {f : Fin 3 → ℤ} (h : ∀ j, ¬ p ∣ f j) (e : ℕ) :
    IsCoprime (p ^ e) (∏ j, f j) := by
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd hp]
  intro hd
  obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp _).mp hd
  exact h j hj

/-- `row_identity` for integers whose cube relations hold only modulo `n`. -/
theorem identity_mod {n : ℕ} (X : Matrix (Fin 3) (Fin 3) ℤ) {G₁ G₂ : ℤ}
    (h₁ : ∀ j, (n : ℤ) ∣ X 1 j ^ 3 - X 0 j ^ 3 - G₁) (h₂ : ∀ j, (n : ℤ) ∣ X 2 j ^ 3 - X 0 j ^ 3 - G₂) :
    (n : ℤ) ∣ (∏ j, colWeight X j) * X.det - G₁ * G₂ * (G₁ - G₂) * (newtonRows X).det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  set f := Int.castRingHom (ZMod n)
  have rel (k : Fin 3) {G : ℤ} (hk : ∀ j, (n : ℤ) ∣ X k j ^ 3 - X 0 j ^ 3 - G) (j : Fin 3) :
      f.mapMatrix X k j ^ 3 - f.mapMatrix X 0 j ^ 3 = f G := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (hk j)
    simp only [RingHom.mapMatrix_apply, map_apply, f, eq_intCast]
    push_cast at this
    linear_combination this
  have hY := row_identity (f.mapMatrix X) (rel 1 h₁) (rel 2 h₂)
  have cw (j : Fin 3) : colWeight (f.mapMatrix X) j = f (colWeight X j) := by
    simp [colWeight, q, f]
  have nr : newtonRows (f.mapMatrix X) = f.mapMatrix (newtonRows X) := by
    ext r j
    fin_cases r <;> simp [newtonRows, colWeight, q, f]
  rw [nr, ← RingHom.map_det, ← RingHom.map_det] at hY
  simp only [cw, ← map_prod] at hY
  simp only [f, eq_intCast] at hY
  simp only [Int.cast_sub, Int.cast_mul]
  linear_combination hY

theorem dvd_sub_rev {p : ℤ} {e : ℕ} {G₁ G₂ : ℤ} (h : p ^ e ∣ G₂ - G₁) : p ^ e ∣ G₁ - G₂ := by
  rw [show G₁ - G₂ = -(G₂ - G₁) by ring]
  exact (dvd_neg).mpr h

/-- Rows with cube gaps `G₁, G₂` from row 0 modulo `p ^ N`: `p^(e₁+e₂+e₃) ∣ det X` when
`p ^ e` divides `G₁, G₂, G₂ − G₁`, `e₁ + e₂ + e₃ ≤ N`, and `p` divides no column weight. -/
theorem row_credit_mod {p : ℕ} (hp : p.Prime) {N : ℕ} {G₁ G₂ : ℤ}
    (h₁ : ∀ j, (p : ℤ) ^ N ∣ X 1 j ^ 3 - X 0 j ^ 3 - G₁)
    (h₂ : ∀ j, (p : ℤ) ^ N ∣ X 2 j ^ 3 - X 0 j ^ 3 - G₂) (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight X j)
    {e₁ e₂ e₃ : ℕ} (d₁ : (p : ℤ) ^ e₁ ∣ G₁) (d₂ : (p : ℤ) ^ e₂ ∣ G₂)
    (d₃ : (p : ℤ) ^ e₃ ∣ G₂ - G₁) (hN : e₁ + e₂ + e₃ ≤ N) :
    (p : ℤ) ^ (e₁ + e₂ + e₃) ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hid := identity_mod (n := p ^ N) X (G₁ := G₁) (G₂ := G₂) (by push_cast; exact h₁)
    (by push_cast; exact h₂)
  push_cast at hid
  have hd : (p : ℤ) ^ (e₁ + e₂ + e₃) ∣ G₁ * G₂ * (G₁ - G₂) * (newtonRows X).det := by
    rw [pow_add, pow_add]
    exact Dvd.dvd.mul_right (mul_dvd_mul (mul_dvd_mul d₁ d₂) (dvd_sub_rev d₃)) _
  have : (p : ℤ) ^ (e₁ + e₂ + e₃) ∣ (∏ j, colWeight X j) * X.det := by
    simpa using dvd_add ((pow_dvd_pow _ hN).trans hid) hd
  exact (isCoprime_prod pp hq _).dvd_of_dvd_mul_left this

/-- `row_credit_mod` together with one column pair `j, l` whose cube gap is `H` modulo `p ^ N`,
credited at `p ^ f`, when `p` also divides none of that pair's `q`s. -/
theorem row_col_credit_mod {p : ℕ} (hp : p.Prime) {N : ℕ} {G₁ G₂ H : ℤ}
    (h₁ : ∀ j, (p : ℤ) ^ N ∣ X 1 j ^ 3 - X 0 j ^ 3 - G₁)
    (h₂ : ∀ j, (p : ℤ) ^ N ∣ X 2 j ^ 3 - X 0 j ^ 3 - G₂) (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight X j)
    {j l : Fin 3} (hjl : l ≠ j) (hH : ∀ i, (p : ℤ) ^ N ∣ X i l ^ 3 - X i j ^ 3 - H)
    (hr : ∀ i, ¬ (p : ℤ) ∣ q (X i l) (X i j)) {e₁ e₂ e₃ f : ℕ} (d₁ : (p : ℤ) ^ e₁ ∣ G₁)
    (d₂ : (p : ℤ) ^ e₂ ∣ G₂) (d₃ : (p : ℤ) ^ e₃ ∣ G₂ - G₁) (df : (p : ℤ) ^ f ∣ H)
    (hN : e₁ + e₂ + e₃ + f ≤ N) : (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hid := identity_mod (n := p ^ N) X (G₁ := G₁) (G₂ := G₂) (by push_cast; exact h₁)
    (by push_cast; exact h₂)
  push_cast at hid
  have hfN : (p : ℤ) ^ f ∣ (p : ℤ) ^ N := pow_dvd_pow _ (by omega)
  -- the two columns agree modulo `p ^ f` in every row
  have hcol (i : Fin 3) : (p : ℤ) ^ f ∣ X i l - X i j := by
    have e := sub_mul_q (X i l) (X i j)
    have hc : IsCoprime ((p : ℤ) ^ f) (q (X i l) (X i j)) :=
      ((Prime.coprime_iff_not_dvd pp).mpr (hr i)).pow_left
    apply hc.dvd_of_dvd_mul_right
    rw [e, show X i l ^ 3 - X i j ^ 3 = (X i l ^ 3 - X i j ^ 3 - H) + H by ring]
    exact dvd_add (hfN.trans (hH i)) df
  have hz (i : Fin 3) : ((X i j : ℤ) : ZMod (p ^ f)) = ((X i l : ℤ) : ZMod (p ^ f)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by exact_mod_cast hcol i)
  have hNr (r : Fin 3) : (p : ℤ) ^ f ∣ newtonRows X r l - newtonRows X r j := by
    have : ((newtonRows X r j : ℤ) : ZMod (p ^ f)) = ((newtonRows X r l : ℤ) : ZMod (p ^ f)) := by
      fin_cases r <;> simp [newtonRows, colWeight, q, hz 0, hz 1, hz 2]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this
  choose V hV using hNr
  have hdet := det_col_op (X := newtonRows X) (p := (p : ℤ) ^ f) (c := -1) hjl (V := V)
    (fun m => by linarith [hV m])
  have hd : (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ G₁ * G₂ * (G₁ - G₂) * (newtonRows X).det := by
    rw [hdet, pow_add, pow_add, pow_add, ← mul_assoc]
    exact Dvd.dvd.mul_right
      (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul d₁ d₂) (dvd_sub_rev d₃)) (dvd_refl _)) _
  have : (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ (∏ j, colWeight X j) * X.det := by
    simpa using dvd_add ((pow_dvd_pow _ hN).trans hid) hd
  exact (isCoprime_prod pp hq _).dvd_of_dvd_mul_left this

theorem dvd_cube_rel (h : AdditiveCubes X) (n : ℤ) (k : Fin 3) (j : Fin 3) :
    n ∣ X k j ^ 3 - X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) := by
  rw [show X k j ^ 3 - X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) = 0 by linarith [h k j]]
  exact dvd_zero _

/-- Exact rows: `p^(e₁+e₂+e₃) ∣ det X` from the three row gaps, when `p` divides no column
weight. -/
theorem row_credit {p : ℕ} (hp : p.Prime) (h : AdditiveCubes X)
    (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight X j) {e₁ e₂ e₃ : ℕ}
    (h₁ : (p : ℤ) ^ e₁ ∣ X 1 0 ^ 3 - X 0 0 ^ 3) (h₂ : (p : ℤ) ^ e₂ ∣ X 2 0 ^ 3 - X 0 0 ^ 3)
    (h₃ : (p : ℤ) ^ e₃ ∣ X 2 0 ^ 3 - X 1 0 ^ 3) : (p : ℤ) ^ (e₁ + e₂ + e₃) ∣ X.det :=
  row_credit_mod hp (N := e₁ + e₂ + e₃) (dvd_cube_rel h _ 1) (dvd_cube_rel h _ 2) hq h₁ h₂
    (by simpa using h₃) le_rfl

/-- Exact rows as in `row_credit`, plus one column pair `j, l` at its own power `p^f`, when `p`
also divides none of that pair's `q`s. -/
theorem row_col_credit {p : ℕ} (hp : p.Prime) (h : AdditiveCubes X)
    (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight X j) {j l : Fin 3} (hjl : l ≠ j)
    (hr : ∀ i, ¬ (p : ℤ) ∣ q (X i l) (X i j)) {e₁ e₂ e₃ f : ℕ}
    (h₁ : (p : ℤ) ^ e₁ ∣ X 1 0 ^ 3 - X 0 0 ^ 3) (h₂ : (p : ℤ) ^ e₂ ∣ X 2 0 ^ 3 - X 0 0 ^ 3)
    (h₃ : (p : ℤ) ^ e₃ ∣ X 2 0 ^ 3 - X 1 0 ^ 3) (hH : (p : ℤ) ^ f ∣ X 0 l ^ 3 - X 0 j ^ 3) :
    (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ X.det :=
  row_col_credit_mod hp (N := e₁ + e₂ + e₃ + f) (dvd_cube_rel h _ 1) (dvd_cube_rel h _ 2) hq hjl
    (fun i => by
      rw [show X i l ^ 3 - X i j ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3) = 0 by
        linarith [h.rect i 0 j l]]
      exact dvd_zero _) hr h₁ h₂ (by simpa using h₃) hH le_rfl

/-- Weights of the rows: the column weights of the transpose. -/
def rowWeight (X : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) : ℤ :=
  q (X i 0) (X i 1) * q (X i 0) (X i 2) * q (X i 1) (X i 2)

/-- The transpose of `row_col_credit`: all column pairs and one row pair `i < k`. -/
theorem col_row_credit {p : ℕ} (hp : p.Prime) (h : AdditiveCubes X)
    (hq : ∀ i, ¬ (p : ℤ) ∣ rowWeight X i) {i k : Fin 3} (hik : k ≠ i)
    (hr : ∀ j, ¬ (p : ℤ) ∣ q (X k j) (X i j)) {e₁ e₂ e₃ f : ℕ}
    (h₁ : (p : ℤ) ^ e₁ ∣ X 0 1 ^ 3 - X 0 0 ^ 3) (h₂ : (p : ℤ) ^ e₂ ∣ X 0 2 ^ 3 - X 0 0 ^ 3)
    (h₃ : (p : ℤ) ^ e₃ ∣ X 0 2 ^ 3 - X 0 1 ^ 3) (hG : (p : ℤ) ^ f ∣ X k 0 ^ 3 - X i 0 ^ 3) :
    (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ X.det := by
  rw [← det_transpose]
  exact row_col_credit hp h.transpose (fun j => by simpa [colWeight, rowWeight] using hq j) hik
    (fun j => by simpa using hr j) (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    (by simpa using hG)

/-! ## When the weights are units -/

/-- At any prime `p ≠ 3`, `q(a, b)` is prime to `p` for congruent units. -/
theorem q_not_dvd_of_congr {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) {x y : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (hxy : (p : ℤ) ∣ y - x) : ¬ (p : ℤ) ∣ q x y := by
  intro hd
  obtain ⟨c, hc⟩ := hxy
  obtain rfl : y = x + p * c := by linarith
  have e : q x (x + p * c) = 3 * x ^ 2 + p * (3 * x * c + p * c ^ 2) := by unfold q; ring
  rw [e] at hd
  have h3 : (p : ℤ) ∣ 3 * x ^ 2 := (dvd_add_left (dvd_mul_right _ _)).mp hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases pp.dvd_or_dvd h3 with h | h
  · have : p ∣ 3 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this
    exact hp3 this
  · exact hx (pp.dvd_of_dvd_pow h)

/-- `q(a, b)` is prime to `p` when the cube gap `a³ − b³` is. -/
theorem q_not_dvd_of_gap {p x y : ℤ} (h : ¬ p ∣ x ^ 3 - y ^ 3) : ¬ p ∣ q x y := fun hd =>
  h (sub_mul_q x y ▸ dvd_mul_of_dvd_right hd _)

/-! ## Twisting by cube roots of unity (split primes) -/

/-- Row `i` multiplied by `w i` and column `j` by `w' j`. -/
def twist (w w' : Fin 3 → ℤ) (X : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => w i * w' j * X i j

theorem det_twist (w w' : Fin 3 → ℤ) (X : Matrix (Fin 3) (Fin 3) ℤ) :
    (twist w w' X).det = (∏ i, w i) * (∏ j, w' j) * X.det := by
  have e : twist w w' X = Matrix.of fun i j => w i * (Matrix.of fun i j => w' j * X i j) i j := by
    ext i j
    simp [twist, mul_assoc]
  rw [e, det_mul_column, det_mul_row, mul_assoc]

/-- Twisting by cube roots of unity modulo `n` keeps every cube modulo `n`. -/
theorem twist_cube {n : ℤ} {w w' : Fin 3 → ℤ} (hw : ∀ i, n ∣ w i ^ 3 - 1)
    (hw' : ∀ j, n ∣ w' j ^ 3 - 1) (i j : Fin 3) : n ∣ twist w w' X i j ^ 3 - X i j ^ 3 := by
  have e : twist w w' X i j ^ 3 - X i j ^ 3 =
      ((w i ^ 3 - 1) * w' j ^ 3 + (w' j ^ 3 - 1)) * X i j ^ 3 := by
    simp only [twist, of_apply]
    ring
  rw [e]
  exact Dvd.dvd.mul_right (dvd_add (Dvd.dvd.mul_right (hw i) _) (hw' j)) _

theorem not_dvd_prod {p : ℤ} (hp : Prime p) {v : Fin 3 → ℤ} (h : ∀ i, ¬ p ∣ v i) :
    ¬ p ∣ ∏ i, v i := fun hd => by
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp _).mp hd
  exact h i hi

/-- The note's credit at a split prime: rows and columns twisted by cube roots of unity modulo
`p ^ N` (so that colliding rows and columns become congruent), all row gaps and one column pair
credited simultaneously. -/
theorem twisted_row_col_credit {p : ℕ} (hp : p.Prime) (h : AdditiveCubes X) {N : ℕ}
    {w w' : Fin 3 → ℤ} (hw : ∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1) (hw' : ∀ j, (p : ℤ) ^ N ∣ w' j ^ 3 - 1)
    (hwu : ∀ i, ¬ (p : ℤ) ∣ w i) (hwu' : ∀ j, ¬ (p : ℤ) ∣ w' j)
    (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight (twist w w' X) j) {j l : Fin 3} (hjl : l ≠ j)
    (hr : ∀ i, ¬ (p : ℤ) ∣ q (twist w w' X i l) (twist w w' X i j)) {e₁ e₂ e₃ f : ℕ}
    (d₁ : (p : ℤ) ^ e₁ ∣ X 1 0 ^ 3 - X 0 0 ^ 3) (d₂ : (p : ℤ) ^ e₂ ∣ X 2 0 ^ 3 - X 0 0 ^ 3)
    (d₃ : (p : ℤ) ^ e₃ ∣ X 2 0 ^ 3 - X 1 0 ^ 3) (df : (p : ℤ) ^ f ∣ X 0 l ^ 3 - X 0 j ^ 3)
    (hN : e₁ + e₂ + e₃ + f ≤ N) : (p : ℤ) ^ (e₁ + e₂ + e₃ + f) ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have tc := twist_cube (X := X) hw hw'
  have rel (k : Fin 3) (j : Fin 3) : (p : ℤ) ^ N ∣
      twist w w' X k j ^ 3 - twist w w' X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) := by
    rw [show twist w w' X k j ^ 3 - twist w w' X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) =
      (twist w w' X k j ^ 3 - X k j ^ 3) - (twist w w' X 0 j ^ 3 - X 0 j ^ 3) by
        linarith [h k j]]
    exact dvd_sub (tc k j) (tc 0 j)
  have hH (i : Fin 3) : (p : ℤ) ^ N ∣
      twist w w' X i l ^ 3 - twist w w' X i j ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3) := by
    rw [show twist w w' X i l ^ 3 - twist w w' X i j ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3) =
      (twist w w' X i l ^ 3 - X i l ^ 3) - (twist w w' X i j ^ 3 - X i j ^ 3) by
        linarith [h.rect i 0 j l]]
    exact dvd_sub (tc i l) (tc i j)
  have ht := row_col_credit_mod hp (rel 1) (rel 2) hq hjl hH hr d₁ d₂ (by simpa using d₃) df hN
  rw [det_twist] at ht
  have hc : IsCoprime ((p : ℤ) ^ (e₁ + e₂ + e₃ + f)) ((∏ i, w i) * ∏ j, w' j) := by
    apply IsCoprime.pow_left
    rw [Prime.coprime_iff_not_dvd pp]
    intro hd
    rcases pp.dvd_or_dvd hd with hd | hd
    · exact not_dvd_prod pp hwu hd
    · exact not_dvd_prod pp hwu' hd
  exact hc.dvd_of_dvd_mul_left ht

/-- The rows-only twisted credit. -/
theorem twisted_row_credit {p : ℕ} (hp : p.Prime) (h : AdditiveCubes X) {N : ℕ}
    {w : Fin 3 → ℤ} (hw : ∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1) (hwu : ∀ i, ¬ (p : ℤ) ∣ w i)
    (hq : ∀ j, ¬ (p : ℤ) ∣ colWeight (twist w 1 X) j) {e₁ e₂ e₃ : ℕ}
    (d₁ : (p : ℤ) ^ e₁ ∣ X 1 0 ^ 3 - X 0 0 ^ 3) (d₂ : (p : ℤ) ^ e₂ ∣ X 2 0 ^ 3 - X 0 0 ^ 3)
    (d₃ : (p : ℤ) ^ e₃ ∣ X 2 0 ^ 3 - X 1 0 ^ 3) (hN : e₁ + e₂ + e₃ ≤ N) :
    (p : ℤ) ^ (e₁ + e₂ + e₃) ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have tc := twist_cube (X := X) (w' := 1) hw (fun j => by simp)
  have rel (k : Fin 3) (j : Fin 3) : (p : ℤ) ^ N ∣
      twist w 1 X k j ^ 3 - twist w 1 X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) := by
    rw [show twist w 1 X k j ^ 3 - twist w 1 X 0 j ^ 3 - (X k 0 ^ 3 - X 0 0 ^ 3) =
      (twist w 1 X k j ^ 3 - X k j ^ 3) - (twist w 1 X 0 j ^ 3 - X 0 j ^ 3) by
        linarith [h k j]]
    exact dvd_sub (tc k j) (tc 0 j)
  have ht := row_credit_mod hp (rel 1) (rel 2) hq d₁ d₂ (by simpa using d₃) hN
  rw [det_twist] at ht
  simp only [Pi.one_apply, Finset.prod_const_one, mul_one] at ht
  have hc : IsCoprime ((p : ℤ) ^ (e₁ + e₂ + e₃)) (∏ i, w i) :=
    ((Prime.coprime_iff_not_dvd pp).mpr (not_dvd_prod pp hwu)).pow_left
  exact hc.dvd_of_dvd_mul_left ht

/-! ## Power grids: one polynomial in every cell -/

section Power

variable {R : Type*} [CommRing R]

/-- First divided difference of `T^k`: `y^k − x^k = (y − x) · dd₁ k x y`. -/
def dd₁ : ℕ → R → R → R
  | 0, _, _ => 0
  | k + 1, x, y => x * dd₁ k x y + y ^ k

/-- Second divided difference of `T^k`. -/
def dd₂ : ℕ → R → R → R → R
  | 0, _, _, _ => 0
  | k + 1, x, y, z => x * dd₂ k x y z + dd₁ k y z

theorem pow_sub_pow_dd₁ (k : ℕ) (x y : R) : y ^ k - x ^ k = (y - x) * dd₁ k x y := by
  induction k with
  | zero => simp [dd₁]
  | succ k ih =>
    simp only [dd₁]
    linear_combination x * ih

theorem dd₁_sub_dd₁ (k : ℕ) (x y z : R) : dd₁ k x z - dd₁ k x y = (z - y) * dd₂ k x y z := by
  induction k with
  | zero => simp [dd₁, dd₂]
  | succ k ih =>
    simp only [dd₁, dd₂]
    linear_combination x * ih + pow_sub_pow_dd₁ k y z

theorem map_dd₁ {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x y : R) :
    f (dd₁ k x y) = dd₁ k (f x) (f y) := by
  induction k with
  | zero => simp [dd₁]
  | succ k ih => simp [dd₁, ih]

theorem map_dd₂ {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (x y z : R) :
    f (dd₂ k x y z) = dd₂ k (f x) (f y) (f z) := by
  induction k with
  | zero => simp [dd₂]
  | succ k ih => simp [dd₂, ih, map_dd₁]

end Power

/-- First divided difference of an integer polynomial, coefficientwise. -/
def pdd₁ (P : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * dd₁ i x y

/-- Second divided difference of an integer polynomial, coefficientwise. -/
def pdd₂ (P : Polynomial ℤ) (x y z : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * dd₂ i x y z

theorem eval_sub_eval (P : Polynomial ℤ) (x y : ℤ) :
    P.eval y - P.eval x = (y - x) * pdd₁ P x y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib, pdd₁,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination P.coeff i * pow_sub_pow_dd₁ i x y

theorem pdd₁_sub (P : Polynomial ℤ) (x y z : ℤ) :
    pdd₁ P x z - pdd₁ P x y = (z - y) * pdd₂ P x y z := by
  rw [pdd₁, pdd₁, ← Finset.sum_sub_distrib, pdd₂, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination P.coeff i * dd₁_sub_dd₁ i x y z

/-- `(b₁ − b₀)(b₂ − b₀)(b₂ − b₁)`. -/
def vdm (b : Fin 3 → ℤ) : ℤ := (b 1 - b 0) * (b 2 - b 0) * (b 2 - b 1)

/-- The column Vandermonde divides the determinant of three polynomials at three nodes. -/
theorem vdm_dvd_det_eval (Q : Fin 3 → Polynomial ℤ) (b : Fin 3 → ℤ) :
    vdm b ∣ (Matrix.of fun r j => (Q r).eval (b j)).det := by
  set K : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun r j => (Q r).eval (b j) with hK
  have c1 := det_col_op (X := K) (p := b 1 - b 0) (c := -1) (j := 0) (l := 1) (by decide)
    (V := fun r => pdd₁ (Q r) (b 0) (b 1)) (fun m => by
      simp only [hK, of_apply]
      linear_combination eval_sub_eval (Q m) (b 0) (b 1))
  set K₁ := K.updateCol 1 (fun r => pdd₁ (Q r) (b 0) (b 1)) with hK₁
  have c2 := det_col_op (X := K₁) (p := b 2 - b 0) (c := -1) (j := 0) (l := 2) (by decide)
    (V := fun r => pdd₁ (Q r) (b 0) (b 2)) (fun m => by
      rw [hK₁, updateCol_ne (show (2 : Fin 3) ≠ 1 by decide),
        updateCol_ne (show (0 : Fin 3) ≠ 1 by decide)]
      simp only [hK, of_apply]
      linear_combination eval_sub_eval (Q m) (b 0) (b 2))
  set K₂ := K₁.updateCol 2 (fun r => pdd₁ (Q r) (b 0) (b 2)) with hK₂
  have c3 := det_col_op (X := K₂) (p := b 2 - b 1) (c := -1) (j := 1) (l := 2) (by decide)
    (V := fun r => pdd₂ (Q r) (b 0) (b 1) (b 2)) (fun m => by
      rw [hK₂, updateCol_self, updateCol_ne (show (1 : Fin 3) ≠ 2 by decide), hK₁,
        updateCol_self]
      linear_combination pdd₁_sub (Q m) (b 0) (b 1) (b 2))
  rw [c1, c2, c3]
  refine ⟨(K₂.updateCol 2 fun r => pdd₂ (Q r) (b 0) (b 1) (b 2)).det, ?_⟩
  unfold vdm
  ring

/-- Both Vandermondes divide `det ((Aᵢ + Bⱼ)^E)`, as a product. -/
theorem det_power_grid (A B : Fin 3 → ℤ) (E : ℕ) :
    vdm A * vdm B ∣ (Matrix.of fun i j => (A i + B j) ^ E).det := by
  set M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (A i + B j) ^ E with hM
  have s1 := det_row_op' (X := M) (i := 0) (k := 1) (by decide) (c := -1) (p := A 1 - A 0)
    (T := fun j => dd₁ E (A 0 + B j) (A 1 + B j)) (fun m => by
      simp only [hM, of_apply]
      linear_combination pow_sub_pow_dd₁ E (A 0 + B m) (A 1 + B m))
  set M₁ := M.updateRow 1 (fun j => dd₁ E (A 0 + B j) (A 1 + B j)) with hM₁
  have s2 := det_row_op' (X := M₁) (i := 0) (k := 2) (by decide) (c := -1) (p := A 2 - A 0)
    (T := fun j => dd₁ E (A 0 + B j) (A 2 + B j)) (fun m => by
      rw [hM₁, updateRow_ne (show (2 : Fin 3) ≠ 1 by decide),
        updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
      simp only [hM, of_apply]
      linear_combination pow_sub_pow_dd₁ E (A 0 + B m) (A 2 + B m))
  set M₂ := M₁.updateRow 2 (fun j => dd₁ E (A 0 + B j) (A 2 + B j)) with hM₂
  have s3 := det_row_op' (X := M₂) (i := 1) (k := 2) (by decide) (c := -1) (p := A 2 - A 1)
    (T := fun j => dd₂ E (A 0 + B j) (A 1 + B j) (A 2 + B j)) (fun m => by
      rw [hM₂, updateRow_self, updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hM₁,
        updateRow_self]
      linear_combination dd₁_sub_dd₁ E (A 0 + B m) (A 1 + B m) (A 2 + B m))
  open Polynomial in
  set Q : Fin 3 → Polynomial ℤ := ![(C (A 0) + X) ^ E, dd₁ E (C (A 0) + X) (C (A 1) + X),
    dd₂ E (C (A 0) + X) (C (A 1) + X) (C (A 2) + X)] with hQ
  have ev (t : ℤ) (u : ℤ) : (Polynomial.C u + Polynomial.X).eval t = u + t := by simp
  have r0 (j : Fin 3) : M₂.updateRow 2 (fun j => dd₂ E (A 0 + B j) (A 1 + B j) (A 2 + B j)) 0 j =
      (Q 0).eval (B j) := by
    rw [updateRow_ne (show (0 : Fin 3) ≠ 2 by decide), hM₂,
      updateRow_ne (show (0 : Fin 3) ≠ 2 by decide), hM₁,
      updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
    simp [hM, hQ]
  have r1 (j : Fin 3) : M₂.updateRow 2 (fun j => dd₂ E (A 0 + B j) (A 1 + B j) (A 2 + B j)) 1 j =
      (Q 1).eval (B j) := by
    rw [updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hM₂,
      updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hM₁, updateRow_self]
    have := map_dd₁ (Polynomial.evalRingHom (B j)) E (Polynomial.C (A 0) + Polynomial.X)
      (Polynomial.C (A 1) + Polynomial.X)
    simp only [Polynomial.coe_evalRingHom, ev] at this
    have q1 : Q 1 = dd₁ E (Polynomial.C (A 0) + Polynomial.X) (Polynomial.C (A 1) + Polynomial.X) :=
      rfl
    rw [q1, this]
  have r2 (j : Fin 3) : M₂.updateRow 2 (fun j => dd₂ E (A 0 + B j) (A 1 + B j) (A 2 + B j)) 2 j =
      (Q 2).eval (B j) := by
    rw [updateRow_self]
    have := map_dd₂ (Polynomial.evalRingHom (B j)) E (Polynomial.C (A 0) + Polynomial.X)
      (Polynomial.C (A 1) + Polynomial.X) (Polynomial.C (A 2) + Polynomial.X)
    simp only [Polynomial.coe_evalRingHom, ev] at this
    have q2 : Q 2 = dd₂ E (Polynomial.C (A 0) + Polynomial.X) (Polynomial.C (A 1) + Polynomial.X)
        (Polynomial.C (A 2) + Polynomial.X) := rfl
    rw [q2, this]
  have hN : M₂.updateRow 2 (fun j => dd₂ E (A 0 + B j) (A 1 + B j) (A 2 + B j)) =
      Matrix.of fun r j => (Q r).eval (B j) := by
    ext r j
    fin_cases r
    exacts [r0 j, r1 j, r2 j]
  obtain ⟨K, hK⟩ := vdm_dvd_det_eval Q B
  rw [s1, s2, s3, hN, hK]
  exact ⟨K, by unfold vdm; ring⟩

/-- Congruent entries, up to the scalars `c` and `d`, give congruent determinants. -/
theorem det_congr {n : ℕ} {Y : Matrix (Fin 3) (Fin 3) ℤ} {c d : ℤ}
    (h : ∀ i j, (n : ℤ) ∣ c * X i j - d * Y i j) : (n : ℤ) ∣ c ^ 3 * X.det - d ^ 3 * Y.det := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
  set f := Int.castRingHom (ZMod n)
  have e : f.mapMatrix (c • X) = f.mapMatrix (d • Y) := by
    ext i j
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (d * Y i j) (c * X i j) n).mpr (h i j)
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, f, eq_intCast]
    exact this.symm
  have := congrArg Matrix.det e
  rw [← RingHom.map_det, ← RingHom.map_det, det_smul, det_smul] at this
  simp only [Fintype.card_fin, f, eq_intCast] at this
  rw [Int.cast_sub, this, sub_self]

/-- If `c · xᵢⱼ ≡ d · (Aᵢ + Bⱼ)^E (mod p^N)` with `c` a `p`-unit, every `p`-power up to `p^N`
dividing `vdm A · vdm B` divides `det X`. -/
theorem credit_of_power {p : ℕ} (hp : p.Prime) {N : ℕ} {A B : Fin 3 → ℤ} {c d : ℤ} {E : ℕ}
    (hc : ¬ (p : ℤ) ∣ c) (h : ∀ i j, (p : ℤ) ^ N ∣ c * X i j - d * (A i + B j) ^ E) {v : ℕ}
    (hv : (p : ℤ) ^ v ∣ vdm A * vdm B) (hvN : v ≤ N) : (p : ℤ) ^ v ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcong := det_congr (n := p ^ N) (X := X) (Y := Matrix.of fun i j => (A i + B j) ^ E)
    (c := c) (d := d) (fun i j => by push_cast; exact h i j)
  push_cast at hcong
  have hM : (p : ℤ) ^ v ∣ d ^ 3 * (Matrix.of fun i j => (A i + B j) ^ E).det :=
    Dvd.dvd.mul_left (hv.trans (det_power_grid A B E)) _
  have h1 : (p : ℤ) ^ v ∣ c ^ 3 * X.det := by
    simpa using dvd_add ((pow_dvd_pow _ hvN).trans hcong) hM
  have hc3 : IsCoprime ((p : ℤ) ^ v) (c ^ 3) :=
    (((Prime.coprime_iff_not_dvd pp).mpr hc).pow_left).pow_right
  exact hc3.dvd_of_dvd_mul_left h1

/-- The six gaps of an additive array: `vdm` of `Aᵢ = x_i0³` and of `Bⱼ = x_0j³ − x_00³`. -/
theorem gap_product_dvd {p : ℕ} (X : Matrix (Fin 3) (Fin 3) ℤ) :
    (p : ℤ) ^ (padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))) ∣
      vdm (fun i => X i 0 ^ 3) * vdm (fun j => X 0 j ^ 3 - X 0 0 ^ 3) := by
  have e : vdm (fun i => X i 0 ^ 3) * vdm (fun j => X 0 j ^ 3 - X 0 0 ^ 3) =
      (X 1 0 ^ 3 - X 0 0 ^ 3) * (X 2 0 ^ 3 - X 0 0 ^ 3) * (X 2 0 ^ 3 - X 1 0 ^ 3) *
      ((X 0 1 ^ 3 - X 0 0 ^ 3) * (X 0 2 ^ 3 - X 0 0 ^ 3) * (X 0 2 ^ 3 - X 0 1 ^ 3)) := by
    unfold vdm
    ring
  rw [e, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
    (padicValInt_dvd _)) (mul_dvd_mul (mul_dvd_mul (padicValInt_dvd _) (padicValInt_dvd _))
    (padicValInt_dvd _))

/-- At a prime `p ≡ 2 (mod 3)` with all nine roots prime to `p`, the full `p`-parts of the six
gaps divide the determinant together: the note's credited product `M` at `p`, for every
collision pattern.  Cubing is invertible on the units modulo `p^N`, so `xᵢⱼ ≡ (Aᵢ + Bⱼ)^E`. -/
theorem inert_credit {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2) (h : AdditiveCubes X)
    (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) :
    (p : ℤ) ^ (padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))) ∣
      X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  set v := padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))
  -- an inverse of 3 modulo `φ (p ^ (v + 1))`
  have hφ : Nat.totient (p ^ (v + 1)) % 3 ≠ 0 := by
    rw [Nat.totient_prime_pow hp.out (by omega)]
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h3) with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp
        (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    · have := hp.out.two_le
      omega
  obtain ⟨E, k, hE⟩ : ∃ E k, 3 * E = 1 + Nat.totient (p ^ (v + 1)) * k := by
    rcases (by omega : Nat.totient (p ^ (v + 1)) % 3 = 1 ∨ Nat.totient (p ^ (v + 1)) % 3 = 2)
      with h1 | h2
    · exact ⟨(1 + Nat.totient (p ^ (v + 1)) * 2) / 3, 2, by omega⟩
    · exact ⟨(1 + Nat.totient (p ^ (v + 1)) * 1) / 3, 1, by omega⟩
  -- every unit root is the `E`-th power of its cube modulo `p ^ (v + 1)`
  have key (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) : (p : ℤ) ^ (v + 1) ∣ 1 * x - 1 * (x ^ 3) ^ E := by
    obtain ⟨a, b, hab⟩ := (((Prime.coprime_iff_not_dvd pp).mpr hx).pow_left (m := v + 1)).symm
    have h0 : ((p : ℤ) ^ (v + 1) : ZMod (p ^ (v + 1))) = 0 := by
      exact_mod_cast ZMod.natCast_self (p ^ (v + 1))
    have hunit : IsUnit (x : ZMod (p ^ (v + 1))) := by
      refine IsUnit.of_mul_eq_one (a : ZMod (p ^ (v + 1))) ?_
      have := congrArg (Int.cast : ℤ → ZMod (p ^ (v + 1))) hab
      push_cast at this h0
      rw [h0, mul_zero, add_zero, mul_comm] at this
      exact this
    obtain ⟨u, hu'⟩ := hunit
    have hφu : (u : ZMod (p ^ (v + 1))) ^ Nat.totient (p ^ (v + 1)) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
    have hu3 : (u : ZMod (p ^ (v + 1))) ^ (3 * E) = u := by
      rw [hE, pow_add (u : ZMod (p ^ (v + 1))) 1, pow_one, pow_mul, hφu, one_pow, mul_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (v + 1))).mp
    push_cast
    rw [← pow_mul, ← hu', hu3]
    ring
  apply credit_of_power hp.out (N := v + 1) (A := fun i => X i 0 ^ 3)
    (B := fun j => X 0 j ^ 3 - X 0 0 ^ 3) (c := 1) (d := 1) (E := E) (Prime.not_dvd_one pp)
    _ (gap_product_dvd X) (by omega)
  intro i j
  rw [show X i 0 ^ 3 + (X 0 j ^ 3 - X 0 0 ^ 3) = X i j ^ 3 by linarith [h i j]]
  exact key _ (hu i j)

theorem exists_inv_three {q : ℕ} (hq : q % 3 ≠ 0) : ∃ E k : ℕ, 3 * E = 1 + q * k := by
  rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h1 | h2
  · exact ⟨(1 + q * 2) / 3, 2, by omega⟩
  · exact ⟨(1 + q * 1) / 3, 1, by omega⟩

/-- In `1 + pℤ` cubing is invertible modulo `p^N` by the exponent `E`, `3E ≡ 1 (mod p^(N−1))`: if
`t x ≡ 1 (mod p)` and `x³ ≡ c (mod p^N)` then `t x ≡ t^(3E) c^E (mod p^N)`. -/
theorem one_add_cube_root {p : ℕ} {N E k : ℕ} (hN : 0 < N) (hE : 3 * E = 1 + p ^ (N - 1) * k)
    {t x c : ℤ} (hu : (p : ℤ) ∣ t * x - 1) (hc : (p : ℤ) ^ N ∣ x ^ 3 - c) :
    (p : ℤ) ^ N ∣ t * x - t ^ (3 * E) * c ^ E := by
  have hpow := dvd_sub_pow_of_dvd_sub (p := p) (a := t * x) (b := 1) (by exact_mod_cast hu) (N - 1)
  rw [one_pow, show N - 1 + 1 = N by omega] at hpow
  have hk := pow_sub_pow_dd₁ k 1 ((t * x) ^ p ^ (N - 1))
  rw [one_pow] at hk
  have hE' := pow_sub_pow_dd₁ E c (x ^ 3)
  have e : t * x - t ^ (3 * E) * c ^ E =
      -(t * x) * (((t * x) ^ p ^ (N - 1)) ^ k - 1) + t ^ (3 * E) * ((x ^ 3) ^ E - c ^ E) := by
    rw [show t ^ (3 * E) * c ^ E = t ^ (3 * E) * (x ^ 3) ^ E - t ^ (3 * E) * ((x ^ 3) ^ E - c ^ E)
      by ring, show t ^ (3 * E) * (x ^ 3) ^ E = (t * x) ^ (3 * E) by ring, hE]
    ring
  rw [e, hk, hE']
  exact dvd_add (Dvd.dvd.mul_left (Dvd.dvd.mul_right hpow _) _)
    (Dvd.dvd.mul_left (Dvd.dvd.mul_right hc _) _)

theorem inv_mod_p {p : ℕ} (hp : p.Prime) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) :
    ∃ t : ℤ, (p : ℤ) ∣ t * r - 1 ∧ ¬ (p : ℤ) ∣ t := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨s, t, hst⟩ := (Prime.coprime_iff_not_dvd pp).mpr hr
  have hs1 : (p : ℤ) ∣ t * r - 1 := ⟨-s, by linarith⟩
  refine ⟨t, hs1, fun d => Prime.not_dvd_one pp ?_⟩
  simpa using dvd_sub (Dvd.dvd.mul_right d r) hs1

theorem pow_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (n : ℕ) : (p ^ n) % 3 ≠ 0 := by
  intro h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h3))
  exact hp3 this.symm

/-- At any prime `p ≠ 3`, if all nine roots are congruent to one `p`-unit `r`, the same full
credit holds: after scaling by an inverse of `r` the roots lie in `1 + pℤ`
(`one_add_cube_root`). -/
theorem common_residue_credit {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) (h : AdditiveCubes X)
    {r : ℤ} (hr : ¬ (p : ℤ) ∣ r) (hX : ∀ i j, (p : ℤ) ∣ X i j - r) :
    (p : ℤ) ^ (padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))) ∣
      X.det := by
  set v := padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))
  obtain ⟨t, ht, htu⟩ := inv_mod_p hp.out hr
  obtain ⟨E, k, hE⟩ := exists_inv_three (pow_mod_three hp.out hp3 (v + 1 - 1))
  apply credit_of_power hp.out (N := v + 1) (A := fun i => X i 0 ^ 3)
    (B := fun j => X 0 j ^ 3 - X 0 0 ^ 3) (c := t) (d := t ^ (3 * E)) (E := E) htu
    _ (gap_product_dvd X) (by omega)
  intro i j
  refine one_add_cube_root (by omega) hE ?_ ?_
  · rw [show t * X i j - 1 = t * (X i j - r) + (t * r - 1) by ring]
    exact dvd_add (Dvd.dvd.mul_left (hX i j) t) ht
  · rw [show X i j ^ 3 - (X i 0 ^ 3 + (X 0 j ^ 3 - X 0 0 ^ 3)) = 0 by linarith [h i j]]
    exact dvd_zero _

/-- At a split prime with proportional rows and columns: if twisting rows and columns by cube
roots of unity modulo `p^N` puts all nine roots in one residue class of a `p`-unit, then the
full credit up to `p^N` holds for `det X`. -/
theorem twisted_common_residue_credit {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    (h : AdditiveCubes X) {N : ℕ} {w w' : Fin 3 → ℤ} (hw : ∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1)
    (hw' : ∀ j, (p : ℤ) ^ N ∣ w' j ^ 3 - 1) (hwu : ∀ i, ¬ (p : ℤ) ∣ w i)
    (hwu' : ∀ j, ¬ (p : ℤ) ∣ w' j) {r : ℤ} (hr : ¬ (p : ℤ) ∣ r)
    (hX : ∀ i j, (p : ℤ) ∣ twist w w' X i j - r)
    (hN : padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3)) < N) :
    (p : ℤ) ^ (padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) + (padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3))) ∣
      X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨t, ht, htu⟩ := inv_mod_p hp.out hr
  obtain ⟨E, k, hE⟩ := exists_inv_three (pow_mod_three hp.out hp3 (N - 1))
  have tc := twist_cube (X := X) hw hw'
  have hY := credit_of_power hp.out (X := twist w w' X) (N := N) (A := fun i => X i 0 ^ 3)
    (B := fun j => X 0 j ^ 3 - X 0 0 ^ 3) (c := t) (d := t ^ (3 * E)) (E := E) htu
    (fun i j => by
      refine one_add_cube_root (by omega) hE ?_ ?_
      · rw [show t * twist w w' X i j - 1 = t * (twist w w' X i j - r) + (t * r - 1) by ring]
        exact dvd_add (Dvd.dvd.mul_left (hX i j) t) ht
      · rw [show twist w w' X i j ^ 3 - (X i 0 ^ 3 + (X 0 j ^ 3 - X 0 0 ^ 3)) =
          twist w w' X i j ^ 3 - X i j ^ 3 by linarith [h i j]]
        exact tc i j)
    (gap_product_dvd X) hN.le
  rw [det_twist] at hY
  refine IsCoprime.dvd_of_dvd_mul_left ?_ hY
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd pp]
  intro hd
  rcases pp.dvd_or_dvd hd with hd | hd
  · exact not_dvd_prod pp hwu hd
  · exact not_dvd_prod pp hwu' hd

#print axioms row_identity
#print axioms row_credit
#print axioms row_col_credit
#print axioms col_row_credit
#print axioms q_not_dvd_of_congr
#print axioms row_credit_mod
#print axioms row_col_credit_mod
#print axioms twisted_row_credit
#print axioms twisted_row_col_credit
#print axioms det_power_grid
#print axioms credit_of_power
#print axioms inert_credit
#print axioms common_residue_credit
#print axioms twisted_common_residue_credit

end OMA.SemiMagicCubes.CompatibleGap

/-! ## Status (2026-11-30)

Checked with the README module recipe for `ResearchClaims RootDeterminantDivisibility
CompatibleGapDeterminant` (Lean 4.33.1, formal-conjectures 9097e2f9): exit 0; the axiom reports
list only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `native_decide` or new
axioms.

Proved: the statements listed in the header.  At every inert prime with unit roots this is the
note's `M ∣ D` at `p`, for every collision pattern.  At a split prime it is proved when all nine
roots share one unit residue, possibly after twisting by cube roots of unity modulo `p^N`; the
twisting integers are inputs (their existence is a Hensel lift not formalized here).

Open: split primes whose rows or columns fall into several residue classes beyond the
`row_col_credit` patterns; the factor at `3`; and combining the primes into `M ∣ D`.
-/
