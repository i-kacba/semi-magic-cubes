import CompatibleGapDeterminant

/-!
# The credited gap factor at every prime `p ≠ 3`

`global_descent_determinant.md` ("Divisor from compatible roots of unity") credits, at a prime
`p ≠ 3` where all nine roots are units, `p ^ v_p(A_k − A_i)` for every row pair with
`A_k ≡ A_i (mod p)` whose root rows are proportional modulo `p`, and the same for columns.  Here
`A_i − A_k` is the row cube gap `x_i0³ − x_k0³`.  `RowCompat` is that condition; `rowCredit` and
`colCredit` add the credited valuations.  `split_credit` proves

    p ^ (rowCredit p X + colCredit p X) ∣ det X

for every integer array with additive cubes and unit roots.  At `p ≡ 1 (mod 3)` this is the
note's split-prime factor; at `p ≡ 2 (mod 3)` every colliding pair is compatible and
`CompatibleGap.inert_credit` already gives the same exponent.

Method.  Compatibility is an equivalence relation (`RowCompat.symm`, `RowCompat.trans`), so each
axis has 0, 1 or 3 credited pairs.  A ratio `c` of compatible rows has `c³ ≡ 1 (mod p)`; for an
inverse `t` of `c` modulo `p`, the Euler power `t ^ p ^ (N − 1)` is a cube root of unity modulo
`p ^ N` congruent to `t` (`lift_inverse`), so twisting by it makes the pair congruent.  With all
pairs of an axis credited the existing twisted theorems apply
(`twisted_common_residue_credit`, `twisted_row_col_credit`, `twisted_row_credit`).  With at most
one credited pair on each axis, `twisted_pair_credit` subtracts the pair's rows and columns: the
row and column differences carry their full gap powers because the `q`s of congruent units are
units, and the shared mixed difference carries both, from
`m · q(d,c) q(b,a) = (d³ − c³) q(b,a) − (b³ − a³) q(d,c)`.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims RootDeterminantDivisibility CompatibleGapDeterminant SplitGapDeterminant`.
-/

namespace OMA.SemiMagicCubes.SplitGap

open Matrix RootDeterminant CompatibleGap

variable {X : Matrix (Fin 3) (Fin 3) ℤ}

/-! ## Compatible pairs and the credited exponent -/

/-- Rows `i, k` are compatible at `p`: equal cube residues and proportional root rows. -/
def RowCompat (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 3) : Prop :=
  (p : ℤ) ∣ X k 0 ^ 3 - X i 0 ^ 3 ∧ ∃ c : ℤ, ∀ m, (p : ℤ) ∣ X k m - c * X i m

open Classical in
/-- The credited exponent of the row gaps at `p`. -/
noncomputable def rowCredit (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) : ℕ :=
  (if RowCompat p X 0 1 then padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) else 0) +
  (if RowCompat p X 0 2 then padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) else 0) +
  (if RowCompat p X 1 2 then padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) else 0)

/-- The credited exponent of the column gaps: the rows of the transpose. -/
noncomputable def colCredit (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) : ℕ := rowCredit p Xᵀ

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem ratio_unit (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {i k : Fin 3} {c : ℤ}
    (hc : ∀ m, (p : ℤ) ∣ X k m - c * X i m) : ¬ (p : ℤ) ∣ c := by
  intro hd
  apply hu k 0
  have := dvd_add (hc 0) (Dvd.dvd.mul_right hd (X i 0))
  simpa using this

theorem ratio_cube (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {i k : Fin 3} {c : ℤ}
    (hcube : (p : ℤ) ∣ X k 0 ^ 3 - X i 0 ^ 3) (hc : ∀ m, (p : ℤ) ∣ X k m - c * X i m) :
    (p : ℤ) ∣ c ^ 3 - 1 := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h1 : (p : ℤ) ∣ X k 0 ^ 3 - (c * X i 0) ^ 3 := by
    rw [pow_sub_pow_dd₁ 3 (c * X i 0) (X k 0)]
    exact Dvd.dvd.mul_right (hc 0) _
  have h2 : (p : ℤ) ∣ (c ^ 3 - 1) * X i 0 ^ 3 := by
    rw [show (c ^ 3 - 1) * X i 0 ^ 3 = (X k 0 ^ 3 - X i 0 ^ 3) - (X k 0 ^ 3 - (c * X i 0) ^ 3) by
      ring]
    exact dvd_sub hcube h1
  rcases pp.dvd_or_dvd h2 with h | h
  · exact h
  · exact absurd (pp.dvd_of_dvd_pow h) (hu i 0)

theorem RowCompat.symm (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {i k : Fin 3} (h : RowCompat p X i k) :
    RowCompat p X k i := by
  obtain ⟨hcube, c, hc⟩ := h
  obtain ⟨t, ht, -⟩ := inv_mod_p hp.out (ratio_unit hu hc)
  refine ⟨dvd_sub_comm.mp hcube, t, fun m => ?_⟩
  rw [show X i m - t * X k m = -(t * (X k m - c * X i m)) - (t * c - 1) * X i m by ring]
  exact dvd_sub (dvd_neg.mpr (Dvd.dvd.mul_left (hc m) t)) (Dvd.dvd.mul_right ht _)

omit hp in
theorem RowCompat.trans {i k k' : Fin 3} (h₁ : RowCompat p X i k) (h₂ : RowCompat p X k k') :
    RowCompat p X i k' := by
  obtain ⟨a₁, c₁, hc₁⟩ := h₁
  obtain ⟨a₂, c₂, hc₂⟩ := h₂
  refine ⟨?_, c₂ * c₁, fun m => ?_⟩
  · have := dvd_add a₂ a₁
    rwa [sub_add_sub_cancel] at this
  · rw [show X k' m - c₂ * c₁ * X i m = (X k' m - c₂ * X k m) + c₂ * (X k m - c₁ * X i m) by
      ring]
    exact dvd_add (hc₂ m) (Dvd.dvd.mul_left (hc₁ m) c₂)

/-! ## Cube roots of unity modulo `p ^ N` -/

theorem pow_prime_pow_sub (t : ℤ) (n : ℕ) : (p : ℤ) ∣ t ^ p ^ n - t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  have key : ∀ n : ℕ, (t : ZMod p) ^ p ^ n = t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  rw [key n, sub_self]

/-- An inverse of a cube root of unity modulo `p`, lifted to a cube root of unity modulo `p ^ N`
by the Euler power `t ^ p ^ (N − 1)`. -/
theorem lift_inverse {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hc3 : (p : ℤ) ∣ c ^ 3 - 1) {N : ℕ}
    (hN : 0 < N) : ∃ w : ℤ, (p : ℤ) ^ N ∣ w ^ 3 - 1 ∧ ¬ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ w * c - 1 := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨t, ht, htu⟩ := inv_mod_p hp.out hc
  have ht3 : (p : ℤ) ∣ t ^ 3 - 1 := by
    rw [show t ^ 3 - 1 = -(t ^ 3 * (c ^ 3 - 1)) + ((t * c) ^ 3 - 1 ^ 3) by ring,
      pow_sub_pow_dd₁ 3 1 (t * c)]
    exact dvd_add (dvd_neg.mpr (Dvd.dvd.mul_left hc3 _)) (Dvd.dvd.mul_right ht _)
  refine ⟨t ^ p ^ (N - 1), ?_, ?_, ?_⟩
  · have h := dvd_sub_pow_of_dvd_sub (p := p) (a := t ^ 3) (b := 1) (by exact_mod_cast ht3)
      (N - 1)
    rw [one_pow, show N - 1 + 1 = N by omega] at h
    rwa [show (t ^ p ^ (N - 1)) ^ 3 = (t ^ 3) ^ p ^ (N - 1) by rw [← pow_mul, ← pow_mul, mul_comm]]
  · exact fun hd => htu (pp.dvd_of_dvd_pow hd)
  · rw [show t ^ p ^ (N - 1) * c - 1 = (t ^ p ^ (N - 1) - t) * c + (t * c - 1) by ring]
    exact dvd_add (Dvd.dvd.mul_right (pow_prime_pow_sub t _) c) ht

/-! ## Each axis: all three pairs credited, or at most one -/

/-- The row data needed below: either all rows are compatible and a twist makes every row
congruent to row 0, or there is one pair `i, k` carrying the whole credit, congruent after
twisting row `k` unless the credit is zero. -/
theorem row_side (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {N : ℕ} (hN : 0 < N) :
    (RowCompat p X 0 1 ∧ RowCompat p X 0 2 ∧ RowCompat p X 1 2 ∧
      ∃ w : Fin 3 → ℤ, (∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1) ∧ (∀ i, ¬ (p : ℤ) ∣ w i) ∧
        ∀ i m, (p : ℤ) ∣ w i * X i m - X 0 m) ∨
    (∃ (i k : Fin 3) (w : Fin 3 → ℤ), k ≠ i ∧ (∀ r, (p : ℤ) ^ N ∣ w r ^ 3 - 1) ∧
      (∀ r, ¬ (p : ℤ) ∣ w r) ∧
      (rowCredit p X = 0 ∨ ∀ m, (p : ℤ) ∣ w k * X k m - w i * X i m) ∧
      (p : ℤ) ^ rowCredit p X ∣ X k 0 ^ 3 - X i 0 ^ 3) := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have tw (i k : Fin 3) (h : RowCompat p X i k) : ∃ w : ℤ, (p : ℤ) ^ N ∣ w ^ 3 - 1 ∧
      ¬ (p : ℤ) ∣ w ∧ ∀ m, (p : ℤ) ∣ w * X k m - X i m := by
    obtain ⟨hcube, c, hc⟩ := h
    obtain ⟨w, hw3, hwu, hwc⟩ := lift_inverse (ratio_unit hu hc) (ratio_cube hu hcube hc) hN
    refine ⟨w, hw3, hwu, fun m => ?_⟩
    rw [show w * X k m - X i m = w * (X k m - c * X i m) + (w * c - 1) * X i m by ring]
    exact dvd_add (Dvd.dvd.mul_left (hc m) w) (Dvd.dvd.mul_right hwc _)
  have one3 : (p : ℤ) ^ N ∣ (1 : ℤ) ^ 3 - 1 := by simp
  have oneu : ¬ (p : ℤ) ∣ 1 := Prime.not_dvd_one pp
  have dv (z : ℤ) : (p : ℤ) ^ padicValInt p z ∣ z := padicValInt_dvd z
  by_cases c01 : RowCompat p X 0 1 <;> by_cases c02 : RowCompat p X 0 2 <;>
    by_cases c12 : RowCompat p X 1 2
  · left
    obtain ⟨w1, a1, b1, d1⟩ := tw 0 1 c01
    obtain ⟨w2, a2, b2, d2⟩ := tw 0 2 c02
    refine ⟨c01, c02, c12, ![1, w1, w2], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [a1, a2]
    · intro i
      fin_cases i <;> simp [b1, b2, oneu]
    · intro i m
      fin_cases i <;> simp [d1, d2]
  · exact absurd ((c01.symm hu).trans c02) c12
  · exact absurd (c01.trans c12) c02
  · right
    obtain ⟨w1, a1, b1, d1⟩ := tw 0 1 c01
    have hc : rowCredit p X = padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) := by
      simp [rowCredit, c01, c02, c12]
    refine ⟨0, 1, ![1, w1, 1], by decide, ?_, ?_, Or.inr fun m => by simpa using d1 m, ?_⟩
    · intro r
      fin_cases r <;> simp [a1]
    · intro r
      fin_cases r <;> simp [b1, oneu]
    · rw [hc]
      exact dv _
  · exact absurd (c02.trans (c12.symm hu)) c01
  · right
    obtain ⟨w2, a2, b2, d2⟩ := tw 0 2 c02
    have hc : rowCredit p X = padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) := by
      simp [rowCredit, c01, c02, c12]
    refine ⟨0, 2, ![1, 1, w2], by decide, ?_, ?_, Or.inr fun m => by simpa using d2 m, ?_⟩
    · intro r
      fin_cases r <;> simp [a2]
    · intro r
      fin_cases r <;> simp [b2, oneu]
    · rw [hc]
      exact dv _
  · right
    obtain ⟨w2, a2, b2, d2⟩ := tw 1 2 c12
    have hc : rowCredit p X = padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) := by
      simp [rowCredit, c01, c02, c12]
    refine ⟨1, 2, ![1, 1, w2], by decide, ?_, ?_, Or.inr fun m => by simpa using d2 m, ?_⟩
    · intro r
      fin_cases r <;> simp [a2]
    · intro r
      fin_cases r <;> simp [b2, oneu]
    · rw [hc]
      exact dv _
  · right
    have hc : rowCredit p X = 0 := by simp [rowCredit, c01, c02, c12]
    refine ⟨0, 1, fun _ => 1, by decide, fun _ => one3, fun _ => oneu, Or.inl hc, ?_⟩
    rw [hc, pow_zero]
    exact one_dvd _

/-! ## At most one credited pair on each axis -/

omit hp in
/-- Two congruent rows modulo `P` and two congruent columns modulo `Q`, with mixed difference
divisible by `P Q`. -/
theorem det_dvd_of_pair' {P Q : ℤ} (hP : P ≠ 0) {i k j l : Fin 3} (hik : k ≠ i) (hjl : l ≠ j)
    (hrow : ∀ m, P ∣ X k m - X i m) (hcol : ∀ m, Q ∣ X m l - X m j)
    (hmix : P * Q ∣ X i j + X k l - X i l - X k j) : P * Q ∣ X.det := by
  choose T hT using hrow
  have h1 := det_row_op (p := P) (c := -1) hik (T := T) (fun m => by linarith [hT m])
  have hY : ∀ m, Q ∣ X.updateRow k T m l - X.updateRow k T m j := by
    intro m
    by_cases hm : m = k
    · rw [hm, updateRow_self]
      have e : P * (T l - T j) = X i j + X k l - X i l - X k j := by linarith [hT l, hT j]
      rw [← e] at hmix
      exact (mul_dvd_mul_iff_left hP).mp hmix
    · rw [updateRow_ne hm]
      exact hcol m
  choose V hV using hY
  have h2 := det_col_op (X := X.updateRow k T) (p := Q) (c := -1) hjl (V := V)
    (fun m => by linarith [hV m])
  rw [h1, h2, ← mul_assoc]
  exact dvd_mul_right _ _

theorem twist_unit (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {w w' : Fin 3 → ℤ}
    (hwu : ∀ i, ¬ (p : ℤ) ∣ w i) (hwu' : ∀ j, ¬ (p : ℤ) ∣ w' j) (i j : Fin 3) :
    ¬ (p : ℤ) ∣ twist w w' X i j := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  intro hd
  simp only [twist, of_apply] at hd
  rcases pp.dvd_or_dvd hd with hd | hd
  · rcases pp.dvd_or_dvd hd with hd | hd
    · exact hwu i hd
    · exact hwu' j hd
  · exact hu i j hd

/-- A difference of twisted cubes keeps the cube gap modulo `p ^ N`; with a `p`-unit `q` it
carries every power of `p` up to `p ^ N` that divides the gap. -/
theorem diff_dvd {N e : ℕ} (he : e ≤ N) {y z : ℤ} {G : ℤ} (hq : ¬ (p : ℤ) ∣ q z y)
    (hcube : (p : ℤ) ^ N ∣ z ^ 3 - y ^ 3 - G) (hG : (p : ℤ) ^ e ∣ G) :
    (p : ℤ) ^ e ∣ z - y := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hc : IsCoprime ((p : ℤ) ^ e) (q z y) :=
    ((Prime.coprime_iff_not_dvd pp).mpr hq).pow_left
  apply hc.dvd_of_dvd_mul_right
  rw [sub_mul_q, show z ^ 3 - y ^ 3 = (z ^ 3 - y ^ 3 - G) + G by ring]
  exact dvd_add ((pow_dvd_pow _ he).trans hcube) hG

/-- One credited row pair `i, k` (power `p^g`) and one credited column pair `j, l` (power
`p^f`), after twisting rows and columns by cube roots of unity modulo `p ^ N`. -/
theorem twisted_pair_credit (hp3 : p ≠ 3) (h : AdditiveCubes X)
    (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) {N : ℕ} {w w' : Fin 3 → ℤ}
    (hw : ∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1) (hw' : ∀ j, (p : ℤ) ^ N ∣ w' j ^ 3 - 1)
    (hwu : ∀ i, ¬ (p : ℤ) ∣ w i) (hwu' : ∀ j, ¬ (p : ℤ) ∣ w' j) {i k j l : Fin 3}
    (hik : k ≠ i) (hjl : l ≠ j) {g f : ℕ}
    (hR : g = 0 ∨ ∀ m, (p : ℤ) ∣ w k * X k m - w i * X i m)
    (hC : f = 0 ∨ ∀ m, (p : ℤ) ∣ w' l * X m l - w' j * X m j)
    (hg : (p : ℤ) ^ g ∣ X k 0 ^ 3 - X i 0 ^ 3) (hf : (p : ℤ) ^ f ∣ X 0 l ^ 3 - X 0 j ^ 3)
    (hN : g + f ≤ N) : (p : ℤ) ^ (g + f) ∣ X.det := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  set Y := twist w w' X with hYdef
  have tc := twist_cube (X := X) hw hw'
  have yu := twist_unit hu hwu hwu'
  have yv (a b : Fin 3) : Y a b = w a * w' b * X a b := rfl
  -- cube gaps of `Y` modulo `p ^ N`
  have rgap (m : Fin 3) : (p : ℤ) ^ N ∣ Y k m ^ 3 - Y i m ^ 3 - (X k 0 ^ 3 - X i 0 ^ 3) := by
    rw [show Y k m ^ 3 - Y i m ^ 3 - (X k 0 ^ 3 - X i 0 ^ 3) =
      (Y k m ^ 3 - X k m ^ 3) - (Y i m ^ 3 - X i m ^ 3) by linarith [h.rect i k m 0]]
    exact dvd_sub (tc k m) (tc i m)
  have cgap (m : Fin 3) : (p : ℤ) ^ N ∣ Y m l ^ 3 - Y m j ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3) := by
    rw [show Y m l ^ 3 - Y m j ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3) =
      (Y m l ^ 3 - X m l ^ 3) - (Y m j ^ 3 - X m j ^ 3) by linarith [h.rect m 0 j l]]
    exact dvd_sub (tc m l) (tc m j)
  -- congruences of `Y` modulo `p`
  have rcong (hr : ∀ m, (p : ℤ) ∣ w k * X k m - w i * X i m) (m : Fin 3) :
      (p : ℤ) ∣ Y k m - Y i m := by
    rw [yv, yv, show w k * w' m * X k m - w i * w' m * X i m =
      w' m * (w k * X k m - w i * X i m) by ring]
    exact Dvd.dvd.mul_left (hr m) _
  have ccong (hc : ∀ m, (p : ℤ) ∣ w' l * X m l - w' j * X m j) (m : Fin 3) :
      (p : ℤ) ∣ Y m l - Y m j := by
    rw [yv, yv, show w m * w' l * X m l - w m * w' j * X m j =
      w m * (w' l * X m l - w' j * X m j) by ring]
    exact Dvd.dvd.mul_left (hc m) _
  -- full gap powers on the differences
  have rd (m : Fin 3) : (p : ℤ) ^ g ∣ Y k m - Y i m := by
    rcases hR with hg0 | hr
    · rw [hg0, pow_zero]
      exact one_dvd _
    · exact diff_dvd (by omega) (q_not_dvd_of_congr hp3 (yu k m)
        (dvd_sub_comm.mp (rcong hr m))) (rgap m) hg
  have cd (m : Fin 3) : (p : ℤ) ^ f ∣ Y m l - Y m j := by
    rcases hC with hf0 | hc
    · rw [hf0, pow_zero]
      exact one_dvd _
    · exact diff_dvd (by omega) (q_not_dvd_of_congr hp3 (yu m l)
        (dvd_sub_comm.mp (ccong hc m))) (cgap m) hf
  -- both powers on the shared mixed difference
  have hmix : (p : ℤ) ^ g * (p : ℤ) ^ f ∣ Y i j + Y k l - Y i l - Y k j := by
    rcases hR with hg0 | hr
    · rw [hg0, pow_zero, one_mul]
      rw [show Y i j + Y k l - Y i l - Y k j = (Y k l - Y k j) - (Y i l - Y i j) by ring]
      exact dvd_sub (cd k) (cd i)
    rcases hC with hf0 | hc
    · rw [hf0, pow_zero, mul_one]
      rw [show Y i j + Y k l - Y i l - Y k j = (Y k l - Y i l) - (Y k j - Y i j) by ring]
      exact dvd_sub (rd l) (rd j)
    set a := Y i j
    set b := Y i l
    set c := Y k j
    set d := Y k l
    have qab : ¬ (p : ℤ) ∣ q b a :=
      q_not_dvd_of_congr hp3 (yu i l) (dvd_sub_comm.mp (ccong hc i))
    have qcd : ¬ (p : ℤ) ∣ q d c :=
      q_not_dvd_of_congr hp3 (yu k l) (dvd_sub_comm.mp (ccong hc k))
    -- `q(b,a) − q(d,c)` carries `p^g` since `b ≡ d` and `a ≡ c`
    obtain ⟨s, hs⟩ := rd l
    obtain ⟨s', hs'⟩ := rd j
    have hqq : (p : ℤ) ^ g ∣ q b a - q d c := by
      refine ⟨-(s * (b + d) + b * s' + c * s + s' * (a + c)), ?_⟩
      unfold q
      linear_combination (-(b + d) - c) * hs + (-b - a - c) * hs'
    have key : (Y i j + Y k l - Y i l - Y k j) * (q d c * q b a) =
        (d ^ 3 - c ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3)) * q b a -
          (b ^ 3 - a ^ 3 - (X 0 l ^ 3 - X 0 j ^ 3)) * q d c +
          (X 0 l ^ 3 - X 0 j ^ 3) * (q b a - q d c) := by
      unfold q
      ring
    have hgf : (p : ℤ) ^ g * (p : ℤ) ^ f ∣ (Y i j + Y k l - Y i l - Y k j) * (q d c * q b a) := by
      rw [key, ← pow_add]
      refine dvd_add (dvd_sub ?_ ?_) ?_
      · exact Dvd.dvd.mul_right ((pow_dvd_pow _ hN).trans (cgap k)) _
      · exact Dvd.dvd.mul_right ((pow_dvd_pow _ hN).trans (cgap i)) _
      · rw [pow_add, mul_comm]
        exact mul_dvd_mul hf hqq
    have hc2 : IsCoprime ((p : ℤ) ^ g * (p : ℤ) ^ f) (q d c * q b a) := by
      rw [← pow_add]
      apply IsCoprime.pow_left
      rw [Prime.coprime_iff_not_dvd pp]
      intro hd
      rcases pp.dvd_or_dvd hd with hd | hd
      · exact qcd hd
      · exact qab hd
    exact hc2.dvd_of_dvd_mul_right hgf
  have hY := det_dvd_of_pair' (X := Y) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    hik hjl rd cd hmix
  rw [hYdef, det_twist, ← pow_add] at hY
  refine IsCoprime.dvd_of_dvd_mul_left ?_ hY
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd pp]
  intro hd
  rcases pp.dvd_or_dvd hd with hd | hd
  · exact not_dvd_prod pp hwu hd
  · exact not_dvd_prod pp hwu' hd

/-! ## All three pairs credited on one axis -/

/-- Rows congruent modulo `p` in a column make its weight a `p`-unit. -/
theorem colWeight_unit (hp3 : p ≠ 3) {Y : Matrix (Fin 3) (Fin 3) ℤ} {j : Fin 3}
    (hY : ∀ i, ¬ (p : ℤ) ∣ Y i j) (hc : ∀ i, (p : ℤ) ∣ Y i j - Y 0 j) :
    ¬ (p : ℤ) ∣ colWeight Y j := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have q01 := q_not_dvd_of_congr hp3 (hY 0) (hc 1)
  have q02 := q_not_dvd_of_congr hp3 (hY 0) (hc 2)
  have q12 := q_not_dvd_of_congr hp3 (hY 1) (by
    rw [show Y 2 j - Y 1 j = (Y 2 j - Y 0 j) - (Y 1 j - Y 0 j) by ring]
    exact dvd_sub (hc 2) (hc 1))
  intro hd
  simp only [colWeight] at hd
  rcases pp.dvd_or_dvd hd with hd | hd
  · rcases pp.dvd_or_dvd hd with hd | hd
    · exact q01 hd
    · exact q02 hd
  · exact q12 hd

omit hp in
theorem rowCredit_full (c01 : RowCompat p X 0 1) (c02 : RowCompat p X 0 2)
    (c12 : RowCompat p X 1 2) : rowCredit p X = padicValInt p (X 1 0 ^ 3 - X 0 0 ^ 3) +
      padicValInt p (X 2 0 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 2 0 ^ 3 - X 1 0 ^ 3) := by
  simp [rowCredit, c01, c02, c12]

/-- All three row pairs credited: the rest follows from the twisted theorems of
`CompatibleGapDeterminant`, for each column pattern. -/
theorem full_rows_credit (hp3 : p ≠ 3) (h : AdditiveCubes X) (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j)
    (c01 : RowCompat p X 0 1) (c02 : RowCompat p X 0 2) (c12 : RowCompat p X 1 2)
    {N : ℕ} (hN : rowCredit p X + colCredit p X < N) {w : Fin 3 → ℤ}
    (hw : ∀ i, (p : ℤ) ^ N ∣ w i ^ 3 - 1) (hwu : ∀ i, ¬ (p : ℤ) ∣ w i)
    (hrow : ∀ i m, (p : ℤ) ∣ w i * X i m - X 0 m) :
    (p : ℤ) ^ (rowCredit p X + colCredit p X) ∣ X.det := by
  have hrc := rowCredit_full c01 c02 c12
  have oneu : ¬ (p : ℤ) ∣ 1 := Prime.not_dvd_one (Nat.prime_iff_prime_int.mp hp.out)
  have huT : ∀ i j, ¬ (p : ℤ) ∣ Xᵀ i j := fun i j => by simpa using hu j i
  have dv (z : ℤ) : (p : ℤ) ^ padicValInt p z ∣ z := padicValInt_dvd z
  rcases row_side (X := Xᵀ) huT (N := N) (by omega) with
    ⟨d01, d02, d12, w', hw', hwu', hcol⟩ | ⟨j, l, w', hlj, hw', hwu', hcongr, hf⟩
  · -- all columns credited too: one common residue
    have hcc : colCredit p X = padicValInt p (X 0 1 ^ 3 - X 0 0 ^ 3) +
        padicValInt p (X 0 2 ^ 3 - X 0 0 ^ 3) + padicValInt p (X 0 2 ^ 3 - X 0 1 ^ 3) := by
      simpa [colCredit] using rowCredit_full d01 d02 d12
    rw [hrc, hcc]
    refine twisted_common_residue_credit hp3 h hw hw' hwu hwu' (hu 0 0) (fun i j => ?_)
      (by rw [← hrc, ← hcc]; exact hN)
    have h1 := hrow i j
    have h2 := hcol j 0
    simp only [transpose_apply] at h2
    simp only [twist, of_apply]
    rw [show w i * w' j * X i j - X 0 0 = w' j * (w i * X i j - X 0 j) + (w' j * X 0 j - X 0 0)
      by ring]
    exact dvd_add (Dvd.dvd.mul_left h1 _) h2
  · -- at most one credited column pair
    have hf' : (p : ℤ) ^ colCredit p X ∣ X 0 l ^ 3 - X 0 j ^ 3 := by
      simpa [colCredit] using hf
    rcases hcongr with hc0 | hc
    · have hc0' : colCredit p X = 0 := hc0
      rw [hc0', add_zero, hrc]
      refine twisted_row_credit hp.out h hw hwu (fun m => colWeight_unit hp3
        (twist_unit hu hwu (fun _ => by simpa using oneu) · m) (fun i => ?_)) (dv _) (dv _) (dv _)
        (by rw [← hrc]; omega)
      simp only [twist, of_apply, Pi.one_apply, mul_one]
      rw [show w i * X i m - w 0 * X 0 m = (w i * X i m - X 0 m) - (w 0 * X 0 m - X 0 m) by ring]
      exact dvd_sub (hrow i m) (hrow 0 m)
    · have hc' : ∀ m, (p : ℤ) ∣ w' l * X m l - w' j * X m j := fun m => by
        simpa using hc m
      rw [hrc]
      refine twisted_row_col_credit hp.out h hw hw' hwu hwu' (fun m => colWeight_unit hp3
        (twist_unit hu hwu hwu' · m) (fun i => ?_)) hlj (fun i => q_not_dvd_of_congr hp3
          (twist_unit hu hwu hwu' i l) ?_) (dv _) (dv _) (dv _) hf' (by rw [← hrc]; omega)
      · simp only [twist, of_apply]
        rw [show w i * w' m * X i m - w 0 * w' m * X 0 m =
          w' m * ((w i * X i m - X 0 m) - (w 0 * X 0 m - X 0 m)) by ring]
        exact Dvd.dvd.mul_left (dvd_sub (hrow i m) (hrow 0 m)) _
      · simp only [twist, of_apply]
        rw [show w i * w' j * X i j - w i * w' l * X i l =
          -(w i * (w' l * X i l - w' j * X i j)) by ring]
        exact dvd_neg.mpr (Dvd.dvd.mul_left (hc' i) _)

/-! ## The credited product -/

/-- At every prime `p ≠ 3` where all nine roots are units, the credited row and column gap
powers divide the determinant together. -/
theorem split_credit (hp3 : p ≠ 3) (h : AdditiveCubes X) (hu : ∀ i j, ¬ (p : ℤ) ∣ X i j) :
    (p : ℤ) ^ (rowCredit p X + colCredit p X) ∣ X.det := by
  have huT : ∀ i j, ¬ (p : ℤ) ∣ Xᵀ i j := fun i j => by simpa using hu j i
  set N := rowCredit p X + colCredit p X + 1 with hNdef
  rcases row_side hu (N := N) (by omega) with
    ⟨c01, c02, c12, w, hw, hwu, hrow⟩ | ⟨i, k, w, hki, hw, hwu, hR, hg⟩
  · exact full_rows_credit hp3 h hu c01 c02 c12 (by omega) hw hwu hrow
  rcases row_side huT (N := N) (by omega) with
    ⟨d01, d02, d12, w', hw', hwu', hcol⟩ | ⟨j, l, w', hlj, hw', hwu', hC, hf⟩
  · have := full_rows_credit hp3 h.transpose huT d01 d02 d12
      (N := N) (by
        have e1 : colCredit p X = rowCredit p Xᵀ := rfl
        have e2 : colCredit p Xᵀ = rowCredit p X := by simp [colCredit]
        omega) hw' hwu' hcol
    rw [det_transpose] at this
    simpa [colCredit, transpose_transpose, add_comm] using this
  · have hC' : colCredit p X = 0 ∨ ∀ m, (p : ℤ) ∣ w' l * X m l - w' j * X m j := by
      rcases hC with hC | hC
      · exact Or.inl hC
      · exact Or.inr fun m => by simpa using hC m
    exact twisted_pair_credit hp3 h hu hw hw' hwu hwu' hki hlj hR hC' hg
      (by simpa [colCredit] using hf) (by omega)

end Prime

#print axioms RowCompat.trans
#print axioms lift_inverse
#print axioms row_side
#print axioms twisted_pair_credit
#print axioms full_rows_credit
#print axioms split_credit

end OMA.SemiMagicCubes.SplitGap

/-! ## Status (2026-11-30)

Checked with the README module recipe for `ResearchClaims RootDeterminantDivisibility
CompatibleGapDeterminant SplitGapDeterminant` (Lean 4.33.1, formal-conjectures 9097e2f9):
exit 0; the axiom reports list only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`,
`native_decide` or new axioms.

Proved: `split_credit`, the note's credited factor at every prime `p ≠ 3` where all nine roots of
an integer array with additive cubes are `p`-units, for every pattern of compatible pairs.  The
twisting cube roots of unity are constructed here (`lift_inverse`), so nothing is assumed.

Combined with the factor at `3` into `M ∣ D` in `AllGapDeterminant.lean`.
-/
