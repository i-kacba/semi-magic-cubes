import RowThreeSplitMasks

/-! Kernel bitset sieve for the finite labels of `RowThreeSplitMasks`.

For every form `k`, the positive labels `n ≤ 6 * 8727992` allowed by all 23 residue
masks are exactly the two labels in `known k`. Each mask is spread periodically over
the bits `0, …, 6 * 8727992` of one natural number by repeated doubling, the 23
numbers are intersected with `&&&`, and the kernel compares the result with the
bitset of `{0} ∪ known k`. -/

namespace OMA.SemiMagicCubes.RowThreeSplitLabelSieve

open OMA.SemiMagicCubes.RowThreeSplitMasks

/-- The label bound. -/
def bound : ℕ := 6 * 8727992

/-- `2 ^ j` copies of the low `p` bits of `m`, built by doubling. -/
def cyc (p m : ℕ) : ℕ → ℕ
  | 0 => m % (1 <<< p)
  | j + 1 => cyc p m j ||| (cyc p m j <<< (p * 2 ^ j))

theorem testBit_cyc (p m j i : ℕ) :
    (cyc p m j).testBit i = (decide (i < p * 2 ^ j) && m.testBit (i % p)) := by
  induction j generalizing i with
  | zero =>
    rw [cyc, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, pow_zero, mul_one]
    by_cases h : i < p
    · simp [h, Nat.mod_eq_of_lt h]
    · simp [h]
  | succ j ih =>
    rw [cyc, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have hw : p * 2 ^ (j + 1) = p * 2 ^ j + p * 2 ^ j := by ring
    by_cases h : i < p * 2 ^ j
    · have h' : i < p * 2 ^ (j + 1) := by omega
      have h'' : ¬ i ≥ p * 2 ^ j := by omega
      simp [h, h', h'']
    · have hge : i ≥ p * 2 ^ j := by omega
      have hmod : (i - p * 2 ^ j) % p = i % p := Nat.sub_mul_mod hge
      by_cases h' : i < p * 2 ^ (j + 1)
      · simp [h, h', hge, hmod, show i - p * 2 ^ j < p * 2 ^ j by omega]
      · simp [h, h', show ¬ i - p * 2 ^ j < p * 2 ^ j by omega]

/-- Doublings used for modulus `p`: enough for `p * 2 ^ depth p > bound`. -/
def depth (p : ℕ) : ℕ := (bound / p).log2 + 1

theorem bound_lt (p : ℕ) (hp : 0 < p) : bound < p * 2 ^ depth p := by
  have h₁ : bound < p * (bound / p + 1) := by
    have := Nat.lt_mul_div_succ bound hp
    simpa [Nat.mul_comm] using this
  have h₂ : bound / p + 1 ≤ 2 ^ depth p := Nat.lt_log2_self
  exact lt_of_lt_of_le h₁ (Nat.mul_le_mul_left p h₂)

/-- One sieve step: keep the labels allowed by the mask of `pm` for form `k`. -/
def step (k : Fin 4) (acc : ℕ) (pm : ℕ × (Fin 4 → ℕ)) : ℕ :=
  acc &&& cyc pm.1 (pm.2 k) (depth pm.1)

/-- The bitset of labels in `0, …, bound` allowed by every mask of form `k`. It is only
reduced by the kernel; `noncomputable` keeps the code generator from folding the
52-million-bit constant `(1 <<< (bound + 1)) - 1` into the olean. -/
noncomputable def sieve (k : Fin 4) : ℕ :=
  table.foldl (step k) ((1 <<< (bound + 1)) - 1)

theorem testBit_foldl (k : Fin 4) (l : List (ℕ × (Fin 4 → ℕ)))
    (hl : ∀ pm ∈ l, 0 < pm.1) (acc : ℕ) {n : ℕ} (hn : n ≤ bound) :
    (l.foldl (step k) acc).testBit n = true ↔
      acc.testBit n = true ∧ ∀ pm ∈ l, (pm.2 k).testBit (n % pm.1) = true := by
  induction l generalizing acc with
  | nil => simp
  | cons pm l ih =>
    have hp := hl pm (by simp)
    rw [List.foldl_cons, ih (fun q hq => hl q (by simp [hq])), step, Nat.testBit_and,
      testBit_cyc, decide_eq_true (lt_of_le_of_lt hn (bound_lt _ hp))]
    simp [and_assoc]

/-- Stated for a variable width, so that the kernel never sees `2 ^ (bound + 1)`. -/
theorem testBit_ones {w n : ℕ} (h : n < w) : ((1 <<< w) - 1).testBit n = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem testBit_sieve (k : Fin 4) {n : ℕ} (hn : n ≤ bound) :
    (sieve k).testBit n = true ↔ Allowed k n := by
  have hpos : ∀ pm ∈ table, 0 < pm.1 := by decide
  rw [sieve, testBit_foldl k table hpos _ hn, Allowed]
  exact and_iff_right (testBit_ones (Nat.lt_succ_of_le hn))

/-- The bitset of a list of labels. -/
def bits : List ℕ → ℕ
  | [] => 0
  | n :: l => (1 <<< n) ||| bits l

theorem testBit_bits (l : List ℕ) (i : ℕ) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons n l ih =>
    rw [bits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih]
    simp [eq_comm]

/-- The kernel computation: survivors are `0` and the two known labels. -/
theorem sieve_eq_0 : sieve 0 = bits (0 :: known 0) := by decide +kernel
theorem sieve_eq_1 : sieve 1 = bits (0 :: known 1) := by decide +kernel
theorem sieve_eq_2 : sieve 2 = bits (0 :: known 2) := by decide +kernel
theorem sieve_eq_3 : sieve 3 = bits (0 :: known 3) := by decide +kernel

theorem sieve_eq (k : Fin 4) : sieve k = bits (0 :: known k) := by
  fin_cases k
  exacts [sieve_eq_0, sieve_eq_1, sieve_eq_2, sieve_eq_3]

/-- The requested bounded sieve statement. -/
theorem mem_known (k : Fin 4) (n : ℕ) (hpos : 0 < n) (hle : n ≤ 6 * 8727992)
    (hallowed : Allowed k n) : n ∈ known k := by
  have h := (testBit_sieve k hle).2 hallowed
  rw [sieve_eq, testBit_bits, List.mem_cons] at h
  rcases h with h | h
  · omega
  · exact h

/-- Exact candidate sets: in `1, …, 6 * 8727992` the allowed labels are `known k`. -/
theorem allowed_iff (k : Fin 4) (n : ℕ) :
    (0 < n ∧ n ≤ 6 * 8727992 ∧ Allowed k n) ↔ n ∈ known k := by
  constructor
  · rintro ⟨hpos, hle, h⟩
    exact mem_known k n hpos hle h
  · intro h
    have hb : ∀ k : Fin 4, ∀ n ∈ known k, 0 < n ∧ n ≤ bound := by decide
    obtain ⟨hpos, hle⟩ := hb k n h
    refine ⟨hpos, hle, (testBit_sieve k hle).1 ?_⟩
    rw [sieve_eq, testBit_bits]
    exact List.mem_cons_of_mem _ h

#print axioms mem_known
#print axioms allowed_iff

end OMA.SemiMagicCubes.RowThreeSplitLabelSieve
