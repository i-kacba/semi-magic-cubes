import ThirdRowSevenLabelMasks

/-! # A CRT wheel for label numerators over 343

A label `n/343` of form `k` has `0 < n ≤ N = 343·6·8727992 ≈ 1.8·10¹⁰`. Its residue at
each chart prime `q` must be a set bit of the mask, read through the inverse `c` of
343 modulo `q`; also `7 ∤ n`.

Write `n = r + M t` with `M = 163·157`. Only the residues `r` passing the masks at
163 and 157 are visited (about 1560 of 25591). For such `r` the remaining
conditions on `t < T` form one bitset: at a modulus `q` the condition on `t` is a
rotation by `s = r·M⁻¹ mod q` of the fixed periodic bitset `pat`, since
`M·(t + s) ≡ r + M t (mod q)`. The kernel intersects these rotations and
compares the result with zero. No bitset is longer than `T + q` bits, about 700,000. -/

namespace OMA.SemiMagicCubes.ThirdRowSevenLabel

open RowThreeSplitMasks

-- Bitset helpers, as in `RowThreeSplitLabelSieve` (copied to avoid building its 52-million-bit sieve).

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

/-- The bitset of a list. -/
def bits : List ℕ → ℕ
  | [] => 0
  | n :: l => (1 <<< n) ||| bits l

theorem testBit_bits (l : List ℕ) (i : ℕ) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons n l ih =>
    rw [bits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih]
    simp [eq_comm]

theorem testBit_ones {w n : ℕ} (h : n < w) : ((1 <<< w) - 1).testBit n = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

/-- Bound on the numerator of a label with denominator 343. -/
def N : ℕ := 343*(6*8727992)

/-- The wheel modulus. -/
def M : ℕ := 163*157

/-- Number of values of `t` per wheel class. -/
def T : ℕ := N/M+1

/-- `a⁻¹ mod q` for a prime `q` not dividing `a`. -/
def inv (a q : ℕ) : ℕ := a^(q-2) % q

/-- The value `c·n mod q` is a set bit of `m`. With `c ≡ 343⁻¹` this reads `n/343 mod q`. -/
def ok (q m c n : ℕ) : Bool := m.testBit (c*n % q)

/-- The table masks at a prime. -/
def maskAt (q : ℕ) : Fin 4 → ℕ := ((table.find? fun e => e.1 == q).map (·.2)).getD fun _ => 0

def wheelOK (k : Fin 4) (r : ℕ) : Bool :=
  ok 163 (maskAt 163 k) (inv 343 163) r && ok 157 (maskAt 157 k) (inv 343 157) r

/-- The chart primes outside the wheel. -/
def restPrimes : List (ℕ × (Fin 4 → ℕ)) :=
  (table.filter fun e => e.1 != 163 && e.1 != 157) ++ extra

/-- Every check after the wheel, as `(q, mask, c)`: first `7 ∤ n`, then the chart masks. -/
def rest (k : Fin 4) : List (ℕ × ℕ × ℕ) :=
  (7, 126, 1) :: restPrimes.map fun e => (e.1, e.2 k, inv 343 e.1)

/-- Bit `u < q` tells whether `n ≡ M u (mod q)` passes. -/
def base (q m c : ℕ) : ℕ := bits ((List.range q).filter fun u => ok q m c (M*u))

def depth (q : ℕ) : ℕ := ((T+q)/q).log2 + 1

/-- `base` repeated beyond `T + q` bits. -/
def pat (q m c : ℕ) : ℕ := cyc q (base q m c) (depth q)

/-- Bit `t < T` is set iff `r + M t` passes every check in `rest k`. -/
def classRes (k : Fin 4) (r : ℕ) : ℕ :=
  (rest k).foldl (fun acc e => acc &&& (pat e.1 e.2.1 e.2.2 >>> (r * inv M e.1 % e.1)))
    ((1 <<< T) - 1)

/-- Every wheel class in `[lo, lo+len)` has no survivor. -/
def chunkOK (k : Fin 4) (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun r => !wheelOK k r || classRes k r == 0

-- Soundness

theorem rest_data (k : Fin 4) : ∀ e ∈ rest k, 0 < e.1 ∧ M * inv M e.1 % e.1 = 1 := by
  have h : ∀ k : Fin 4, (rest k).all (fun e => decide (0 < e.1) && M * inv M e.1 % e.1 == 1) = true := by
    decide +kernel
  intro e he
  have := List.all_eq_true.mp (h k) e he
  simpa using this

theorem ok_mod {q m c n : ℕ} : ok q m c (n % q) = ok q m c n := by
  unfold ok
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem ok_congr {q m c x y : ℕ} (h : (x : ZMod q) = y) : ok q m c x = ok q m c y := by
  rw [← ok_mod (n := x), ← ok_mod (n := y), ← ZMod.val_natCast, ← ZMod.val_natCast, h]

theorem testBit_base {q m c u : ℕ} :
    (base q m c).testBit u = true ↔ u < q ∧ ok q m c (M*u) = true := by
  rw [base, testBit_bits, List.mem_filter, List.mem_range]

theorem lt_cycle {q : ℕ} (hq : 0 < q) : T + q < q * 2 ^ depth q := by
  have h₁ : T + q < q * ((T + q) / q + 1) := by
    have := Nat.lt_mul_div_succ (T + q) hq
    simpa [Nat.mul_comm] using this
  have h₂ : (T + q) / q + 1 ≤ 2 ^ depth q := Nat.lt_log2_self
  exact lt_of_lt_of_le h₁ (Nat.mul_le_mul_left q h₂)

/-- One rotation: bit `t` of the shifted pattern is the check of `r + M t`. -/
theorem testBit_rot {q m c r t : ℕ} (hq : 0 < q) (hM : M * inv M q % q = 1) (ht : t < T) :
    (pat q m c >>> (r * inv M q % q)).testBit t = ok q m c (r + M*t) := by
  have hs : r * inv M q % q < q := Nat.mod_lt _ hq
  rw [Nat.testBit_shiftRight, pat, testBit_cyc,
    decide_eq_true (show r * inv M q % q + t < q * 2 ^ depth q by have := lt_cycle hq; omega),
    Bool.true_and]
  have u := Nat.mod_lt (r * inv M q % q + t) hq
  have hM' : ((M : ZMod q) * (inv M q : ZMod q)) = 1 := by
    have := congrArg (fun x : ℕ => (x : ZMod q)) hM
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using this
  have key : ok q m c (M * ((r * inv M q % q + t) % q)) = ok q m c (r + M*t) := by
    apply ok_congr
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]
    linear_combination (r : ZMod q) * hM'
  rw [← key]
  exact Bool.eq_iff_iff.mpr ⟨fun h => (testBit_base.mp h).2, fun h => testBit_base.mpr ⟨u, h⟩⟩

theorem testBit_classRes {k : Fin 4} {r t : ℕ} (ht : t < T) :
    (classRes k r).testBit t = true ↔ ∀ e ∈ rest k, ok e.1 e.2.1 e.2.2 (r + M*t) = true := by
  have go : ∀ (l : List (ℕ × ℕ × ℕ)), (∀ e ∈ l, 0 < e.1 ∧ M * inv M e.1 % e.1 = 1) →
      ∀ acc : ℕ, (l.foldl (fun acc e => acc &&& (pat e.1 e.2.1 e.2.2 >>> (r * inv M e.1 % e.1)))
        acc).testBit t = true ↔ acc.testBit t = true ∧ ∀ e ∈ l, ok e.1 e.2.1 e.2.2 (r + M*t) = true := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro hl acc
      have he := hl e (by simp)
      simp only [List.foldl_cons]
      rw [ih (fun x hx => hl x (by simp [hx])), Nat.testBit_and, testBit_rot he.1 he.2 ht]
      simp [and_assoc]
  rw [classRes, go _ (rest_data k), testBit_ones ht]
  simp

theorem chunk_spec {k : Fin 4} {lo len r : ℕ} (h : chunkOK k lo len = true)
    (hlo : lo ≤ r) (hhi : r < lo + len) (hw : wheelOK k r = true) : classRes k r = 0 := by
  have := List.all_eq_true.mp h r (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  simpa [hw] using this

/-- If every wheel class is empty, no `n ≤ N` passes the wheel and all further checks. -/
theorem no_numerator {k : Fin 4} (hall : ∀ r < M, wheelOK k r = true → classRes k r = 0)
    {n : ℕ} (hn : n ≤ N) (hw : wheelOK k n = true)
    (hrest : ∀ e ∈ rest k, ok e.1 e.2.1 e.2.2 n = true) : False := by
  have hM : 0 < M := by decide
  let r := n % M
  let t := n / M
  have ht : t < T := by
    have : n / M ≤ N / M := Nat.div_le_div_right hn
    exact Nat.lt_succ_of_le this
  have hr : r < M := Nat.mod_lt _ hM
  have nrt : r + M*t = n := Nat.mod_add_div n M
  have hwr : wheelOK k r = true := by
    have c1 : ((r : ℕ) : ZMod 163) = n :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd n (by decide : 163 ∣ M))
    have c2 : ((r : ℕ) : ZMod 157) = n :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd n (by decide : 157 ∣ M))
    simp only [wheelOK, Bool.and_eq_true] at hw ⊢
    rw [ok_congr c1, ok_congr c2]
    exact hw
  have z := hall r hr hwr
  have b := (testBit_classRes (k := k) (r := r) ht).mpr (by rw [nrt]; exact hrest)
  rw [z, Nat.zero_testBit] at b
  exact Bool.false_ne_true b

#print axioms testBit_classRes
#print axioms no_numerator

end OMA.SemiMagicCubes.ThirdRowSevenLabel
