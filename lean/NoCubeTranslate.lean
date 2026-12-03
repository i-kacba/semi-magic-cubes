import BoundedGapDenominators

/-!
# Primes forced into the denominator by a missing cube translate

For fixed integer offsets `a i + b j`, a prime `p` such that no translate `t + (a i + b j)` has
all nine values cubes in `ZMod p` must divide the least common denominator of every rational
grid with those offsets (`rational_dvd_of_no_translate`). Reduce the primitive numerator array
`y = W x` modulo `p` and divide by `W`.

For the eight-cube example gaps `(240597, 1147627)` and `(4118877, 231536907)`, a kernel check
(`eight_checks`, through the cube-residue bit mask `cubeMask` and its soundness lemma
`noTranslate_sound`) shows this for the 21 primes `31, 37, 73, …, 433`, all `≡ 1 (mod 3)`.
Hence (`eight_cube_prod_dvd`) their product, about `1.44 · 10^48`, divides the denominator of
any rational grid with these exact gaps, and no such grid has at most two split primes
(`eight_cube_not_two_split`).
-/

namespace OMA.SemiMagicCubes.NoCubeTranslate

open OMA.SemiMagicCubes BoundedGapDenominators RationalGapDenominator

/-! ## The general criterion -/

/-- If no translate of the nine offsets is a set of cubes modulo `p`, then `p ∣ W`. -/
theorem dvd_of_no_translate {H₁ H₂ V₁ V₂ : ℤ} {W : ℕ} {y : Fin 3 → Fin 3 → ℤ}
    (h : Scaled H₁ H₂ V₁ V₂ W y) {p : ℕ} [Fact p.Prime]
    (hno : ∀ t : ZMod p, ∃ i j, ∀ z : ZMod p,
      z ^ 3 ≠ t + ((offs V₁ V₂ i + offs H₁ H₂ j : ℤ) : ZMod p)) : p ∣ W := by
  by_contra hpW
  have hW0 : (W : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpW
  set w : ZMod p := (W : ZMod p)⁻¹
  have hww : (W : ZMod p) * w = 1 := mul_inv_cancel₀ hW0
  obtain ⟨i, j, hij⟩ := hno ((((y 0 0 : ℤ) : ZMod p) * w) ^ 3)
  apply hij (((y i j : ℤ) : ZMod p) * w)
  have hc := congrArg (fun z : ℤ => (z : ZMod p)) (h.cube i j)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hc
  calc (((y i j : ℤ) : ZMod p) * w) ^ 3 = ((y i j : ℤ) : ZMod p) ^ 3 * w ^ 3 := by ring
    _ = (((y 0 0 : ℤ) : ZMod p) ^ 3 + (W : ZMod p) ^ 3 *
          (((offs V₁ V₂ i : ℤ) : ZMod p) + ((offs H₁ H₂ j : ℤ) : ZMod p))) * w ^ 3 := by rw [hc]
    _ = (((y 0 0 : ℤ) : ZMod p) * w) ^ 3 +
          (((offs V₁ V₂ i : ℤ) : ZMod p) + ((offs H₁ H₂ j : ℤ) : ZMod p)) *
            ((W : ZMod p) * w) ^ 3 := by ring
    _ = (((y 0 0 : ℤ) : ZMod p) * w) ^ 3 + ((offs V₁ V₂ i + offs H₁ H₂ j : ℤ) : ZMod p) := by
          rw [hww, Int.cast_add]; ring

/-- The same for rational grids with the offsets of `FixedGapGrid`. -/
theorem rational_dvd_of_no_translate {H₁ H₂ V₁ V₂ : ℤ} {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid H₁ H₂ V₁ V₂ x) {p : ℕ} [Fact p.Prime]
    (hno : ∀ t : ZMod p, ∃ i j, ∀ z : ZMod p,
      z ^ 3 ≠ t + ((offs V₁ V₂ i + offs H₁ H₂ j : ℤ) : ZMod p)) : p ∣ lcd x := by
  obtain ⟨y, hy⟩ := scaled_of_rational hx
  exact dvd_of_no_translate hy hno

/-! ## A kernel-checkable certificate -/

/-- Bit mask of the cube residues modulo `p`. -/
def cubeMask (p : ℕ) : ℕ :=
  ((List.range p).map fun x => x ^ 3 % p).foldl (fun m r => m ||| 2 ^ r) 0

/-- No translate of the offsets `s` lies entirely in the cube residues modulo `p`. -/
def noTranslate (p : ℕ) (s : List ℕ) : Bool :=
  (List.range p).all fun t => s.any fun o => !(cubeMask p).testBit ((t + o) % p)

lemma foldl_mono (l : List ℕ) (m r : ℕ) (hm : m.testBit r = true) :
    (l.foldl (fun m r => m ||| 2 ^ r) m).testBit r = true := by
  induction l generalizing m with
  | nil => simpa using hm
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Nat.testBit_or, hm, Bool.true_or]

lemma foldl_mem (l : List ℕ) (m r : ℕ) (hr : r ∈ l) :
    (l.foldl (fun m r => m ||| 2 ^ r) m).testBit r = true := by
  induction l generalizing m with
  | nil => simp at hr
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · apply foldl_mono
      rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
    · exact ih _ hr

lemma cube_mem_mask {p : ℕ} [NeZero p] (z : ZMod p) : (cubeMask p).testBit (z ^ 3).val = true := by
  unfold cubeMask
  apply foldl_mem
  rw [List.mem_map]
  refine ⟨z.val, List.mem_range.mpr (ZMod.val_lt z), ?_⟩
  rw [← ZMod.val_natCast p (z.val ^ 3), Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Soundness of the certificate. -/
theorem noTranslate_sound {p : ℕ} [NeZero p] {s : List ℕ} (hs : noTranslate p s = true)
    (t : ZMod p) : ∃ o ∈ s, ∀ z : ZMod p, z ^ 3 ≠ t + (o : ZMod p) := by
  unfold noTranslate at hs
  rw [List.all_eq_true] at hs
  obtain ⟨o, ho, hbit⟩ := List.any_eq_true.mp (hs t.val (List.mem_range.mpr (ZMod.val_lt t)))
  refine ⟨o, ho, fun z hz => ?_⟩
  have h1 := cube_mem_mask z
  have e : (t + (o : ZMod p)).val = (t.val + o) % p := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hz, e] at h1
  simp [h1] at hbit

/-! ## The eight-cube gaps -/

/-- The nine offsets `a i + b j`, rows `a = (0, 4118877, 235655784)`, columns
`b = (0, 240597, 1388224)`. -/
def eightSums : List ℕ :=
  [0, 240597, 1388224, 4118877, 4359474, 5507101, 235655784, 235896381, 237044008]

lemma eightSums_offs : ∀ o ∈ eightSums,
    ∃ i j, (offs 4118877 231536907 i + offs 240597 1147627 j : ℤ) = (o : ℤ) := by
  intro o ho
  simp only [eightSums, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨1, 0, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨2, 0, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 2, by decide⟩

/-- The 21 primes, all `≡ 1 (mod 3)`, with no cube translate of `eightSums`. -/
def eightPrimes : List ℕ :=
  [31, 37, 73, 97, 103, 157, 181, 193, 211, 229, 241, 271, 283, 313, 331, 337, 367, 379, 397,
    421, 433]

/-- Kernel certificate: no translate of the nine offsets is cubic modulo any listed prime. -/
theorem eight_checks : eightPrimes.all (fun p => noTranslate p eightSums) = true := by
  decide +kernel

lemma eightPrimes_prime : ∀ p ∈ eightPrimes, p.Prime ∧ p % 3 = 1 := by
  intro p hp
  simp only [eightPrimes, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Every listed prime divides the least common denominator of a rational grid with the
eight-cube gaps. -/
theorem eight_cube_prime_dvd {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid 240597 1147627 4118877 231536907 x) : ∀ p ∈ eightPrimes, p ∣ lcd x := by
  intro p hp
  have : Fact p.Prime := ⟨(eightPrimes_prime p hp).1⟩
  have : NeZero p := ⟨(eightPrimes_prime p hp).1.ne_zero⟩
  have hs : noTranslate p eightSums = true := List.all_eq_true.mp eight_checks p hp
  refine rational_dvd_of_no_translate hx fun t => ?_
  obtain ⟨o, ho, hz⟩ := noTranslate_sound hs t
  obtain ⟨i, j, hij⟩ := eightSums_offs o ho
  exact ⟨i, j, by rw [hij, Int.cast_natCast]; exact hz⟩

/-- The product of the 21 primes divides the least common denominator. -/
theorem eight_cube_prod_dvd {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid 240597 1147627 4118877 231536907 x) :
    1440089504613844538810842192961420432132281485001 ∣ lcd x := by
  have hnd : eightPrimes.Nodup := by decide
  have e : (∏ p ∈ eightPrimes.toFinset, p) = 1440089504613844538810842192961420432132281485001 := by
    rw [List.prod_toFinset _ hnd, List.map_id']; decide +kernel
  rw [← e]
  apply Finset.prod_primes_dvd
  · intro a ha
    exact (eightPrimes_prime a (List.mem_toFinset.mp ha)).1.prime
  · intro a ha
    exact eight_cube_prime_dvd hx a (List.mem_toFinset.mp ha)

/-- A lower bound for the denominator, with no restriction on its split primes. -/
theorem eight_cube_lcd_ge {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid 240597 1147627 4118877 231536907 x) :
    1440089504613844538810842192961420432132281485001 ≤ lcd x := by
  obtain ⟨y, hy⟩ := scaled_of_rational hx
  exact Nat.le_of_dvd hy.hW (eight_cube_prod_dvd hx)

/-- A `SplitPower` has at most one prime factor. -/
lemma eq_of_dvd_splitPower {q r C : ℕ} (hq : q.Prime) (hr : r.Prime) (hC : SplitPower C)
    (hqC : q ∣ C) (hrC : r ∣ C) : q = r := by
  rcases hC with rfl | ⟨p, e, hp, -, -, rfl⟩
  · exact absurd (Nat.le_of_dvd one_pos hqC) (by have := hq.two_le; omega)
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqC),
      (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrC)]

/-- **No rational grid with the eight-cube gaps has at most two split primes in its
denominator.** The primes `31, 37, 73` all divide `W = I·A·B` but not `I`, and each of `A`, `B`
has at most one prime factor. -/
theorem eight_cube_not_two_split {x : Fin 3 → Fin 3 → ℚ}
    (hx : FixedGapGrid 240597 1147627 4118877 231536907 x) {I A B : ℕ}
    (hW : lcd x = I * A * B) (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) (hA : SplitPower A)
    (hB : SplitPower B) : False := by
  have side : ∀ q ∈ eightPrimes, q ∣ A ∨ q ∣ B := by
    intro q hq
    obtain ⟨hqp, hq1⟩ := eightPrimes_prime q hq
    have h := eight_cube_prime_dvd hx q hq
    rw [hW] at h
    rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hqp).mp h with h | h
      · exact absurd hq1 (hI q hqp h)
      · exact Or.inl h
    · exact Or.inr h
  have p31 : Nat.Prime 31 := by norm_num
  have p37 : Nat.Prime 37 := by norm_num
  have p73 : Nat.Prime 73 := by norm_num
  rcases side 31 (by decide) with a | a <;> rcases side 37 (by decide) with b | b <;>
    rcases side 73 (by decide) with c | c
  · exact absurd (eq_of_dvd_splitPower p31 p37 hA a b) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p31 p37 hA a b) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p31 p73 hA a c) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p37 p73 hB b c) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p37 p73 hA b c) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p31 p73 hB a c) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p31 p37 hB a b) (by norm_num)
  · exact absurd (eq_of_dvd_splitPower p31 p37 hB a b) (by norm_num)

end OMA.SemiMagicCubes.NoCubeTranslate

#print axioms OMA.SemiMagicCubes.NoCubeTranslate.dvd_of_no_translate
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.rational_dvd_of_no_translate
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.noTranslate_sound
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.eight_checks
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.eight_cube_prime_dvd
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.eight_cube_prod_dvd
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.eight_cube_lcd_ge
#print axioms OMA.SemiMagicCubes.NoCubeTranslate.eight_cube_not_two_split
