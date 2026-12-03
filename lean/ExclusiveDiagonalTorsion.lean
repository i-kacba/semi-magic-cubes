import ExclusiveDiagonalMW

/-! # Removing the torsion premise for the class `(7,1,8)`

`ExclusiveDiagonalMW.not_781_of_rank` assumed `TorsionT`. Here:

* `tors2`, `tors3`: on `E : y² = x³ + 784`, there is no rational 2-torsion, and the rational
  3-torsion is `{0, T, -T}`. The proofs are elementary: `x³ = -784` and `x³ = -3136` have no
  rational root, because 7 divides both numbers exactly twice. The 3-torsion abscissas are the roots
  of `x (x³ + 3136)`.
* `psi_add`, `psiHom`: on `E(𝔽₁₃)` the cubic character of `y + 28` is an additive homomorphism to
  `ZMod 3`. This is checked over all points by `psi_check`. At 13 the number 7 is not a cube, so under `ReductionHom 13` it
  gives the Kummer congruence `m ≡ n + 2t (mod 3)` whenever `m • Q = n • G + t • T` and `Q` comes
  from a row (`kummer`).
* The sieve moves to the supersingular primes 11, 17, 23, 71, whose group orders all divide 72.
  Then saturation is needed only at 2 and 3, and the two torsion lemmas replace `TorsionT`.

Main result `not_781_of_finiteIndex`: the class `(7,1,8)` is excluded from `FiniteIndex`
(rank ≤ 1) and `ReductionHom` at 5, 11, 13, 17, 23, 71. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalTorsion

open WeierstrassCurve ExclusiveDiagonalMW

/- ## Rational 2- and 3-torsion -/

theorem no_cube {x c : ℚ} (hc : c = -784 ∨ c = -3136) : x ^ 3 ≠ c := by
  intro h
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have v1 := padicValRat.pow (p := 7) x (k := 3)
  have v2 : padicValRat 7 c = 2 := by
    rcases hc with rfl | rfl
    · rw [padicValRat.neg, show (784 : ℚ) = ((7 ^ 2 * 16 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
    · rw [padicValRat.neg, show (3136 : ℚ) = ((7 ^ 2 * 64 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
  rw [h, v2] at v1
  omega

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 + 784 := by
  have e := h.1
  rw [Affine.equation_iff] at e
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] at e
  linear_combination e

theorem negY_E (x y : ℚ) : E.negY x y = -y := by simp [Affine.negY, curve]

theorem some_ne_zero {x y : ℚ} {h : E.Nonsingular x y} : (Affine.Point.some x y h : E.Point) ≠ 0 :=
  fun e => by cases e

/-- No rational point of order 2. -/
theorem tors2 {R : E.Point} (h : (2 : ℕ) • R = 0) : R = 0 := by
  rcases R with _ | ⟨x, y, hR⟩
  · rfl
  · exfalso
    rw [two_nsmul] at h
    by_cases hy : y = E.negY x y
    · rw [negY_E] at hy
      have hy0 : y = 0 := by linarith
      have e := eqn hR
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy] at h
      exact some_ne_zero h

/-- The rational 3-torsion is `{0, T, -T}`. -/
theorem tors3 {R : E.Point} (h : (3 : ℕ) • R = 0) : R = 0 ∨ R = T ∨ R = -T := by
  rcases R with _ | ⟨x, y, hR⟩
  · exact Or.inl rfl
  · right
    have e := eqn hR
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h
    have h2 := eq_neg_of_add_eq_zero_left h
    by_cases hy : y = E.negY x y
    · exfalso
      rw [negY_E] at hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
      have hy0 : y ≠ 0 := fun h0 => hy (by rw [negY_E, h0, neg_zero])
      set sl := E.slope x x y y with hsl
      have hsy : sl * (2 * y) = 3 * x ^ 2 := by
        rw [hsl, Affine.slope_of_Y_ne rfl hy, negY_E]
        simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
        rw [div_mul_eq_mul_div, div_eq_iff (by rw [sub_neg_eq_add]; intro h0; apply hy0; linarith)]
        ring
      have hs2 : sl ^ 2 = 3 * x := by
        have := h2.1
        simp only [Affine.addX, curve_a₁, curve_a₂, zero_mul, add_zero, sub_zero] at this
        linarith
      have h9 : 9 * x ^ 4 = 12 * x * y ^ 2 := by
        calc 9 * x ^ 4 = (3 * x ^ 2) ^ 2 := by ring
          _ = (sl * (2 * y)) ^ 2 := by rw [hsy]
          _ = sl ^ 2 * (4 * y ^ 2) := by ring
          _ = 3 * x * (4 * y ^ 2) := by rw [hs2]
          _ = 12 * x * y ^ 2 := by ring
      have hx0 : x * (x ^ 3 + 3136) = 0 := by linear_combination (-1/3 : ℚ) * h9 - 4 * x * e
      have hx' : x = 0 := by
        rcases mul_eq_zero.mp hx0 with h0 | h0
        · exact h0
        · exact absurd (by linarith : x ^ 3 = -3136) (no_cube (Or.inr rfl))
      subst hx'
      have hy2 : y = 28 ∨ y = -28 := by
        have : (y - 28) * (y + 28) = 0 := by linear_combination e
        rcases mul_eq_zero.mp this with h0 | h0
        · left; linarith
        · right; linarith
      rcases hy2 with rfl | rfl
      · left; rfl
      · right
        rw [T, Affine.Point.neg_some, Affine.Point.some.injEq, negY_E]
        norm_num

theorem torsion23 {p : ℕ} (hp : p = 2 ∨ p = 3) {R : E.Point} (h : p • R = 0) :
    ∃ u : ℕ, R = u • T := by
  rcases hp with rfl | rfl
  · exact ⟨0, by rw [tors2 h, zero_nsmul]⟩
  · rcases tors3 h with h0 | h0 | h0
    · exact ⟨0, by rw [h0, zero_nsmul]⟩
    · exact ⟨1, by rw [h0, one_nsmul]⟩
    · exact ⟨2, by rw [h0, two_nsmul, T_add_T]⟩

/- ## Saturation at 2 and 3 without `TorsionT` -/

theorem sat_trivial' {p : ℕ} (hp : p.Prime) (h23 : p = 2 ∨ p = 3) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : p • Q' = n • G + t • T) (hn : n % p = 0) (ht : p ≠ 3 ∨ t % 3 = 0) :
    ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, t • T = p • (s • T) := by
    rcases ht with h3 | h3
    · have hp2 : p = 2 := by rcases h23 with h | h; exact h; exact absurd h h3
      subst hp2
      refine ⟨2 * t, ?_⟩
      rw [smul_smul, nsmul_mod3 three_T t, nsmul_mod3 three_T (2 * (2 * t))]
      congr 1
      omega
    · exact ⟨0, by rw [nsmul_mod3 three_T, h3, zero_nsmul, nsmul_zero]⟩
  have hk : n = (p : ℤ) * (n / p) := by
    have := Int.emod_add_mul_ediv n p
    rw [hn, zero_add] at this
    exact this.symm
  set R := Q' - ((n / p) • G + s • T)
  have hpG : p • ((n / p) • G) = n • G := by
    rw [← natCast_zsmul, smul_smul, ← hk]
  have hR : p • R = 0 := by
    rw [nsmul_sub, h, nsmul_add, ← hs, hpG, sub_self]
  obtain ⟨u, hu⟩ := torsion23 h23 hR
  refine ⟨n / p, s + u, ?_⟩
  rw [add_nsmul, ← add_assoc, ← hu]
  simp only [R]
  abel

theorem sat2' (h5 : ReductionHom 5) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : (2 : ℕ) • Q' = n • G + t • T) : ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  by_cases hn : n % ((2 : ℕ) : ℤ) = 0
  · exact sat_trivial' Nat.prime_two (Or.inl rfl) h hn (Or.inl (by norm_num))
  · exfalso
    obtain ⟨red, hf⟩ := h5
    obtain ⟨X, hX⟩ := class_in_pE (by norm_num) hf (by norm_num) h
    have hi : (n % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hi0 : (n % ((2 : ℕ) : ℤ)).toNat ≠ 0 := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert2 _ (List.mem_range.mpr hi)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hi0, false_or] at c
    exact notInPE_spec (by norm_num) c X hX

theorem sat3' (h5 : ReductionHom 5) (h17 : ReductionHom 17) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : (3 : ℕ) • Q' = n • G + t • T) : ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  by_cases hn : n % ((3 : ℕ) : ℤ) = 0 ∧ t % 3 = 0
  · exact sat_trivial' Nat.prime_three (Or.inr rfl) h hn.1 (Or.inr hn.2)
  · exfalso
    obtain ⟨red5, hf5⟩ := h5
    obtain ⟨red17, hf17⟩ := h17
    obtain ⟨X5, hX5⟩ := class_in_pE (by norm_num) hf5 (by norm_num) h
    obtain ⟨X17, hX17⟩ := class_in_pE (by norm_num) hf17 (by norm_num) h
    have hi : (n % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hij : ¬ ((n % ((3 : ℕ) : ℤ)).toNat = 0 ∧ t % 3 = 0) := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert3 _ (List.mem_range.mpr hi)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij, false_or] at c
    rcases c with c | c
    · exact notInPE_spec (by norm_num) c X5 hX5
    · exact notInPE_spec (by norm_num) c X17 hX17

/-- Every rational point has a multiple prime to 6 in `ℤG + ℕT`. -/
theorem gen6 (hFI : FiniteIndex) (h5 : ReductionHom 5) (h17 : ReductionHom 17) (Q : E.Point) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 72 ∧ ∃ n : ℤ, ∃ t : ℕ, m • Q = n • G + t • T := by
  classical
  have hex := hFI Q
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, Nat.coprime_of_dvd fun p hp hpm hp72 => ?_, hm.2⟩
  have hp' : p = 2 ∨ p = 3 := by
    have h72 : p ∣ 2 ^ 3 * 3 ^ 2 := hp72
    rcases (Nat.Prime.dvd_mul hp).mp h72 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨k, hk⟩ := hpm
  obtain ⟨n, t, hnt⟩ := hm.2
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; exact absurd hk hm.1.ne'
    · exact h0
  have hlt : k < Nat.find hex := by
    rw [hk]; have := hp.two_le; nlinarith
  have hpk : p • (k • Q) = n • G + t • T := by rw [smul_smul, ← hk, hnt]
  have hsat : ∃ n' : ℤ, ∃ t' : ℕ, k • Q = n' • G + t' • T := by
    rcases hp' with rfl | rfl
    · exact sat2' h5 hpk
    · exact sat3' h5 h17 hpk
  exact Nat.find_min hex hlt ⟨hkpos, hsat⟩

/- ## The cubic character at 13 -/

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩
instance fact71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩

/-- Exponent of the cubic character of `y + 28` modulo 13 (with `3` as the chosen cube root of
unity), and `1` at the point `(0, -28)`. -/
def psiN : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some (_, y) => if (y + 28) % 13 = 0 then 1 else
      if (y + 28) ^ 4 % 13 = 1 then 0 else if (y + 28) ^ 4 % 13 = 3 then 1 else 2

/-- All points of `E(𝔽_ℓ)`. -/
def ptsN (ℓ : ℕ) : List (Option (ℕ × ℕ)) :=
  none :: (List.range ℓ).flatMap fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 784) % ℓ) []).map fun y => some (x, y)

theorem mem_ptsN {ℓ : ℕ} [Fact ℓ.Prime] (X : (curve (784 : ZMod ℓ)).toAffine.Point) :
    coords X ∈ ptsN ℓ := by
  rcases hX : coords X with _ | ⟨x, y⟩
  · exact List.mem_cons_self
  · obtain ⟨hx, hy, he⟩ := coords_spec hX
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩)
    exact List.mem_map.mpr ⟨y, mem_sqRoots hy he, rfl⟩

theorem psi_check : (ptsN 13).all (fun P => (ptsN 13).all fun Q =>
    psiN (addN 13 P Q) == (psiN P + psiN Q) % 3) = true := by decide +kernel

theorem psi_add (X Y : (curve (784 : ZMod 13)).toAffine.Point) :
    psiN (coords (X + Y)) = (psiN (coords X) + psiN (coords Y)) % 3 := by
  rw [coords_add (by norm_num)]
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp psi_check _ (mem_ptsN X)) _
    (mem_ptsN Y))

/-- The cubic character at 13, as a homomorphism `E(ℚ) → ZMod 3`. -/
def psiHom (red : E.Point →+ (curve (784 : ZMod 13)).toAffine.Point) : E.Point →+ ZMod 3 :=
  AddMonoidHom.mk' (fun Q => (psiN (coords (red Q)) : ZMod 3)) fun P Q => by
    rw [map_add, psi_add, ZMod.natCast_mod, Nat.cast_add]

theorem psiN_some (x y : ℕ) : psiN (some (x, y)) = psiN (some (0, y)) := rfl

/-- The row point never reduces to `0` at 13: otherwise 7 would be a cube there. -/
theorem not_dvd13 {P0 P1 P2 : ℕ} (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3)
    (cop : Nat.Coprime (7 * P0 * P1) P2) : ¬ 13 ∣ P2 := by
  intro h
  have h0 : ¬ 13 ∣ P0 := fun h' => by
    have d := Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' 7) P1) h
    rw [cop.gcd_eq_one] at d
    norm_num at d
  have hmod : (7 * (P0 % 13) ^ 3 + (P1 % 13) ^ 3) % 13 = 0 := by
    have m1 : 7 * (P0 % 13) ^ 3 + (P1 % 13) ^ 3 ≡ 7 * P0 ^ 3 + P1 ^ 3 [MOD 13] :=
      (((Nat.mod_modEq P0 13).pow 3).mul_left 7).add ((Nat.mod_modEq P1 13).pow 3)
    rw [m1, heq]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow h (by norm_num)) 8)
  have chk : ∀ a < 13, ∀ b < 13, a ≠ 0 → (7 * a ^ 3 + b ^ 3) % 13 ≠ 0 := by decide
  exact chk _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
    (fun e => h0 (Nat.dvd_of_mod_eq_zero e)) hmod

/-- The `y`-coordinate of the reduced row point is `49 s³ - 28` with `s = P₀/P₂`. -/
theorem red_Q_y {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red)
    {P0 P1 P2 : ℕ} (hP2 : 0 < P2) (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) (hd : ¬ ℓ ∣ P2) :
    ∃ x : ℕ, coords (red (Qpt hP2 heq)) =
      some (x, (49 * (P0 * inv ℓ P2 % ℓ) ^ 3 + (ℓ - 28 % ℓ)) % ℓ) := by
  have hl : ℓ.Prime := Fact.out
  have lpos := hl.pos
  have dx : ((xQ P0 P1 P2).den : ℤ) ∣ (P2 : ℤ) ^ 2 := Rat.den_dvd _ _
  have dy : ((yQ P0 P2).den : ℤ) ∣ (P2 : ℤ) ^ 3 := Rat.den_dvd _ _
  have hxd : ((xQ P0 P1 P2).den : ZMod ℓ) ≠ 0 :=
    den_cast_ne (m := P2 ^ 2) (by exact_mod_cast dx) (fun h => hd (hl.dvd_of_dvd_pow h))
  have hyd : ((yQ P0 P2).den : ZMod ℓ) ≠ 0 :=
    den_cast_ne (m := P2 ^ 3) (by exact_mod_cast dy) (fun h => hd (hl.dvd_of_dvd_pow h))
  have p2 : (P2 : ZMod ℓ) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [Qpt, red_some hf _ hxd]
  set sN := P0 * inv ℓ P2 % ℓ with hsN
  have cs : (sN : ZMod ℓ) = P0 / P2 := by
    rw [hsN, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
      pow_sub_two h2, div_eq_mul_inv]
  have cy : ((yQ P0 P2 : ℚ) : ZMod ℓ) = 49 * sN ^ 3 - 28 := by
    have e : yQ P0 P2 * ((P2 ^ 3 : ℕ) : ℚ) = ((49 * (P0 : ℤ) ^ 3 - 28 * (P2 : ℤ) ^ 3 : ℤ) : ℚ) := by
      rw [yQ_eq hP2]
      have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
      push_cast
      field_simp
    have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
    rw [Rat.cast_mul_of_ne_zero hyd (by simp), Rat.cast_natCast, Rat.cast_intCast] at e2
    push_cast at e2
    rw [cs]
    field_simp
    linear_combination e2
  have vy : ((yQ P0 P2 : ℚ) : ZMod ℓ).val = (49 * sN ^ 3 + (ℓ - 28 % ℓ)) % ℓ :=
    val_of_cast (Nat.mod_lt _ lpos) (by
      rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod, cy]; push_cast; ring)
  rw [vy]
  exact ⟨_, rfl⟩

theorem psi_row : ∀ s < 13, psiN (some (0, (49 * s ^ 3 + (13 - 28 % 13)) % 13)) = 1 := by decide

theorem psi_G : psiN (some ((-7 : ZMod 13).val, (21 : ZMod 13).val)) = 1 := by decide
theorem psi_T : psiN (some ((0 : ZMod 13).val, (28 : ZMod 13).val)) = 2 := by decide

/-- **Kummer congruence.** If `m • Q = n • G + t • T` for the point of a diagonal triple, then
`m ≡ n + 2t (mod 3)`. -/
theorem kummer (h13 : ReductionHom 13) {P0 P1 P2 : ℕ} (hP2 : 0 < P2)
    (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) (cop : Nat.Coprime (7 * P0 * P1) P2) {m : ℕ} {n : ℤ}
    {t : ℕ} (hQ : m • Qpt hP2 heq = n • G + t • T) : ((m : ℤ) - n - 2 * t) % 3 = 0 := by
  obtain ⟨red, hf⟩ := h13
  have e := congrArg (psiHom red) hQ
  rw [map_nsmul, map_add, map_zsmul, map_nsmul] at e
  have hQ1 : psiHom red (Qpt hP2 heq) = 1 := by
    obtain ⟨x, hx⟩ := red_Q_y (by norm_num) hf hP2 heq (not_dvd13 heq cop)
    change ((psiN (coords (red (Qpt hP2 heq))) : ℕ) : ZMod 3) = 1
    rw [hx, psiN_some, psi_row _ (Nat.mod_lt _ (by norm_num))]
    rfl
  have hG1 : psiHom red G = 1 := by
    change ((psiN (coords (red G)) : ℕ) : ZMod 3) = 1
    rw [red_G hf, psi_G]; rfl
  have hT2 : psiHom red T = 2 := by
    change ((psiN (coords (red T)) : ℕ) : ZMod 3) = 2
    rw [red_T hf, psi_T]; rfl
  rw [hQ1, hG1, hT2] at e
  have e' : (((m : ℤ) - n - 2 * t : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [nsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at e
    linear_combination e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e'
  push_cast at d
  omega

/- ## The sieve at 11, 17, 23, 71 -/

def U11 : List ℕ := [2, 3, 5, 8, 9, 10]
def U17 : List ℕ := [3, 4, 5, 8, 9, 10, 13, 14, 15]
def U23 : List ℕ := [3, 5, 6, 7, 8, 10, 12, 15, 16, 17, 20, 21]
def U71 : List ℕ := [2, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 23, 25, 26, 28, 32, 34, 35, 37,
  39, 42, 43, 45, 47, 50, 52, 53, 59, 64, 65, 66, 67, 68, 70]

theorem rowU : rowUCheck 11 U11 = true ∧ rowUCheck 17 U17 = true ∧ rowUCheck 23 U23 = true ∧
    rowUCheck 71 U71 = true := by decide +kernel

def gN (ℓ : ℕ) : Option (ℕ × ℕ) := some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val)
def tN (ℓ : ℕ) : Option (ℕ × ℕ) := some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val)

theorem periods72 : ∀ ℓ ∈ [11, 17, 23, 71], mulN ℓ (gN ℓ) 72 = none ∧ mulN ℓ (tN ℓ) 3 = none ∧
    killedBy ℓ 72 = true := by decide +kernel

/-- No residue pair `(n mod 72, t mod 3)` with `n + 2t ≡ 1 (mod 3)` is allowed at all four primes. -/
theorem sieve72 : (List.range 72).all (fun a => (List.range 3).all fun b =>
    !(decide ((a + 2 * b) % 3 = 1)) ||
    !((allowedE 11 U11).contains (addN 11 (mulN 11 (gN 11) a) (mulN 11 (tN 11) b)) &&
      (allowedE 17 U17).contains (addN 17 (mulN 17 (gN 17) a) (mulN 17 (tN 17) b)) &&
      (allowedE 23 U23).contains (addN 23 (mulN 23 (gN 23) a) (mulN 23 (tN 23) b)) &&
      (allowedE 71 U71).contains (addN 71 (mulN 71 (gN 71) a) (mulN 71 (tN 71) b)))) = true := by
  decide +kernel

theorem red_of_coprime' {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} {e : ℕ} (hk : killedBy ℓ e = true)
    {Q : E.Point} {m m' : ℕ} (hmm : m * m' % e = 1) {n : ℤ} {t : ℕ}
    (hQ : m • Q = n • G + t • T) :
    red Q = red (((m' : ℤ) * n) • G + (m' * t) • T) := by
  have kill := killedBy_spec h2 hk (red Q)
  have h1 : (m * m') • red Q = red Q := by
    conv_lhs => rw [← Nat.mod_add_div (m * m') e, hmm, add_nsmul, one_nsmul, mul_nsmul, kill,
      nsmul_zero, add_zero]
  have h2' : m' • (n • G + t • T) = ((m' : ℤ) * n) • G + (m' * t) • T := by
    have e1 : m' • (n • G) = ((m' : ℤ) * n) • G := by rw [← natCast_zsmul, smul_smul]
    rw [nsmul_add, e1, smul_smul]
  rw [← h1, mul_nsmul, ← map_nsmul, hQ, ← map_nsmul, h2']

/-- The local membership of the row point at a sieve prime, in residue form. -/
theorem local_mem {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h7 : ¬ ℓ ∣ 7) (hℓ : ℓ ∈ [11, 17, 23, 71])
    (hR : ReductionHom ℓ) {U : List ℕ} {P0 P1 P2 : ℕ} (hP2 : 0 < P2)
    (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) (cop : Nat.Coprime (7 * P0 * P1) P2)
    (hU : projN ℓ (8 * P2 ^ 3) (7 * P0 ^ 3) ∈ U) {m m' : ℕ} (hmm : m * m' % 72 = 1) {n : ℤ} {t : ℕ}
    (hQ : m • Qpt hP2 heq = n • G + t • T) :
    addN ℓ (mulN ℓ (gN ℓ) ((((m' : ℤ) * n) % (72 : ℕ)).toNat))
      (mulN ℓ (tN ℓ) ((((m' * t : ℕ) : ℤ) % 3).toNat)) ∈ allowedE ℓ U := by
  obtain ⟨red, hf⟩ := hR
  obtain ⟨p1, p2, p3⟩ := periods72 ℓ hℓ
  have hm := Q_mem h2 h7 hf hP2 heq cop hU
  rw [red_of_coprime' h2 p3 hmm hQ, red_decomp h2 hf (by norm_num) p1 p2] at hm
  exact hm

/-- **Exclusion of `(7,1,8)` from the rank bound alone.** If every rational point of
`y² = x³ + 784` has a positive multiple in `ℤG + ℕT` (rank ≤ 1) and reduction at
5, 11, 13, 17, 23 and 71 is a homomorphism with the standard formula, then no primitive scale-133
row has exclusive decomposition `(7,1,8)`. No torsion hypothesis is used. -/
theorem not_781_of_finiteIndex (hFI : FiniteIndex) (h5 : ReductionHom 5) (h11 : ReductionHom 11)
    (h13 : ReductionHom 13) (h17 : ReductionHom 17) (h23 : ReductionHom 23)
    (h71 : ReductionHom 71) {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (q2 : 0 < P2)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3)) (e2 : c - a = h * (8 * P2 ^ 3))
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    False := by
  have hsum : h * (7 * P0 ^ 3) + h * (1 * P1 ^ 3) = h * (8 * P2 ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  have heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3 := by
    rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  have cop' : Nat.Coprime (7 * P0 * P1) P2 := by
    have a1 : Nat.Coprime (7 * P0) P2 := Nat.Coprime.coprime_dvd_left
      (Nat.mul_dvd_mul_left 7 (dvd_pow_self P0 (by norm_num)))
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c02)
    have a2 : Nat.Coprime P1 P2 := Nat.Coprime.coprime_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self P1 (by norm_num)) 1)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c12)
    exact Nat.Coprime.mul_left a1 a2
  obtain ⟨r11, r17, r23, r71⟩ := rowU
  have u11 := row_u (ℓ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r11 hab hbc cop hb hc hh e0 e2 c02
  have u17 := row_u (ℓ := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r17 hab hbc cop hb hc hh e0 e2 c02
  have u23 := row_u (ℓ := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r23 hab hbc cop hb hc hh e0 e2 c02
  have u71 := row_u (ℓ := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r71 hab hbc cop hb hc hh e0 e2 c02
  obtain ⟨m, hm0, hcop, n, t, hQ⟩ := gen6 hFI h5 h17 (Qpt q2 heq)
  have hk := kummer h13 q2 heq cop' hQ
  set m' := m ^ (Nat.totient 72 - 1)
  have hmm : m * m' % 72 = 1 := by
    have ht : 0 < Nat.totient 72 := Nat.totient_pos.mpr (by norm_num)
    rw [show m * m' = m ^ Nat.totient 72 by rw [← pow_succ', Nat.sub_add_cancel ht]]
    exact Nat.ModEq.pow_totient hcop
  have m11 := local_mem (ℓ := 11) (by norm_num) (by norm_num) (by simp) h11 q2 heq cop' u11 hmm hQ
  have m17 := local_mem (ℓ := 17) (by norm_num) (by norm_num) (by simp) h17 q2 heq cop' u17 hmm hQ
  have m23 := local_mem (ℓ := 23) (by norm_num) (by norm_num) (by simp) h23 q2 heq cop' u23 hmm hQ
  have m71 := local_mem (ℓ := 71) (by norm_num) (by norm_num) (by simp) h71 q2 heq cop' u71 hmm hQ
  -- the residues and the Kummer congruence
  set A := (((m' : ℤ) * n) % (72 : ℕ)).toNat
  set B := (((m' * t : ℕ) : ℤ) % 3).toNat
  have hA : A < 72 := by omega
  have hB : B < 3 := by omega
  have hcong : (A + 2 * B) % 3 = 1 := by
    have h1 : ((m' : ℤ) * n + 2 * ((m' * t : ℕ) : ℤ)) % 3 = 1 := by
      have hmm3 : ((m * m' : ℕ) : ℤ) % 3 = 1 := by omega
      have e3 : (m' : ℤ) * n + 2 * ((m' * t : ℕ) : ℤ) =
          (m * m' : ℕ) - (m' : ℤ) * ((m : ℤ) - n - 2 * t) := by push_cast; ring
      rw [e3]
      have hd : (3 : ℤ) ∣ (m' : ℤ) * ((m : ℤ) - n - 2 * t) :=
        Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hk) _
      omega
    omega
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp sieve72 A (List.mem_range.mpr hA)) B (List.mem_range.mpr hB)
  rw [decide_eq_true hcong, List.contains_iff_mem.mpr m11, List.contains_iff_mem.mpr m17,
    List.contains_iff_mem.mpr m23, List.contains_iff_mem.mpr m71] at hs
  exact absurd hs (by decide)

end OMA.SemiMagicCubes.ExclusiveDiagonalTorsion

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTorsion.tors2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTorsion.tors3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTorsion.kummer
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTorsion.sieve72
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTorsion.not_781_of_finiteIndex
