import ExclusiveDiagonal3926DualLocal

/-! # The surviving dual classes on `H : a³ − b³ = 31408 w³`

For a primitive point of `H` with `w ≠ 0`, write `X = a − ηb`, `A = a − b`. The class of
`f = X/A` modulo cubes in `ℚ(ζ₃)` is the dual Kummer class of the point. This file proves, with no
hypothesis:

* `class3`: in any domain with a root `z` of `z² + z + 1`, the pair form together with `local2`
  and `local151` gives `X·δ³ = A·c·γ³` with `δ ≠ 0` and `c` one of
  `c₀ = z²·3926²`, `c₁ = 4z²·π̄₁₃π₁₅₁`, `c₂ = 4z²·π₁₃π̄₁₅₁`.
  This uses `X·31408w³ = A·X²X̄`, `13 = π₁₃π̄₁₃` and `151 = π₁₅₁π̄₁₅₁`. In the coordinates
  `(κ', e₁₃, e₁₅₁)` of `η, π₁₃/π̄₁₃, π₁₅₁/π̄₁₅₁` the classes are `(2,0,0)`, `(2,1,2)`, `(2,2,1)`.
* `reps`: all three are attained. `(−70, −106, 3)` has class `c₁` and `(106, 70, 3)` has class
  `c₂`; their images under `φ̂` are `P₂ = (7420/9, −767008/27)` and `−P₂`. The point
  `(1028122, 46622, 32585)` has class `c₀`.
* `dual_class`: the statement in `𝓞(ℚ(ζ₃))` for every primitive point of `H` with `w ≠ 0`.
* `descent_interface`: every `P ∈ E(ℚ)` is `n•P₁ + t•T + Q`. Here `Q = O`, or `Q = φ̂(a : b : w)`
  for a primitive point of `H` whose dual class is `c₀`, `c₁` or `c₂`.

To get `E(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E(ℚ)` from `descent_interface`, the remaining inputs are:
class `c₀` gives `Q ∈ 3E(ℚ)`; class `c₁` gives `Q − P₂ ∈ 3E(ℚ)`; class `c₂` gives
`Q + P₂ ∈ 3E(ℚ)`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass

open RectangleQuotientRankDual NumberField ExclusiveDiagonalPhi ExclusiveDiagonalSelmer
  ExclusiveDiagonal3926Dual ExclusiveDiagonal3926DualLocal

section Class

variable {R : Type*} [CommRing R] [IsDomain R] {z : R}

/-- The class `η²·3926²`, i.e. `(κ', e₁₃, e₁₅₁) = (2,0,0)`. -/
def c0 (z : R) : R := z ^ 2 * 3926 ^ 2

/-- The class `4η²·π̄₁₃π₁₅₁`, i.e. `(2,1,2)`; attained by `P₂`. -/
def c1 (z : R) : R := 4 * z ^ 2 * ev z p13b * ev z p151

/-- The class `4η²·π₁₃π̄₁₅₁`, i.e. `(2,2,1)`; attained by `−P₂`. -/
def c2 (z : R) : R := 4 * z ^ 2 * ev z p13 * ev z p151b

omit [IsDomain R] in
lemma conj_p13 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p13 = ev z p13b := by
  simp only [ev, p13, p13b]; push_cast; linear_combination hz

omit [IsDomain R] in
lemma conj_p13b (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p13b = ev z p13 := by
  simp only [ev, p13, p13b]; push_cast; linear_combination (-1 : R) * hz

omit [IsDomain R] in
lemma conj_p151 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p151 = ev z p151b := by
  simp only [ev, p151, p151b]; push_cast; linear_combination (5 : R) * hz

omit [IsDomain R] in
lemma conj_p151b (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p151b = ev z p151 := by
  simp only [ev, p151, p151b]; push_cast; linear_combination (-5 : R) * hz

omit [IsDomain R] in
lemma q13 (hz : z ^ 2 + z + 1 = 0) : ev z p13 * ev z p13b = 13 := by
  simp only [ev, p13, p13b]; push_cast; linear_combination (-1 : R) * hz

omit [IsDomain R] in
lemma q151 (hz : z ^ 2 + z + 1 = 0) : ev z p151 * ev z p151b = 151 := by
  simp only [ev, p151, p151b]; push_cast; linear_combination (-25 : R) * hz

/-- **The three surviving dual classes.** Under the pair form and the local conditions at 2 and
151, `X·δ³ = A·c·γ³` with `c ∈ {c₀, c₁, c₂}` and `δ ≠ 0`. -/
theorem class3 (hz : z ^ 2 + z + 1 = 0) (h2 : (2 : R) ≠ 0) (h13 : (13 : R) ≠ 0)
    (h151 : (151 : R) ≠ 0) {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ}
    (hs : s = 1 ∨ s = -1) (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3) (hw : (w : R) ≠ 0)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d)
    (hc2 : (k + 2 * n2 + 2 * n3 + n4 + 2 * n5 + n6) % 3 = 2)
    (hc151 : (k + 2 * n2 + n3 + 2 * n4 + n5 + 2 * n6) % 3 = 2) :
    ∃ c γ δ : R, (c = c0 z ∨ c = c1 z ∨ c = c2 z) ∧ δ ≠ 0 ∧
      ev z (LX a b) * δ ^ 3 = ((a - b : ℤ) : R) * c * γ ^ 3 := by
  have hX : ev z (LX a b) = s * ((z ^ k * 2 ^ n1 * (z - 1) ^ n2 * ev z p13 ^ n3 *
      ev z p13b ^ n4 * ev z p151 ^ n5 * ev z p151b ^ n6) * ev z d ^ 3) := by
    rw [h, ev_form6 hz]
  have hXb : ev (z ^ 2) (LX a b) = s * (((z ^ 2) ^ k * 2 ^ n1 *
      ((-1) ^ n2 * (z ^ 2) ^ n2 * (z - 1) ^ n2) * ev z p13b ^ n3 * ev z p13 ^ n4 *
      ev z p151b ^ n5 * ev z p151 ^ n6) * ev (z ^ 2) d ^ 3) := by
    rw [h, ev_form6 (root_sq hz), conj_p13 hz, conj_p13b hz, conj_p151 hz, conj_p151b hz,
      conj_lam hz, mul_pow, neg_pow]
  have hnorm : ((a - b : ℤ) : R) * (ev z (LX a b) * ev (z ^ 2) (LX a b)) =
      31408 * (w : R) ^ 3 := by
    rw [ev_norm hz]
    have e : (a - b) * znorm (LX a b) = 31408 * w ^ 3 := by
      simp only [znorm, LX]; linear_combination hH
    have e' := congrArg (Int.cast : ℤ → R) e
    push_cast at e' ⊢
    exact e'
  have hs2 : (s : R) ^ 2 = 1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨σ, hσ⟩ : ∃ σ : R, σ = (s : R) ^ 3 * (-1) ^ n2 := ⟨_, rfl⟩
  have hσ3 : σ ^ 3 = σ := by
    have e2 : σ ^ 2 = 1 := by
      rw [hσ, mul_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, hs2,
        one_pow, one_mul, mul_comm n2 2, pow_mul]
      norm_num
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [e2, mul_one]
  obtain ⟨M, hM⟩ : ∃ M : R, M = 2 ^ n1 * (z - 1) ^ n2 * ev z d ^ 2 * ev (z ^ 2) d := ⟨_, rfl⟩
  have hY : ev z (LX a b) * (31408 * (w : R) ^ 3) = ((a - b : ℤ) : R) *
      (σ * z ^ (4 * k + 2 * n2) * ev z p13 ^ (2 * n3 + n4) * ev z p13b ^ (n3 + 2 * n4) *
        ev z p151 ^ (2 * n5 + n6) * ev z p151b ^ (n5 + 2 * n6) * M ^ 3) := by
    rw [← hnorm, hσ, hM, hX, hXb]
    ring
  obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 2 + 3 * q := ⟨(4 * k + 2 * n2 - 2) / 3, by omega⟩
  have hres : (2 * n3 + n4) % 3 = 0 ∨ (2 * n3 + n4) % 3 = 1 ∨ (2 * n3 + n4) % 3 = 2 := by omega
  rcases hres with hr | hr | hr
  · obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    have h7852 : (7852 : R) ≠ 0 := by
      rw [show (7852 : R) = 2 * 2 * 13 * 151 by norm_num]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h13) h151
    refine ⟨c0 z, σ * (z ^ q * ev z p13 ^ m1 * ev z p13b ^ m2 * ev z p151 ^ m3 *
      ev z p151b ^ m4 * M), 7852 * w, Or.inl rfl, mul_ne_zero h7852 hw, ?_⟩
    rw [mul_pow σ, hσ3, show ev z (LX a b) * (7852 * (w : R)) ^ 3 =
      ev z (LX a b) * (31408 * (w : R) ^ 3) * 3926 ^ 2 by ring, hY, hq, hm1, hm2, hm3, hm4, c0]
    ring
  · obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 1 + 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 2 + 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 2 + 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 1 + 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    refine ⟨c1 z, σ * (z ^ q * ev z p13 ^ m1 * ev z p13b ^ m2 * ev z p151 ^ m3 *
      ev z p151b ^ m4 * M), 4 * w, Or.inr (Or.inl rfl), mul_ne_zero (by
        rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hw, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero h13 h151)
    rw [mul_pow σ, hσ3, show (13 : R) * 151 * (ev z (LX a b) * (4 * (w : R)) ^ 3) =
      4 * (ev z (LX a b) * (31408 * (w : R) ^ 3)) by ring, hY, hq, hm1, hm2, hm3, hm4,
      ← q13 hz, ← q151 hz, c1]
    ring
  · obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 2 + 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 1 + 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 1 + 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 2 + 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    refine ⟨c2 z, σ * (z ^ q * ev z p13 ^ m1 * ev z p13b ^ m2 * ev z p151 ^ m3 *
      ev z p151b ^ m4 * M), 4 * w, Or.inr (Or.inr rfl), mul_ne_zero (by
        rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hw, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero h13 h151)
    rw [mul_pow σ, hσ3, show (13 : R) * 151 * (ev z (LX a b) * (4 * (w : R)) ^ 3) =
      4 * (ev z (LX a b) * (31408 * (w : R) ^ 3)) by ring, hY, hq, hm1, hm2, hm3, hm4,
      ← q13 hz, ← q151 hz, c2]
    ring

omit [IsDomain R] in
/-- **The three classes are attained.** `(−70, −106, 3)` and `(106, 70, 3)` lie on `H`, map to
`P₂` and `−P₂` under `φ̂`, and have classes `c₁` and `c₂`; `(1028122, 46622, 32585)` lies on
`H` and has class `c₀`. -/
theorem reps (hz : z ^ 2 + z + 1 = 0) :
    (-70 : ℤ) ^ 3 - (-106) ^ 3 = 31408 * 3 ^ 3 ∧ (106 : ℤ) ^ 3 - 70 ^ 3 = 31408 * 3 ^ 3 ∧
      (1028122 : ℤ) ^ 3 - 46622 ^ 3 = 31408 * 32585 ^ 3 ∧
      ((-70 : ℚ) * (-106)) / 3 ^ 2 = 7420 / 9 ∧
      (((-70 : ℚ)) ^ 3 + (-106) ^ 3) / (2 * 3 ^ 3) = -767008 / 27 ∧
      ((106 : ℚ) * 70) / 3 ^ 2 = 7420 / 9 ∧ ((106 : ℚ) ^ 3 + 70 ^ 3) / (2 * 3 ^ 3) = 767008 / 27 ∧
      ev z (LX (-70) (-106)) * (-2 + 2 * z) ^ 3 = (((-70) - (-106) : ℤ) : R) * c1 z * 1 ^ 3 ∧
      ev z (LX 106 70) * (-2 + 2 * z) ^ 3 = ((106 - 70 : ℤ) : R) * c2 z * (1 + z) ^ 3 ∧
      ev z (LX 1028122 46622) * 19630 ^ 3 =
        ((1028122 - 46622 : ℤ) : R) * c0 z * (92 + 59 * z) ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩ <;>
    simp only [ev, LX, c0, c1, c2, p13, p13b, p151, p151b] <;> push_cast
  · linear_combination ((1568 : R) * z ^ 2 - 3088 * z + 560) * hz
  · linear_combination ((720 : R) * z ^ 5 + 1296 * z ^ 4 - 6336 * z ^ 3 - 13376 * z ^ 2 +
      3952 * z - 848) * hz
  · linear_combination ((-3107040608087026000 : R) * z ^ 3 - 11427590033133638000 * z ^ 2 -
      8129539172208168000 * z + 7776882748644334000) * hz

end Class

/-! ## In `𝓞(ℚ(ζ₃))` -/

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The dual class of a primitive point of `H`.** In `ℤ[η] = 𝓞(ℚ(ζ₃))`,
`(a − ηb)·δ³ = (a − b)·c·γ³` with `δ ≠ 0` and `c ∈ {c₀, c₁, c₂}`. -/
theorem dual_class {a b w : ℤ} (hprim : Primitive a b w) (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3)
    (hw : w ≠ 0) :
    ∃ c γ δ : 𝓞 (CyclotomicField 3 ℚ),
      (c = c0 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger ∨
        c = c1 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger ∨
        c = c2 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) ∧
      δ ≠ 0 ∧
      ((a : 𝓞 (CyclotomicField 3 ℚ)) -
        b * (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) * δ ^ 3 =
        ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨s, k, n1, n2, n3, n4, n5, n6, d, hs, hd, hf⟩ := pair_form31408 hζ hprim hH hw
  have hc2 := local2 hprim hH hs hd hf
  have hc151 := local151 hprim hH hw hs hf
  obtain ⟨c, γ, δ, hcs, hδ, he⟩ := class3 (RectangleQuotientRankFactorization.eta_rel hζ)
    (by norm_num) (by norm_num) (by norm_num) hs hH (by exact_mod_cast hw) hf hc2 hc151
  refine ⟨c, γ, δ, hcs, hδ, ?_⟩
  rw [← he, ev_LX']

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The combined descent interface.** Every `P ∈ E(ℚ)` is `n•P₁ + t•T + Q`, where `Q = O` or
`Q = φ̂(a : b : w)` for a primitive point of `H : a³ − b³ = 31408 w³` with `w ≠ 0` whose dual class
is `c₀`, `c₁` or `c₂`. -/
theorem descent_interface (P : ExclusiveDiagonal3926Descent.E.Point) :
    ∃ n t : ℕ, ∃ Q : ExclusiveDiagonal3926Descent.E.Point,
      P = n • ExclusiveDiagonal3926Descent.P1 + t • ExclusiveDiagonal3926Descent.T + Q ∧
      (Q = 0 ∨ ∃ (x y : ℚ) (h : ExclusiveDiagonal3926Descent.E.Nonsingular x y) (a b w : ℤ),
        Q = .some x y h ∧ Primitive a b w ∧ w ≠ 0 ∧ a ^ 3 - b ^ 3 = 31408 * w ^ 3 ∧
        x = (a * b : ℚ) / w ^ 2 ∧ y = ((a : ℚ) ^ 3 + b ^ 3) / (2 * w ^ 3) ∧
        ∃ c γ δ : 𝓞 (CyclotomicField 3 ℚ),
          (c = c0 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger ∨
            c = c1 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger ∨
            c = c2 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) ∧
          δ ≠ 0 ∧
          ((a : 𝓞 (CyclotomicField 3 ℚ)) -
            b * (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) * δ ^ 3 =
            ((a - b : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3) := by
  obtain ⟨n, t, Q, hP, hQ⟩ := ExclusiveDiagonal3926DescentCover.lift_H P
  refine ⟨n, t, Q, hP, ?_⟩
  rcases hQ with h0 | ⟨x, y, h, a, b, w, hQ, hp, hw, hH, hx, hy⟩
  · exact Or.inl h0
  · right
    exact ⟨x, y, h, a, b, w, hQ, hp, hw, hH, hx, hy, dual_class hp hH hw⟩

end OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.q13
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.q151
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.class3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.reps
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.dual_class
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualClass.descent_interface
