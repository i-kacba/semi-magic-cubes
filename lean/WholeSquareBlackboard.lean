import Mathlib

/-! Whole-square blackboard, round 1.

* `inert_scale_valuation`, `same_scale_sync`: on a primitive integral point of the
  row cubic `q y³ = p z³ + (q-p) x³`, an inert prime `ℓ ≡ 2 (mod 3)` with `ℓ ∤ p`
  sees the scale class `(y³-x³)/(p x³)` only through `v_ℓ(y-x)`; same-scale points
  agree there modulo 3.
* `tangent_point`, `tangent_point_not_positive`: the tangent at the base point
  `(1:1:1)` meets the row cubic again at `(p+q : q-2p : p-2q)`, never a positive row.
* `twisted_starts`, `twisted_configuration`: the three rational starts of the twisted
  control `β = -1584-720ω` are two points collinear with the base point and the
  tangent point at the base point.
* `index_bound`: the combinatorial core of the conditional rank-one exclusion. -/

namespace OMA.SemiMagicCubes.WholeSquareBlackboard

/-- At an inert prime the Eisenstein norm form has only the trivial zero
(the argument of `EdgeGluing.inert_quadratic_residue`). -/
theorem inert_norm_zero {p : ℕ} [hp : Fact p.Prime] (hinert : p % 3 = 2)
    {x y : ZMod p} (h : x^2 + x*y + y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases y0 : y = 0
  · rw [y0] at h
    exact ⟨by simpa using h, y0⟩
  let r := x / y
  have hr : r^2 + r + 1 = 0 := by dsimp [r]; field_simp; linear_combination h
  have hr0 : r ≠ 0 := by rintro e; rw [e] at hr; simp at hr
  have hr3 : r^3 = 1 := by linear_combination (r - 1) * hr
  have hh := ZMod.pow_card_sub_one_eq_one hr0
  have hp' : p - 1 = 3 * (p / 3) + 1 := by omega
  rw [hp', pow_add, pow_mul, hr3, one_pow, pow_one, one_mul] at hh
  rw [hh] at hr
  have h3 : ((3:ℕ) : ZMod p) = 0 := by norm_num at hr ⊢; linear_combination hr
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
  have peq : p = 3 :=
    (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.out.ne_one
  omega

/-- On a primitive integral point of the row cubic, an inert prime not dividing `p`
does not divide `x² + xy + y²`. -/
theorem inert_norm_not_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hinert : ℓ % 3 = 2)
    {p q x y z : ℤ} (hcurve : q * y^3 = p * z^3 + (q - p) * x^3)
    (hp : ¬ (ℓ:ℤ) ∣ p) (hprim : ¬ ((ℓ:ℤ) ∣ x ∧ (ℓ:ℤ) ∣ y ∧ (ℓ:ℤ) ∣ z)) :
    ¬ (ℓ:ℤ) ∣ x^2 + x*y + y^2 := by
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2 + x*y + y^2) ℓ).mpr hd
  push_cast at hz
  obtain ⟨hx, hy⟩ := inert_norm_zero hinert hz
  have hxd : (ℓ:ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x ℓ).mp hx
  have hyd : (ℓ:ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y ℓ).mp hy
  have hpz : (ℓ:ℤ) ∣ p * z^3 := by
    have e : p * z^3 = q * y^3 - (q - p) * x^3 := by linear_combination (-1 : ℤ) * hcurve
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left (dvd_pow hyd (by norm_num)) _)
      (Dvd.dvd.mul_left (dvd_pow hxd (by norm_num)) _)
  have hpr : Prime (ℓ:ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
  rcases hpr.dvd_or_dvd hpz with h | h
  · exact hp h
  · exact hprim ⟨hxd, hyd, hpr.dvd_of_dvd_pow h⟩

/-- The inert valuation of the cube difference of a row equals that of its root step. -/
theorem inert_scale_valuation {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hinert : ℓ % 3 = 2)
    {p q x y z : ℤ} (hcurve : q * y^3 = p * z^3 + (q - p) * x^3)
    (hp : ¬ (ℓ:ℤ) ∣ p) (hprim : ¬ ((ℓ:ℤ) ∣ x ∧ (ℓ:ℤ) ∣ y ∧ (ℓ:ℤ) ∣ z)) (hxy : y ≠ x) :
    padicValInt ℓ (y^3 - x^3) = padicValInt ℓ (y - x) := by
  have hn := inert_norm_not_dvd hinert hcurve hp hprim
  have hne : x^2 + x*y + y^2 ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy
  have e : y^3 - x^3 = (y - x) * (x^2 + x*y + y^2) := by ring
  rw [e, padicValInt.mul hsub hne, padicValInt.eq_zero_of_not_dvd hn, add_zero]

theorem padicValInt_pow {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a^n) = n * padicValInt ℓ a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero k ha) ha, ih]
    ring

/-- Same-scale synchronization at an inert prime.  Two primitive integral points of the
row cubic whose scale classes `(y³-x³)/(p x³)` differ by the rational cube `(c/d)³`
have the same `ℓ`-adic order of `y-x` modulo 3. -/
theorem same_scale_sync {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hinert : ℓ % 3 = 2)
    {p q x₁ y₁ z₁ x₂ y₂ z₂ c d : ℤ}
    (h₁ : q * y₁^3 = p * z₁^3 + (q - p) * x₁^3) (h₂ : q * y₂^3 = p * z₂^3 + (q - p) * x₂^3)
    (hp : ¬ (ℓ:ℤ) ∣ p)
    (pr₁ : ¬ ((ℓ:ℤ) ∣ x₁ ∧ (ℓ:ℤ) ∣ y₁ ∧ (ℓ:ℤ) ∣ z₁))
    (pr₂ : ¬ ((ℓ:ℤ) ∣ x₂ ∧ (ℓ:ℤ) ∣ y₂ ∧ (ℓ:ℤ) ∣ z₂))
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ x₁) (hy₂ : y₂ ≠ x₂) (hc : c ≠ 0) (hd : d ≠ 0)
    (scale : (y₁^3 - x₁^3) * x₂^3 * c^3 = (y₂^3 - x₂^3) * x₁^3 * d^3) :
    padicValInt ℓ (y₁ - x₁) % 3 = padicValInt ℓ (y₂ - x₂) % 3 := by
  have v₁ := inert_scale_valuation hinert h₁ hp pr₁ hy₁
  have v₂ := inert_scale_valuation hinert h₂ hp pr₂ hy₂
  have n₁ : y₁^3 - x₁^3 ≠ 0 := by
    intro h
    have : (y₁ - x₁) * (x₁^2 + x₁*y₁ + y₁^2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact hy₁ (by linarith)
    · exact inert_norm_not_dvd hinert h₁ hp pr₁ (h' ▸ dvd_zero _)
  have n₂ : y₂^3 - x₂^3 ≠ 0 := by
    intro h
    have : (y₂ - x₂) * (x₂^2 + x₂*y₂ + y₂^2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact hy₂ (by linarith)
    · exact inert_norm_not_dvd hinert h₂ hp pr₂ (h' ▸ dvd_zero _)
  have hv := congrArg (padicValInt ℓ) scale
  rw [padicValInt.mul (mul_ne_zero n₁ (pow_ne_zero 3 hx₂)) (pow_ne_zero 3 hc),
    padicValInt.mul n₁ (pow_ne_zero 3 hx₂),
    padicValInt.mul (mul_ne_zero n₂ (pow_ne_zero 3 hx₁)) (pow_ne_zero 3 hd),
    padicValInt.mul n₂ (pow_ne_zero 3 hx₁)] at hv
  rw [padicValInt_pow hx₁, padicValInt_pow hx₂, padicValInt_pow hc, padicValInt_pow hd,
    v₁, v₂] at hv
  omega

/-- The tangent to `q y³ = p z³ + (q-p) x³` at `(1:1:1)`: along the tangent direction
`(p, 0, -(q-p))` the cubic has a double root at the base point and the root
`t = 3/(q-2p)`, which is the point `(p+q : q-2p : p-2q)`. -/
theorem tangent_point (p q t : ℚ) :
    q * 1^3 - p * (1 - t*(q-p))^3 - (q-p) * (1 + t*p)^3
      = -p*(q-p)*t^2*(3*q + (2*p - q)*q*t) ∧
    q * (q-2*p)^3 - p * (p-2*q)^3 - (q-p) * (p+q)^3 = 0 ∧
    -(q-p) * (p+q) + q * (q-2*p) - p * (p-2*q) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- No rescaling of `(p+q, q-2p, p-2q)` has three positive coordinates when `0 < p < q`. -/
theorem tangent_point_not_positive {p q : ℚ} (hp : 0 < p) (hq : p < q) (l : ℚ) :
    ¬ (0 < l*(p+q) ∧ 0 < l*(q-2*p) ∧ 0 < l*(p-2*q)) := by
  rintro ⟨h1, -, h3⟩
  rcases lt_trichotomy l 0 with hl | hl | hl
  · nlinarith
  · subst hl; simp at h1
  · nlinarith

/-- Eisenstein integers `a + b ω` as pairs. -/
def emul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1 - a.2*b.2)
def ecube (a : ℤ × ℤ) : ℤ × ℤ := emul (emul a a) a

/-- The twisted row cubic for `β = -1584 - 720ω`, in coordinates `y = u + vω`:
`5 Re(y³ - x³) - 11 Im(y³)` in the basis `1, ω`, so its rational points are exactly the
rows with `y³ - x³ ∈ ℚ·β`. -/
def Ftw (x u v : ℤ) : ℤ := 5*u^3 - 33*u^2*v + 18*u*v^2 + 5*v^3 - 5*x^3

theorem ecube_formula (u v : ℤ) :
    ecube (u, v) = (u^3 - 3*u*v^2 + v^3, 3*u^2*v - 3*u*v^2) := by
  simp only [ecube, emul, Prod.mk.injEq]; constructor <;> ring

theorem Ftw_formula (x u v : ℤ) :
    Ftw x u v = 5 * ((ecube (u, v)).1 - x^3) - 11 * (ecube (u, v)).2 := by
  rw [ecube_formula]; simp only [Ftw]; ring

/-- The three rational starts `c = -2, 10, 17` of the twisted control:
`c³ + β = (u + vω)³`. -/
theorem twisted_starts :
    ecube (-12, -2) = ((-2)^3 - 1584, -720) ∧
    ecube (-10, -4) = (10^3 - 1584, -720) ∧
    ecube (-16, -15) = (17^3 - 1584, -720) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ecube, emul]

/-- The configuration: base point `O = (1,1,0)`, starts `A = (-2,-12,-2)`,
`B = (10,-10,-4)`, `C = (17,-16,-15)` lie on `Ftw = 0`; `O, A, B` are collinear;
`C ≠ O` lies on the tangent line at `O` (gradient `(-15, 15, -33)`), so `C` is the
tangent point and `A + B = C` in the group with origin `O`. -/
theorem twisted_configuration :
    Ftw 1 1 0 = 0 ∧ Ftw (-2) (-12) (-2) = 0 ∧ Ftw 10 (-10) (-4) = 0 ∧
    Ftw 17 (-16) (-15) = 0 ∧
    (1 * ((-12) * (-4) - (-2) * (-10)) - 1 * ((-2) * (-4) - (-2) * 10)
      + 0 * ((-2) * (-10) - (-12) * 10) : ℤ) = 0 ∧
    ((-15) * 17 + 15 * (-16) + (-33) * (-15) : ℤ) = 0 ∧
    (-15 : ℤ) = -15 * 1^2 ∧ (15 : ℤ) = 15*1^2 - 66*1*0 + 18*0^2 ∧
    (-33 : ℤ) = -33*1^2 + 36*1*0 + 15*0^2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Ftw]

/-- Combinatorial core of the conditional rank-one exclusion.  `N i` is the order of the
generator modulo the inert prime `i`.  The hypothesis `sync` is only used at a prime whose
order equals the largest index: there `(EDS)`, `PD(R₀)` and `same_scale_sync` give it,
since the largest point `±rG` has depth `≢ 0 (mod 3)` at that prime, so every same-scale
index has positive depth there and is divisible by `r`.  Conclusion: three distinct
nonzero same-scale indices all have absolute value at most `R₀`. -/
theorem index_bound {ι : Type*} (N : ι → ℕ) (R₀ : ℕ)
    (prim : ∀ r : ℕ, R₀ < r → ∃ i, N i = r)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (sync : ∀ i, R₀ < N i → (a.natAbs = N i ∨ b.natAbs = N i ∨ c.natAbs = N i) →
      (N i : ℤ) ∣ a ∧ (N i : ℤ) ∣ b ∧ (N i : ℤ) ∣ c) :
    a.natAbs ≤ R₀ ∧ b.natAbs ≤ R₀ ∧ c.natAbs ≤ R₀ := by
  by_contra hcon
  set m := max (max a.natAbs b.natAbs) c.natAbs with hm
  have hmR : R₀ < m := by
    by_contra h'
    have h := not_lt.mp h'
    exact hcon ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h,
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h,
      le_trans (le_max_right _ _) h⟩
  obtain ⟨i, hi⟩ := prim m hmR
  -- the maximum is attained by one of the three indices
  have att : a.natAbs = N i ∨ b.natAbs = N i ∨ c.natAbs = N i := by
    rw [hi]
    rcases max_choice (max a.natAbs b.natAbs) c.natAbs with h | h
    · rcases max_choice a.natAbs b.natAbs with h' | h'
      · exact Or.inl (by rw [hm, h, h'])
      · exact Or.inr (Or.inl (by rw [hm, h, h']))
    · exact Or.inr (Or.inr (by rw [hm, h]))
  have hall : (m : ℤ) ∣ a ∧ (m : ℤ) ∣ b ∧ (m : ℤ) ∣ c := by
    have := sync i (hi ▸ hmR) att
    rw [hi] at this
    exact this
  have lower : ∀ x : ℤ, x ≠ 0 → (m : ℤ) ∣ x → m ≤ x.natAbs := fun x hx hdx =>
    Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (by
      have := Int.natAbs_dvd_natAbs.mpr hdx
      simpa using this)
  have ea : a.natAbs = m := le_antisymm
    (le_trans (le_max_left _ _) (le_max_left _ _)) (lower a ha hall.1)
  have eb : b.natAbs = m := le_antisymm
    (le_trans (le_max_right _ _) (le_max_left _ _)) (lower b hb hall.2.1)
  have ec : c.natAbs = m := le_antisymm (le_max_right _ _) (lower c hc hall.2.2)
  rcases Int.natAbs_eq a with ha' | ha' <;> rcases Int.natAbs_eq b with hb' | hb' <;>
    rcases Int.natAbs_eq c with hc' | hc' <;> rw [ea] at ha' <;> rw [eb] at hb' <;>
    rw [ec] at hc' <;> omega

end OMA.SemiMagicCubes.WholeSquareBlackboard

open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms inert_scale_valuation
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms same_scale_sync
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms tangent_point
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms tangent_point_not_positive
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms twisted_starts
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms twisted_configuration
open OMA.SemiMagicCubes.WholeSquareBlackboard in
#print axioms index_bound
