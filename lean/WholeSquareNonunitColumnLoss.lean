import WholeSquareInertNonunitControl
import WholeSquareMixedMinor

/-! A local control for the uncaptured part of the six gaps in the mixed minor K. -/

namespace OMA.SemiMagicCubes.WholeSquareNonunitColumnLoss

open Matrix
open WholeSquareInertNonunitControl (Mat gapProduct)

/-- Cube values with L equal to the cube of the scale. -/
def values {R : Type} [Ring R] (L : R) : Mat R :=
  fun i j => ![1, 8, 27] i * L + ![0, 1, 2] j

theorem additive_values {R : Type} [CommRing R] (L : R) (i j : Fin 3) :
    values L i j + values L 0 0 = values L i 0 + values L 0 j := by
  unfold values
  ring

theorem gap_factorization {R : Type} [CommRing R] (t : R) :
    gapProduct (values (t^3)) = 6916 * t^9 := by
  simp [gapProduct, values]
  ring

/-- The three row gaps followed by the three column gaps, all in increasing index order. -/
def axialGaps (L : ℤ) : Fin 6 → ℤ :=
  let B := values L
  ![B 1 0 - B 0 0, B 2 0 - B 0 0, B 2 0 - B 1 0,
    B 0 1 - B 0 0, B 0 2 - B 0 0, B 0 2 - B 0 1]

theorem axialGaps_eq (L : ℤ) : axialGaps L = ![7*L, 26*L, 19*L, 1, 2, 1] := by
  funext i
  fin_cases i <;> simp [axialGaps, values] <;> ring

/-- H is the least gap and G is the gcd of the six gaps. -/
theorem gap_min_gcd (t : ℤ) (ht : 1 ≤ t) :
    IsLeast (Set.range (axialGaps (t^3))) 1 ∧
    (Finset.univ : Finset (Fin 6)).gcd (fun i => (axialGaps (t^3) i).natAbs) = 1 := by
  rw [axialGaps_eq]
  have hL : 1 ≤ t^3 := one_le_pow₀ ht
  constructor
  · refine ⟨⟨3, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp <;> omega
  · exact Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ (3 : Fin 6)))

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def scale (s : ℕ) : ℤ_[p] := (p : ℤ_[p])^s

def Realizes (s : ℕ) (g : Mat ℤ_[p]) : Prop :=
  ∀ i j, g i j ^ 3 = values ((scale (p := p) s)^3) i j

local notation "red" => PadicInt.toZMod

private theorem red_prime_ne_zero {q : ℕ} (hq : q.Prime) (hne : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

private theorem red_scale {s : ℕ} (hs : 0 < s) : red (scale (p := p) s) = 0 := by
  simp [scale, Nat.ne_of_gt hs]

private theorem dvd_iff_red_zero {x : ℤ_[p]} : (p : ℤ_[p]) ∣ x ↔ red x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem unit_of_red {x : ℤ_[p]} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h (dvd_iff_red_zero.mp ((PadicInt.norm_lt_one_iff_dvd x).mp
    (PadicInt.not_isUnit_iff.mp hn)))

private theorem exact_factor_valuation (n : ℕ) {u : ℤ_[p]} (hu : red u ≠ 0) :
    (p : ℤ_[p])^n * u ≠ 0 ∧ ((p : ℤ_[p])^n * u).valuation = n := by
  have hu0 := (unit_of_red hu).ne_zero
  have hv : u.valuation = 0 := by
    by_contra h
    have hm := (PadicInt.mem_span_pow_iff_le_valuation u hu0 1).2 (by omega)
    rw [pow_one, Ideal.mem_span_singleton] at hm
    exact hu (dvd_iff_red_zero.mp hm)
  exact ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) hu0,
    by rw [PadicInt.valuation_p_pow_mul n u hu0, hv, add_zero]⟩

private theorem unit_cube (hi : p % 3 = 2) {z : ℤ_[p]} (hz : red z ≠ 0) :
    ∃ x : ℤ_[p], x^3 = z := by
  let y := (red z)^(2 * (p / 3) + 1)
  have he : (2 * (p / 3) + 1) * 3 = (p - 1) * 2 + 1 := by omega
  have hy : y^3 = red z := by
    dsimp [y]
    rw [← pow_mul, he, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul, pow_one]
  let a : ℤ_[p] := (y.val : ℕ)
  have ha : red a = y := by simp [a]
  have ha0 : red a ≠ 0 := by
    intro h
    rw [← ha, h] at hy
    exact hz (by simpa using hy.symm)
  have h3 : (3 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 3) Nat.prime_three (by omega)
  have hder : ‖3*a^2‖ = 1 := PadicInt.isUnit_iff.mp
    (unit_of_red (by simpa only [map_mul, map_pow, map_ofNat] using mul_ne_zero h3 (pow_ne_zero 2 ha0)))
  apply SixGapSharpness.hensel_cube (a := a)
  rw [hder, one_pow, PadicInt.norm_lt_one_iff_dvd, dvd_iff_red_zero, map_sub, map_pow, ha, hy, sub_self]

theorem realizes (hi : p % 3 = 2) (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s) :
    ∃ g : Mat ℤ_[p], Realizes s g := by
  have h2 : (2 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 2) Nat.prime_two (by omega)
  have root (i j : Fin 3) : ∃ x : ℤ_[p], x^3 = values ((scale (p := p) s)^3) i j := by
    by_cases hj : j = 0
    · subst j
      refine ⟨![1, 2, 3] i * scale s, ?_⟩
      fin_cases i <;> norm_num [values, mul_pow]
    · apply unit_cube hi
      fin_cases i <;> fin_cases j <;> simp_all [values, red_scale hs, map_ofNat]
  classical
  exact ⟨of (fun i j => Classical.choose (root i j)), fun i j =>
    Classical.choose_spec (root i j)⟩

theorem realizes_unique (hi : p % 3 = 2) (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s) :
    ∃! g : Mat ℤ_[p], Realizes s g := by
  obtain ⟨g, hg⟩ := realizes hi hp5 hs
  refine ⟨g, hg, ?_⟩
  intro y hy
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply WholeSquareInertNonunitControl.cube_injective hi
  have e := (hy i j).trans (hg i j).symm
  simpa only [PadicInt.coe_pow] using congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) e

theorem first_column (hi : p % 3 = 2) {s : ℕ} {g : Mat ℤ_[p]} (hg : Realizes s g)
    (i : Fin 3) : g i 0 = ![1, 2, 3] i * scale s := by
  have e : g i 0 ^ 3 = (![1, 2, 3] i * scale s)^3 := by
    rw [hg i 0]
    fin_cases i <;> norm_num [values, mul_pow]
  apply Subtype.ext
  apply WholeSquareInertNonunitControl.cube_injective hi
  simpa only [PadicInt.coe_pow] using congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) e

theorem zero_pattern (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) (i j : Fin 3) : red (g i j) = 0 ↔ j = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 2) Nat.prime_two (by omega)
  have e := congrArg red (hg i j)
  simp only [map_pow] at e
  rw [← pow_eq_zero_iff (n := 3) (by decide), e]
  fin_cases i <;> fin_cases j <;> simp [values, red_scale hs, map_ofNat, h2]

theorem unit_columns (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) (i j : Fin 3) (hj : j ≠ 0) : IsUnit (g i j) :=
  unit_of_red (fun h => hj ((zero_pattern hp5 hs hg i j).mp h))

/-- The ideal generated by the four corners of each rectangle is the unit ideal. -/
theorem corner_gcd_unit (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) (i k j l : Fin 3) (hjl : j ≠ l) :
    Ideal.span {g i j, g i l, g k j, g k l} = ⊤ := by
  by_cases hj : j = 0
  · have hl : l ≠ 0 := fun h => hjl (hj.trans h.symm)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
      (unit_columns hp5 hs hg i l hl)
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
      (unit_columns hp5 hs hg i j hj)

theorem gap_valuation (hi : p % 3 = 2) (hp5 : 5 ≤ p) (s : ℕ) :
    let Δ := gapProduct (values ((scale (p := p) s)^3))
    Δ ≠ 0 ∧ Δ.valuation = 9*s := by
  dsimp only
  rw [gap_factorization, mul_comm 6916, scale, ← pow_mul, Nat.mul_comm s 9]
  apply exact_factor_valuation
  have h2 : (2 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 2) Nat.prime_two (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 7) (by decide) (by omega)
  have h13 : (13 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 13) (by decide) (by omega)
  have h19 : (19 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 19) (by decide) (by omega)
  rw [show (6916 : ℤ_[p]) = 2^2*7*13*19 by norm_num]
  simpa only [map_mul, map_pow, map_ofNat] using
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) h7) h13) h19

private theorem row_step (hi : p % 3 = 2) {L A B J x y c : ℤ_[p]}
    (hL : red L = 0) (hL0 : L ≠ 0) (hc0 : red c ≠ 0) (hc : c^3 = J)
    (hx : x^3 = A*L+J) (hy : y^3 = B*L+J) :
    ∃ q, y-x = L*q ∧ red (3*c^2*q) = red (B-A) := by
  have same {z a : ℤ_[p]} (hz : z^3 = a*L+J) : red z = red c := by
    have eq : (red z)^3 = (red c)^3 := by
      have e := congrArg red (hz.trans (congrArg (a*L + ·) hc.symm))
      simpa [hL] using e
    have e : (red z - red c) * ((red z)^2 + red z * red c + (red c)^2) = 0 := by
      linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (fun h => hc0 (WholeSquareBlackboard.inert_norm_zero hi h).2))
  have factored : (y-x)*(y^2+y*x+x^2) = L*(B-A) := by linear_combination hy - hx
  have factor : red (y^2+y*x+x^2) = red (3*c^2) := by
    simp only [map_add, map_pow, map_mul, same hx, same hy, map_ofNat]
    ring
  have h3 : (3 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 3) Nat.prime_three (by omega)
  have unit : IsUnit (y^2+y*x+x^2) := unit_of_red (by
    rw [factor, map_mul, map_pow, map_ofNat]
    exact mul_ne_zero h3 (pow_ne_zero 2 hc0))
  obtain ⟨q, hq⟩ : L ∣ y-x := unit.dvd_mul_right.mp ⟨B-A, factored⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, mul_assoc] at factored
  have e := congrArg red (mul_left_cancel₀ hL0 factored)
  rw [map_mul, factor, ← map_mul] at e
  simpa [mul_comm] using e

/-- The leading residue of K/t⁴, with the denominator cleared by ρ². -/
theorem minor_leading_residue (hi : p % 3 = 2) (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) :
    ∃ ρ u : ℤ_[p], ρ^3 = 2 ∧
      WholeSquareMixedMinor.minor g = (scale (p := p) s)^4 * u ∧
      red (ρ^2*u) = red (4*(ρ^2-1)) ∧ red u ≠ 0 := by
  let t := scale (p := p) s
  have ht : red t = 0 := red_scale hs
  have ht0 : t^3 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (NeZero.ne _))
  have h2 : (2 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 2) Nat.prime_two (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := red_prime_ne_zero (p := p) (q := 3) Nat.prime_three (by omega)
  obtain ⟨ρ, hρ⟩ := unit_cube hi (z := 2) (by simpa only [map_ofNat] using h2)
  have hρ3 : (red ρ)^3 = 2 := by simpa only [map_pow, map_ofNat] using congrArg red hρ
  have hρ0 : red ρ ≠ 0 := by
    intro h
    rw [h] at hρ3
    exact h2 (by simpa using hρ3.symm)
  have hρ2 : (red ρ)^2 ≠ 1 := by
    intro h
    have e : (4 : ZMod p) = 1 := calc
      4 = ((red ρ)^3)^2 := by rw [hρ3]; ring
      _ = ((red ρ)^2)^3 := by ring
      _ = 1 := by rw [h, one_pow]
    exact h3 (by linear_combination e)
  have e01 : g 0 1 ^ 3 = 1*t^3+1 := by simpa [values, t] using hg 0 1
  have e11 : g 1 1 ^ 3 = 8*t^3+1 := by simpa [values, t] using hg 1 1
  have e21 : g 2 1 ^ 3 = 27*t^3+1 := by simpa [values, t] using hg 2 1
  have e02 : g 0 2 ^ 3 = 1*t^3+2 := by simpa [values, t] using hg 0 2
  have e12 : g 1 2 ^ 3 = 8*t^3+2 := by simpa [values, t] using hg 1 2
  have e22 : g 2 2 ^ 3 = 27*t^3+2 := by simpa [values, t] using hg 2 2
  have hL : red (t^3) = 0 := by simp [ht]
  have h1 : red (1 : ℤ_[p]) ≠ 0 := by simp
  have h13 : (1 : ℤ_[p])^3 = 1 := one_pow _
  obtain ⟨a, ea, ha⟩ := row_step hi hL ht0 h1 h13 e01 e11
  obtain ⟨b, eb, hb⟩ := row_step hi hL ht0 hρ0 hρ e02 e12
  obtain ⟨c, ec, hc⟩ := row_step hi hL ht0 h1 h13 e11 e21
  obtain ⟨d, ed, hd⟩ := row_step hi hL ht0 hρ0 hρ e12 e22
  let u := c-d-a+b+t^2*(a*d-b*c)
  have e : (red ρ)^2 * red u = 4*((red ρ)^2-1) := by
    apply mul_left_cancel₀ h3
    simp only [u, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, ht,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, one_pow, mul_one] at ha hb hc hd ⊢
    linear_combination (red ρ)^2*(hc-ha) - hd + hb
  refine ⟨ρ, u, hρ, ?_, by simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using e, ?_⟩
  · have f₀ : g 0 0 = t := by simpa [t] using first_column hi hg 0
    have f₁ : g 1 0 = 2*t := by simpa [t] using first_column hi hg 1
    have f₂ : g 2 0 = 3*t := by simpa [t] using first_column hi hg 2
    have m₀₀ : WholeSquareMixedMinor.m g 0 0 = t-t^3*a := by
      change g 0 1 + g 1 0 - g 0 0 - g 1 1 = _
      rw [f₀, f₁]
      linear_combination -ea
    have m₀₁ : WholeSquareMixedMinor.m g 0 1 = t^3*(a-b) := by
      change g 0 2 + g 1 1 - g 0 1 - g 1 2 = _
      linear_combination ea - eb
    have m₁₀ : WholeSquareMixedMinor.m g 1 0 = t-t^3*c := by
      change g 1 1 + g 2 0 - g 1 0 - g 2 1 = _
      rw [f₁, f₂]
      linear_combination -ec
    have m₁₁ : WholeSquareMixedMinor.m g 1 1 = t^3*(c-d) := by
      change g 1 2 + g 2 1 - g 1 1 - g 2 2 = _
      linear_combination ec - ed
    change WholeSquareMixedMinor.m g 0 0 * WholeSquareMixedMinor.m g 1 1 -
      WholeSquareMixedMinor.m g 0 1 * WholeSquareMixedMinor.m g 1 0 = t^4*u
    rw [m₀₀, m₀₁, m₁₀, m₁₁]
    dsimp only [u]
    ring
  · intro hu
    have coeff : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2^2 by ring]
      exact pow_ne_zero _ h2
    rw [hu, mul_zero] at e
    exact (mul_ne_zero coeff (sub_ne_zero.mpr hρ2)) e.symm

theorem minor_valuation (hi : p % 3 = 2) (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) :
    let K := WholeSquareMixedMinor.minor g
    K ≠ 0 ∧ K.valuation = 4*s := by
  obtain ⟨ρ, u, _, hu, _, hu0⟩ := minor_leading_residue hi hp5 hs hg
  dsimp only
  rw [hu, scale, ← pow_mul, Nat.mul_comm s 4]
  exact exact_factor_valuation _ hu0

theorem deficit (hi : p % 3 = 2) (hp5 : 5 ≤ p) {s : ℕ} (hs : 0 < s)
    {g : Mat ℤ_[p]} (hg : Realizes s g) :
    (gapProduct (values ((scale (p := p) s)^3))).valuation -
      (WholeSquareMixedMinor.minor g).valuation = 5*s := by
  rw [(gap_valuation hi hp5 s).2, (minor_valuation hi hp5 hs hg).2]
  omega

#print axioms additive_values
#print axioms gap_factorization
#print axioms axialGaps_eq
#print axioms gap_min_gcd
#print axioms realizes
#print axioms realizes_unique
#print axioms first_column
#print axioms zero_pattern
#print axioms unit_columns
#print axioms corner_gcd_unit
#print axioms gap_valuation
#print axioms minor_leading_residue
#print axioms minor_valuation
#print axioms deficit

end OMA.SemiMagicCubes.WholeSquareNonunitColumnLoss
