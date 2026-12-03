import SixGapProduct
import SixGapSharpness
import WholeSquareBlackboard

/-! A local additive cube array at each prime congruent to two modulo three.
The determinant and six-gap product have valuations separated by an arbitrarily
large amount, even though no rectangle has four zero root residues. -/

namespace OMA.SemiMagicCubes.WholeSquareInertNonunitControl

open Matrix

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R

/-- The prescribed cube values, with L equal to the cube of the scale. -/
def values {R : Type} [Ring R] (L : R) : Mat R :=
  !![L, 28*L - 1, 65*L - 1;
    8*L, 35*L - 1, 72*L - 1;
    1, 27*L, 64*L]

/-- The comparison root matrix modulo L. -/
def model {R : Type} [Ring R] (t : R) : Mat R :=
  !![t, -1, -1;
    2*t, -1, -1;
    1, 3*t, 4*t]

theorem additive_values {R : Type} [CommRing R] (L : R) (i j : Fin 3) :
    values L i j + values L 0 0 = values L i 0 + values L 0 j := by
  fin_cases i <;> fin_cases j <;> simp [values] <;> ring

/-- Product of the six axial spacings of a cube-value matrix. -/
def gapProduct {R : Type} [CommRing R] (A : Mat R) : R :=
  ((A 1 0 - A 0 0) * (A 2 0 - A 0 0) * (A 2 0 - A 1 0)) *
  ((A 0 1 - A 0 0) * (A 0 2 - A 0 0) * (A 0 2 - A 0 1))

theorem gapProduct_cubes_int (G : Mat ℤ) :
    gapProduct (of fun i j => G i j ^ 3) = SixGaps.gapProduct G := by
  simp [gapProduct, SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose,
    indexPair, Fin.prod_univ_three]

theorem gap_factorization {R : Type} [CommRing R] (t : R) :
    gapProduct (values (t^3)) =
      t^6 * (7*37*(1 - t^3)*(1 - 8*t^3)*(27*t^3 - 1)*(64*t^3 - 1)) := by
  simp [gapProduct, values]
  ring

theorem model_det {R : Type} [CommRing R] (t : R) : (model t).det = t^2 := by
  simp [Matrix.det_fin_three, model]
  ring

variable {p : ℕ} [hp : Fact p.Prime]

def Realizes (s : ℕ) (G : Mat ℤ_[p]) : Prop :=
  ∀ i j, G i j ^ 3 = values (((p : ℤ_[p]) ^ s)^3) i j

def NoZeroRectangle (G : Mat ℤ_[p]) : Prop :=
  ∀ i k j l, i ≠ k → j ≠ l →
    ¬ (PadicInt.toZMod (G i j) = 0 ∧ PadicInt.toZMod (G i l) = 0 ∧
       PadicInt.toZMod (G k j) = 0 ∧ PadicInt.toZMod (G k l) = 0)

private theorem red_prime_ne_zero {q : ℕ} (hq : q.Prime) (hne : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

private theorem red_scale (s : ℕ) (hs : 0 < s) :
    PadicInt.toZMod ((p : ℤ_[p]) ^ s) = 0 := by
  simp [Nat.ne_of_gt hs]

private theorem dvd_iff_red_zero {x : ℤ_[p]} :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem unit_of_red {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h (dvd_iff_red_zero.mp ((PadicInt.norm_lt_one_iff_dvd x).mp
    (PadicInt.not_isUnit_iff.mp hn)))

private theorem exact_factor_valuation (n : ℕ) {u : ℤ_[p]} (hu : PadicInt.toZMod u ≠ 0) :
    (p : ℤ_[p])^n * u ≠ 0 ∧ ((p : ℤ_[p])^n * u).valuation = n := by
  have hu0 := (unit_of_red hu).ne_zero
  have hv : u.valuation = 0 := by
    by_contra h
    have hm := (PadicInt.mem_span_pow_iff_le_valuation u hu0 1).2 (by omega)
    rw [pow_one, Ideal.mem_span_singleton] at hm
    exact hu (dvd_iff_red_zero.mp hm)
  exact ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) hu0,
    by rw [PadicInt.valuation_p_pow_mul n u hu0, hv, add_zero]⟩

private theorem principal_root (hi : p % 3 = 2) {L : ℤ_[p]}
    (hL : PadicInt.toZMod L = 0) (a : ℤ_[p]) :
    ∃ x : ℤ_[p], x^3 = a*L - 1 := by
  have h3 : PadicInt.toZMod (3 : ℤ_[p]) ≠ 0 := by
    change PadicInt.toZMod ((3 : ℕ) : ℤ_[p]) ≠ 0
    rw [map_natCast]
    exact red_prime_ne_zero Nat.prime_three (by omega)
  have derivative : ‖3 * (-1 : ℤ_[p])^2‖ = 1 := by
    simpa using PadicInt.isUnit_iff.mp (unit_of_red h3)
  apply SixGapSharpness.hensel_cube (a := -1)
  rw [derivative, one_pow, PadicInt.norm_lt_one_iff_dvd, dvd_iff_red_zero]
  norm_num [hL]

/-- At these primes every p-adic root of a value aL-1 agrees with -1 modulo L. -/
theorem principal_root_congr (hi : p % 3 = 2) {L a x : ℤ_[p]}
    (hx : x^3 = a*L - 1) : L ∣ x + 1 := by
  have e : (x + 1)*(x^2 - x + 1) = a*L := by linear_combination hx
  have unit : IsUnit (x^2 - x + 1) := by
    apply unit_of_red
    intro h
    have hh : PadicInt.toZMod x ^ 2 + PadicInt.toZMod x * (-1) + (-1)^2 = 0 := by
      simp only [map_add, map_sub, map_pow, map_one] at h
      linear_combination h
    have bad := (WholeSquareBlackboard.inert_norm_zero hi hh).2
    exact neg_ne_zero.mpr one_ne_zero bad
  rw [← unit.dvd_mul_right, e]
  exact dvd_mul_left L a

/-- Cubing is injective over the local field at an inert prime. -/
theorem cube_injective (hi : p % 3 = 2) : Function.Injective (fun x : ℚ_[p] => x^3) := by
  intro x y he
  change x^3 = y^3 at he
  by_cases hy : y = 0
  · subst y
    simpa using he
  let z : ℚ_[p] := x / y
  have hz : z^3 = 1 := by
    change (x/y)^3 = 1
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  have hn : ‖z‖ ≤ 1 := by
    have hh := congrArg norm hz
    rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide)] at hh
    exact hh.le
  let u : ℤ_[p] := ⟨z, hn⟩
  have hu : u^3 = 1 := Subtype.ext hz
  have factored : (u - 1) * (u^2 + u + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.mp factored with h | h
  · have eq : z = 1 := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) (sub_eq_zero.mp h)
    exact (div_eq_iff hy).mp (by simpa only [z] using eq) |>.trans (one_mul y)
  · have hm := congrArg PadicInt.toZMod h
    simp only [map_add, map_pow, map_one, map_zero] at hm
    have hh : PadicInt.toZMod u ^ 2 + PadicInt.toZMod u * 1 + 1^2 = 0 := by
      linear_combination hm
    exact (one_ne_zero (WholeSquareBlackboard.inert_norm_zero hi hh).2).elim

private theorem cube_injective_int (hi : p % 3 = 2) {x y : ℤ_[p]} (h : x^3 = y^3) : x = y := by
  apply Subtype.ext
  apply cube_injective hi
  simpa only [PadicInt.coe_pow] using congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) h

theorem realizes (hi : p % 3 = 2) {s : ℕ} (hs : 0 < s) : ∃ G : Mat ℤ_[p], Realizes s G := by
  let t : ℤ_[p] := (p : ℤ_[p])^s
  have hL : PadicInt.toZMod (t^3) = 0 := by simp [t, red_scale s hs]
  obtain ⟨a, ha⟩ := principal_root hi hL 28
  obtain ⟨b, hb⟩ := principal_root hi hL 65
  obtain ⟨c, hc⟩ := principal_root hi hL 35
  obtain ⟨d, hd⟩ := principal_root hi hL 72
  refine ⟨!![t,a,b; 2*t,c,d; 1,3*t,4*t], ?_⟩
  intro i j
  change _ = values (t^3) i j
  fin_cases i <;> fin_cases j <;> norm_num [values, ha, hb, hc, hd, mul_pow]

theorem additive_cubes {s : ℕ} {G : Mat ℤ_[p]} (hG : Realizes s G) (i j : Fin 3) :
    G i j ^ 3 + G 0 0 ^ 3 = G i 0 ^ 3 + G 0 j ^ 3 := by
  rw [hG i j, hG 0 0, hG i 0, hG 0 j]
  exact additive_values _ i j

theorem root_congruence (hi : p % 3 = 2) {s : ℕ}
    {G : Mat ℤ_[p]} (hG : Realizes s G) (i j : Fin 3) :
    let t := (p : ℤ_[p])^s
    t^3 ∣ G i j - model t i j := by
  let t : ℤ_[p] := (p : ℤ_[p])^s
  change t^3 ∣ G i j - model t i j
  have h : G i j ^ 3 = values (t^3) i j := hG i j
  have from_cube (x y : ℤ_[p]) (e : x^3 = y^3) : t^3 ∣ x - y := by
    rw [cube_injective_int hi e, sub_self]
    exact dvd_zero _
  fin_cases i <;> fin_cases j <;> simp [values, model] at h ⊢
  all_goals first
    | exact principal_root_congr hi h
    | apply from_cube
      rw [h] <;> ring

/-- With the rows and columns in the prescribed order, the leading term is positive t². -/
theorem det_congruence (hi : p % 3 = 2) {s : ℕ}
    {G : Mat ℤ_[p]} (hG : Realizes s G) :
    let t := (p : ℤ_[p])^s
    t^3 ∣ G.det - t^2 := by
  let t : ℤ_[p] := (p : ℤ_[p])^s
  change t^3 ∣ G.det - t^2
  let I : Ideal ℤ_[p] := Ideal.span {t^3}
  let f := Ideal.Quotient.mk I
  have e : f.mapMatrix G = f.mapMatrix (model t) := by
    ext i j
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (Ideal.mem_span_singleton.mpr (root_congruence hi hG i j))
  rw [← model_det]
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
    (by simpa only [RingHom.map_det] using congrArg Matrix.det e))

theorem det_valuation (hi : p % 3 = 2) {s : ℕ} (hs : 0 < s)
    {G : Mat ℤ_[p]} (hG : Realizes s G) : G.det ≠ 0 ∧ G.det.valuation = 2*s := by
  let t : ℤ_[p] := (p : ℤ_[p])^s
  obtain ⟨q, hq⟩ : t^3 ∣ G.det - t^2 := det_congruence hi hG
  have e : G.det = t^2*(1 + t*q) := by linear_combination hq
  rw [e, show t^2 = (p : ℤ_[p])^(2*s) by dsimp [t]; rw [← pow_mul, Nat.mul_comm]]
  exact exact_factor_valuation _ (by simp [t, red_scale s hs])

theorem gap_valuation (hi : p % 3 = 2) {s : ℕ} (hs : 0 < s) :
    let Δ := gapProduct (values (((p : ℤ_[p])^s)^3))
    Δ ≠ 0 ∧ Δ.valuation = 6*s := by
  let t : ℤ_[p] := (p : ℤ_[p])^s
  change gapProduct (values (t^3)) ≠ 0 ∧ (gapProduct (values (t^3))).valuation = 6*s
  have r7 : PadicInt.toZMod (7 : ℤ_[p]) ≠ 0 := by
    change PadicInt.toZMod ((7 : ℕ) : ℤ_[p]) ≠ 0
    rw [map_natCast]
    exact red_prime_ne_zero (by decide) (by omega)
  have r37 : PadicInt.toZMod (37 : ℤ_[p]) ≠ 0 := by
    change PadicInt.toZMod ((37 : ℕ) : ℤ_[p]) ≠ 0
    rw [map_natCast]
    exact red_prime_ne_zero (by decide) (by omega)
  have h : PadicInt.toZMod (7*37*(1 - t^3)*(1 - 8*t^3)*(27*t^3 - 1)*(64*t^3 - 1)) ≠ 0 := by
    simp [t, red_scale s hs, r7, r37]
  rw [gap_factorization, show t^6 = (p : ℤ_[p])^(6*s) by dsimp [t]; rw [← pow_mul, Nat.mul_comm]]
  exact exact_factor_valuation _ h

theorem zero_pattern {s : ℕ} (hs : 0 < s) {G : Mat ℤ_[p]} (hG : Realizes s G) (i j : Fin 3) :
    PadicInt.toZMod (G i j) = 0 ↔
      ((i = 0 ∨ i = 1) ∧ j = 0) ∨ (i = 2 ∧ j ≠ 0) := by
  have e := congrArg PadicInt.toZMod (hG i j)
  simp only [map_pow] at e
  rw [← pow_eq_zero_iff (n := 3) (by decide), e]
  fin_cases i <;> fin_cases j <;> simp [values, red_scale s hs]

theorem no_zero_rectangle {s : ℕ} (hs : 0 < s) {G : Mat ℤ_[p]} (hG : Realizes s G) :
    NoZeroRectangle G := by
  intro i k j l hik hjl
  simp only [zero_pattern hs hG]
  fin_cases i <;> fin_cases k <;> simp_all <;> omega

theorem deficit (hi : p % 3 = 2) {s : ℕ} (hs : 0 < s) {G : Mat ℤ_[p]}
    (hG : Realizes s G) :
    (gapProduct (values (((p : ℤ_[p])^s)^3))).valuation - G.det.valuation = 4*s := by
  rw [(gap_valuation hi hs).2, (det_valuation hi hs hG).2]
  omega

theorem unbounded_deficit (hi : p % 3 = 2) (B : ℕ) :
    ∃ s > 0, ∃ G : Mat ℤ_[p], Realizes s G ∧ NoZeroRectangle G ∧ G.det ≠ 0 ∧
      B < (gapProduct (values (((p : ℤ_[p])^s)^3))).valuation - G.det.valuation := by
  have hs : 0 < B + 1 := by omega
  obtain ⟨G, hG⟩ := realizes (p := p) hi hs
  refine ⟨B+1, hs, G, hG, no_zero_rectangle hs hG, (det_valuation hi hs hG).1, ?_⟩
  rw [deficit hi hs hG]
  omega

#print axioms additive_values
#print axioms gapProduct_cubes_int
#print axioms gap_factorization
#print axioms model_det
#print axioms principal_root_congr
#print axioms cube_injective
#print axioms realizes
#print axioms additive_cubes
#print axioms root_congruence
#print axioms det_congruence
#print axioms det_valuation
#print axioms gap_valuation
#print axioms zero_pattern
#print axioms no_zero_rectangle
#print axioms deficit
#print axioms unbounded_deficit

end OMA.SemiMagicCubes.WholeSquareInertNonunitControl

