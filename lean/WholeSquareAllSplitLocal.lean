import RowPrimePatternControl
import WholeSquareInertNonunitControl
import WholeSquareMixedMinor

/-! A local realization of complete mixed-minor loss at every split prime. -/

namespace OMA.SemiMagicCubes.WholeSquareAllSplitLocal

open Matrix
open WholeSquareMixedMinor (minor m)
open WholeSquareInertNonunitControl (Mat gapProduct)

def cols {R : Type} [Ring R] : Fin 3 → R := ![1, 8, 27]

@[simp] private theorem cols_zero {R : Type} [Ring R] : cols (R := R) 0 = 1 := rfl
@[simp] private theorem cols_one {R : Type} [Ring R] : cols (R := R) 1 = 8 := rfl
@[simp] private theorem cols_two {R : Type} [Ring R] : cols (R := R) 2 = 27 := rfl

def values {R : Type} [Ring R] (L : R) : Mat R :=
  fun i j => (i.val : R) * L + cols j

theorem additive_values (L : ℤ) : SixGapSharpness.IsAdditive (values L) := by
  intro i j
  unfold values
  ring

/-- Entire rows are separated; within each row the columns increase. -/
theorem ordered_values {L : ℤ} (hL : 26 < L) :
    (∀ i j, 0 < values L i j) ∧
    (∀ i, StrictMono (values L i)) ∧
    (∀ i k : Fin 3, i < k → ∀ j l, values L i j < values L k l) := by
  have bounds (j : Fin 3) : 1 ≤ cols (R := ℤ) j ∧ cols (R := ℤ) j ≤ 27 := by
    fin_cases j <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have := mul_nonneg (Int.natCast_nonneg i.val) (by omega : 0 ≤ L)
    unfold values
    linarith [(bounds j).1]
  · have hc : StrictMono (cols (R := ℤ)) := by decide +kernel
    intro i j l hjl
    exact add_lt_add_right (hc hjl) _
  · intro i k hik j l
    have hik' : (i.val : ℤ) + 1 ≤ k.val := by exact_mod_cast (show i.val + 1 ≤ k.val from hik)
    have h := mul_le_mul_of_nonneg_right hik' (by omega : 0 ≤ L)
    unfold values
    linarith [(bounds j).2, (bounds l).1]

theorem distinct_values {L : ℤ} (hL : 26 < L) :
    Function.Injective (fun ij : Fin 3 × Fin 3 => values L ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change values L i j = values L k l at h
  obtain ⟨_, hc, hr⟩ := ordered_values hL
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact ((hr i k hik j l).ne h).elim
  · exact congrArg (Prod.mk i) ((hc i).injective h)
  · exact ((hr k i hki l j).ne h.symm).elim

def axialGaps (L : ℤ) : Fin 6 → ℤ :=
  let B := values L
  ![B 1 0 - B 0 0, B 2 0 - B 0 0, B 2 0 - B 1 0,
    B 0 1 - B 0 0, B 0 2 - B 0 0, B 0 2 - B 0 1]

theorem axialGaps_eq (L : ℤ) : axialGaps L = ![L, 2*L, L, 7, 26, 19] := by
  funext i
  fin_cases i <;> norm_num [axialGaps, values]
  ring

theorem gap_min_gcd {L : ℤ} (hL : 26 < L) :
    IsLeast (Set.range (axialGaps L)) 7 ∧
    (Finset.univ : Finset (Fin 6)).gcd (fun i => (axialGaps L i).natAbs) = 1 := by
  rw [axialGaps_eq]
  constructor
  · refine ⟨⟨3, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp <;> omega
  · apply Nat.dvd_one.mp
    have d := Nat.dvd_gcd
      (Finset.gcd_dvd (f := fun i : Fin 6 => (![L, 2*L, L, 7, 26, 19] i).natAbs)
        (Finset.mem_univ (3 : Fin 6)))
      (Finset.gcd_dvd (f := fun i : Fin 6 => (![L, 2*L, L, 7, 26, 19] i).natAbs)
        (Finset.mem_univ (5 : Fin 6)))
    have d7 : (Finset.univ.gcd fun i : Fin 6 => (![L, 2*L, L, 7, 26, 19] i).natAbs) ∣
        Nat.gcd 7 19 := d
    rwa [show Nat.gcd 7 19 = 1 by decide] at d7

theorem gap_factorization {R : Type} [CommRing R] (L : R) :
    gapProduct (values L) = 6916*L^3 := by
  norm_num [gapProduct, values]
  ring

/-- The gap of seven in row 1 is already too small for two integer cubes. -/
theorem no_integer_roots {L : ℤ} (hL : 26 < L) :
    ¬ ∃ g : Mat ℤ, ∀ i j, g i j ^ 3 = values L i j := by
  rintro ⟨g,hg⟩
  let a := g 1 0
  let b := g 1 1
  have ha : a^3 = L+1 := by simpa [a, values, cols] using hg 1 0
  have hb : b^3 = L+8 := by simpa [b, values, cols] using hg 1 1
  have mono := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have ha3 : (3 : ℤ) < a := mono.lt_iff_lt.mp (by omega)
  have hab : a < b := mono.lt_iff_lt.mp (by omega)
  have h := mono.monotone (by omega : a+1 ≤ b)
  change (a+1)^3 ≤ b^3 at h
  nlinarith [sq_nonneg a]

variable {p : ℕ} [hp : Fact p.Prime]

theorem gap_valuation (s : ℕ) :
    padicValInt p (gapProduct (values ((p : ℤ)^s))) = 3*s + padicValInt p 6916 := by
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [gap_factorization, padicValInt.mul (by decide) (pow_ne_zero _ (pow_ne_zero _ nz)),
    WholeSquareBlackboard.padicValInt_pow (pow_ne_zero _ nz), WholeSquareBlackboard.padicValInt_pow nz,
    padicValInt_self]
  ring

theorem constant_valuation (hsplit : p % 3 = 1) :
    padicValInt p 6916 = if p=7 ∨ p=13 ∨ p=19 then 1 else 0 := by
  split_ifs with h
  · rcases h with rfl | rfl | rfl <;> apply SixGapSharpness.padicValInt_eq <;> decide +kernel
  · apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have d : p ∣ 6916 := by exact_mod_cast hd
    rw [show 6916 = 2*2*7*13*19 by decide] at d
    simp only [hp.out.dvd_mul, Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 19)] at d
    omega

def branch {R : Type} [CommRing R] (z : R) : Mat R :=
  !![1, 2, 3; z, 2, 3; 1, 2*z, 3]

theorem branch_minor {R : Type} [CommRing R] (z : R) : minor (branch z) = 2*(z-1)^2 := by
  simp only [minor, m, show (0 : Fin 2).castSucc=0 from rfl, show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl, show (1 : Fin 2).succ=2 from rfl]
  simp [branch]
  ring

private lemma map_branch {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : R)
    (i j : Fin 3) : f (branch z i j) = branch (f z) i j := by
  fin_cases i <;> fin_cases j <;> simp [branch, map_ofNat]

private lemma map_minor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Mat R) :
    f (minor g) = minor (f.mapMatrix g) := by simp [minor, m]

private lemma branch_cube {R : Type} [CommRing R] {z : R} (hz : z^3=1) (i j : Fin 3) :
    (branch z i j)^3 = cols j := by
  fin_cases i <;> fin_cases j <;> norm_num [branch, cols, mul_pow, hz]

local notation "red" => PadicInt.toZMod

private lemma prime_nonzero {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : (q : ZMod p) ≠ 0 := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

private lemma branch_nonzero (hsplit : p % 3 = 1) {w : ZMod p} (hw : w^3=1) (i j : Fin 3) :
    branch w i j ≠ 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h2 : (2 : ZMod p) ≠ 0 := prime_nonzero (p := p) Nat.prime_two (by rintro rfl; norm_num at hsplit)
  have h3 : (3 : ZMod p) ≠ 0 := prime_nonzero (p := p) Nat.prime_three (by rintro rfl; norm_num at hsplit)
  fin_cases i <;> fin_cases j <;> simp [branch, hw0, h2, h3]

theorem exists_phase (hsplit : p % 3 = 1) : ∃ w : ZMod p, w^3=1 ∧ w≠1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiv : p - 1 = 3 * (p / 3) := by omega
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units, hdiv]; exact dvd_mul_right 3 _
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 3 h3
  have ht3 : t^3=1 := by rw [← ht]; exact pow_orderOf_eq_one t
  refine ⟨t, by rw [← Units.val_pow_eq_pow_val, ht3, Units.val_one], ?_⟩
  intro h
  rw [Units.val_eq_one.mp h, orderOf_one] at ht
  norm_num at ht

private lemma lift_phase (hsplit : p % 3 = 1) {w : ZMod p} (hw : w^3=1) :
    ∃ ζ : ℤ_[p], ζ^3=1 ∧ red ζ = w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h3 : (3 : ZMod p) ≠ 0 := prime_nonzero (p := p) Nat.prime_three (by rintro rfl; norm_num at hsplit)
  obtain ⟨ζ, hc, hr⟩ := RowPrimePatternControl.root_near (p := p) (u := 1) (A := w.val)
    (by simpa using mul_ne_zero h3 (pow_ne_zero 2 hw0))
    (by simp [hw])
  exact ⟨ζ, by simpa using hc, by simpa using hr⟩

private lemma dvd_iff_red_zero {x : ℤ_[p]} : (p : ℤ_[p]) ∣ x ↔ red x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

private lemma unit_of_red {x : ℤ_[p]} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h (dvd_iff_red_zero.mp ((PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)))

/-- Hensel lifting preserves the full precision of a perturbation of a simple unit cube. -/
private lemma lift_perturbation (hsplit : p % 3 = 1) {s : ℕ} (hs : 0 < s) (a k : ℤ_[p])
    (ha : red a ≠ 0) : ∃ x : ℤ_[p], x^3 = k*(p : ℤ_[p])^s + a^3 ∧ red x = red a ∧
      (p : ℤ_[p])^s ∣ x-a := by
  let u := k*(p : ℤ_[p])^s + a^3
  have h3 : (3 : ZMod p) ≠ 0 := prime_nonzero (p := p) Nat.prime_three (by rintro rfl; norm_num at hsplit)
  have hd : ‖3*a^2‖ = 1 := PadicInt.isUnit_iff.mp
    (unit_of_red (by simpa only [map_mul, map_pow, map_ofNat] using mul_ne_zero h3 (pow_ne_zero 2 ha)))
  obtain ⟨x, hx, hc⟩ := RowPrimePatternControl.hensel_cube_near (a := a) (u := u) (by
    rw [hd, one_pow, PadicInt.norm_lt_one_iff_dvd, dvd_iff_red_zero]
    simp [u, hs.ne'])
  rw [hd, PadicInt.norm_lt_one_iff_dvd, dvd_iff_red_zero, map_sub, sub_eq_zero] at hc
  have unit : IsUnit (x^2 + x*a + a^2) := by
    apply unit_of_red
    have e : red (x^2+x*a+a^2) = 3*(red a)^2 := by simp only [map_add, map_mul, map_pow, hc]; ring
    rw [e]
    exact mul_ne_zero h3 (pow_ne_zero 2 ha)
  refine ⟨x,hx,hc,unit.dvd_mul_right.mp ⟨k, ?_⟩⟩
  dsimp [u] at hx
  linear_combination hx

/-- Roots are p-adic integers. The branch matrix is specified to precision p^s. -/
structure Realization (s : ℕ) (w : ZMod p) (ζ : ℤ_[p]) (g : Mat ℤ_[p]) : Prop where
  phase_cube : ζ^3=1
  phase_red : red ζ = w
  cubes : ∀ i j, g i j ^ 3 = values ((p : ℤ_[p])^s) i j
  residues : ∀ i j, red (g i j) = branch w i j
  precision : ∀ i j, (p : ℤ_[p])^s ∣ g i j - branch ζ i j

theorem realize_phase (hsplit : p % 3 = 1) {s : ℕ} (hs : 0 < s) {w : ZMod p} (hw : w^3=1) :
    ∃ ζ g, Realization s w ζ g := by
  obtain ⟨ζ, hc, hr⟩ := lift_phase hsplit hw
  have lift (i j : Fin 3) := lift_perturbation hsplit hs (branch ζ i j) (i.val : ℤ_[p])
    (by rw [map_branch, hr]; exact branch_nonzero hsplit hw i j)
  choose g hcube hres hprec using lift
  refine ⟨ζ,g,hc,hr,?_,?_,hprec⟩
  · intro i j
    simpa [values, branch_cube hc i j] using hcube i j
  · intro i j
    rw [hres, map_branch, hr]

/-- The same integer values used for order and gcd occur in the local cube equations. -/
theorem cubes_of_integer_values {s : ℕ} {w : ZMod p} {ζ g} (h : Realization s w ζ g)
    (i j : Fin 3) : g i j ^ 3 = (values ((p : ℤ)^s) i j : ℤ) := by
  rw [h.cubes]
  fin_cases j <;> simp [values]

theorem minor_precision {s : ℕ} {w : ZMod p} {ζ g} (h : Realization s w ζ g) :
    (p : ℤ_[p])^s ∣ minor g - 2*(ζ-1)^2 := by
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])^s}
  let f := Ideal.Quotient.mk I
  have e : f.mapMatrix g = f.mapMatrix (branch ζ) := by
    ext i j
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr (h.precision i j))
  rw [← branch_minor]
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mp
    (by simpa only [map_minor] using congrArg minor e))

theorem minor_residue {s : ℕ} {w : ZMod p} {ζ g} (h : Realization s w ζ g) :
    red (minor g) = 2*(w-1)^2 := by
  rw [map_minor, ← branch_minor]
  congr 1
  exact Matrix.ext h.residues

theorem full_loss (hsplit : p % 3 = 1) {s : ℕ} (hL : 26 < p^s) :
    ∃ (w : ZMod p) (ζ : ℤ_[p]) (g : Mat ℤ_[p]), w^3=1 ∧ w≠1 ∧ Realization s w ζ g ∧
      (∀ i j, IsUnit (g i j)) ∧ IsUnit (minor g) ∧ (minor g).valuation = 0 ∧
      padicValInt p (gapProduct (values ((p : ℤ)^s))) = 3*s + padicValInt p 6916 := by
  have hs : 0 < s := by
    cases s with
    | zero => norm_num at hL
    | succ k => exact Nat.zero_lt_succ k
  obtain ⟨w, hw, hw1⟩ := exists_phase hsplit
  obtain ⟨ζ,g,h⟩ := realize_phase hsplit hs hw
  have h2 : (2 : ZMod p) ≠ 0 := prime_nonzero (p := p) Nat.prime_two (by rintro rfl; norm_num at hsplit)
  have hn : red (minor g) ≠ 0 := by rw [minor_residue h]; exact mul_ne_zero h2 (pow_ne_zero _ (sub_ne_zero.mpr hw1))
  have hu := unit_of_red hn
  refine ⟨w,ζ,g,hw,hw1,h,fun i j => unit_of_red ((h.residues i j).symm ▸ branch_nonzero hsplit hw i j),
    hu,?_,gap_valuation s⟩
  by_contra hc
  have hm := (PadicInt.mem_span_pow_iff_le_valuation _ hu.ne_zero 1).2 (by omega)
  rw [pow_one, Ideal.mem_span_singleton] at hm
  exact hn (dvd_iff_red_zero.mp hm)

theorem at_thirty_one {s : ℕ} (hs : 0 < s) :
    ∃ (ζ : ℤ_[31]) (g : Mat ℤ_[31]), Realization s (5 : ZMod 31) ζ g ∧ PadicInt.toZMod (minor g) = 1 := by
  obtain ⟨ζ,g,h⟩ := realize_phase (p := 31) (by decide) hs (w := 5) (by decide +kernel)
  exact ⟨ζ,g,h,(minor_residue h).trans (by decide +kernel)⟩

#print axioms ordered_values
#print axioms distinct_values
#print axioms additive_values
#print axioms axialGaps_eq
#print axioms gap_min_gcd
#print axioms gap_factorization
#print axioms no_integer_roots
#print axioms gap_valuation
#print axioms constant_valuation
#print axioms exists_phase
#print axioms realize_phase
#print axioms cubes_of_integer_values
#print axioms minor_precision
#print axioms minor_residue
#print axioms full_loss
#print axioms at_thirty_one

end OMA.SemiMagicCubes.WholeSquareAllSplitLocal
