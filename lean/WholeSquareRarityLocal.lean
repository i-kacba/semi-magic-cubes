import AdditiveGrid
import Mathlib

/-! Local models for all nine cube equations and for the image of the five-root cross. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityLocal

open Finset
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3
abbrev Grid (R : Type*) := Fin 3 → Fin 3 → R
abbrev Cross (R : Type*) := Fin 5 → R

def cross {R : Type*} (g : Grid R) : Cross R :=
  ![g 0 0, g 1 0, g 2 0, g 0 1, g 0 2]

def fill {R : Type*} [SubtractionMonoid R] (a : Cross R) : Grid R :=
  ![![a 0, a 3, a 4],
    ![a 1, a 1 + a 3 - a 0, a 1 + a 4 - a 0],
    ![a 2, a 2 + a 3 - a 0, a 2 + a 4 - a 0]]

def additive {R : Type*} [Add R] (g : Grid R) : Prop :=
  ∀ i j, g i j + g 0 0 = g i 0 + g 0 j

theorem cross_fill {R : Type*} [SubtractionMonoid R] (a : Cross R) :
    cross (fill a) = a := by
  funext i
  fin_cases i <;> rfl

theorem additive_iff {R : Type*} [AddCommGroup R] (g : Grid R) :
    additive g ↔ fill (cross g) = g := by
  constructor
  · intro h
    funext i j
    have e := h i j
    fin_cases i <;> fin_cases j <;> simp [fill, cross] <;> apply (sub_eq_iff_eq_add).2 <;>
      exact e.symm
  · intro h
    have hf : additive (fill (cross g)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [fill, cross] <;> abel
    exact h ▸ hf

def physical {R : Type*} (g : Grid R) : Grid R :=
  fun i j => g (cell (i, j)).1 (cell (i, j)).2

private theorem physical_eq {R : Type*} (g : Grid R) :
    physical g =
    ![![g 1 2, g 0 1, g 2 0], ![g 0 0, g 2 2, g 1 1], ![g 2 1, g 1 0, g 0 2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Valid in every characteristic, including over every prime-power quotient. -/
theorem physical_iff {R : Type*} [CommRing R] (g : Grid R) :
    ((∀ i, ∑ j, physical g i j = ∑ j, physical g 0 j) ∧
     (∀ j, ∑ i, physical g i j = ∑ j, physical g 0 j)) ↔ additive g := by
  simp only [physical_eq, Fin.sum_univ_three]
  constructor
  · rintro ⟨hr, hc⟩ i j
    have h2 := hr 2
    have h3 := hc 0
    have h4 := hc 1
    have h5 := hc 2
    simp at h2 h3 h4 h5
    fin_cases i <;> fin_cases j
    all_goals try (first | rfl | apply add_comm)
    · change g 1 1 + g 0 0 = g 1 0 + g 0 1
      linear_combination h5 + h3 - h2
    · change g 1 2 + g 0 0 = g 1 0 + g 0 2
      linear_combination h3 - h2
    · change g 2 1 + g 0 0 = g 2 0 + g 0 1
      linear_combination h3
    · change g 2 2 + g 0 0 = g 2 0 + g 0 2
      linear_combination h4 + h3 - h2
  · intro h
    have a := h 1 1
    have b := h 1 2
    have c := h 2 1
    have d := h 2 2
    constructor <;> intro i <;> fin_cases i <;> simp
    · linear_combination a + d - b
    · linear_combination c - b
    · linear_combination c
    · linear_combination d - b
    · linear_combination a - b

def cube {R : Type*} [Monoid R] (x : R) : R := x ^ 3

def crossCell : Fin 5 → Cell := ![(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)]

def seeds : Finset Cell := univ.image crossCell

def fibre {R : Type*} [Monoid R] (v : R) := {x : R // cube x = v}

noncomputable def choices {R : Type*} [Finite R] [Monoid R]
    (B : Finset Cell) (v : Grid R) (ij : Cell) : ℕ := by
  classical
  exact if ij ∈ B then Nat.card (fibre (v ij.1 ij.2))
    else if Nonempty (fibre (v ij.1 ij.2)) then 1 else 0

def RootData {R : Type u} [Monoid R] (B : Finset Cell) (v : Grid R) :=
  ∀ ij : Cell, if ij ∈ B then fibre (v ij.1 ij.2)
    else ULift.{u} (PLift (Nonempty (fibre (v ij.1 ij.2))))

instance {R : Type*} [Finite R] [Monoid R] (B : Finset Cell) (v : Grid R) :
    Finite (RootData B v) := by
  let (ij : Cell) : Finite (if ij ∈ B then fibre (v ij.1 ij.2)
      else ULift (PLift (Nonempty (fibre (v ij.1 ij.2))))) := by
    split_ifs
    · unfold fibre
      infer_instance
    · infer_instance
  unfold RootData
  infer_instance

theorem card_rootData {R : Type*} [Finite R] [Monoid R] (B : Finset Cell) (v : Grid R) :
    Nat.card (RootData B v) = ∏ ij : Cell, choices B v ij := by
  classical
  unfold RootData
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  unfold choices
  split_ifs with h hne
  · rfl
  · have : Nonempty (ULift (PLift (Nonempty (fibre (v i.1 i.2))))) := ⟨⟨⟨hne⟩⟩⟩
    exact Nat.card_unique
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => hne x.down.down⟩)

def prim {R S : Type*} [Zero S] (ρ : R → S) (a : Cross R) : Prop :=
  ∃ i, ρ (a i) ≠ 0

noncomputable def weightedCount {R S : Type*} [Finite R] [AddCommGroup R] [Monoid R] [Zero S]
    (ρ : R → S) (B : Finset Cell) :=
  Nat.card (Σ a : {t : Cross R // prim ρ t}, RootData B (fill a.1))

/-- Exact count at any finite modulus, with arbitrary protected base reductions.
Taking all cells in B weights by all nine multiplicities. Taking the cross in B
weights only the five sampled roots, so the four other factors are joint indicators. -/
theorem weightedCount_eq {R S : Type*} [Fintype R] [AddCommGroup R] [Monoid R] [Zero S]
    (ρ : R → S) (B : Finset Cell) [DecidablePred (prim ρ)] :
    weightedCount ρ B =
      ∑ a : Cross R, if prim ρ a then ∏ ij : Cell, choices B (fill a) ij else 0 := by
  unfold weightedCount
  rw [Nat.card_sigma]
  simp_rw [card_rootData]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := prim ρ) (univ.filter (prim ρ)) (by simp)
    (fun a => ∏ ij : Cell, choices B (fill a) ij)).symm

/-- At a prime reduction the chart is primitive exactly when some cell survives. -/
theorem primitive_iff {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (a : Cross R) :
    prim ρ a ↔ ∃ i j, ρ (fill a i j) ≠ 0 := by
  have h : ∀ i, cross (fill a) i = a i := congrFun (cross_fill a)
  constructor
  · rintro ⟨i, hi⟩
    rw [← h i] at hi
    fin_cases i
    exacts [⟨0, 0, hi⟩, ⟨1, 0, hi⟩, ⟨2, 0, hi⟩, ⟨0, 1, hi⟩, ⟨0, 2, hi⟩]
  · rintro ⟨i, j, hij⟩
    unfold prim
    by_contra! hzero
    fin_cases i <;> fin_cases j <;> simp [fill, hzero] at hij

theorem root_primitive_iff {R S : Type*} [CommRing R] [CommRing S] [NoZeroDivisors S]
    (ρ : R →+* S) (x : Grid R) :
    (∃ i j, ρ (x i j) ≠ 0) ↔ ∃ i j, ρ (cube (x i j)) ≠ 0 := by
  simp [cube]

/-- Every singular branch satisfies this relation, with its actual lift digit on the right. -/
theorem cube_digit (x d q : ℤ) :
    q ^ 2 ∣ (x + q * d) ^ 3 - x ^ 3 - q * (3 * x ^ 2 * d) := by
  refine ⟨3 * x * d ^ 2 + q * d ^ 3, ?_⟩
  ring

/-- In the ramified unit calculation, a root digit at 3^n controls a value digit at 3^(n+1). -/
theorem cube_digit_three (x d : ℤ) (n : ℕ) :
    (3 : ℤ) ^ (n + 3) ∣
      (x + 3 ^ (n + 1) * d) ^ 3 - x ^ 3 - 3 ^ (n + 2) * x ^ 2 * d := by
  refine ⟨3 ^ n * x * d ^ 2 + 3 ^ (2 * n) * d ^ 3, ?_⟩
  rw [show 2 * n = n + n by omega]
  simp only [pow_add, pow_one]
  ring

theorem cube_scale (x p : ℤ) : (p * x) ^ 3 = p ^ 3 * x ^ 3 := mul_pow ..

/-- The nonzero mod-3 classes are the two unit cube residues mod 9. -/
theorem cube_mod_nine (x : ZMod 9) :
    x ^ 3 = 0 ∨ x ^ 3 = 1 ∨ x ^ 3 = -1 := by revert x; decide +kernel

/-- A nonzero value modulo p² can be divisible by p and still have no cube root. -/
theorem inert_counterexample : (∀ x : ZMod 2, x ^ 3 = x) ∧
    (¬ ∃ x : ZMod 4, x ^ 3 = 2) := by decide +kernel

/-- The good inert-prime bijection, valid only at precision one. -/
theorem inert_cube_bijective (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 2) :
    Function.Bijective (cube : ZMod p → ZMod p) := by
  have hc : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    apply Nat.coprime_comm.mp
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    omega
  have hb := hc.pow_left_bijective (G := (ZMod p)ˣ)
  constructor
  · intro x y he
    by_cases hx : x = 0
    · simpa [hx, cube, eq_comm] using he
    by_cases hy : y = 0
    · simp [hy, cube, hx] at he
    have hu : Units.mk0 x hx ^ 3 = Units.mk0 y hy ^ 3 := by
      apply Units.ext
      simpa [cube] using he
    simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) (hb.1 hu)
  · intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, cube]⟩
    obtain ⟨u, hu⟩ := hb.2 (Units.mk0 x hx)
    exact ⟨u, by simpa [cube] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) hu⟩

/-- The two good classes have respectively one and three cube roots of a cubical unit. -/
theorem unit_cube_kernel (p : ℕ) [Fact p.Prime] :
    Nat.card (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).ker = (p - 1).gcd 3 := by
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units]

def lineMoment {R : Type*} [Fintype R] [Add R] (w u : R → ℕ) (d e : R) : ℕ :=
  ∑ x, w x * u (x + d) * u (x + e)

def momentSum {R : Type*} [Fintype R] [Add R] (w v u : R → ℕ) : ℕ :=
  ∑ d, ∑ e, lineMoment w w d e * lineMoment v u d e ^ 2

/-- Factorization is over row starts after the two shared gaps have been fixed. -/
theorem row_moment {R : Type*} [Fintype R] [Add R] (w v u : R → ℕ) (d e : R) :
    (∑ a, ∑ b, ∑ c,
        (w a * w (a + d) * w (a + e)) *
        (v b * u (b + d) * u (b + e)) *
        (v c * u (c + d) * u (c + e))) =
      lineMoment w w d e * lineMoment v u d e ^ 2 := by
  let A a := w a * w (a + d) * w (a + e)
  let B b := v b * u (b + d) * u (b + e)
  change (∑ a, ∑ b, ∑ c, A a * B b * B c) = (∑ a, A a) * (∑ b, B b) ^ 2
  calc
    _ = ∑ a, ∑ b, (A a * B b) * (∑ c, B c) := by simp only [Finset.mul_sum]
    _ = ∑ a, A a * ((∑ b, B b) * (∑ c, B c)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by rw [mul_comm (B b) (B c)]
    _ = _ := by rw [← Finset.sum_mul, pow_two]

/-- If two matching residue blocks are independently lifted, their vertex coordinates split.
An edge difference is recovered from one row and one column coordinate in its own block. -/
theorem block_coordinates {R : Type*} [AddCommGroup R] {I J : Type*}
    (u : I → R) (v : J → R) (i₀ : I) (j₀ : J) (i : I) (j : J) :
    u i - v j = (u i - v j₀) + (u i₀ - v j) - (u i₀ - v j₀) := by abel

/-- Critical and supercritical exponents in the fully weighted model. -/
theorem scaling_exponents :
    (2 * (2 * 3) - 3 * (2 + 3 - 1) : ℤ) = 0 ∧
    (2 * (3 * 2) - 3 * (3 + 2 - 1) : ℤ) = 0 ∧
    (2 * (3 * 3) - 3 * (3 + 3 - 1) : ℤ) = 3 := by norm_num

/-- The finite CRT transports a cube fibre to a product of the two cube fibres. -/
def cubeFibreCRT {m n : ℕ} (h : m.Coprime n) (v : ZMod (m * n)) :
    fibre v ≃ fibre (ZMod.chineseRemainder h v).1 × fibre (ZMod.chineseRemainder h v).2 := by
  let e := ZMod.chineseRemainder h
  unfold fibre
  refine (e.toEquiv.subtypeEquiv
    (q := fun w => cube w.1 = (e v).1 ∧ cube w.2 = (e v).2) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun z : ZMod m => cube z = (e v).1)
      (q := fun z : ZMod n => cube z = (e v).2))
  intro x
  change x ^ 3 = v ↔ (e x).1 ^ 3 = (e v).1 ∧ (e x).2 ^ 3 = (e v).2
  constructor
  · intro hx
    have H := (map_pow e x 3).symm.trans (congrArg e hx)
    exact ⟨congrArg Prod.fst H, congrArg Prod.snd H⟩
  · rintro ⟨h₁, h₂⟩
    exact e.injective ((map_pow e x 3).trans (Prod.ext h₁ h₂))

/-- Distinct modular data and distinct integer data are different conditions. This
identity explains intrinsic dependence even with uniformly sampled cross values. -/
theorem closure_relation {R : Type*} [AddCommGroup R] (a : Cross R) :
    fill a 1 1 + fill a 2 2 = fill a 1 2 + fill a 2 1 := by
  simp [fill]
  abel

/-- Vanishing of a true cube at the first digit forces three vanishing value digits. -/
theorem zero_cube_lift {p : ℕ} (hp : p.Prime) {x y : ℤ} (hy : (p : ℤ) ∣ y) :
    (p : ℤ) ^ 3 ∣ x ^ 3 - y ↔
      (p : ℤ) ∣ x ∧ (p : ℤ) ^ 3 ∣ y := by
  constructor
  · intro h
    have hh := (dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans h
    have hx := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      (show (p : ℤ) ∣ x ^ 3 from by simpa using dvd_add hh hy)
    exact ⟨hx, dvd_sub (pow_dvd_pow_of_dvd hx 3) h |> fun d => by simpa using d⟩
  · rintro ⟨hx, hy'⟩
    exact dvd_sub (pow_dvd_pow_of_dvd hx 3) hy'

/-- The nonunit lift at every deeper precision reduces to the smaller cube fibre. -/
theorem divide_cube_branch {p : ℕ} (hp : p.Prime) (k : ℕ) (r y : ℤ) :
    (p : ℤ) ^ (k + 3) ∣ ((p : ℤ) * r) ^ 3 - (p : ℤ) ^ 3 * y ↔
      (p : ℤ) ^ k ∣ r ^ 3 - y := by
  rw [cube_scale, ← mul_sub, pow_add, mul_comm ((p : ℤ) ^ k)]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))

/-- The exact cross-to-row change of variables, with integral inverse. -/
def rowChart {R : Type*} [AddCommGroup R] : R × R × R × R × R ≃ Cross R where
  toFun t := ![t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.2.2.1 + t.1, t.2.2.1 + t.2.1]
  invFun a := (a 3 - a 0, a 4 - a 0, a 0, a 1, a 2)
  left_inv t := by rcases t with ⟨d,e,a,b,c⟩; simp [add_sub_cancel_left]
  right_inv a := by ext i; fin_cases i <;> simp

/-- Row moments give the exact joint weighted count for the five-coordinate chart. -/
theorem moments_in_cross {R : Type*} [Fintype R] [AddCommGroup R] (w v u : R → ℕ) :
    momentSum w v u =
      ∑ a : Cross R,
        (w (fill a 0 0) * w (fill a 0 1) * w (fill a 0 2)) *
        (v (fill a 1 0) * u (fill a 1 1) * u (fill a 1 2)) *
        (v (fill a 2 0) * u (fill a 2 1) * u (fill a 2 2)) := by
  rw [← Fintype.sum_equiv (rowChart (R := R)) _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, momentSum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← row_moment]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have shift (x y z : R) : y + (x + z) - x = y + z := by abel
  simp [rowChart, fill, shift]

def cubeMultiplicity {R : Type*} [Fintype R] [DecidableEq R] [Monoid R] (v : R) : ℕ :=
  (univ.filter fun x => cube x = v).card

theorem cubeMultiplicity_eq {R : Type*} [Fintype R] [DecidableEq R] [Monoid R] (v : R) :
    cubeMultiplicity v = Nat.card (fibre v) := by
  unfold cubeMultiplicity fibre
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (by simp)).symm

def indicator (n : ℕ) := if n = 0 then 0 else 1

/-- Direct finite-modulus formula by two row moments. The second moment uses
an indicator for the two closure cells in each of the last two rows. -/
def modularMoment (p q : ℕ) [NeZero q] (projected : Bool) : ℕ :=
  let total (w : ZMod q → ℕ) :=
    momentSum w w (if projected then indicator ∘ w else w)
  total cubeMultiplicity - total (fun v => if v.val % p = 0 then cubeMultiplicity v else 0)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem modular_counts :
    (modularMoment 2 2 false, modularMoment 2 2 true) = (31, 31) ∧
    (modularMoment 2 4 false, modularMoment 2 4 true) = (1856, 500) ∧
    (modularMoment 2 8 false, modularMoment 2 8 true) = (151552, 11152) ∧
    (modularMoment 3 3 false, modularMoment 3 3 true) = (242, 242) ∧
    (modularMoment 3 9 false, modularMoment 3 9 true) = (1692738, 20898) ∧
    (modularMoment 7 7 false, modularMoment 7 7 true) = (299214, 5646) := by
  decide +kernel

/-- The active closure coordinates have three free parameters, plus two free cross coordinates. -/
theorem closure_coordinates {R : Type*} [AddCommGroup R] (a b x y z : R) :
    let t : Cross R := ![a, b, z - x + b, x - b + a, y - b + a]
    t 0 = a ∧ t 1 = b ∧ fill t 1 1 = x ∧ fill t 1 2 = y ∧
      fill t 2 1 = z ∧ fill t 2 2 = y + z - x := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change b + (x - b + a) - a = x
    abel
  · change b + (y - b + a) - a = y
    abel
  · change (z - x + b) + (x - b + a) - a = z
    abel
  · change (z - x + b) + (y - b + a) - a = y + z - x
    abel

/-- Linear growth on each progression once a physical block has self-coefficient one.
The positive forcing and the recurrence comparison are explicit hypotheses. -/
theorem critical_growth (D : ℕ → ℝ) (c : ℝ)
    (step : ∀ k, D k + c ≤ D (k + 3)) (r n : ℕ) :
    D r + n * c ≤ D (r + 3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step (r + 3 * n)
    rw [show r + 3 * (n + 1) = r + 3 * n + 3 by omega, Nat.cast_succ]
    linarith

/-- Arithmetic error bound from the zero-residue count and a rescue bound.
Here t = 1/p, and the two bounds describe the unconditioned primitive mass. -/
theorem inert_bounds_of_rescue {t j : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hj : 0 ≤ j)
    (hj' : j ≤ 1)
    (hl : 1 - 4*t + 6*t^2 - 3*t^3 ≤ (1-t^5)*j)
    (hu : (1-t^5)*j ≤ 1 - 4*t + 6*t^2 - 3*t^3 + 8*t^3) :
    |j - (1 - 4*t + 6*t^2)| ≤ 6*t^3 := by
  have hp : 0 ≤ t^5 * j := mul_nonneg (pow_nonneg ht _) hj
  have hq : t^5 * j ≤ t^3 := calc
    _ ≤ t^5 * 1 := mul_le_mul_of_nonneg_left hj' (pow_nonneg ht _)
    _ = t^5 := mul_one _
    _ ≤ t^3 := pow_le_pow_of_le_one ht ht' (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg ht 3]

/-- Quantitative comparison for a finite set of local projection factors.
A divergent sum of losses then forces the raw product to zero. -/
theorem finite_product_bound {I : Type*} (s : Finset I) (J loss : I → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ J i) (bound : ∀ i ∈ s, J i ≤ 1 - loss i) :
    (∏ i ∈ s, J i) ≤ Real.exp (-(∑ i ∈ s, loss i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod nonneg fun i hi =>
    (bound i hi).trans (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-loss i))

def oneClosureNumerator (p q : ℕ) [NeZero q] : ℕ :=
  let total (w : ZMod q → ℕ) :=
    (∑ x, ∑ y, ∑ z, w x * w y * w z * indicator (w (x + y - z))) * (∑ x, w x)^2
  total cubeMultiplicity - total (fun v => if v.val % p = 0 then cubeMultiplicity v else 0)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem finite_dependence :
    oneClosureNumerator 2 4 = 800 ∧
    (500 / 992 : ℚ) > (800 / 992 : ℚ)^4 := by
  decide +kernel

#print axioms closure_coordinates
#print axioms critical_growth
#print axioms inert_bounds_of_rescue
#print axioms finite_product_bound
#print axioms finite_dependence
#print axioms zero_cube_lift
#print axioms divide_cube_branch
#print axioms moments_in_cross
#print axioms closure_relation
#print axioms cubeMultiplicity_eq
#print axioms modular_counts
#print axioms inert_cube_bijective
#print axioms unit_cube_kernel
#print axioms row_moment
#print axioms block_coordinates
#print axioms scaling_exponents
#print axioms cubeFibreCRT
#print axioms cross_fill
#print axioms additive_iff
#print axioms physical_iff
#print axioms card_rootData
#print axioms weightedCount_eq
#print axioms primitive_iff
#print axioms root_primitive_iff
#print axioms cube_digit
#print axioms cube_digit_three
#print axioms cube_scale
#print axioms cube_mod_nine
#print axioms inert_counterexample
end OMA.SemiMagicCubes.WholeSquareRarityLocal
