import PrimitiveGapContent
import WholeSquarePrimitiveFiniteness

/-! Common inert gap content gives spacing of the roots of a primitive cube
grid, and a fourth-power gap saving then bounds its height. -/
namespace OMA.SemiMagicCubes.WholeSquareInertSpacing

open ResearchClaims PrimitiveRoots AxialSearch
open RationalGapDenominator (Q root_congr Q_not_dvd isCoprime_of_primes)
open WholeSquarePrimitiveFiniteness (Axial)

def InertSupported (q : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → p % 3 = 2

private theorem offsets_dvd {g : Grid ℤ} {q : ℤ}
    (divides : ∀ H, Axial g H → q ∣ H) :
    (∀ i, q ∣ g i 0 ^ 3 - g 0 0 ^ 3) ∧ (∀ j, q ∣ g 0 j ^ 3 - g 0 0 ^ 3) := by
  constructor
  · intro i
    by_cases h : i = 0
    · simp [h]
    · exact divides _ ⟨0,i,by omega,.inr rfl⟩
  · intro j
    by_cases h : j = 0
    · simp [h]
    · exact divides _ ⟨0,j,by omega,.inl rfl⟩

private theorem three_not_dvd {q : ℤ} (support : InertSupported q) : ¬ (3 : ℤ) ∣ q := by
  intro h
  have hc := support 3 Nat.prime_three (by exact_mod_cast h)
  norm_num at hc

/-- Cancel the quadratic factor modulo the whole integer q. Coprimality at
each prime of q suffices, so no squarefreeness assumption is needed. -/
theorem root_dvd_of_cube_dvd {q x y : ℤ} (support : InertSupported q)
    (ux : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → ¬ (p : ℤ) ∣ x)
    (uy : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → ¬ (p : ℤ) ∣ y)
    (hcube : q ∣ x^3-y^3) : q ∣ x-y := by
  have hcop : IsCoprime q (Q x y) := by
    apply isCoprime_of_primes
    intro p hp hpd
    have inert := support p hp hpd
    have hp3 : p ≠ 3 := by rintro rfl; norm_num at inert
    exact Q_not_dvd hp hp3 (ux p hp hpd) (root_congr hp inert (uy p hp hpd) (hpd.trans hcube))
  have fact : x^3-y^3 = (x-y)*Q x y := by unfold Q; ring
  exact hcop.dvd_of_dvd_mul_right (fact ▸ hcube)

theorem roots_congruent {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {q : ℤ} (support : InertSupported q) (divides : ∀ H, Axial g H → q ∣ H)
    (i j k l : Fin 3) : q ∣ g i j-g k l := by
  obtain ⟨hr,hc⟩ := offsets_dvd divides
  have unit (r s : Fin 3) (p : ℕ) (hp : p.Prime) (pd : (p : ℤ) ∣ q) : ¬ (p : ℤ) ∣ g r s :=
    primitive_units_of_gap_content hg hu hp (fun r => pd.trans (hr r)) (fun s => pd.trans (hc s)) r s
  have at_base (r s : Fin 3) : q ∣ g r s^3-g 0 0^3 := by
    have h : g r s^3-g 0 0^3 = (g r 0^3-g 0 0^3)+(g 0 s^3-g 0 0^3) := by
      linear_combination hg.2.2.2.2 r s
    rw [h]
    exact dvd_add (hr r) (hc s)
  apply root_dvd_of_cube_dvd support (unit i j) (unit k l)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (at_base i j) (at_base k l)

theorem inert_square_span {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {q : ℤ} (support : InertSupported q) (divides : ∀ H, Axial g H → q ∣ H) :
    4*q^2 < g 2 2-1 := by
  obtain ⟨hr,hc⟩ := offsets_dvd divides
  have hs := common_gap_span hg hu hr hc (fun p hp pd => .inl (support p hp pd))
  rw [if_neg (three_not_dvd support),one_mul] at hs
  have h₁ := hs.trans_le (min_le_left _ _)
  have h₂ : g 0 2 < g 2 2 := hg.2.2.2.1 2 (by decide)
  have h₀ := hg.2.1 0 0
  omega

private theorem cube_gap_floors {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) (span : d ≤ b-a) :
    d*b^2 < b^3-a^3 ∧ 3*d*a^2 < b^3-a^3 := by
  have hab : a < b := by omega
  have hb : 0 < b := ha.trans hab
  have hQ : 0 ≤ Q b a := by unfold Q; positivity
  have hu : b^2 < Q b a := by
    unfold Q
    nlinarith only [mul_pos hb ha,sq_nonneg a]
  have hl : 3*a^2 < Q b a := by
    unfold Q
    nlinarith only [sq_nonneg (b-a),mul_pos ha (sub_pos.mpr hab)]
  have widen := mul_le_mul_of_nonneg_right span hQ
  have exactGap : (b-a)*Q b a = b^3-a^3 := by unfold Q; ring
  rw [exactGap] at widen
  refine ⟨(mul_lt_mul_of_pos_left hu hd).trans_le widen,?_⟩
  have h := (mul_lt_mul_of_pos_left hl hd).trans_le widen
  nlinarith only [h]

theorem square_lt_cube_gap {a b q : ℤ} (ha : 0 < a) (hab : a < b) (hq : 0 < q)
    (divides : q ∣ b-a) : q*b^2 < b^3-a^3 :=
  (cube_gap_floors ha hq (Int.le_of_dvd (sub_pos.mpr hab) divides)).1

private theorem horizontal_bound {g : Grid ℤ} (hg : SortedRootGrid g) {q : ℤ} (hq : 0 < q)
    (cong : ∀ i j k l : Fin 3, q ∣ g i j-g k l)
    (i j k : Fin 3) (hjk : j < k) :
    108*q^5*g 2 2^4 < (g i k^3-g i j^3)^3 := by
  have pos := hg.2.1
  have row := hg.2.2.1
  have col := hg.2.2.2.1
  have d₁ : q ≤ g 1 2-g 0 2 := Int.le_of_dvd (sub_pos.mpr (col 2 (show (0 : Fin 3)<1 by decide))) (cong 1 2 0 2)
  have d₂ : q ≤ g 2 2-g 1 2 := Int.le_of_dvd (sub_pos.mpr (col 2 (show (1 : Fin 3)<2 by decide))) (cong 2 2 1 2)
  have span : 2*q ≤ g 2 2-g 0 2 := by linarith only [d₁,d₂]
  have top := (cube_gap_floors (pos 0 2) (by positivity : 0 < 2*q) span).1
  have corner := hg.2.2.2.2 2 2
  have left : 2*q*g 2 2^2 < g 2 0^3 := by
    linarith only [top,corner,pow_pos (pos 0 0) 3]
  have step := Int.le_of_dvd (sub_pos.mpr (row 2 hjk)) (cong 2 k 2 j)
  have gap := (cube_gap_floors (pos 2 j) hq step).2
  have first : g 2 0^2 ≤ g 2 j^2 :=
    pow_le_pow_left₀ (pos 2 0).le ((row 2).monotone (by omega)) 2
  have hGap : 3*q*g 2 0^2 < g i k^3-g i j^3 := by
    have lo := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 3*q)
    linarith only [lo,gap,rectangle hg 2 i k j]
  have sq : (2*q*g 2 2^2)^2 < (g 2 0^3)^2 := pow_lt_pow_left₀ left (by positivity) (by decide)
  calc
    _ = 27*q^3*(2*q*g 2 2^2)^2 := by ring
    _ < 27*q^3*(g 2 0^3)^2 := mul_lt_mul_of_pos_left sq (by positivity)
    _ = (3*q*g 2 0^2)^3 := by ring
    _ < _ := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) hGap

/-- The factor 108 comes from a two-step span on the far axis and the lower
root estimate on the chosen axis. -/
theorem axial_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g) {q H : ℤ}
    (hq : 0 < q) (support : InertSupported q) (divides : ∀ E, Axial g E → q ∣ E)
    (axis : Axial g H) : 108*q^5*g 2 2^4 < H^3 := by
  have cong := roots_congruent hg hu support divides
  obtain ⟨j,k,hjk,rfl|rfl⟩ := axis
  · exact horizontal_bound hg hq cong 0 j k hjk
  · exact horizontal_bound (transpose_grid hg) hq (fun i j k l => cong j i l k) 0 j k hjk

theorem axial_bound_q5 {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g) {q H : ℤ}
    (hq : 0 < q) (support : InertSupported q) (divides : ∀ E, Axial g E → q ∣ E)
    (axis : Axial g H) : q^5*g 2 2^4 < H^3 := by
  have h := axial_bound hg hu hq support divides axis
  have hp : 0 ≤ q^5*g 2 2^4 := by positivity
  nlinarith only [hp,h]

/-- A single gap satisfying H ≤ K*q⁴ suffices. The span and the root
congruence both follow from the common inert cube gap divisor. -/
theorem height_of_quartic_gap {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {q H : ℤ} (hq : 0 < q) (support : InertSupported q) (divides : ∀ E, Axial g E → q ∣ E)
    (axis : Axial g H) {K : ℝ} (saving : (H : ℝ) ≤ K*(q : ℝ)^4) :
    (g 2 2 : ℝ) < K^6/((108 : ℝ)^2*4^7) := by
  let Z : ℝ := g 2 2
  let Q : ℝ := q
  have zpos : 0 < Z := by dsimp [Z]; exact_mod_cast hg.2.1 2 2
  have qpos : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  have lower : (108 : ℝ)*Q^5*Z^4 < (H : ℝ)^3 := by
    dsimp [Z,Q]
    exact_mod_cast axial_bound hg hu hq support divides axis
  have uc : (H : ℝ)^3 ≤ (K*Q^4)^3 :=
    (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone saving
  have hprod : (108*Z^4)*Q^5 < (K^3*Q^7)*Q^5 := by
    calc
      _ = 108*Q^5*Z^4 := by ring
      _ < (H : ℝ)^3 := lower
      _ ≤ (K*Q^4)^3 := uc
      _ = _ := by ring
  have hLin := lt_of_mul_lt_mul_right hprod (pow_nonneg qpos.le 5)
  have hSpan : (4 : ℝ)*Q^2 < Z-1 := by
    dsimp [Z,Q]
    exact_mod_cast inert_square_span hg hu support divides
  have hpow : (Q^2)^7 ≤ (Z/4)^7 := pow_le_pow_left₀ (sq_nonneg Q) (by linarith) 7
  have he : (108 : ℝ)^2*Z^8 < K^6*(Z^7/4^7) := by
    calc
      _ = (108*Z^4)^2 := by ring
      _ < (K^3*Q^7)^2 := pow_lt_pow_left₀ hLin (by positivity) (by decide)
      _ = K^6*(Q^2)^7 := by ring
      _ ≤ K^6*(Z/4)^7 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [div_pow]
  have hScaled : (Z*((108 : ℝ)^2*4^7))*Z^7 < K^6*Z^7 := by
    calc
      _ = 4^7*(108^2*Z^8) := by ring
      _ < 4^7*(K^6*(Z^7/4^7)) := mul_lt_mul_of_pos_left he (by positivity)
      _ = _ := by ring
  exact (lt_div_iff₀ (by positivity)).2 (lt_of_mul_lt_mul_right hScaled (pow_nonneg zpos.le 7))

theorem height_of_quartic_gap_4_pow_7 {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {q H : ℤ} (hq : 0 < q) (support : InertSupported q) (divides : ∀ E, Axial g E → q ∣ E)
    (axis : Axial g H) {K : ℝ} (saving : (H : ℝ) ≤ K*(q : ℝ)^4) :
    (g 2 2 : ℝ) < K^6/(4 : ℝ)^7 := by
  apply (height_of_quartic_gap hg hu hq support divides axis saving).trans_le
  have hK : 0 ≤ K^6 := by positivity
  linarith only [hK]

#print axioms root_dvd_of_cube_dvd
#print axioms roots_congruent
#print axioms inert_square_span
#print axioms square_lt_cube_gap
#print axioms axial_bound
#print axioms axial_bound_q5
#print axioms height_of_quartic_gap
#print axioms height_of_quartic_gap_4_pow_7

end OMA.SemiMagicCubes.WholeSquareInertSpacing
