import WholeSquareRarityCornerProduct
import WholeSquareHeronTransversalIsogeny
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! The forward Mordell 3-isogeny sees both poles and sufficiently
deep flexes. Its denominator readings give a joint scale bound. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronSubpowerScale

/-- Abscissa of the forward 3-isogeny on the nonzero-abscissa chart. -/
def isogenyRead (B x : ℚ) : ℚ := x + 4*B/x^2

/-- The two forward Vélu coordinate formulas take the source to the
short Mordell equation with coefficient −27B. -/
theorem isogeny_curve {B x y : ℚ} (hx : x ≠ 0) (h : y^2 = x^3+B) :
    (y*(1-8*B/x^3))^2 = (isogenyRead B x)^3-27*B := by
  unfold isogenyRead
  field_simp [hx]
  linear_combination (x^3-8*B)^2*h

/-- In strict valuation regimes the isogeny reads the smaller of the
two terms exactly, at every prime and for either sign of B. -/
theorem isogeny_valuation_of_gap {p : ℕ} [Fact p.Prime] {B x : ℚ}
    (hB : B ≠ 0) (hx : x ≠ 0)
    (gap : 3*padicValRat p x ≠ padicValRat p (4*B)) :
    isogenyRead B x ≠ 0 ∧
      padicValRat p (isogenyRead B x) =
        min (padicValRat p x) (padicValRat p (4*B)-2*padicValRat p x) := by
  have b : 4*B ≠ 0 := mul_ne_zero (by norm_num) hB
  have hterm : 4*B/x^2 ≠ 0 := div_ne_zero b (pow_ne_zero _ hx)
  have val : padicValRat p (4*B/x^2) = padicValRat p (4*B)-2*padicValRat p x := by
    rw [padicValRat.div b (pow_ne_zero _ hx), padicValRat.pow]
    norm_num
  have different : padicValRat p x ≠ padicValRat p (4*B/x^2) := by rw [val]; omega
  have nz : isogenyRead B x ≠ 0 := by
    intro eq
    have e : 4*B/x^2 = -x := by
      change x+4*B/x^2 = 0 at eq
      linear_combination eq
    exact different (by rw [e, padicValRat.neg])
  refine ⟨nz, ?_⟩
  exact (padicValRat.add_eq_min nz hx hterm different).trans (by rw [val])

/-- A pole remains a pole of the same order on the forward integral model. -/
theorem isogeny_pole_valuation {p : ℕ} [Fact p.Prime] {B x : ℚ}
    (hB : B ≠ 0) (hx : x ≠ 0) (integral : 0 ≤ padicValRat p (4*B))
    (pole : padicValRat p x < 0) :
    isogenyRead B x ≠ 0 ∧ padicValRat p (isogenyRead B x) = padicValRat p x := by
  have gap : 3*padicValRat p x ≠ padicValRat p (4*B) := by omega
  obtain ⟨nz, val⟩ := isogeny_valuation_of_gap hB hx gap
  exact ⟨nz, val.trans (min_eq_left (by omega))⟩

/-- Even at a bad prime, the exceptional shallow regime is paid by
half of the valuation of 4B. -/
theorem isogeny_depth_tradeoff {a e b : ℤ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (deep : e < 3*a → 2*a-e ≤ 2*b) : a ≤ b+e/2 := by
  by_cases h : e < 3*a
  · have := deep h
    omega
  · omega

/-- The local transfer from an off-permutation product and the exact
ordinary cancellation formula to the combined denominator budget.
The parameter q is half the residual twist exponent, rounded down. -/
theorem isogeny_scale_local {k r b₁ bφ s q a : ℤ}
    (cancellation : k-r ≤ b₁+s) (off_permutation : 2*s+3*r-2*k ≤ a)
    (isogenous : a ≤ bφ+3*s+q) :
    k ≤ 3*b₁+bφ+4*s+q := by omega

/-- The primewise scale bounds imply actual divisibility by the
denominator lcms and the square part of the reduced twist. -/
theorem isogeny_scale_dvd {u m L N : ℕ}
    (hu : u ≠ 0) (hm : m ≠ 0) (hL : L ≠ 0) (hN : N ≠ 0)
    (primewise : ∀ p, u.factorization p ≤ 3*L.factorization p+N.factorization p+
      4*(2:ℕ).factorization p+m.factorization p) : u ∣ 16*m*L^3*N := by
  apply (Nat.factorization_le_iff_dvd hu (by positivity)).mp
  rw [Finsupp.le_def]
  intro p
  have near : (16:ℕ)*m ≠ 0 := by positivity
  have far : (16:ℕ)*m*L^3 ≠ 0 := by positivity
  rw [Nat.factorization_mul far hN, Nat.factorization_mul near (pow_ne_zero _ hL),
    Nat.factorization_mul (by decide : (16:ℕ)≠0) hm, show (16:ℕ)=2^4 by decide,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have := primewise p
  omega

/-- Earlier invisible-scale estimate, with integer powers and exact
hypotheses on the denominator lcm and common permutation content. -/
theorem invisible_scale_square {u L G Z : ℕ} (hG : 0 < G)
    (cancellation : u = L * Nat.gcd u (2*G))
    (content : G^6 ≤ Z^9) : u^2 ≤ 4*L^2*Z^3 := by
  have hg : Nat.gcd u (2*G) ≤ 2*G :=
    Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)
  have hu : u ≤ 2*L*G := by
    rw [cancellation]
    simpa only [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left L hg
  have gp : G^2 ≤ Z^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    simpa only [← pow_mul] using content
  calc
    u^2 ≤ (2*L*G)^2 := Nat.pow_le_pow_left hu 2
    _ = 4*L^2*G^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ gp

open WholeSquareHeronTransversalIsogeny (H N s₁ s₂ s₃)

/-- A common factor in all three paired products cancels from the
transversal coordinates when it is also present in the scale. -/
theorem transversal_scale_cancel {a b c t v : ℚ} (ht : t ≠ 0) (hv : v ≠ 0) :
    12*H (t*a) (t*b) (t*c)/(t*v)^2 = 12*H a b c/v^2 ∧
    (-36)*N (t*a) (t*b) (t*c)/(t*v)^3 = (-36)*N a b c/v^3 := by
  unfold N H s₁ s₂ s₃
  constructor <;> field_simp [ht, hv]

open WholeSquareRarityCornerProduct (height product Physical height_attained root_square_lt_product)
open WholeSquareUnitaryCubes (I)
open ResearchClaims (Grid)

/-- The pinned all-rectangle product inequality transfers a supplied
raw integral-point logarithmic bound to the largest grid root. -/
theorem raw_log_transfer {g : Grid ℤ} {S : ℤ} (physical : Physical g S)
    (r c : I) {bound : ℝ} (raw : Real.log (4*(product g r c : ℝ)) ≤ bound) :
    2*Real.log (height g : ℝ)+Real.log 4 < bound := by
  obtain ⟨i,j,hi⟩ := height_attained g
  have less : (height g : ℝ)^2 < (product g r c : ℝ) := by
    rw [hi]
    exact_mod_cast root_square_lt_product physical i j r c
  have heightPos : 0 < (height g : ℝ) := by
    rw [hi]
    exact_mod_cast physical.pos i j
  have read := Real.log_lt_log (pow_pos heightPos 2) less
  rw [Real.log_pow] at read
  norm_num at read
  have pos : 0 < (product g r c : ℝ) := (pow_pos heightPos 2).trans less
  rw [Real.log_mul (by norm_num) pos.ne'] at raw
  linarith

#print axioms isogeny_curve
#print axioms isogeny_valuation_of_gap
#print axioms isogeny_pole_valuation
#print axioms isogeny_depth_tradeoff
#print axioms isogeny_scale_local
#print axioms isogeny_scale_dvd
#print axioms invisible_scale_square
#print axioms transversal_scale_cancel
#print axioms raw_log_transfer

end OMA.SemiMagicCubes.WholeSquareHeronSubpowerScale
