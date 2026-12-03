import SlopeQuarticReverseSplitPole
import SlopeInertGapValuation

/-! Quadratic coordinates and the boundary of the reverse ordinary-slope curve. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

open SlopeQuarticReverse

def beta (q : ℚ) := 6*(2-3*q+2*q^2)/q^3
def gamma (q : ℚ) := -3/q^4
def poly {R : Type*} [CommRing R] (b c x : R) := -3*x^2+b*x+c

theorem coordinate {k q y : ℚ} (qn : q≠0) (e : y^2=D k q) (c : ℚ) :
    (c*y/q^2)^2=poly (c*beta q) (c^2*gamma q) (c*k) := by
  dsimp [poly,beta,gamma]
  rw [div_pow,mul_pow,e]
  unfold D
  field_simp [qn]
  ring

theorem integral_coefficients {m n : ℚ} (hm : m≠0) (hn : n≠0) :
    m^3*beta (m/n)=6*n*(2*n^2-3*m*n+2*m^2) ∧ m^4*gamma (m/n)=-3*n^4 := by
  unfold beta gamma
  constructor <;> field_simp [hm,hn]

theorem beta_decreasing {q r : ℚ} (qp : 0<q) (qr : q<r) (r1 : r<1) : beta r<beta q := by
  have rp := qp.trans qr
  have fac' : (2-3*q+2*q^2)*r^3-(2-3*r+2*r^2)*q^3 =
      (r-q)*(q^2*(1-r)*(2-r)+r^2*(1-q)*(2-q)+2*q*r) := by ring
  unfold beta
  rw [div_lt_div_iff₀ (pow_pos rp 3) (pow_pos qp 3)]
  have g : 0<(r-q)*(q^2*(1-r)*(2-r)+r^2*(1-q)*(2-q)+2*q*r) := by
    have rq := qr.trans r1
    have x : 0<1-q := by linarith
    have y : 0<1-r := by linarith
    have z : 0<2-q := by linarith
    have v : 0<2-r := by linarith
    have u := sub_pos.mpr qr
    positivity
  linarith only [g,fac']

theorem boundary_char_zero_one (q : ℚ) :
    D 0 q = -3 ∧ D 1 q = -3*(1-q)^4 := by
  constructor <;> unfold D <;> ring

theorem no_rational_zero_cusp (q y : ℚ) : y^2≠D 0 q := by
  rw [(boundary_char_zero_one q).1]
  nlinarith only [sq_nonneg y]

theorem quotient_boundary (q r : ℚ) :
    (3:ℚ)^2 = D 0 q*D 0 r ∧
    (3*(1-q)^2*(1-r)^2)^2 = D 1 q*D 1 r := by
  rw [(boundary_char_zero_one q).1,(boundary_char_zero_one r).1,
      (boundary_char_zero_one q).2,(boundary_char_zero_one r).2]
  constructor <;> ring

/-- A common physical window need not contain any two rational row lifts. -/
theorem incompatible_pair {H K : ℚ} (q : RowSlopeSquare.HasRow H K (1/2) 1)
    (r : RowSlopeSquare.HasRow H K (2/3) 1) : False := by
  have h := (SlopeInertGapValuation.row_orders (p:=2) (by decide)
    (by norm_num : (0:ℚ)<1/2) (by norm_num) q).1
  have j := (SlopeInertGapValuation.row_orders (p:=2) (by decide)
    (by norm_num : (0:ℚ)<2/3) (by norm_num) r).1
  have a : padicValRat 2 (1/2) = -1 := by decide +kernel
  have b : padicValRat 2 (2/3) = 1 := by decide +kernel
  rw [a] at h; rw [b] at j
  have hq := (h.2.1 (by decide)).2
  have hr := (j.1 (by decide)).1
  omega

/-- Primitive projective coordinates K,L cannot lift both quadratics even over Q₂.
After multiplying D(1/2),D(2/3) by square factors 16,81, reduce mod 8. -/
theorem incompatible_pair_mod_eight : ∀ K L u v : ZMod 8,
    u^2= -3*K^2+48*K*L-48*L^2 →
    v^2= -48*K^2+288*K*L-243*L^2 → 4*K=0 ∧ 4*L=0 := by decide +kernel

theorem marked_pair (k : ℚ) (e : k=65624/1147) :
    (209739/23569 : ℚ)^2=D k (31/182) ∧ (74361/9176 : ℚ)^2=D k (1/8) := by
  subst k
  norm_num [D]

#print axioms incompatible_pair_mod_eight
#print axioms marked_pair
#print axioms coordinate
#print axioms integral_coefficients
#print axioms beta_decreasing
#print axioms no_rational_zero_cusp
#print axioms quotient_boundary
#print axioms incompatible_pair
end OMA.SemiMagicCubes.SlopeQuarticEffective

