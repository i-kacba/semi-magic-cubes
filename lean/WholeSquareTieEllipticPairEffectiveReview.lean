import WholeSquareTieEllipticPairEffective

/-! Independent height normalization and the ambient-quadric cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareTieEllipticPairEffectiveReview

open Filter Topology
open ExclusiveDiagonalHeight (H)
open WholeSquareSixShiftArithmetic (E B X naive)
open WholeSquareSixShiftCanonical (canonical sample limit_value canonical_scale)
open WholeSquareTieEllipticPair (base_height_lower)

noncomputable def naturalHeight (P : E.Point) : ℝ := Real.log 2 * canonical P

theorem natural_limit (P : E.Point) :
    Tendsto (fun k : ℕ => (1/4:ℝ)^k * Real.log (H (X (((2:ℤ)^k) • P))) / 2)
      atTop (𝓝 (naturalHeight P)) := by
  have limit := (limit_value P).const_mul (Real.log 2)
  apply limit.congr'
  filter_upwards with k
  simp only [sample, naive, Real.logb]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ) < 2) (by norm_num)]

theorem natural_scale (n : ℤ) (P : E.Point) :
    naturalHeight (n • P)=(n:ℝ)^2*naturalHeight P := by
  unfold naturalHeight
  rw [canonical_scale]
  ring

private theorem log_two_lower : (1:ℝ)/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem natural_base : (1:ℝ)/4 < naturalHeight B := by
  have h : (97:ℝ)/192 ≤ canonical B := base_height_lower
  have k := mul_le_mul log_two_lower h (by norm_num : (0:ℝ) ≤ 97/192)
    (by linarith [log_two_lower] : 0 ≤ Real.log 2)
  unfold naturalHeight
  linarith

/-- At the affine archimedean patch the denominator form dominates. -/
theorem affine_doubling_lower {r t : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (triangle : 9 ≤ r^3+t) :
    1/2 ≤ 4*t := by
  have v := pow_le_one₀ r0 r1 (n:=3)
  linarith

/-- The two normalized forms at the reciprocal archimedean patch.
The three inequalities are the triangle inequalities for their terms. -/
theorem reciprocal_doubling_lower {r u v : ℝ} (rp : 0 ≤ r)
    (low : 1 ≤ u+72*r^3) (high : 72*r^3 ≤ u+1) (other : 1 ≤ v+9*r^3) :
    1/2 ≤ max u (4*r*v) := by
  by_cases h : 1/2 ≤ u
  · exact h.trans (le_max_left ..)
  · have us : u<1/2 := lt_of_not_ge h
    have rb : 1/6<r := by
      by_contra! h
      have c := pow_le_pow_left₀ rp h 3
      linarith only [c,low,us]
    have vb : 13/16<v := by nlinarith only [other,high,us]
    have m := mul_le_mul rb.le vb.le (by norm_num : (0:ℝ) ≤ 13/16)
      (by linarith only [rb])
    exact (by nlinarith only [m] : (1:ℝ)/2 ≤ 4*r*v).trans (le_max_right ..)

/-- Cubing the local bound keeps the estimate exact even over ramified
extensions, where the valuation on an abscissa may be fractional. -/
theorem three_adic_doubling_lower {K : Type*} [Field K] (abv : AbsoluteValue K ℝ)
    (na : IsNonarchimedean abv) (n4 : abv 4 = 1) (n9 : abv 9 = 1 / 9)
    (n81 : abv 81 = 1 / 81) (x : K) :
    (1:ℝ) / 3^14 ≤ (max (abv (x^4 - 72*x)) (abv (4*(x^3 + 9))))^3 := by
  have sub_right {a b : K} (lt : abv a < abv b) : abv (a - b) = abv b := by
    rw [sub_eq_add_neg, IsNonarchimedean.add_eq_right_of_lt na
      (show abv a < abv (-b) by simpa only [abv.map_neg] using lt), abv.map_neg]
  by_cases hx : 1 / 81 ≤ abv (x^3 + 9)
  · have g : 1 / 81 ≤ abv (4*(x^3 + 9)) := by rwa [abv.map_mul, n4, one_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 81)
      (g.trans (le_max_right (abv (x^4 - 72*x)) _)) 3
    exact (by norm_num : (1:ℝ) / 3^14 ≤ (1/81)^3).trans h
  · have lt := lt_of_not_ge hx
    have nx : abv (x^3) = 1 / 9 := calc
      abv (x^3) = abv ((x^3 + 9) - 9) := by congr 1; ring
      _ = abv (9:K) := sub_right (by rw [n9]; linarith)
      _ = _ := n9
    have ny : abv (x^3 - 72) = 1 / 81 := calc
      abv (x^3 - 72) = abv ((x^3 + 9) - 81) := by congr 1; ring
      _ = abv (81:K) := sub_right (by rwa [n81])
      _ = _ := n81
    have F : abv (x^4 - 72*x)^3 = (1:ℝ) / 3^14 := by
      rw [show x^4 - 72*x = x*(x^3 - 72) by ring, abv.map_mul, ny, mul_pow,
        ← abv.map_pow, nx]
      norm_num
    rw [← F]
    exact pow_le_pow_left₀ (abv.nonneg _) (le_max_left ..) 3

/-- Squared Euclidean height at one archimedean place. -/
theorem archimedean_point_comparison {r s : ℝ} (rp : 0 ≤ r)
    (hr : r^3 ≤ s^2+9) (hs : s^2 ≤ r^3+9) :
    (max 1 r)^3 ≤ 9*(1+r^2+s^2) ∧ (1+r^2+s^2) ≤ 12*(max 1 r)^3 := by
  have m1 : (1:ℝ) ≤ max 1 r := le_max_left ..
  have r1 : r ≤ max 1 r := le_max_right ..
  have m3 : 1 ≤ (max 1 r)^3 := one_le_pow₀ m1
  have r2 : r^2 ≤ (max 1 r)^3 :=
    (pow_le_pow_left₀ rp r1 2).trans (pow_le_pow_right₀ m1 (by decide : 2 ≤ 3))
  have r3 : r^3 ≤ (max 1 r)^3 := pow_le_pow_left₀ rp r1 3
  constructor
  · rcases le_total r 1 with h|h
    · rw [max_eq_left h]; nlinarith only [sq_nonneg r,sq_nonneg s]
    · rw [max_eq_right h]; nlinarith only [hr,sq_nonneg r,sq_nonneg s]
  · nlinarith only [m3,r2,r3,hs]

/-- Passing to the half-abscissa doubling limit over a number field
requires only explicit lower and upper defects of the abscissa height. -/
theorem doubled_limit_squeeze (x : ℕ → ℝ) {C D H : ℝ} (cp : 0 ≤ C) (dp : 0 ≤ D)
    (lower : ∀ k, 4*x k-C ≤ x (k+1)) (upper : ∀ k, x (k+1) ≤ 4*x k+D)
    (lim : Tendsto (fun k : ℕ => (1/4:ℝ)^k*x k/2) atTop (𝓝 H)) :
    x 0-C/3 ≤ 2*H ∧ 2*H ≤ x 0+D/3 := by
  have lo (k : ℕ) : (4:ℝ)^k*(x 0-C/3) ≤ x k-C/3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith only [ih,lower k]
  have hi (k : ℕ) : x k+D/3 ≤ (4:ℝ)^k*(x 0+D/3) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith only [ih,upper k]
  have scale (k : ℕ) : (1/4:ℝ)^k*(4:ℝ)^k=1 := by rw [←mul_pow]; norm_num
  have lo' (k : ℕ) : (x 0-C/3)/2 ≤ (1/4:ℝ)^k*x k/2 := by
    have A := mul_le_mul_of_nonneg_left (lo k) (by positivity : 0 ≤ (1/4:ℝ)^k)
    rw [←mul_assoc,scale,one_mul,mul_sub] at A
    have B := mul_nonneg (by positivity : 0 ≤ (1/4:ℝ)^k) (by linarith : 0 ≤ C/3)
    linarith only [A,B]
  have hi' (k : ℕ) : (1/4:ℝ)^k*x k/2 ≤ (x 0+D/3)/2 := by
    have A := mul_le_mul_of_nonneg_left (hi k) (by positivity : 0 ≤ (1/4:ℝ)^k)
    rw [←mul_assoc,scale,one_mul,mul_add] at A
    have B := mul_nonneg (by positivity : 0 ≤ (1/4:ℝ)^k) (by linarith : 0 ≤ D/3)
    linarith only [A,B]
  have A := le_of_tendsto_of_tendsto' tendsto_const_nhds lim lo'
  have B := le_of_tendsto_of_tendsto' lim tendsto_const_nhds hi'
  exact ⟨by linarith,by linarith⟩

private theorem log_two_upper : Real.log 2 ≤ (5:ℝ)/6 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  have e : Real.log 2=Real.log (4/3)+Real.log (3/2) := by
    rw [←Real.log_mul (by norm_num : (4/3:ℝ) ≠ 0) (by norm_num : (3/2:ℝ) ≠ 0)]
    norm_num
  linarith

private theorem log_three_upper : Real.log 3 ≤ (4:ℝ)/3 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  have e : Real.log 3=Real.log (3/2)+Real.log 2 := by
    rw [←Real.log_mul (by norm_num : (3/2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  linarith [log_two_upper]

/-- The point constants in the original cutoff follow already from
the elementary doubling defects. -/
theorem product_point_constants :
    (3:ℝ)*(Real.log 73/2+Real.log 3) ≤ 15 ∧
    (3:ℝ)/2*(Real.log 8+(14:ℝ)/3*Real.log 3+Real.log 12) ≤ 30 := by
  have q : Real.log 73 ≤ 7*Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<73) (by norm_num : (73:ℝ) ≤ 2^7)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have l8 : Real.log 8=3*Real.log 2 := by
    rw [←show (2:ℝ)^3=8 by norm_num,Real.log_pow]; norm_num
  have l12 : Real.log 12=Real.log 3+2*Real.log 2 := by
    rw [←show (3:ℝ)*2^2=12 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [l8,l12]
  constructor <;> linarith only [q,log_two_upper,log_three_upper]

/-- The old cutoff needs only a point-height lower bound, a height
comparison on the translated line, and its intersection with the
ambient degree-two hypersurface. -/
theorem ambient_quadric_cutoff {H hP hL hD d R : ℝ}
    (d0 : 0 ≤ d) (dmax : d ≤ 9*10^4)
    (residual : d*R ≤ 18*H/10^2)
    (line : hL ≤ 6*d*R+60*d)
    (quadric : hD ≤ 700)
    (point : 3*H ≤ hP+15)
    (bezout : hP ≤ 2*hL+d*hD+28*d) :
    H ≤ (19100:ℝ)^2/4 := by
  have A : d*hD ≤ d*700 := by
    exact mul_le_mul_of_nonneg_left quadric d0
  linarith only [dmax,residual,line,A,point,bezout]

theorem signed_indices {a b c : ℤ} {H : ℝ}
    (h : H=((a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2)*naturalHeight B)
    (cap : H ≤ (19100:ℝ)^2/4) :
    |a| ≤ 19100 ∧ |b| ≤ 19100 ∧ |c| ≤ 19100 := by
  have t := natural_base
  have E := mul_le_mul_of_nonneg_left t.le
    (by positivity : 0 ≤ (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2)
  rw [←h] at E
  have one (k : ℤ) (e : (k:ℝ)^2 ≤ (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2) : |k| ≤ 19100 := by
    have n : (k:ℝ)^2 ≤ (19100:ℝ)^2 := by linarith only [e,E,cap]
    have v := sq_le_sq.mp n
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 19100)] at v
    exact_mod_cast v
  exact ⟨one a (by linarith only [sq_nonneg (b:ℝ),sq_nonneg (c:ℝ)]),
    one b (by linarith only [sq_nonneg (a:ℝ),sq_nonneg (c:ℝ)]),
    one c (by linarith only [sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)])⟩

theorem projective_height_budgets :
    Real.log 2352 + 26 * 26 ≤ 700 ∧
    (27:ℝ) / 2 * Real.log 2 ≤ 14 ∧
    162 * 700 + 2 * (4 * 162 * 30) + 14 * 162 * 2 ≤ (160000:ℝ) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2352)
    (by norm_num : (2352:ℝ) ≤ (2:ℝ)^12)
  rw [Real.log_pow] at h
  norm_num at h
  refine ⟨by linarith only [h, log_two_upper], by linarith only [log_two_upper], by norm_num⟩

#print axioms natural_limit
#print axioms natural_scale
#print axioms natural_base
#print axioms affine_doubling_lower
#print axioms reciprocal_doubling_lower
#print axioms three_adic_doubling_lower
#print axioms archimedean_point_comparison
#print axioms doubled_limit_squeeze
#print axioms product_point_constants
#print axioms ambient_quadric_cutoff
#print axioms signed_indices
#print axioms projective_height_budgets

end OMA.SemiMagicCubes.WholeSquareTieEllipticPairEffectiveReview
