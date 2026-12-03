import ThreeRationalTranslates

/-! Algebra of the two genus-two shift quotients and their elliptic maps. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftCurve

open CubeProgressions ThreeRationalTranslates

/-- The first two cube values are numerator factors, and the last is the denominator factor. -/
def QuotientAt (h k t u : ℚ) : Prop := t * (t+h) = u^3 * (t+k)

def Sextic (h k u v : ℚ) : Prop := v^2 = u^6 + (4*k-2*h)*u^3 + h^2

/-- A marked shift determines its sextic point and is recovered by the second coordinate. -/
theorem sextic_iff {h k t u : ℚ} :
    Sextic h k u (2*t+h-u^3) ↔ QuotientAt h k t u := by
  unfold Sextic QuotientAt
  constructor <;> intro H
  · linear_combination H / 4
  · linear_combination 4 * H

/-- Reflect and reverse the triple. The middle gap becomes `k-h`, and the two
largest original factors become the two numerator factors in the reflected chart. -/
theorem reflect_quotient {h k t u : ℚ} :
    QuotientAt (k-h) k (-t-k) (-u) ↔ (t+h)*(t+k) = u^3*t := by
  unfold QuotientAt
  constructor <;> intro H <;> linear_combination H

theorem reflect_full {h k t : ℚ} (ht : t ∈ starts h k) :
    -t-k < -k ∧ CubeValue (-t-k) ∧ CubeValue (-t-k+(k-h)) ∧ CubeValue (-t-k+k) := by
  rcases ht with ⟨ht, ⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩⟩
  refine ⟨by linarith, ⟨-z, ?_⟩, ⟨-y, ?_⟩, ⟨-x, ?_⟩⟩
  · linear_combination -hz
  · linear_combination -hy
  · linear_combination -hx

/-- Reflection exchanges the finite branch marks at zero and the outer gap. -/
theorem reflect_marks (h k : ℚ) :
    -(0 : ℚ)-k = -k ∧ -(-k)-k = 0 ∧ -(-h)-k = -(k-h) := by
  constructor
  · ring
  · constructor <;> ring

/-- The other point above the same hyperelliptic coordinate. -/
def partner (h k t : ℚ) : ℚ := -k*(t+h)/(t+k)

theorem partner_coordinates {h k t u : ℚ} (den : t+k ≠ 0) (ht : QuotientAt h k t u) :
    partner h k t = u^3-h-t ∧
      partner h k t+h = (h-k)*t/(t+k) ∧
      partner h k t+k = k*(k-h)/(t+k) := by
  unfold partner QuotientAt at *
  refine ⟨?_, ?_, ?_⟩
  · field_simp [den]
    linear_combination ht
  · field_simp [den]
    ring
  · field_simp [den]
    ring

theorem partner_chambers {h k t u : ℚ} (hh : 0 < h) (hk : h < k)
    (den : t+k ≠ 0) (ht : QuotientAt h k t u) :
    (0 < t → -k < partner h k t ∧ partner h k t < -h) ∧
      (t < -k → partner h k t < -k) := by
  obtain ⟨_, a, b⟩ := partner_coordinates den ht
  have p := mul_pos (show 0 < k by linarith) (show 0 < k-h by linarith)
  constructor
  · intro hp
    have hb : 0 < k*(k-h)/(t+k) := div_pos p (by linarith)
    have ha : (h-k)*t/(t+k) < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · intro hp
    have hb : k*(k-h)/(t+k) < 0 := div_neg_of_pos_of_neg p (by linarith)
    linarith

theorem partner_not_cubical {h k t y z : ℚ} (y0 : y ≠ 0) (z0 : z ≠ 0)
    (hy : y^3=t+h) (hz : z^3=t+k) (hk : ¬ CubeValue k) :
    ¬ CubeValue (partner h k t) := by
  rintro ⟨x,hx⟩
  apply hk
  refine ⟨-x*z/y, ?_⟩
  rw [partner, ← hy, ← hz] at hx
  field_simp [z0] at hx
  field_simp [y0]
  linear_combination -hx

/-- Rationality of the nonidentity reciprocal of the branch locus would make the gap a cube. -/
theorem reciprocal_requires_cube {h c : ℚ} (hn : h ≠ 0) (hc : c^3=h^2) : CubeValue h := by
  refine ⟨c^2/h, ?_⟩
  field_simp [hn]
  linear_combination (c^3+h^2)*hc

/-- The two nonreal branch pairs lie in the same half-plane after sending the
real branch points to zero and infinity. -/
theorem re_branch_coordinate_pos {z : ℂ} {a b : ℝ} (hz : 0 < z.re) (ha : a < 0) (hb : b < 0) :
    0 < ((z-a)/(z-b)).re := by
  have hw : z-(b : ℂ) ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    simp at H'
    linarith
  have hn := Complex.normSq_pos.mpr hw
  rw [Complex.div_re]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (by linarith) (by linarith)) hn)
    (div_nonneg (mul_self_nonneg _) hn.le)

/-- The two extreme quotients share the middle cube and identify the cube classes
of the two outer values. -/
theorem extreme_product {h k t : ℚ} (t0 : t ≠ 0) (y0 : t+h ≠ 0) (z0 : t+k ≠ 0) :
    (∃ u w, QuotientAt h k t u ∧ (t+h)*(t+k) = w^3*t) ↔
    ∃ y q, y^3 = t+h ∧ q^3*(t+k) = t := by
  constructor
  · rintro ⟨u,w,hu,hw⟩
    unfold QuotientAt at hu
    have uv : (u*w)^3 = (t+h)^2 := by
      rw [mul_pow]
      apply (mul_left_cancel₀ (mul_ne_zero z0 t0))
      calc
        (t+k)*t*(u^3*w^3) = (u^3*(t+k))*(w^3*t) := by ring
        _ = ((t+h)^2)*(t+k)*t := by rw [← hu, ← hw]; ring
        _ = _ := by ring
    have uw0 : u*w ≠ 0 := by
      intro H; rw [H,zero_pow (by decide : 3 ≠ 0)] at uv
      exact (pow_ne_zero 2 y0) uv.symm
    let y := (t+h)/(u*w)
    have yc : y^3=t+h := by
      dsimp [y]
      rw [div_pow,uv]
      field_simp [y0]
    have yn : y ≠ 0 := div_ne_zero y0 uw0
    refine ⟨y,u/y,yc,?_⟩
    rw [div_pow,yc]
    calc
      u^3/(t+h)*(t+k) = u^3*(t+k)/(t+h) := by ring
      _ = t := by rw [← hu]; exact mul_div_cancel_right₀ _ y0
  · rintro ⟨y,q,hy,hq⟩
    have q0 : q ≠ 0 := by
      intro H; apply t0; simpa [H] using hq.symm
    refine ⟨y*q,y/q,?_,?_⟩
    · unfold QuotientAt
      rw [mul_pow,hy]
      linear_combination -(t+h)*hq
    · rw [div_pow,hy]
      have eq : t+k = t/q^3 := (eq_div_iff (pow_ne_zero 3 q0)).mpr (by linear_combination hq)
      calc
        (t+h)*(t+k) = (t+h)*(t/q^3) := congrArg ((t+h)*·) eq
        _ = _ := by ring

/-- With both extreme projections present, one more outer cube condition is enough. -/
theorem one_more_cube {k t q : ℚ} (t0 : t ≠ 0) (hq : q^3*(t+k)=t) :
    CubeValue t ↔ CubeValue (t+k) := by
  have q0 : q ≠ 0 := by
    intro H; apply t0; simpa [H] using hq.symm
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/q, ?_⟩
    rw [div_pow,hx]
    exact (div_eq_iff (pow_ne_zero 3 q0)).mpr (by linear_combination -hq)
  · rintro ⟨z,hz⟩
    exact ⟨q*z, by rw [mul_pow,hz,hq]⟩

/-- The elliptic map over a field containing a cube root of the gap, with denominators cleared. -/
theorem elliptic_map_identity {F : Type*} [Field F] {τ k u v : F}
    (h : v^2=u^6+(k+2)*τ^3*u^3+τ^6) :
    (k*v)^2 = (k*τ*u)^3 + (3*(k*τ*u)*(u+τ)-k*(u+τ)^3)^2 := by
  linear_combination k^2*h

/-- Numerator of the pullback of the invariant differential. -/
theorem trace_differentials {F : Type*} [Field F] (a b c u : F) (s : a+b+c=0)
    (ss : a^2+b^2+c^2=0) : a*(a-u)+b*(b-u)+c*(c-u)=0 := by
  linear_combination ss-u*s

theorem two_differentials_det {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : a^2*(-b) - (-a)*b^2 ≠ 0 := by
  rw [show a^2*(-b) - (-a)*b^2 = a*b*(b-a) by ring]
  exact mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab.symm)

/-- The denominator of the j-invariant clears only for this short menu.
The geometric fact that CM implies integrality is external. -/
theorem integral_j_menu {m n : ℕ} (hm : 0 < m) (hmn : m < n) (cop : n.Coprime m)
    (integral : n*(n-m)^3 ∣ 27*m*(8*n+m)^3) :
    (m = 2 ∧ n = 3) ∨ (m = 8 ∧ n = 9) ∨ (m = 26 ∧ n = 27) := by
  have N : n ∣ 27*m*(8*n+m)^3 := (dvd_mul_right n _).trans integral
  have cop' : n.Coprime (8*n+m) := by
    rw [add_comm]; exact (Nat.coprime_add_mul_right_right _ _ _).mpr cop
  have nd : n ∣ 27 := cop.dvd_of_dvd_mul_right ((cop'.pow_right 3).dvd_of_dvd_mul_right N)
  have nh : n = 3 ∨ n = 9 ∨ n = 27 := by
    have nd' : n ∣ (3 : ℕ)^3 := by norm_num; exact nd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp nd'
    interval_cases i
    · norm_num at hmn
      omega
    · norm_num
    · norm_num
    · norm_num
  have hn3 : 3 ∣ n := by rcases nh with h | h | h <;> rw [h] <;> decide
  have d1 : n-m=1 := by
    by_contra H
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd H
    have pm : ¬ p ∣ m := by
      intro d
      apply hp.not_dvd_one
      rw [← cop.gcd_eq_one]
      exact Nat.dvd_gcd (by simpa [Nat.sub_add_cancel hmn.le] using dvd_add pd d) d
    have p3 : p ≠ 3 := by
      rintro rfl
      exact pm ((Nat.dvd_sub_iff_right hmn.le hn3).mp pd)
    have p27 : ¬ p ∣ 27 := by
      intro d
      apply p3
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow (n := 3) (by simpa using d))
    have pN : p ∣ 27*m*(8*n+m)^3 :=
      (pd.trans ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (dvd_mul_left _ _))).trans integral
    have pR := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp pN).resolve_left (fun d =>
      (hp.dvd_mul.mp d).elim p27 pm))
    have sub : 8*n+m-8*(n-m) = 9*m := by omega
    have p9m : p ∣ 9*m := by
      rw [← sub]
      exact Nat.dvd_sub pR (dvd_mul_of_dvd_right pd 8)
    have p9 : p ∣ 9 := (hp.dvd_mul.mp p9m).resolve_right pm
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (n := 2) (by simpa using p9)))
  rcases nh with h | h | h <;> omega

/-- The reflected gap ratio and the original ratio cannot both be exceptions. -/
theorem nonintegral_one_extreme {m n : ℕ} (hm : 0 < m) (hmn : m < n) (cop : n.Coprime m) :
    ¬ (n*(n-m)^3 ∣ 27*m*(8*n+m)^3 ∧ n*(n-(n-m))^3 ∣ 27*(n-m)*(8*n+(n-m))^3) := by
  rintro ⟨h₁,h₂⟩
  have cop' : n.Coprime (n-m) := (Nat.coprime_self_sub_right hmn.le).mpr cop
  have a := integral_j_menu hm hmn cop h₁
  have b := integral_j_menu (m := n-m) (by omega) (by omega) cop' h₂
  omega

#print axioms sextic_iff
#print axioms reflect_quotient
#print axioms reflect_full
#print axioms reflect_marks
#print axioms partner_chambers
#print axioms re_branch_coordinate_pos
#print axioms reciprocal_requires_cube
#print axioms partner_not_cubical
#print axioms extreme_product
#print axioms one_more_cube
#print axioms elliptic_map_identity
#print axioms trace_differentials
#print axioms two_differentials_det
#print axioms integral_j_menu
#print axioms nonintegral_one_extreme

end OMA.SemiMagicCubes.WholeSquareShiftCurve
