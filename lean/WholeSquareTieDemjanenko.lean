import WholeSquareTieFibreTrace
import WholeSquareLocalGlobal

/-! Height matrix bounds and profile identities for either aligned tie. -/
namespace OMA.SemiMagicCubes.WholeSquareTieDemjanenko

section HeightMatrix

theorem mixed_height_bound {h h₁ h₂ w₁ w₂ d e g : ℝ}
    (low₁ : w₁*h-d ≤ h₁) (low₂ : w₂*h-d ≤ h₂)
    (plus : h₁+h₂+2*g ≤ (w₁+w₂)*h+h/6+e)
    (minus : h₁+h₂-2*g ≤ (w₁+w₂)*h+h/6+e) :
    |g| ≤ h/12+d+e/2 := by
  apply abs_le.mpr
  constructor <;> linarith

private theorem cross_loss {g b : ℝ} (hb : 0 ≤ b) (hg : |g| ≤ b) (x y : ℝ) :
    -(b*(x^2+y^2)) ≤ 2*g*x*y := by
  have hxy : 2 * |x*y| ≤ x^2+y^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hh : |2*g*x*y| ≤ b*(x^2+y^2) := calc
    _ = |g| * (2 * |x*y|) := by
      rw [show 2*g*x*y = g*(2*(x*y)) by ring, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := mul_le_mul hg hxy (by positivity) hb
  exact (neg_le_neg hh).trans (neg_abs_le _)

theorem gram_lower {h m a b c u v w : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ m)
    (da : h/3-m ≤ a) (db : h/3-m ≤ b) (dc : 2*h/3-m ≤ c)
    (du : |u| ≤ h/12+m) (dv : |v| ≤ h/12+m) (dw : |w| ≤ h/12+m)
    (x y z : ℝ) :
    (h/6-3*m)*(x^2+y^2+z^2) ≤
      a*x^2+b*y^2+c*z^2+2*u*x*y+2*v*x*z+2*w*y*z := by
  have hB : 0 ≤ h/12+m := by positivity
  have hax := mul_le_mul_of_nonneg_right da (sq_nonneg x)
  have hby := mul_le_mul_of_nonneg_right db (sq_nonneg y)
  have hcz := mul_le_mul_of_nonneg_right dc (sq_nonneg z)
  nlinarith [cross_loss hB du x y, cross_loss hB dv x z, cross_loss hB dw y z,
    mul_nonneg hh (sq_nonneg z)]

theorem dependence_cutoff {h m a b c u v w : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ m)
    (da : h/3-m ≤ a) (db : h/3-m ≤ b) (dc : 2*h/3-m ≤ c)
    (du : |u| ≤ h/12+m) (dv : |v| ≤ h/12+m) (dw : |w| ≤ h/12+m)
    {x y z : ℝ} (nonzero : 0 < x^2+y^2+z^2)
    (dep : a*x^2+b*y^2+c*z^2+2*u*x*y+2*v*x*z+2*w*y*z = 0) : h ≤ 18*m := by
  have low := gram_lower hh hm da db dc du dv dw x y z
  rw [dep] at low
  have hm' := nonpos_of_mul_nonpos_left low nonzero
  linarith

theorem degree_budgets :
    (3 : ℚ)/9*(3/9)*(6/9)=2/27 ∧
      9*15-2*9*6=27 ∧ 9*21-2*9*9=27 ∧ 2*10≤(27:ℕ) := by norm_num

end HeightMatrix

section Coordinates

variable {K : Type*} [Field K]

theorem branch_determinants (T L : K) :
    (-1)*(-1)*(-1)*(-L)*(-T*L)*T*(T-1)*(1-L)*(1-T*L)*
        (1-T*L)*(1-T^2*L)*(L-T*L) =
      T^2*L^3*(T-1)^2*(1-L)*(1-T*L)^2*(1-T^2*L) := by ring

theorem integral_twist (a b : K) (hb : b ≠ 0) :
    4*(a/b)*(a/b-1)*b^3 = 4*a*b*(a-b) := by field_simp [hb]

theorem descent_values {T A B s a b r : K} (hr : r ≠ 0)
    (ha : a^3=A-s) (hb : b^3=B-T*s)
    (ht : T*A-B=(T-1)*r^3) :
    let c := 4*T*(T-1)
    let Y := 4*T*(2*T*s-(T*A+B))/r^3
    Y+c = -8*T*(b/r)^3 ∧ Y-c = -8*T^2*(a/r)^3 ∧
      (b/r)^3-T*(a/r)^3=1-T := by
  dsimp only
  simp only [div_pow,ha,hb]
  have R : r^3 ≠ 0 := pow_ne_zero _ hr
  constructor
  · field_simp [R]
    linear_combination -4*T*ht
  constructor
  · field_simp [R]
    linear_combination 4*T*ht
  · field_simp [R]
    linear_combination -ht

def fB (T L : K) : K := 2*(T*L-1)/(T-1)

def fC (T L : K) : K := 2*(T^2*L-1)/(T-1)

theorem profile_marks {T L : K} (ht : T-1 ≠ 0) :
    fC T L-2 = T*fB T L ∧
      fB T L = (2*T*L-(T+1))/(T-1)+1 ∧
      fC T L = (2*T*(T*L)-(T+1))/(T-1)+1 := by
  unfold fB fC
  exact ⟨by field_simp [ht]; ring, by field_simp [ht]; ring, by field_simp [ht]; ring⟩

theorem common_twist_anchor {T d b : K} (h : 4*T*(T-1)=d*b^3) :
    (d*(2*T-1))^2 = (d*b)^3+d^2 := by linear_combination d^2*h

theorem boundary_marks {T L d b v u w : K} (hb : b ≠ 0)
    (hc : 4*T*(T-1)=d*b^3)
    (hu : u^3=1-L) (hv : v^3=1-T*L) (hw : w^3=1-T^2*L) :
    let x₁ := 4*T*(u*v)/b^2
    let y₁ := 4*T*(2*T*L-(T+1))/b^3
    let x₂ := 4*T*(v*w)/b^2
    let y₂ := 4*T*(2*T*(T*L)-(T+1))/b^3
    y₁^2=x₁^3+d^2 ∧ y₂^2=x₂^3+d^2 := by
  dsimp only
  have h₁ : (u*v)^3 = (1-L)*(1-T*L) := by rw [mul_pow,hu,hv]
  have h₂ : (v*w)^3 = (1-T*L)*(1-T*(T*L)) := by rw [mul_pow,hv,hw]; ring
  constructor
  · apply (WholeSquareTieFibreTrace.remove_cube_twist (r:=b) hb).mp
    rw [← hc]
    convert WholeSquareTieFibreTrace.elliptic_coordinates (A:=1) (B:=1) h₁ using 1 <;> ring
  · apply (WholeSquareTieFibreTrace.remove_cube_twist (r:=b) hb).mp
    rw [← hc]
    convert WholeSquareTieFibreTrace.elliptic_coordinates (A:=1) (B:=1) h₂ using 1 <;> ring

end Coordinates

theorem two_moving_exceptions {T L : ℚ} (ht : T-1 ≠ 0)
    (hB : fB T L = -2 ∨ T*fB T L=2) :
    1-T^2*L = (1-T*L)^2 ∨ 1-L = (1-T*L)^2 := by
  unfold fB at hB
  rcases hB with h | h
  · left
    have h' := (div_eq_iff ht).mp h
    have e : T*L=2-T := by linear_combination h'/2
    rw [show T^2*L=T*(T*L) by ring,e]
    ring
  · right
    rw [← mul_div_assoc] at h
    have h' := (div_eq_iff ht).mp h
    linear_combination -L/2*h'

theorem triangle_exceptions {T L : ℚ} (ht0 : 0 < T) (ht : T-1 ≠ 0)
    (hB : fB T L = 2*(T-1)/T ∨ fB T L = -2/(T-1)) :
    (1-L)*(1-T^2*L) ≤ 0 ∨ L=0 := by
  unfold fB at hB
  rcases hB with h | h
  · left
    have h' := (div_eq_div_iff ht ht0.ne').mp h
    have e : T^2*L=T^2-T+1 := by linear_combination h'/2
    have es : T^2*(1-L)*(1-T^2*L) = -T*(T-1)^2 := by
      rw [show T^2*(1-L)=T^2-T^2*L by ring,e]
      ring
    have hq : T^2*((1-L)*(1-T^2*L)) ≤ 0 := by
      rw [← mul_assoc,es]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (sq_nonneg _)
    exact nonpos_of_mul_nonpos_left (by simpa only [mul_comm] using hq) (sq_pos_of_ne_zero ht0.ne')
  · right
    have hz := mul_right_cancel₀ ht ((div_eq_div_iff ht ht).mp h)
    have e : T*L=0 := by linear_combination hz/2
    exact (mul_eq_zero.mp e).resolve_left ht0.ne'

theorem two_moving_impossible {T L p q r : ℚ} (ht0 : T ≠ 0) (ht : T-1 ≠ 0)
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr : r^3=1-T*L)
    (hp : (p*r)^3=1-L) (hq : (q*r)^3=1-T^2*L) :
    ¬ (fB T L=-2 ∨ T*fB T L=2) := by
  have solve {s : ℚ} (e : s^3+(s*r)^3=2*(1:ℚ)^3) : False := by
    rcases CubeProgressions.rational_cube_progression.mp e with ⟨h₁,h₂⟩ | ⟨h,_⟩
    · apply hr1
      simpa [h₁] using h₂.symm
    · norm_num at h
  unfold fB
  rintro (ha | ha)
  · have h' := (div_eq_iff ht).mp ha
    have e : T*L=2-T := by linear_combination h'/2
    have hD : T*(1-L)=2*(T-1) := by linear_combination -e
    have hP : p^3*r^3=1-L := by rw [← mul_pow,hp]
    have hR : r^3=T-1 := by rw [hr,e]; ring
    have hPT : T*p^3=2 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hr0)
      rw [mul_assoc,hP,hR,hD]
    apply solve (s:=p)
    rw [mul_pow,hR]
    linear_combination hPT
  · rw [← mul_div_assoc] at ha
    have h' := (div_eq_iff ht).mp ha
    have e : T^2*L=2*T-1 := by linear_combination h'/2
    have hR : T*r^3=1-T := by rw [hr]; linear_combination -e
    have hF : 1-T^2*L=2*(1-T) := by rw [e]; ring
    have hQ : q^3*r^3=1-T^2*L := by rw [← mul_pow,hq]
    have hQT : q^3=2*T := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hr0)
      rw [hQ,mul_assoc,hR,hF]
    apply solve (s:=q)
    rw [hQT,hq,hF]
    ring

theorem large_slope_family {T Q : ℚ} (ht : 1<T) (hq : 0<Q) (hqt : Q<T) :
    let L := (1-Q)/(T*(T-Q))
    0<1-L ∧ 0<1-T*L ∧ 0<1-T^2*L ∧ 1-T^2*L=Q*(1-T*L) := by
  let L := (1-Q)/(T*(T-Q))
  change 0<1-L ∧ 0<1-T*L ∧ 0<1-T^2*L ∧ 1-T^2*L=Q*(1-T*L)
  have T0 : 0<T := by linarith
  have D : 0<T*(T-Q) := mul_pos T0 (sub_pos.mpr hqt)
  have hl : L*(T*(T-Q))=1-Q := div_mul_cancel₀ _ D.ne'
  have E : 1-T*L=(T-1)/(T-Q) :=
    (eq_div_iff (sub_ne_zero.mpr hqt.ne')).mpr (by linear_combination -hl)
  have F : 1-T^2*L=Q*(1-T*L) := by linear_combination -hl
  have H : 1-L=(T-1)*(T+1-Q)/(T*(T-Q)) :=
    (eq_div_iff D.ne').mpr (by linear_combination -hl)
  have e : 0<1-T*L := by rw [E]; exact div_pos (by linarith) (by linarith)
  exact ⟨by rw [H]; exact div_pos (mul_pos (by linarith) (by linarith)) D,e,by rw [F]; exact mul_pos hq e,F⟩

theorem rectangle_two_excluded {a b c e : ℚ} (ha : 0<a) (hab : a<b) (hac : a<c)
    (he : 0<e) (add : a^3+e^3=b^3+c^3) : b*c/(a*e) ≠ 2 := by
  intro h
  exact WholeSquareLocalGlobal.taxicab_product_ne_two ha hab hac he add
    ((div_eq_iff (mul_pos ha he).ne').mp h)

#print axioms mixed_height_bound
#print axioms gram_lower
#print axioms dependence_cutoff
#print axioms degree_budgets
#print axioms branch_determinants
#print axioms integral_twist
#print axioms descent_values
#print axioms profile_marks
#print axioms common_twist_anchor
#print axioms boundary_marks
#print axioms two_moving_exceptions
#print axioms two_moving_impossible
#print axioms triangle_exceptions
#print axioms large_slope_family
#print axioms rectangle_two_excluded

end OMA.SemiMagicCubes.WholeSquareTieDemjanenko
