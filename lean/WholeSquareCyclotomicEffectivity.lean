import WholeSquareCyclotomicContact
import WholeSquareAdaptiveLineRadical

/-! The cube cofactor of the cyclotomic level, and the arithmetic inputs
needed for a height bound. -/

namespace OMA.SemiMagicCubes.WholeSquareCyclotomicEffectivity

open WholeSquareCyclotomicContact (quad eisenstein_norm)
open WholeSquareAdaptiveLineRadical (radical radical_dvd)

abbrev phi36 {R : Type*} [CommRing R] (a b : R) := quad (a^6) (b^6)

theorem fermat_factor {R : Type*} [CommRing R] (a b : R) :
    (a^6+b^6)*phi36 a b = a^18+b^18 := by
  unfold phi36 quad
  ring

theorem norm_factor {R : Type*} [CommRing R] {w : R} (h : w^2+w+1=0) (a b : R) :
    (a^6+w*b^6)*(a^6+(-1-w)*b^6)=phi36 a b :=
  eisenstein_norm h _ _

theorem local_coprime {K : Type*} [Field K] {w a b : K}
    (h : w^2+w+1=0) (three : (3 : K) ≠ 0) (prim : ¬ (a=0 ∧ b=0)) :
    ¬ (a^6+w*b^6=0 ∧ a^6+(-1-w)*b^6=0) := by
  rintro ⟨hl, hr⟩
  have wne : 2*w+1 ≠ 0 := by
    intro e
    apply three
    calc
      3 = 4*(w^2+w+1)-(2*w+1)^2 := by ring
      _ = 0 := by rw [h,e]; ring
  have e : (2*w+1)*b^6=0 := by linear_combination hl-hr
  have b0 : b=0 := by
    by_contra hb
    exact (mul_ne_zero wne (pow_ne_zero 6 hb)) e
  have a0 : a=0 := by
    by_contra ha
    exact (pow_ne_zero 6 ha) (by simpa [b0] using hl)
  exact prim ⟨a0,b0⟩

theorem avoids_three : ∀ a b : ZMod 3, ¬ (a=0 ∧ b=0) → phi36 a b ≠ 0 := by
  unfold phi36 quad
  decide +kernel

/-- Coefficients of an Eisenstein cube multiplied by a fixed twist. -/
theorem descent_coefficients {R : Type*} [CommRing R] {w : R} (h : w^2+w+1=0)
    (A B x y : R) :
    let U := x^3-3*x*y^2+y^3
    let V := 3*x^2*y-3*x*y^2
    (A+B*w)*(x+y*w)^3 = (A*U-B*V)+(A*V+B*U-B*V)*w := by
  have hc : w^3=1 := by linear_combination (w-1)*h
  have cube : (x+y*w)^3 = (x^3-3*x*y^2+y^3)+(3*x^2*y-3*x*y^2)*w := by
    linear_combination 3*x*y^2*h + y^3*hc
  rw [cube]
  dsimp only
  linear_combination B*(3*x^2*y-3*x*y^2)*h

private theorem quad_bounds {X Y : ℚ} (yl : 0 ≤ Y) (le : Y ≤ X) :
    (3/4)*X^2 ≤ quad X Y ∧ quad X Y ≤ X^2 := by
  unfold quad
  constructor
  · nlinarith only [sq_nonneg (X-2*Y)]
  · nlinarith only [mul_nonneg yl (sub_nonneg.mpr le)]

theorem phi_bounds {a b H : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : H=max a b) :
    (3/4)*H^12 ≤ phi36 a b ∧ phi36 a b ≤ H^12 := by
  subst H
  rcases le_total b a with h|h
  · rw [max_eq_left h]
    have core := quad_bounds (pow_nonneg hb 6) (pow_le_pow_left₀ hb h 6)
    rw [show (a^6)^2=a^12 by ring] at core
    exact core
  · rw [max_eq_right h]
    have eq : phi36 a b=quad (b^6) (a^6) := by unfold phi36 quad; ring
    rw [eq]
    have core := quad_bounds (pow_nonneg ha 6) (pow_le_pow_left₀ ha h 6)
    rw [show (b^6)^2=b^12 by ring] at core
    exact core

theorem cofactor_exponents {d c : ℕ} (dn : d≠0) (cn : c≠0) (p : ℕ) :
    (d*c^3).factorization p = d.factorization p+3*c.factorization p := by
  simp [Nat.factorization_mul dn (pow_ne_zero _ cn),Nat.factorization_pow]

theorem twist_chart {a b d c : ℚ} (an : a≠0) (bn : b≠0) (h : phi36 a b=d*c^3) :
    ((a^6-b^6)/(a*b)^3)^2 = d*(c/(a*b)^2)^3-1 := by
  have f : (a^6-b^6)^2=d*c^3-(a*b)^6 := by
    unfold phi36 quad at h
    linear_combination h
  calc
    _ = (a^6-b^6)^2/(a*b)^6 := by rw [div_pow]; congr 1; ring
    _ = (d*c^3-(a*b)^6)/(a*b)^6 := by rw [f]
    _ = _ := by field_simp [an,bn]

theorem radical_dvd_weighted {m d₁ d₂ c : ℕ} (mn : m≠0) (d₁n : d₁≠0)
    (d₂n : d₂≠0) (cn : c≠0) : radical (m*d₁*d₂^2*c^3) ∣ m*d₁*d₂*c := by
  have f : (m*d₁*d₂^2*c^3).primeFactors = (m*d₁*d₂*c).primeFactors := by
    simp only [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero mn d₁n) (pow_ne_zero 2 d₂n))
        (pow_ne_zero 3 cn),
      Nat.primeFactors_mul (mul_ne_zero mn d₁n) (pow_ne_zero 2 d₂n),
      Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero mn d₁n) d₂n) cn,
      Nat.primeFactors_mul (mul_ne_zero mn d₁n) d₂n,
      Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0),
      Nat.primeFactors_pow _ (by decide : (3 : ℕ) ≠ 0)]
  change (∏ p ∈ (m*d₁*d₂^2*c^3).primeFactors, p) ∣ _
  rw [f]
  exact radical_dvd _

theorem class_menu_cap {H F d c L : ℚ} (cp : 0<c) (Hn : 0≤H)
    (dom : H^4≤L*c) (f : F=d*c^3) (top : F≤H^12) : d≤L^3 := by
  have m := pow_le_pow_left₀ (pow_nonneg Hn 4) dom 3
  have mt : H^12≤L^3*c^3 := calc
    H^12 = (H^4)^3 := by ring
    _ ≤ (L*c)^3 := m
    _ = L^3*c^3 := by ring
  apply (mul_le_mul_iff_left₀ (pow_pos cp 3)).mp
  rw [←f]
  exact top.trans mt

theorem radical_budget {H R d₁ d₂ c : ℚ} (Hn : 0≤H) (rn : 0≤R)
    (d₁n : 0≤d₁) (d₂n : 0≤d₂) (r : R≤2*H^8*d₁*d₂*c)
    (f : d₁*d₂^2*c^3≤H^12) : R^3≤8*H^36*(d₁^2*d₂) := by
  calc
    R^3 ≤ (2*H^8*d₁*d₂*c)^3 := pow_le_pow_left₀ rn r _
    _ = (8*H^24*(d₁^2*d₂))*(d₁*d₂^2*c^3) := by ring
    _ ≤ (8*H^24*(d₁^2*d₂))*H^12 := mul_le_mul_of_nonneg_left f
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Hn _)) (mul_nonneg (pow_nonneg d₁n _) d₂n))
    _ = 8*H^36*(d₁^2*d₂) := by ring

/-- The first hypothesis is the effective abc estimate at exponent 18/17,
raised to the seventeenth power. -/
theorem abc_bound {H R A E : ℚ} (hp : 0<H) (rn : 0≤R) (an : 0≤A)
    (abc : H^306≤A*R^18) (rad : R^3≤8*H^36*E) : H^90≤2^18*A*E^6 := by
  apply (mul_le_mul_iff_left₀ (pow_pos hp 216)).mp
  calc
    H^90*H^216 = H^306 := by ring
    _ ≤ A*R^18 := abc
    _ ≤ A*(8*H^36*E)^6 := by
      rw [show R^18=(R^3)^6 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg rn 3) rad 6) an
    _ = (2^18*A*E^6)*H^216 := by ring

/-- A bound for the grid height using one chosen cyclotomic reading. -/
theorem all_scale_cutoff {H Z A E L : ℚ} (hp : 0<H) (zn : 0≤Z) (an : 0≤A) (en : 0≤E)
    (height : H^90≤2^18*A*E^6) (budget : E*Z≤L*H^15) :
    Z^6≤2^18*A*L^6 := by
  apply (mul_le_mul_iff_right₀ (pow_pos hp 90)).mp
  calc
    H^90*Z^6 ≤ (2^18*A*E^6)*Z^6 := mul_le_mul_of_nonneg_right height (pow_nonneg zn _)
    _ = (2^18*A)*(E*Z)^6 := by ring
    _ ≤ (2^18*A)*(L*H^15)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg en zn) budget 6) (by positivity)
    _ = H^90*(2^18*A*L^6) := by ring

theorem pair_cube_chart {u v q : ℚ} (h : (1-u^3)*(1-v^3)=q) :
    (v*(1-u^3))^3 = (1-u^3-q)*(1-u^3)^2 := by
  linear_combination -(1-u^3)^2*h

theorem local_pair {K : Type*} [Field K] {p q v : K}
    (hp : p≠0) (h₁ : 1-p^3≠0)
    (hc : v^3=1+q*p^3/(1-p^3)) :
    (1-(p⁻¹)^3)*(1-v^3)=q := by
  rw [hc]
  field_simp [hp,h₁]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The class 3 quartic for the 2-isogenous curve to y²=x³−1
has no primitive residue pair modulo 3. -/
theorem rank_zero_descent_residue :
    ∀ u v n : ZMod 9, n^2=3*u^4-6*u^2*v^2-v^4 →
      u.val % 3=0 ∧ v.val % 3=0 := by decide +kernel

#print axioms fermat_factor
#print axioms norm_factor
#print axioms local_coprime
#print axioms avoids_three
#print axioms descent_coefficients
#print axioms phi_bounds
#print axioms cofactor_exponents
#print axioms twist_chart
#print axioms radical_dvd_weighted
#print axioms class_menu_cap
#print axioms radical_budget
#print axioms abc_bound
#print axioms all_scale_cutoff
#print axioms pair_cube_chart
#print axioms local_pair
#print axioms rank_zero_descent_residue

end OMA.SemiMagicCubes.WholeSquareCyclotomicEffectivity
