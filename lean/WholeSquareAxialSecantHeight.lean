import Mathlib

/-! Explicit constants on the rational gap cubic y³-x³=D, in the ratio x/y. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantHeight

def form {K : Type*} [CommRing K] (a b : K) : K := a * (a^3-2*b^3)

/-- Substitution of the tangent at ratio r. The repeated root is r; inversion
of the ratio of the third point gives the ratio of twice the point. -/
theorem tangent_factor (r u : ℚ) :
    (1-r^3)^2*(1-u^3)-(1-r^2*u)^3 =
    (u-r)^2*((2*r^3-1)*u + r*(r^3-2)) := by ring

/-- A common divisor of the two duplication forms on a primitive integer
pair divides three. This includes the affine ratios 0 and infinity. -/
theorem common_dvd_three {a b k : ℤ} (hab : IsCoprime a b)
    (hv : k ∣ form a b) (hu : k ∣ form b a) : k ∣ 3 := by
  obtain ⟨s,t,hst⟩ : IsCoprime (a^7) (b^7) := hab.pow_left.pow_right
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := hu
  refine ⟨s*((3*a^3-2*b^3)*v-4*a*b^2*u) + t*((3*b^3-2*a^3)*u-4*b*a^2*v), ?_⟩
  unfold form at hv hu
  linear_combination -3*hst + (s*(3*a^3-2*b^3)-4*t*b*a^2)*hv +
    (t*(3*b^3-2*a^3)-4*s*a*b^2)*hu

private theorem unit_chart {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ 2*max |1-2*t^3| |t*(t^3-2)| ∧ max |1-2*t^3| |t*(t^3-2)| ≤ 3 := by
  have hc : |t^3| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg t) ht 3
  have tc := (abs_le.mp hc).2
  have tc' := (abs_le.mp hc).1
  constructor
  · by_cases h : |t| ≤ 1/2
    · have h3 := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).monotone ((abs_le.mp h).2)
      calc
        1 ≤ 2*|1-2*t^3| := by nlinarith [le_abs_self (1-2*t^3)]
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have m : 1 ≤ |t^3-2| := by linarith [neg_le_abs (t^3-2)]
      have q := mul_le_mul_of_nonneg_left m (abs_nonneg t)
      rw [← abs_mul, mul_one] at q
      linarith [le_max_right |1-2*t^3| |t*(t^3-2)|]
  · apply max_le
    · apply abs_le.mpr; constructor <;> linarith
    · rw [abs_mul]
      have m : |t^3-2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul ht m (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Both archimedean bounds are uniform over all real signs. -/
theorem arch_bounds (a b : ℝ) :
    (max |a| |b|)^4 ≤ 2*max |form a b| |form b a| ∧
      max |form a b| |form b a| ≤ 3*(max |a| |b|)^4 := by
  have half (a b : ℝ) (h : |b| ≤ |a|) :
      |a|^4 ≤ 2*max |form a b| |form b a| ∧ max |form a b| |form b a| ≤ 3*|a|^4 := by
    by_cases hn : a=0
    · have hb : b=0 := abs_eq_zero.mp (le_antisymm (by simpa [hn] using h) (abs_nonneg _))
      simp [hn,hb,form]
    let t := b/a
    have ht : |t| ≤ 1 := by
      dsimp [t]; rw [abs_div,div_le_one (abs_pos.mpr hn)]; exact h
    obtain ⟨lo,hi⟩ := unit_chart ht
    have e : form a b = a^4*(1-2*t^3) := by dsimp [form,t]; field_simp
    have f : form b a = a^4*(t*(t^3-2)) := by dsimp [form,t]; field_simp
    rw [e, f, abs_mul, abs_mul, abs_pow, ← mul_max_of_nonneg _ _ (by positivity)]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ |a|^4 by positivity)]
    · nlinarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ |a|^4 by positivity)]
  rcases le_total |b| |a| with h | h
  · simpa only [max_eq_left h] using half a b h
  · rw [max_eq_right h,max_comm |form a b|]
    exact half b a h

def height (a b : ℤ) : ℝ := max |(a:ℝ)| |(b:ℝ)|

/-- Take the positive gcd as k and the reduced form coordinates as u,v. -/
theorem duplication_height {a b k u v : ℤ} (hab : IsCoprime a b) (kp : 0 < k)
    (hn : form b a = k*u) (hd : form a b = k*v) :
    height a b ^ 4 ≤ 6*height u v ∧ height u v ≤ 3*height a b ^ 4 := by
  have kd := common_dvd_three hab ⟨_,hd⟩ ⟨_,hn⟩
  have k3 : k ≤ 3 := Int.le_of_dvd (by decide : (0:ℤ)<3) kd
  have kg : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have kl : (k:ℝ) ≤ 3 := by exact_mod_cast k3
  have hn' : form (b:ℝ) (a:ℝ) = (k:ℝ)*u := by unfold form; exact_mod_cast (show b*(b^3-2*a^3)=k*u from hn)
  have hd' : form (a:ℝ) (b:ℝ) = (k:ℝ)*v := by unfold form; exact_mod_cast (show a*(a^3-2*b^3)=k*v from hd)
  have e := arch_bounds (a:ℝ) (b:ℝ)
  rw [hn',hd',abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ k by linarith),
      ← mul_max_of_nonneg _ _ (by linarith : (0:ℝ) ≤ k), max_comm |(v:ℝ)|] at e
  have hpos : 0 ≤ height u v := le_trans (abs_nonneg _) (le_max_left _ _)
  change height a b ^ 4 ≤ 2*((k:ℝ)*height u v) ∧ (k:ℝ)*height u v ≤ 3*height a b ^ 4 at e
  constructor
  · nlinarith only [e.1, mul_le_mul_of_nonneg_right kl hpos]
  · nlinarith only [e.2, mul_le_mul_of_nonneg_right kg hpos]

/-- A finite form of the telescoping comparison with the normalized height. -/
theorem orbit_bounds (h : ℕ → ℝ) (A B : ℝ)
    (step : ∀ i, 4*h i-A ≤ h (i+1) ∧ h (i+1) ≤ 4*h i+B) (n : ℕ) :
    (4:ℝ)^n*(h 0-A/3)+A/3 ≤ h n ∧
    h n ≤ (4:ℝ)^n*(h 0+B/3)-B/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    constructor <;> linarith only [ih.1, ih.2, (step n).1, (step n).2]

open Filter Topology

theorem canonical_comparison (h : ℕ → ℝ) (A B H : ℝ)
    (step : ∀ i, 4*h i-A ≤ h (i+1) ∧ h (i+1) ≤ 4*h i+B)
    (limit : Tendsto (fun n : ℕ => h n / 4^n) atTop (𝓝 H)) :
    h 0-A/3 ≤ H ∧ H ≤ h 0+B/3 := by
  have z : Tendsto (fun n : ℕ => (1/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lower : Tendsto (fun n : ℕ => h 0-A/3+(A/3)*(1/4)^n) atTop (𝓝 (h 0-A/3)) := by
    simpa using (tendsto_const_nhds (x:=h 0-A/3)).add ((tendsto_const_nhds (x:=A/3)).mul z)
  have upper : Tendsto (fun n : ℕ => h 0+B/3-(B/3)*(1/4)^n) atTop (𝓝 (h 0+B/3)) := by
    simpa using (tendsto_const_nhds (x:=h 0+B/3)).sub ((tendsto_const_nhds (x:=B/3)).mul z)
  constructor
  · apply le_of_tendsto_of_tendsto' lower limit
    intro n
    rw [le_div_iff₀ (by positivity), div_pow, one_pow]
    field_simp
    linarith only [(orbit_bounds h A B step n).1]
  · apply le_of_tendsto_of_tendsto' limit upper
    intro n
    rw [div_le_iff₀ (by positivity), div_pow, one_pow]
    field_simp
    linarith only [(orbit_bounds h A B step n).2]

theorem narrow_band {logD logd logTwo logThree systole mark : ℝ}
    (small : 9*logD + 6*logThree + 10*(2*logTwo+logThree) ≤ 10*logd)
    (lower : (logd-(2*logTwo+logThree))/3 ≤ systole)
    (upper : mark ≤ logD/2+logThree/3) : mark ≤ (5/3)*systole := by linarith

theorem narrow_by_coordinates {logH logd logTwo logThree systole mark : ℝ}
    (small : 9*logH + 3*logThree + 5*(2*logTwo+logThree) ≤ 5*logd)
    (lower : (logd-(2*logTwo+logThree))/3 ≤ systole)
    (upper : mark ≤ logH+logThree/3) : mark ≤ (5/3)*systole := by linarith

theorem printed_example :
    (15:ℤ)^3-2^3=3367 ∧ (16:ℤ)^3-9^3=3367 ∧ (34:ℤ)^3-33^3=3367 ∧
    (34:ℤ)^3-13^3≠3367 ∧ ((34:ℤ)-16)*(15+9)=(33-9)*(2+16) := by decide +kernel

#print axioms tangent_factor
#print axioms common_dvd_three
#print axioms arch_bounds
#print axioms duplication_height
#print axioms orbit_bounds
#print axioms canonical_comparison
#print axioms narrow_band
#print axioms narrow_by_coordinates
#print axioms printed_example

end OMA.SemiMagicCubes.WholeSquareAxialSecantHeight
