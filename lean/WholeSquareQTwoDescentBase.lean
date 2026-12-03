import RectangleQuotientRankFactorization
import WholeSquareShapeQuotients

/-! The cubic and polynomial maps for the 3-isogeny descent at `q = 2`. -/
namespace OMA.SemiMagicCubes.WholeSquareQTwoDescent

open RectangleQuotientRankDual

def Hesse {R : Type*} [CommRing R] (t v w : R) : Prop :=
  t ^ 3 - v ^ 3 - 3 * t * v * w = -7 * w ^ 3

def Tate (x a b : ℚ) : Prop := a * b = x ^ 3 ∧ a - b = 3 * x - 7

def norm {R : Type*} [CommRing R] (f g : R) : R := f ^ 2 - f * g + g ^ 2
def cube₀ {R : Type*} [CommRing R] (f g : R) : R := f ^ 3 + g ^ 3 - 3 * f * g ^ 2
def cube₁ {R : Type*} [CommRing R] (f g : R) : R := 3 * f ^ 2 * g - 3 * f * g ^ 2

def phi {R : Type*} [CommRing R] (f g m : R) : R × R × R :=
  (cube₁ f g - cube₀ f g - norm f g * m, cube₀ f g + norm f g * m, norm f g * m)

def trip {R : Type*} [CommRing R] (t v w : R) : R × R × R :=
  phi (t ^ 3 + v ^ 3) (t ^ 3 - 7 * w ^ 3) (3 * t * v * w)

def smul3 {R : Type*} [CommRing R] (k : R) (p : R × R × R) : R × R × R :=
  (k * p.1, k * p.2.1, k * p.2.2)

def neg3 {R : Type*} [CommRing R] (p : R × R × R) : R × R × R := (-p.2.1, -p.1, p.2.2)

theorem phi_scale {R : Type*} [CommRing R] (k f g m : R) :
    phi (k * f) (k * g) (k * m) = smul3 (k ^ 3) (phi f g m) := by
  simp only [phi, smul3, cube₀, cube₁, norm, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem phi_swap {R : Type*} [CommRing R] (f g m : R) : phi g f m = neg3 (phi f g m) := by
  simp only [phi, neg3, cube₀, cube₁, norm, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem phi_neg {R : Type*} [CommRing R] (f g m : R) :
    phi (-f) (g - f) m = neg3 (phi f g m) := by
  simp only [phi, neg3, cube₀, cube₁, norm, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem trip_scale {R : Type*} [CommRing R] (k t v w : R) :
    trip (k * t) (k * v) (k * w) = smul3 (k ^ 9) (trip t v w) := by
  unfold trip
  have h₁ : (k*t)^3 + (k*v)^3 = k^3*(t^3+v^3) := by ring
  have h₂ : (k*t)^3 - 7*(k*w)^3 = k^3*(t^3-7*w^3) := by ring
  have h₃ : 3*(k*t)*(k*v)*(k*w) = k^3*(3*t*v*w) := by ring
  rw [h₁, h₂, h₃, phi_scale, ← pow_mul]

theorem norm_identity {R : Type*} [CommRing R] (t v w : R) :
    (t-v-w) * norm (v-w) (t+v) = t^3-v^3-3*t*v*w-w^3 := by
  unfold norm
  ring

theorem local_three {t v w : ℤ} (h : Hesse t v w) : 3 ∣ w ∧ 3 ∣ t-v := by
  have key : ∀ t v w : ZMod 9, Hesse t v w → 3*w=0 ∧ 3*(t-v)=0 := by
    unfold Hesse
    decide +kernel
  unfold Hesse at h
  have hc := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at hc
  obtain ⟨hw, htv⟩ := key _ _ _ hc
  have hw' : ((3*w : ℤ) : ZMod 9) = 0 := by push_cast; exact hw
  have htv' : ((3*(t-v) : ℤ) : ZMod 9) = 0 := by push_cast; exact htv
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hw' htv'
  push_cast at hw' htv'
  constructor <;> omega

theorem units_three {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) :
    ¬ (3 : ℤ) ∣ t ∧ ¬ (3 : ℤ) ∣ v := by
  obtain ⟨hw, htv⟩ := local_three h
  have hv : ¬ (3 : ℤ) ∣ v := fun hv => hp 3 Nat.prime_three (by
    push_cast
    exact ⟨by simpa using dvd_add htv hv, hv, hw⟩)
  exact ⟨fun ht => hv (by simpa using dvd_sub ht htv), hv⟩

/-- In addition to `3 | w`, the rational Fourier factor `t-v-w` is divisible by 9. -/
theorem nine_dvd {t v w : ℤ} (hp : Primitive t v w) (h : Hesse t v w) : (9 : ℤ) ∣ t-v-w := by
  have hv := (units_three hp h).2
  obtain ⟨n, hn⟩ := (local_three h).1
  obtain ⟨m, hm⟩ := (local_three h).2
  have ht : t = v + 3*m := by linarith
  unfold Hesse at h
  rw [ht, hn] at h
  have hdiv : (3 : ℤ) ∣ v ^ 2 * (m-n) := by
    refine ⟨-(v*m^2 + m^3 - v*m*n + 7*n^3), ?_⟩
    have e : 9*(v^2*(m-n)) = 9*(3*(-(v*m^2 + m^3 - v*m*n + 7*n^3))) := by
      linear_combination h
    exact mul_left_cancel₀ (by norm_num) e
  have hmn := (Int.prime_three.dvd_or_dvd hdiv).resolve_left
    (fun hh => hv (Int.prime_three.dvd_of_dvd_pow hh))
  obtain ⟨k, hk⟩ := hmn
  exact ⟨k, by linarith⟩

theorem tate_of_minus {X Y : ℚ} (h : WholeSquareShapeQuotients.Minus 7 X Y) :
    Tate (X/4) ((Y+3*X-28)/8) ((Y-3*X+28)/8) := by
  unfold WholeSquareShapeQuotients.Minus at h
  constructor
  · linear_combination (1/64 : ℚ)*h
  · ring

theorem excludes_shape_of_tate
    (ht : ∀ x a b : ℚ, Tate x a b → x = 0)
    {k v w h : ℚ} (hc : WholeSquareProductShape.Conditions k v w h)
    (hd : WholeSquareShapeQuotients.parameter k v w = 7) : False := by
  obtain ⟨u, y, _, hu, hm, _⟩ := WholeSquareShapeQuotients.required_by_shape hc
  rw [hd] at hm
  have hx := ht _ _ _ (tate_of_minus hm)
  have hn : (-4*(7:ℚ)/(u-2))/4 ≠ 0 := by
    exact div_ne_zero (div_ne_zero (by norm_num) (sub_ne_zero.mpr hu.ne')) (by norm_num)
  exact hn hx

#print axioms excludes_shape_of_tate
#print axioms nine_dvd

end OMA.SemiMagicCubes.WholeSquareQTwoDescent
