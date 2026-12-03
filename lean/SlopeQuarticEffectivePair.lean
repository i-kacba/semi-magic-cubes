import SlopeQuarticEffective

/-! Integer denominator bounds from the sum or difference of the two scaled ordinates. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffective

def form {R : Type*} [CommRing R] (b c K L : R) := -3*K^2+b*K*L+c*L^2

theorem two_square_relation {R : Type*} [CommRing R] (u v P Q : R)
    (uq : u^2=P) (vq : v^2=Q) :
    (u+v)^4-2*(u+v)^2*(P+Q)+(P-Q)^2=0 := by rw [←uq,←vq]; ring

/-- K/L in lowest terms, u+v=t a and L=t b with a/b reduced.
Use -v for the other orientation. -/
theorem complementary_divisor {K t a b u v B C E F : ℤ} (tn : t≠0)
    (cop : IsCoprime t K) (uq : u^2=form B C K (b*t)) (vq : v^2=form E F K (b*t))
    (sum : u+v=t*a) : t ∣ 12*a^2+(B-E)^2*b^2 := by
  apply cop.pow_right.dvd_of_dvd_mul_right (z:=K^2)
  have eq := two_square_relation u v _ _ uq vq
  rw [sum] at eq
  unfold form at eq
  refine ⟨-b*(-2*(B+E)*a^2+2*(B-E)*(C-F)*b^2)*K -
    (a^4-2*(C+F)*a^2*b^2+(C-F)^2*b^4)*t,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 tn)
  linear_combination eq

theorem arch_band {x u B C : ℝ} (eq : u^2=poly B C x) (neg : C≤0) (pos : 0≤B) :
    |Real.sqrt 12*u|≤B := by
  have sq : (Real.sqrt 12*u)^2=12*u^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have z : (Real.sqrt 12*u)^2≤B^2 := by unfold poly at eq; nlinarith only [sq,eq,neg,sq_nonneg (6*x-B)]
  exact (sq_le_sq₀ (abs_nonneg _) pos).mp (by rwa [sq_abs])

theorem arch_sum {x u v B C E F : ℝ} (uq : u^2=poly B C x) (vq : v^2=poly E F x)
    (cn : C≤0) (fn : F≤0) (bp : 0≤B) (ep : 0≤E) :
    12*(u+v)^2+(B-E)^2 ≤ 2*(B^2+E^2) := by
  have s : |Real.sqrt 12*(u+v)| ≤ B+E := by
    rw [mul_add]
    exact (abs_add_le ..).trans (add_le_add (arch_band uq cn bp) (arch_band vq fn ep))
  have se := (sq_le_sq₀ (abs_nonneg _) (add_nonneg bp ep)).mpr s
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num)] at se
  linarith only [se,show (B+E)^2+(B-E)^2=2*(B^2+E^2) by ring]

theorem cubic_cap {t b a B E : ℤ} (bp : 0<b) (ne : B≠E)
    (divs : t ∣ 12*a^2+(B-E)^2*b^2)
    (arch : 12*a^2+(B-E)^2*b^2≤2*(B^2+E^2)*b^2) :
    b*t≤2*(B^2+E^2)*b^3 := by
  have nz := sub_ne_zero.mpr ne
  have hh : 0<12*a^2+(B-E)^2*b^2 := by positivity
  have h := (Int.le_of_dvd hh divs).trans arch
  calc b*t≤b*(2*(B^2+E^2)*b^2) := mul_le_mul_of_nonneg_left h bp.le
       _ = 2*(B^2+E^2)*b^3 := by ring

/-- The order-independent coarse slope-height constants. -/
theorem slope_cap {Z X B M V W b : ℝ} (Bp : 0<B) (Mp : 0<M) (bp : 0≤b)
    (vm : 0≤V) (wm : 0≤W) (mc : M≤B^6)
    (vs : V≤12*M*B^3) (ws : W≤12*M*B^3)
    (zx : Z≤M*X) (xb : X≤2*(V^2+W^2)*b^3) :
    Z≤576*B^24*b^3 := by
  have sp := pow_nonneg bp 3
  have u := add_le_add (pow_le_pow_left₀ vm vs 2) (pow_le_pow_left₀ wm ws 2)
  calc Z ≤ M*(2*(V^2+W^2)*b^3) := zx.trans (mul_le_mul_of_nonneg_left xb Mp.le)
       _ ≤ M*(2*((12*M*B^3)^2+(12*M*B^3)^2)*b^3) := by gcongr
       _ = 576*M^3*B^6*b^3 := by ring
       _ ≤ 576*(B^6)^3*B^6*b^3 := by gcongr
       _ = 576*B^24*b^3 := by ring

#print axioms two_square_relation
#print axioms complementary_divisor
#print axioms arch_band
#print axioms arch_sum
#print axioms cubic_cap
#print axioms slope_cap
end OMA.SemiMagicCubes.SlopeQuarticEffective

