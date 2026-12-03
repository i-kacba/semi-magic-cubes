import WholeSquareAxialSecantLattice
import ResearchClaims

/-! A genuinely transverse pair of reflected secants on one strictly
ordered additive real grid. The upper-left rectangle determines the two
third intersections by the cubic root sum. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantTransverse

open WholeSquareAxialSecantLattice ResearchClaims

private theorem cubic_factor {F : Type*} [Field F] {A B C D s t w : F} (z : F)
    (hne : s ≠ t) (hs : A*s^3+B*s^2+C*s+D=0)
    (ht : A*t^3+B*t^2+C*t+D=0) (sum : A*(s+t+w)+B=0) :
    A*z^3+B*z^2+C*z+D=A*(z-s)*(z-t)*(z-w) := by
  have divided : A*(s^2+s*t+t^2)+B*(s+t)+C=0 := by
    apply (mul_eq_zero.mp (show
      (s-t)*(A*(s^2+s*t+t^2)+B*(s+t)+C)=0 by linear_combination hs-ht)).resolve_left
    exact sub_ne_zero.mpr hne
  linear_combination hs+(z-s)*divided+(z-s)*(z-t)*sum

/-- This factorization also works over the rationals. The reflection and the
known positive mark are the first two roots of the line pullback. -/
theorem reflected_cubic_factor {F : Type*} [Field F] {x y u v : F}
    (rectangle : x^3+v^3=y^3+u^3) (denom : u+y ≠ 0)
    (nonparallel : ((v+x)/(u+y))^3 ≠ 1) (s : F) :
    let t := (v+x)/(u+y)
    let b := t*y-x
    let w := y-u+3*t^2*b/(1-t^3)
    (t*s+b)^3-s^3-(y^3-x^3) = (t^3-1)*(s+y)*(s-u)*(s-w) := by
  dsimp only
  set t := (v+x)/(u+y) with ht
  set b := t*y-x with hb
  set w := y-u+3*t^2*b/(1-t^3) with hw
  change t^3 ≠ 1 at nonparallel
  have hline : t*(u+y)=v+x := by rw [ht,div_mul_cancel₀ _ denom]
  have at_u : t*u+b=v := by rw [hb]; linear_combination hline
  have at_neg : t*(-y)+b= -x := by rw [hb]; ring
  have hn : -y ≠ u := by intro e; exact denom (by linear_combination -e)
  have he : 1-t^3 ≠ 0 := sub_ne_zero.mpr nonparallel.symm
  have hsum : (t^3-1)*(-y+u+w)+3*t^2*b=0 := by
    rw [hw]
    field_simp [he]
    ring
  have hs : (t^3-1)*(-y)^3+(3*t^2*b)*(-y)^2+(3*t*b^2)*(-y)+(b^3-(y^3-x^3))=0 := by
    calc
      _ = (t*(-y)+b)^3-(-y)^3-(y^3-x^3) := by ring
      _ = 0 := by rw [at_neg]; ring
  have hu : (t^3-1)*u^3+(3*t^2*b)*u^2+(3*t*b^2)*u+(b^3-(y^3-x^3))=0 := by
    calc
      _ = (t*u+b)^3-u^3-(y^3-x^3) := by ring
      _ = 0 := by rw [at_u]; linear_combination rectangle
  calc
    _ = (t^3-1)*s^3+(3*t^2*b)*s^2+(3*t*b^2)*s+(b^3-(y^3-x^3)) := by ring
    _ = _ := by
      have hh := cubic_factor s hn hs hu hsum
      linear_combination hh

private noncomputable def root (a : ℝ) : ℝ := a ^ ((3 : ℝ)⁻¹)

private theorem root_cube {a : ℝ} (ha : 0 ≤ a) : root a ^ 3 = a := by
  simpa only [root, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 3) ha (by decide)

private theorem cube_strict : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

def horizontal (g : Grid ℝ) : ℝ :=
  secantPolynomial (g 0 0,g 0 1) (g 1 0,g 1 1) (g 2 0,g 2 1)

def vertical (g : Grid ℝ) : ℝ := horizontal (fun i j => g j i)

def residual (D t b s : ℝ) : ℝ := (t*s+b)^3-s^3-D

/-- A positive later intersection of the reflected chord is simple. -/
theorem chord_residual_deriv_neg {D t b u v w a : ℝ} (hD : 0 < D)
    (hp : positive D (u,v)) (hq : positive D (w,a))
    (huw : u < w) (h₁ : t*u+b=v) (h₂ : t*w+b=a) :
    deriv (residual D t b) w < 0 := by
  have ha : 0 < a := by
    have e : a^3-w^3=D := hq.2
    exact cube_strict.lt_iff_lt.mp (by norm_num; linarith only [e,hD,cube_strict hq.1])
  have hs : slope (u,v) (w,a)=t := by
    change (a-v)/(w-u)=t
    rw [div_eq_iff (sub_ne_zero.mpr huw.ne')]
    linear_combination h₁-h₂
  have bound := (slope_between_tangents hD hp hq huw).2
  rw [hs] at bound
  change t < (w/a)^2 at bound
  rw [div_pow] at bound
  have lt := (lt_div_iff₀ (sq_pos_of_pos ha)).mp bound
  have left : HasDerivAt (fun s : ℝ => t*s+b) t w := by
    simpa using ((hasDerivAt_id w).const_mul t).add_const b
  have hx : HasDerivAt (residual D t b)
      (3*(t*w+b)^2*t-3*w^2) w := by
    change HasDerivAt (fun s : ℝ => (t*s+b)^3-s^3-D) _ w
    simpa using ((left.pow 3).sub ((hasDerivAt_id w).pow 3)).sub_const D
  rw [hx.deriv,h₂]
  nlinarith only [lt]

/-- Both adjacent first-pair secants vanish on a single positive, distinct
real grid. The two diagonal entries of the residual Jacobian in the
independent outer-root variables are strictly negative. -/
theorem distinct_real_two_secants :
    ∃ (g : Grid ℝ) (t : ℝ), SortedRootGrid g ∧ horizontal g=0 ∧ vertical g=0 ∧
      deriv (residual 7 t (2*t-1)) (g 2 0) < 0 ∧
      deriv (residual (19/8) t ((3/2)*t-1)) (g 0 2) < 0 := by
  let v := root (83/8)
  have vc : v^3=83/8 := root_cube (by norm_num)
  have vlo : 43/20 < v := cube_strict.lt_iff_lt.mp (by rw [vc]; norm_num)
  have vhi : v < 23/10 := cube_strict.lt_iff_lt.mp (by rw [vc]; norm_num)
  let t := (v+1)/(7/2)
  have tlo : 9/10 < t := by dsimp [t]; linarith only [vlo]
  have thi : t < 1 := by dsimp [t]; linarith only [vhi]
  have tp : 0 < t := by linarith only [tlo]
  have t3 : t^3 < 1 := by simpa using cube_strict thi
  have kden : 0 < 1-t^3 := sub_pos.mpr t3
  let k := 3*t^2/(1-t^3)
  have klo : 8 < k := by
    dsimp [k]
    apply (lt_div_iff₀ kden).mpr
    have a1 := cube_strict tlo
    have a2 := mul_pos (sub_pos.mpr tlo) (show 0 < t+9/10 by positivity)
    norm_num at a1
    nlinarith only [a1,a2]
  let w := 1/2+k*(2*t-1)
  let z := -1/2+k*((3/2)*t-1)
  have zlo : 23/10 < z := by
    have lo : (7/20 : ℝ) < (3/2)*t-1 := by linarith only [tlo]
    have prod := mul_lt_mul klo lo.le (by norm_num : (0 : ℝ) < 7/20)
      (by linarith only [klo] : 0 ≤ k)
    change 23/10 < -1/2+k*((3/2)*t-1)
    nlinarith only [prod]
  have wz : z+1 < w := by
    have prod := mul_pos (show 0 < k by linarith only [klo]) tp
    dsimp [w,z]
    nlinarith only [prod]
  let a := t*w+2*t-1
  let b := t*z+(3/2)*t-1
  have eqh : (1:ℝ)^3+v^3=2^3+(3/2)^3 := by rw [vc]; norm_num
  have eqv : (1:ℝ)^3+v^3=(3/2)^3+2^3 := by rw [vc]; norm_num
  have wc : a^3=w^3+7 := by
    have h := reflected_cubic_factor eqh (by norm_num) (by
      change ((v+1)/((3/2 : ℝ)+2))^3 ≠ 1
      norm_num
      exact t3.ne) w
    dsimp only at h
    have et : (v+1)/((3/2 : ℝ)+2)=t := by norm_num [t]
    rw [et] at h
    have ew : (2:ℝ)-3/2+3*t^2*(t*2-1)/(1-t^3)=w := by
      change _ = 1/2 + (3*t^2/(1-t^3))*(2*t-1)
      ring
    rw [ew,sub_self] at h
    change (t*w+(t*2-1))^3-w^3-(2^3-1^3)=_ at h
    dsimp [a]
    linear_combination h
  have zc : b^3=z^3+19/8 := by
    have h := reflected_cubic_factor eqv (by norm_num) (by
      change ((v+1)/((2 : ℝ)+3/2))^3 ≠ 1
      norm_num
      exact t3.ne) z
    dsimp only at h
    have et : (v+1)/((2 : ℝ)+3/2)=t := by norm_num [t]
    rw [et] at h
    have ez : (3/2:ℝ)-2+3*t^2*(t*(3/2)-1)/(1-t^3)=z := by
      change _ = -1/2 + (3*t^2/(1-t^3))*((3/2)*t-1)
      ring
    rw [ez,sub_self] at h
    change (t*z+(t*(3/2)-1))^3-z^3-((3/2)^3-1^3)=_ at h
    dsimp [b]
    linear_combination h
  let n := root (w^3+z^3-1)
  have z2 : 2 < z := by linarith only [zlo]
  have w2 : 2 < w := by linarith only [wz,zlo]
  have z3 : 8 < z^3 := by simpa only [show (2 : ℝ)^3=8 by norm_num] using cube_strict z2
  have w3 : 8 < w^3 := by simpa only [show (2 : ℝ)^3=8 by norm_num] using cube_strict w2
  have nc : n^3=w^3+z^3-1 := root_cube (by linarith only [z3,w3])
  have farther : b < w := cube_strict.lt_iff_lt.mp (by
    have wx := cube_strict wz
    rw [zc]
    nlinarith only [wx,zlo,sq_nonneg z])
  have first : (2:ℝ) < v := by linarith only [vlo]
  have second : v < z := by linarith only [vhi,zlo]
  have third : z < b := cube_strict.lt_iff_lt.mp (by rw [zc]; linarith)
  have fourth : w < a := cube_strict.lt_iff_lt.mp (by rw [wc]; linarith)
  have fifth : a < n := cube_strict.lt_iff_lt.mp (by rw [wc,nc]; linarith only [z3])
  let values : Fin 9 → ℝ := ![1,3/2,2,v,z,b,w,a,n]
  let positions : Grid (Fin 9) := ![![0,2,4],![1,3,5],![6,7,8]]
  let g : Grid ℝ := fun i j => values (positions i j)
  have values_mono : StrictMono values := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    exacts [by change (1:ℝ) < 3/2; norm_num, by change (3/2:ℝ) < 2; norm_num,
      first, second, third, farther, fourth, fifth])
  have positions_inj : positions.Injective2 := by unfold Function.Injective2; decide
  have positions_row : ∀ i, StrictMono (positions i) := by decide
  have positions_col : ∀ j, StrictMono (fun i => positions i j) := by decide
  have pos : ∀ i j, 0 < g i j := by
    intro i j
    have low := values_mono.monotone (Fin.zero_le (positions i j))
    exact (show 0 < values 0 by norm_num [values]).trans_le low
  have additive : ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g,values,positions] <;> linarith only [vc,wc,zc,nc]
  have sorted : SortedRootGrid g :=
    ⟨fun _ _ _ _ e => positions_inj (values_mono.injective e),pos,
      fun i => values_mono.comp (positions_row i),fun j => values_mono.comp (positions_col j),additive⟩
  have tu : t*(3/2+2)=v+1 := by dsimp [t]; ring
  have th : t*(3/2)+(2*t-1)=v := by linear_combination tu
  have tv : t*2+((3/2)*t-1)=v := by linear_combination tu
  have ta : t*w+(2*t-1)=a := by dsimp [a]; ring
  have tb : t*z+((3/2)*t-1)=b := by dsimp [b]; ring
  refine ⟨g,t,sorted,?_,?_,?_,?_⟩
  · change (w-3/2)*(v+1)-(a-v)*(3/2+2)=0
    linear_combination -(w-3/2)*tu+(3/2+2)*(ta-th)
  · change (z-2)*(v+1)-(b-v)*(2+3/2)=0
    linear_combination -(z-2)*tu+(2+3/2)*(tb-tv)
  · change deriv (residual 7 t (2*t-1)) w < 0
    exact chord_residual_deriv_neg (by norm_num)
      ⟨by norm_num, by change v^3-(3/2)^3=7; linarith only [vc]⟩
      ⟨by linarith only [w2],by change a^3-w^3=7; linarith only [wc]⟩
      (by linarith only [w2]) th ta
  · change deriv (residual (19/8) t ((3/2)*t-1)) z < 0
    exact chord_residual_deriv_neg (by norm_num)
      ⟨by norm_num,by change v^3-2^3=19/8; linarith only [vc]⟩
      ⟨by linarith only [z2],by change b^3-z^3=19/8; linarith only [zc]⟩ z2 tv tb

#print axioms reflected_cubic_factor
#print axioms chord_residual_deriv_neg
#print axioms distinct_real_two_secants

end OMA.SemiMagicCubes.WholeSquareAxialSecantTransverse
