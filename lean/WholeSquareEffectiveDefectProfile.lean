import WholeSquareDefectRatioElimination
import WholeSquareFibreArithmetic
import WholeSquareFibreHeight

/-! Arithmetic tests on a fixed defect profile with a moving parameter. -/
namespace OMA.SemiMagicCubes.WholeSquareEffectiveDefectProfile

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareDefectRatioElimination (defect grid_chart)
open WholeSquareMixedCubicBand (ratio)

def Cube (x : ℚ) : Prop := ∃ y : ℚ, y^3=x

/-- On a fixed profile the missing corner is a constant cubic twist of
the product of the two outer axes. -/
theorem corner_iff {a b u v : ℚ} (un : u≠0) (vn : v≠0)
    (hu : u^3=1-a) (hv : v^3=1-b) :
    (∃ z : ℚ, z^3=u⁻¹^3+v⁻¹^3-1) ↔ Cube (1-a*b) := by
  have h : (u^3*v^3)*(u⁻¹^3+v⁻¹^3-1)=1-a*b := by
    rw [show a=1-u^3 by linarith only [hu],show b=1-v^3 by linarith only [hv]]
    field_simp [un,vn]
    ring
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨u*v*z,?_⟩
    rw [mul_pow,mul_pow,hz,h]
  · rintro ⟨q,hq⟩
    refine ⟨q/(u*v),?_⟩
    rw [div_pow,mul_pow,hq,←h,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ vn))]

/-- The pole coordinate enters the missing-corner decision only through
a product of complementary factors that is fixed on the profile. -/
theorem fixed_ninth {U V S t u v : ℚ} (tn : t≠0) (un : u≠0) (vn : v≠0)
    (hu : u^3=1-U*t) (hv : v^3=1-S*V/t) :
    (∃ z : ℚ, z^3=u⁻¹^3+v⁻¹^3-1) ↔ Cube (1-S*U*V) := by
  have h : U*t*(S*V/t)=S*U*V := by field_simp [tn]
  rw [←h]
  exact corner_iff un vn hu hv

/-- The ninth corner gives the rational normalization of the reciprocal
sextic, with squared difference as the second coordinate. -/
theorem reciprocal_sextic {a b u v q : ℚ} (qn : q≠0)
    (hu : u^3=1-a) (hv : v^3=1-b) (hq : q^3=1-a*b) :
    let w := u*v/q
    let z := (a-b)/q^3
    let k := (1+a*b)/q^3
    z^2=w^6-2*k*w^3+1 := by
  dsimp only
  have hw : (u*v/q)^3=((1-a)*(1-b))/q^3 := by rw [div_pow,mul_pow,hu,hv]
  rw [show (u*v/q)^6=((u*v/q)^3)^2 by ring,hw]
  field_simp [qn]
  linear_combination -(1-a*b+q^3)*hq

/-- Both degree-two elliptic projections of the reciprocal sextic. -/
theorem trace_quartics {w z k : ℚ} (wn : w≠0) (h : z^2=w^6-2*k*w^3+1) :
    let x := w+1/w
    (z*(w+1)/w^2)^2=(x+2)*(x^3-3*x-2*k) ∧
    (z*(w-1)/w^2)^2=(x-2)*(x^3-3*x-2*k) := by
  dsimp only
  constructor
  · rw [div_pow,mul_pow,h]
    field_simp [wn]
    ring
  · rw [div_pow,mul_pow,h]
    field_simp [wn]
    ring

/-- A rational trace recovers the cubic normalization by a rational
operation. The identity also applies before rationality is known. -/
theorem trace_recovers {K : Type*} [Field K] {w : K} (wn : w≠0) :
    let x := w+1/w
    w*(x^2-1)=w^3+x := by
  dsimp only
  field_simp [wn]
  ring

/-- The trace is rational if and only if the positive cubic normalization
is rational. This prevents a noncube ninth coefficient from giving a
spurious rational point on the trace pair. -/
theorem rational_trace_iff {r : ℚ} {w : ℝ} (wp : 0<w) (wl : w<1)
    (wc : w^3=(r:ℝ)) :
    (∃ x : ℚ, (x:ℝ)=w+1/w) ↔ ∃ z : ℚ, (z:ℝ)=w := by
  constructor
  · rintro ⟨x,hx⟩
    have H := sq_pos_of_ne_zero (sub_ne_zero.mpr wl.ne)
    have J : 2-w<1/w := (lt_div_iff₀ wp).mpr (by nlinarith only [H])
    have xp : (2:ℝ)<x := by rw [hx]; linarith only [J]
    have hn : (x:ℝ)^2-1≠0 := (by nlinarith [sq_nonneg ((x:ℝ)-2)] : 0<(x:ℝ)^2-1).ne'
    refine ⟨(r+x)/(x^2-1),?_⟩
    push_cast
    apply (div_eq_iff hn).mpr
    have id := trace_recovers wp.ne'
    change w*((w+1/w)^2-1)=w^3+(w+1/w) at id
    rw [←hx,wc] at id
    exact id.symm
  · rintro ⟨z,hz⟩
    exact ⟨z+1/z,by push_cast; rw [hz]⟩

/-- The extra rational coordinate on the eighth-root family detects
exactly the missing fixed quotient cube. -/
theorem ninth_trace_iff {P u v : ℚ} {q : ℝ}
    (qp : 0<q) (hq : q^3=(1-(P:ℝ)))
    (wp : 0<(u:ℝ)*v/q) (wl : (u:ℝ)*v/q<1) :
    let w := (u:ℝ)*v/q
    (∃ x : ℚ, (x:ℝ)=w+1/w) ↔ Cube (1-P) := by
  dsimp only
  let w := (u:ℝ)*v/q
  have hw : w^3=((((u*v)^3/(1-P) : ℚ)):ℝ) := by
    dsimp [w]
    rw [div_pow,hq]
    push_cast
    rfl
  change (∃ x : ℚ, (x:ℝ)=w+1/w) ↔ Cube (1-P)
  rw [rational_trace_iff wp wl hw]
  constructor
  · rintro ⟨z,hz⟩
    have zn : (z:ℝ)≠0 := hz ▸ wp.ne'
    have eq : ((u*v/z:ℚ):ℝ)=q := by
      push_cast
      apply (div_eq_iff zn).mpr
      rw [hz]
      field_simp [qp.ne']
    refine ⟨u*v/z,?_⟩
    have p := congrArg (fun r : ℝ => r^3) eq
    change ((u*v/z:ℚ):ℝ)^3=q^3 at p
    rw [hq] at p
    exact_mod_cast p
  · rintro ⟨z,hz⟩
    have qz : (z:ℝ)=q := by
      apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
      change (z:ℝ)^3=q^3
      rw [hq]
      exact_mod_cast hz
    refine ⟨u*v/z,?_⟩
    push_cast
    rw [qz]

/-- The eliminated pole coordinate has degree at most two over the
recovered trace data. -/
theorem parameter_polynomial {U B t u v q : ℚ} (tn : t≠0) (qn : q≠0)
    (hu : u^3=1-U*t) (hv : v^3=1-B/t) :
    U*t^2-(1+U*B-q^3*(u*v/q)^3)*t+B=0 := by
  rw [div_pow,mul_pow,hu,hv]
  field_simp [tn,qn]
  ring

/-- Transformation of either elliptic projection to a Weierstrass chart. -/
theorem trace_weierstrass {x y k s : ℚ} (hs : s=1 ∨ s= -1) (xn : x+2*s≠0)
    (h : y^2=(x+2*s)*(x^3-3*x-2*k)) :
    let d := 2*(k+s)
    let X := -d/(x+2*s)
    let Y := d*y/(x+2*s)^2
    Y^2=X^3+(3*s*X+d)^2 := by
  dsimp only
  let R := x+2*s
  let D := 2*(k+s)
  change (D*y/R^2)^2=(-D/R)^3+(3*s*(-D/R)+D)^2
  have H : y^2=R*(R^3-6*s*R^2+9*R-D) := by
    rcases hs with rfl|rfl <;> dsimp [R,D] <;> rw [h] <;> ring
  have rn : R≠0 := xn
  rw [div_pow,mul_pow,H]
  field_simp [rn]
  rcases hs with rfl|rfl <;> ring

/-- Vélu coordinates for the rational three-torsion are related to the
minus projection by the minus-three twist and a translation by twelve. -/
theorem trace_three_isogeny_coordinates {x y b : ℚ} (xn : x≠0)
    (h : y^2=x^3+(3*x+b)^2) :
    let X := x+12*b/x+4*b^2/x^2+12
    let Y := y*(1-12*b/x^2-8*b^2/x^3)
    Y^2=X^3-27*X^2-54*(b-4)*X-27*(b-4)^2 := by
  dsimp only
  rw [mul_pow,h]
  field_simp [xn]
  ring

/-- The order chamber puts the trace on the outer real branch. -/
theorem trace_positive {a b u v q : ℚ}
    (ap : 0<a) (bp : 0<b) (al : a<1) (bl : b<1)
    (up : 0<u) (vp : 0<v) (qp : 0<q)
    (hu : u^3=1-a) (hv : v^3=1-b) (hq : q^3=1-a*b) :
    let w := u*v/q
    0<w ∧ w<1 ∧ 2<w+1/w := by
  dsimp only
  have d : 0<a*(1-b)+b*(1-a) :=
    add_pos (mul_pos ap (sub_pos.mpr bl)) (mul_pos bp (sub_pos.mpr al))
  have wlt : u*v/q<1 := (div_lt_one qp).mpr
    ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by
      rw [mul_pow,hu,hv,hq]
      nlinarith only [d]))
  have wp := div_pos (mul_pos up vp) qp
  refine ⟨wp,wlt,?_⟩
  have H := sq_pos_of_ne_zero (sub_ne_zero.mpr wlt.ne)
  have J : 2-u*v/q<1/(u*v/q) := (lt_div_iff₀ wp).mpr (by nlinarith only [H])
  linarith only [J]

/-- A positive reduced quadratic root consumes endpoint coefficients,
independently of the middle coefficient. -/
theorem quadratic_root_divisors {A B C m n : ℤ} (cp : IsCoprime m n)
    (h : A*m^2+B*m*n+C*n^2=0) :
    m∣C ∧ n∣A := by
  have hc : m∣C*n^2 := ⟨-(A*m+B*n),by linear_combination h⟩
  have ha : n∣A*m^2 := ⟨-(B*m+C*n),by linear_combination h⟩
  exact ⟨cp.pow_right.dvd_of_dvd_mul_right hc,cp.symm.pow_right.dvd_of_dvd_mul_right ha⟩

/-- The two anchored ratios are obtained from adjacent ratios by linear
expressions in their common scale. -/
theorem adjacent_to_anchored {g : Grid ℤ} (hg : g∈candidates) :
    let S := defect g 2 2
    defect g 1 2/S=1+(defect g 0 2/S)*(1-S) ∧
    defect g 2 1/S=1+(defect g 2 0/S)*(1-S) := by
  dsimp only
  let S := defect g 2 2
  let U := defect g 1 2/S
  let V := defect g 2 1/S
  have sn : 1-S≠0 := by
    unfold S defect
    simpa only [sub_sub_cancel] using pow_ne_zero 3 ((WholeSquareMixedCubicBand.ratio_range hg 2 2).1.ne')
  have e₁ : defect g 0 2/S=(U-1)/(1-S) := grid_chart hg 0 2
  have e₂ : defect g 2 0/S=(V-1)/(1-S) := grid_chart hg 2 0
  change U=1+defect g 0 2/S*(1-S) ∧ V=1+defect g 2 0/S*(1-S)
  have h₁ : (defect g 0 2/S)*(1-S)=U-1 := (eq_div_iff sn).mp e₁
  have h₂ : (defect g 2 0/S)*(1-S)=V-1 := (eq_div_iff sn).mp e₂
  rw [h₁,h₂]
  constructor <;> ring

/-- Coefficient budget before reducing either anchored ratio. -/
theorem anchor_budget {L a b c d : ℤ} (hL : 0<L) (ha : 0<a) (hab : a<b)
    (hb : b≤L^3) (hc : 0<c) (hcl : c≤L) (hd : 0<d) (hdl : d≤L) :
    0<d*b ∧ d*b≤L^4 ∧ 0<d*b+c*(b-a) ∧ d*b+c*(b-a)≤2*L^4 := by
  have bp := ha.trans hab
  have H : d*b≤L*L^3 := mul_le_mul hdl hb bp.le hL.le
  have J : c*(b-a)≤L*L^3 := mul_le_mul hcl (by omega) (by omega) hL.le
  have P := mul_pos hd bp
  have Q := mul_pos hc (sub_pos.mpr hab)
  refine ⟨P,?_,add_pos P Q,?_⟩ <;> nlinarith only [H,J]

/-- A prime away from the determinant of two branch forms cannot hit
both at a primitive pole parameter. -/
theorem separated_at_good_prime {a b c d m n p : ℤ} (cp : IsCoprime m n)
    (good : ¬p∣a*d-b*c) (hit : p∣a*m+b*n) : ¬p∣c*m+d*n :=
  fun h => good (WholeSquareFibreArithmetic.gcd_linear_forms cp hit h)

theorem branch_determinant_cap {a b c d B : ℤ}
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) (hd : |d|≤B) :
    |a*d-b*c|≤2*B^2 := by
  calc
    _ ≤ |a*d|+|b*c| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (a*d) (-(b*c))
    _ ≤ B*B+B*B := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb))
    _ = _ := by ring

/-- A nonzero branch form in a reduced cube ratio has depth divisible
by three at a prime that misses the opposite form. -/
theorem cube_contact {a b c d p : ℕ} (a0 : a≠0) (b0 : b≠0)
    (c0 : c≠0) (d0 : d≠0) (good : ¬p∣b) (h : a*d^3=b*c^3) :
    a.factorization p % 3=0 := by
  have v := congrArg (fun z : ℕ => z.factorization p) h
  simp only [Nat.factorization_mul a0 (pow_ne_zero _ d0),
    Nat.factorization_mul b0 (pow_ne_zero _ c0),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd good,
    zero_add] at v
  omega

/-- Clearing the trace equation leaves only the extreme coefficients in
the bound on the reduced pole parameter. -/
theorem parameter_height_bound {K D G H A B m n L : ℤ}
    (cp : IsCoprime m n)
    (kp : 0<K) (dp : 0<D) (gp : 0<G) (hp : 0<H) (bp : 0<B) (lp : 0<L)
    (kf : K≤2*L^4) (df : D≤2*L^4) (gf : G≤2*L^7) (hf : H≤2*L^7)
    (h : K*H*B^3*m^2-((D*H+K*G)*B^3-(D*H-K*G)*A^3)*m*n+G*D*B^3*n^2=0) :
    max m n≤4*L^11*B^3 := by
  have h' : K*H*B^3*m^2+(-((D*H+K*G)*B^3-(D*H-K*G)*A^3))*m*n+G*D*B^3*n^2=0 := by
    linear_combination h
  obtain ⟨hm,hn⟩ := quadratic_root_divisors cp h' 
  have KB : K*H≤4*L^11 := by
    calc
      _ ≤ (2*L^4)*(2*L^7) := mul_le_mul kf hf hp.le (by positivity)
      _ = _ := by ring
  have GB : G*D≤4*L^11 := by
    calc
      _ ≤ (2*L^7)*(2*L^4) := mul_le_mul gf df dp.le (by positivity)
      _ = _ := by ring
  exact max_le (le_trans (Int.le_of_dvd (by positivity) hm)
    (mul_le_mul_of_nonneg_right GB (by positivity)))
    (le_trans (Int.le_of_dvd (by positivity) hn)
      (mul_le_mul_of_nonneg_right KB (by positivity)))

theorem trace_reduced_fraction {a b : ℤ} (cop : IsCoprime a b) :
    IsCoprime (a^2+b^2) (a*b) := by
  have ha : IsCoprime a (a^2+b^2) := by
    rw [show a^2+b^2=b^2+a*a by ring]
    exact cop.pow_right.add_mul_left_right a
  have hb : IsCoprime b (a^2+b^2) := by
    rw [show a^2+b^2=a^2+b*b by ring]
    exact cop.symm.pow_right.add_mul_left_right b
  exact ha.symm.mul_right hb.symm

open WholeSquareFibreHeight (Z R T height_bridge)

theorem trace_grid_cutoff {g : Grid ℤ} (hg : g∈candidates) {A W X : ℝ}
    (hr : (R g)^3≤A) (ht : T g≤A*W^3)
    (hx : W^2≤X) : (Z g)^3<2*A^8*X^6 := by
  have rn : 0≤R g := by
    unfold R
    exact (Height.mulHeight₁_nonneg _).trans ((le_max_left ..).trans (le_max_left ..))
  have tn : 0≤T g := Height.mulHeight₁_nonneg _
  have hR : (R g)^12≤A^4 := by
    rw [show (R g)^12=((R g)^3)^4 by ring]
    exact pow_le_pow_left₀ (pow_nonneg rn _) hr _
  have hT : (T g)^4≤A^4*W^12 := by
    rw [show A^4*W^12=(A*W^3)^4 by ring]
    exact pow_le_pow_left₀ tn ht _
  calc
    _ < 2*(R g)^12*(T g)^4 := (height_bridge hg).1
    _ ≤ 2*A^4*(A^4*W^12) := by gcongr
    _ = 2*A^8*(W^2)^6 := by ring
    _ ≤ _ := by gcongr

/-- At the ninth collision the primitive part of the branch determinant
is the numerator cube of its fixed quotient. -/
theorem ninth_determinant {D H K G a b : ℕ} (ab : a<b) (cp : a.Coprime b)
    (h : (K*G)*b^3=(D*H)*(b^3-a^3)) :
    D*H-K*G=Nat.gcd (D*H) (K*G)*a^3 :=
  (WholeSquareFibreArithmetic.clear_cube ab cp h).2.2

private def cubicDisc (a b c : ℤ) := a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c

/-- The two integral Weierstrass equations have the same possible bad
primes, after excluding 2. -/
theorem integral_trace_discriminants (c e : ℤ) :
    let B₁ := 4*e^3
    let B₂ := 4*(e^3-c^3)
    cubicDisc ((3*c)^2) (2*(3*c)*B₁) (B₁^2)=-27*4^4*e^9*(e^3-c^3) ∧
    cubicDisc ((-3*c)^2) (2*(-3*c)*B₂) (B₂^2)=-27*4^4*(e^3-c^3)^3*e^3 := by
  dsimp only [cubicDisc]
  constructor <;> ring

/-- The allowed ramification budget for a base change to four cubic
branch points bounds its degree. -/
theorem modular_base_degree {d ram : ℤ} (lower : 8*d≤3*ram+12)
    (upper : ram≤2*d-2) : d≤3 := by omega

theorem modular_branch_count_two {m : ℤ} (hm : m≤6) (ram : 8-m≤2) : m=6 := by omega

theorem modular_branch_count_three {m n : ℤ} (hm : m≤6)
    (degree : m+3*n≤12) (ram : 12-(m+n)≤4) : m=6 ∧ n=2 := by omega

private theorem half_den : (1/2:ℚ).den=2 := by
  rw [show (1/2:ℚ)=Rat.divInt 1 2 by simp [Rat.divInt_eq_div]]
  norm_num [Rat.den_divInt]

theorem half_not_cube : ¬ Cube (1/2) := by
  rintro ⟨q,h⟩
  have e : q.den^3=2 := by rw [←Rat.den_pow,h,half_den]
  by_cases k : q.den≤1
  · have u : q.den=1 := by have := q.den_pos; omega
    rw [u] at e
    norm_num at e
  · have v : (2:ℕ)≤q.den := by omega
    have := Nat.pow_le_pow_left v 3
    omega

theorem half_not_square (q : ℚ) : q^2≠1/2 := by
  intro h
  have e : q.den^2=2 := by rw [←Rat.den_pow,h,half_den]
  by_cases k : q.den≤1
  · have u : q.den=1 := by have := q.den_pos; omega
    rw [u] at e
    norm_num at e
  · have v : (2:ℕ)≤q.den := by omega
    have := Nat.pow_le_pow_left v 2
    omega

/-- Two marks on each axis give a positive cube as their cross-ratio. -/
theorem crossed_harmonic_excluded {a b c d : ℚ} (ap : 0<a) (bp : 0<b)
    (cp : 0<c) (dp : 0<d) :
    let r := a^3*d^3/(b^3*c^3)
    r≠1/2 ∧ r≠2 ∧ r≠ -1 := by
  let q := a*d/(b*c)
  have e : q^3=a^3*d^3/(b^3*c^3) := by dsimp [q]; rw [div_pow,mul_pow,mul_pow]
  have qp : 0<q := div_pos (mul_pos ap dp) (mul_pos bp cp)
  dsimp only
  rw [←e]
  refine ⟨fun h => half_not_cube ⟨q,h⟩,?_,?_⟩
  · intro h
    apply half_not_cube
    exact ⟨q⁻¹,by rw [inv_pow,h]; norm_num⟩
  · have h := pow_pos qp 3
    linarith only [h]

/-- Sending a single opposite mark to infinity gives three reciprocal
cubes. Their middle term cannot be an arithmetic midpoint. -/
theorem reciprocal_harmonic_excluded {a b c : ℚ}
    (ac : a≠c) (bn : b≠0) :
    ((a⁻¹)^3-(b⁻¹)^3)/((a⁻¹)^3-(c⁻¹)^3)≠1/2 := by
  intro h
  have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  have nz : (a⁻¹)^3-(c⁻¹)^3≠0 := sub_ne_zero.mpr (fun z => ac (inv_injective (mono z)))
  have e := (div_eq_iff nz).mp h
  have prog : (a⁻¹)^3+(c⁻¹)^3=2*(b⁻¹)^3 := by linarith only [e]
  rcases CubeProgressions.rational_cube_progression.mp prog with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
  · exact ac (inv_injective (h₁.trans h₂))
  · exact inv_ne_zero bn h₁

/-- Projective inversion at either zero of an axis pair still gives a
separable quadratic cubic-root equation. -/
theorem integral_axis_models {U t a b : ℚ} (un : U≠0) (an : a≠0) (bn : b≠0)
    (ha : a^3=1-t) (hb : b^3=1-U*t) :
    (a*b)^3=(1-t)*(1-U*t) ∧
    (b/a^2)^3=(1-U)*(1/a^3)^2+U*(1/a^3) ∧
    (a/b^2)^3=(1-1/U)*(1/b^3)^2+(1/U)*(1/b^3) := by
  refine ⟨by rw [mul_pow,ha,hb],?_,?_⟩
  · rw [div_pow,show (a^2)^3=(a^3)^2 by ring,hb]
    field_simp [an]
    linear_combination -U*ha
  · rw [div_pow,show (b^2)^3=(b^3)^2 by ring,ha]
    field_simp [bn,un]
    linear_combination -hb

#print axioms corner_iff
#print axioms fixed_ninth
#print axioms reciprocal_sextic
#print axioms trace_quartics
#print axioms trace_recovers
#print axioms rational_trace_iff
#print axioms ninth_trace_iff
#print axioms parameter_polynomial
#print axioms trace_weierstrass
#print axioms trace_three_isogeny_coordinates
#print axioms trace_positive
#print axioms quadratic_root_divisors
#print axioms adjacent_to_anchored
#print axioms anchor_budget
#print axioms separated_at_good_prime
#print axioms branch_determinant_cap
#print axioms cube_contact
#print axioms parameter_height_bound
#print axioms trace_reduced_fraction
#print axioms trace_grid_cutoff
#print axioms ninth_determinant
#print axioms integral_trace_discriminants
#print axioms modular_base_degree
#print axioms modular_branch_count_two
#print axioms modular_branch_count_three
#print axioms half_not_cube
#print axioms half_not_square
#print axioms crossed_harmonic_excluded
#print axioms reciprocal_harmonic_excluded
#print axioms integral_axis_models

end OMA.SemiMagicCubes.WholeSquareEffectiveDefectProfile
