import WholeSquareSixShiftInfinity
import WholeSquareSixShiftKummer

/-! The local parameter at O and the chord sum in its integral chart. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftParameter
open WholeSquareSixShiftArithmetic WholeSquareSixShiftSaturation WholeSquareSixShiftDenominators
open WholeSquareSixShiftInfinity ExclusiveDiagonalReduction
open WeierstrassCurve
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₄)

def param (P : E.Point) : ℚ := -(X P)/Y P

theorem affine_depth {p : ℕ} [hp : Fact p.Prime] {x y : ℚ} (e : y^2=x^3+9)
    (out : AtInfinity p (point x y e)) :
    padicValRat p (param (point x y e))=(padicValNat p (delta (point x y e)):ℤ) ∧
    0<padicValRat p (param (point x y e)) ∧ 0<padicValRat p (-1/y) := by
  have hx := (affine_infinity e).mp out
  have xd : p∣x.den := by simpa [intg_iff] using hx
  have xn : x≠0 := fun h => hx (h ▸ intg_zero)
  have yn : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
  have d := delta_sq (point x y e)
  change x.den=_ at d
  have num : ¬(p:ℤ)∣x.num := fun h => by
    have := Nat.dvd_gcd (Int.ofNat_dvd_left.mp h) xd
    rw [x.reduced.gcd_eq_one] at this
    exact hp.out.not_dvd_one this
  have vx : padicValRat p x= -2*(padicValNat p (delta (point x y e)):ℤ) := by
    rw [padicValRat_def,padicValInt.eq_zero_of_not_dvd num,d,padicValNat.pow]
    push_cast; ring
  have neg : padicValRat p x<0 := lt_of_not_ge (fun h => hx (intg_of_val h))
  have dn : 0≤padicValRat p (9:ℚ) := val_nonneg (intg_ofNat 9)
  have cube : padicValRat p (x^3)=3*padicValRat p x := by rw [padicValRat.pow]; norm_num
  have low : padicValRat p (x^3)<padicValRat p (9:ℚ) := by omega
  have vy := congrArg (padicValRat p) e
  rw [padicValRat.pow,padicValRat.add_eq_min (by rw [←e]; exact pow_ne_zero 2 yn)
    (pow_ne_zero 3 xn) (by norm_num) low.ne,min_eq_left low.le,cube] at vy
  change padicValRat p (-x/y)=_ ∧ 0<padicValRat p (-x/y) ∧ _
  rw [padicValRat.div (neg_ne_zero.mpr xn) yn,padicValRat.neg,
    padicValRat.div (by norm_num : (-1:ℚ)≠0) yn,padicValRat.neg,padicValRat.one]
  push_cast at vy; omega

/-- Symmetric sums of the three affine abscissae of a chord, including tangency,
give the trace of x/y on its intersection divisor. -/
theorem chord_trace {x a b m c L n : ℚ} (sum : x+a+b=m^2)
    (pairs : x*a+x*b+a*b= -2*m*c) (prod : x*a*b=c^2-9)
    (slope : n*m=L) (intercept : n*c= -1)
    (y1 : m*x+c≠0) (y2 : m*a+c≠0) (y3 : m*b+c≠0) :
    (x/(m*x+c)+a/(m*a+c)+b/(m*b+c))*(1+9*L^3)=27*L^2*n := by
  have ys : (m*x+c)*(m*a+c)*(m*b+c)=c^3-9*m^3 := by
    linear_combination m^3*prod+m^2*c*pairs+m*c^2*sum
  have xs : x*(m*a+c)*(m*b+c)+a*(m*x+c)*(m*b+c)+b*(m*x+c)*(m*a+c)= -27*m^2 := by
    linear_combination 3*m^2*prod+2*m*c*pairs+c^2*sum
  have scale : 1+9*L^3= -n^3*((m*x+c)*(m*a+c)*(m*b+c)) := by
    rw [ys,←slope]
    linear_combination (1-n*c+(n*c)^2)*intercept
  rw [scale,←slope]
  have clear (u v w d f g : ℚ) (hd : d≠0) (hf : f≠0) (hg : g≠0) :
      (u/d+v/f+w/g)*(d*f*g)=u*f*g+v*d*g+w*d*f := by field_simp
  calc _ = -n^3*((x/(m*x+c)+a/(m*a+c)+b/(m*b+c))*((m*x+c)*(m*a+c)*(m*b+c))) := by ring
       _ = _ := by rw [clear _ _ _ _ _ _ y1 y2 y3,xs]; ring

theorem chart_slope {x y a b m : ℚ} (e : y^2=x^3+9) (f : b^2=a^3+9)
    (yn : y≠0) (bn : b≠0) (line : b=m*(a-x)+y)
    (tan : x=a → m*(2*y)=3*x^2)
    {t u w v L n : ℚ} (tx : t= -x/y) (ux : u= -a/b) (wy : w= -1/y) (vy : v= -1/b)
    (unit : 1-9*(w^2+w*v+v^2)≠0)
    (sec : L*(1-9*(w^2+w*v+v^2))=t^2+t*u+u^2) (inter : n=w-L*t) :
    n*m=L ∧ n*(y-m*x)= -1 := by
  have eqw : t^3=w-9*w^3 := by rw [tx,wy]; field_simp [yn]; linear_combination e
  have eqv : u^3=v-9*v^3 := by rw [ux,vy]; field_simp [bn]; linear_combination f
  have sec2 : v-w=L*(u-t) := by
    apply mul_right_cancel₀ unit
    linear_combination (u-t)*(-sec)+eqw-eqv
  have line1 : L*x-n*y=1 := by rw [inter,tx,wy]; field_simp [yn]; ring
  have inter2 : n=v-L*u := by rw [inter]; linarith [sec2]
  have line2 : L*a-n*b=1 := by rw [inter2,ux,vy]; field_simp [bn]; ring
  have actual : n*m=L := by
    by_cases same : x=a
    · have by' : b=y := by rw [←same] at line; linarith
      have mt := tan same
      subst a b
      rw [tx,ux,wy,vy] at sec
      field_simp [yn] at sec
      have id : L*(y^2-27)=3*x^2 := by linear_combination sec
      have c : 2*y*(m*x-y)=y^2-27 := by linear_combination x*mt-3*e
      apply mul_right_cancel₀ (pow_ne_zero 2 yn)
      linear_combination (L*c+id-mt)/2-y*m*line1
    · apply mul_right_cancel₀ (sub_ne_zero.mpr same)
      linear_combination n*line+line2-line1
  exact ⟨actual,by linear_combination -line1-x*actual⟩


/-- The addition law in the parameter t agrees with addition modulo s³ for
any two points at infinity whose parameters are divisible by s locally. -/
theorem param_add {p : ℕ} [hp : Fact p.Prime] {P Q : E.Point}
    (ph : AtInfinity p P) (qh : AtInfinity p Q) {s i j : ℚ}
    (si : Intg p s) (sz : (s:ZMod p)=0) (ii : Intg p i) (ji : Intg p j)
    (pi' : param P=s*i) (qj : param Q=s*j) :
    ∃ h : ℚ, Intg p h ∧ param (P+Q)=param P+param Q+s^3*h := by
  by_cases pz : P=0
  · subst P; refine ⟨0,intg_zero,?_⟩; simp [param,X,Y]
  by_cases qz : Q=0
  · subst Q; refine ⟨0,intg_zero,?_⟩; simp [param,X,Y]
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero pz
  obtain ⟨a,b,f,rfl⟩ := affine_of_nonzero qz
  change -x/y=s*i at pi'
  change -a/b=s*j at qj
  by_cases opp : x=a ∧ y=E.negY a b
  · refine ⟨0,intg_zero,?_⟩
    simp only [point,Affine.Point.add_of_Y_eq opp.1 opp.2,param,X,Y,mul_zero,add_zero]
    rw [opp.1,opp.2,negY_c]; ring
  let m := E.slope x a y b
  let c := y-m*x
  let z := m^2-x-a
  have ⟨line,pairs,prod⟩ := WholeSquareSixShiftKummer.chord_coefficients
    (nonsingular e) (nonsingular f) opp (show E.slope x a y b=m from rfl)
  have tangent : x=a → m*(2*y)=3*x^2 := by
    rintro rfl
    dsimp [m]
    rw [Affine.slope_of_Y_ne rfl (fun h => opp ⟨rfl,h⟩),negY_c]
    simp only [curve_a₁,curve_a₂,curve_a₄,mul_zero,zero_mul,add_zero,sub_zero]
    have yn : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
    rw [show y- -y=2*y by ring,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero yn)]
  let w := -1/y
  let v := -1/b
  obtain ⟨wi,wc⟩ := zero_of_val (affine_depth e ph).2.2
  obtain ⟨vi,vc⟩ := zero_of_val (affine_depth f qh).2.2
  change Intg p w at wi; change (w:ZMod p)=0 at wc
  change Intg p v at vi; change (v:ZMod p)=0 at vc
  let d := 1-9*(w^2+w*v+v^2)
  have di : Intg p d := by dsimp [d]; intg_tac
  have dc : (d:ZMod p)=1 := by
    dsimp [d]
    rw [cast_sub intg_one (by intg_tac),cast_mul (intg_ofNat 9) (by intg_tac),
      cast_add (by intg_tac) (by intg_tac),cast_add (by intg_tac) (by intg_tac),
      cast_pow wi,cast_mul wi vi,cast_pow vi,wc,vc]; simp
  have dn : d≠0 := by intro h; rw [h] at dc; simp at dc
  let A := (i^2+i*j+j^2)/d
  have ai : Intg p A := (intg_div (by intg_tac) di (dc ▸ one_ne_zero)).1
  let L := s^2*A
  have li : Intg p L := intg_mul (intg_pow si 2) ai
  have lc : (L:ZMod p)=0 := by change ((s^2*A:ℚ):ZMod p)=0; rw [cast_mul (intg_pow si 2) ai,cast_pow si,sz]; simp
  let n := w-L*(s*i)
  have ni : Intg p n := intg_sub wi (intg_mul li (intg_mul si ii))
  have sec : L*d=(s*i)^2+s*i*(s*j)+(s*j)^2 := by dsimp [L,A]; field_simp [dn]
  have yn : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
  have bn : b≠0 := fun h => no_cube a (by rw [h] at f; linarith)
  obtain ⟨sl,ic⟩ := chart_slope e f yn bn line tangent pi'.symm qj.symm
    (show w= -1/y from rfl) (show v= -1/b from rfl) dn sec (show n=w-L*(s*i) from rfl)
  have by1 : m*x+c=y := by dsimp [c]; ring
  have by2 : m*a+c=b := by dsimp [c]; linarith [line]
  have y3 : (m*z+c)^2=z^3+9 := by
    dsimp [z,c]; linear_combination (m^2-x-a)*pairs+prod
  have by3 : m*z+c≠0 := fun h => no_cube z (by rw [h] at y3; linarith)
  have tr := chord_trace (show x+a+z=m^2 by dsimp [z]; ring)
    (show x*a+x*z+a*z= -2*m*c by linarith only [pairs])
    (show x*a*z=c^2-9 by linarith only [prod]) sl ic
    (by rwa [by1]) (by rwa [by2]) by3
  rw [by1,by2] at tr
  let U := 1+9*L^3
  have ui : Intg p U := intg_add intg_one (intg_mul (intg_ofNat 9) (intg_pow li 3))
  have uc : (U:ZMod p)=1 := by
    dsimp [U]; rw [cast_add intg_one (by intg_tac),cast_mul (intg_ofNat 9) (intg_pow li 3),cast_pow li,lc]; simp
  have un : U≠0 := by intro h; rw [h] at uc; simp at uc
  have id : x/y+a/b+z/(m*z+c)=27*L^2*n/U := (eq_div_iff un).mpr tr
  refine ⟨27*s*A^2*n/U,(intg_div (by intg_tac) ui (uc ▸ one_ne_zero)).1,?_⟩
  simp only [point,Affine.Point.add_some opp,param,X,Y,addX_c,addY_c]
  change -z/(-(m*(z-x)+y))= -x/y+ -a/b+s^3*_
  rw [neg_div_neg_eq,show m*(z-x)+y=m*z+c by dsimp [c]; ring]
  dsimp only [L] at id
  linear_combination id

#print axioms param_add

#print axioms affine_depth
#print axioms chord_trace
#print axioms chart_slope
end OMA.SemiMagicCubes.WholeSquareSixShiftParameter

