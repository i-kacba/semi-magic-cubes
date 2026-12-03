import Mathlib

/-! A Runge function on each of the four nonreal infinity orbits of
y³-x³=A, z³-x³=B. All variables below are integers. The arbitrary scale d
recovers a column of a primitive full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge

theorem reduced {x y : ℤ} (xp : 0 < x) (yp : 0 < y) :
    ∃ k m n : ℤ, 0 < k ∧ 0 < m ∧ 0 < n ∧ x=k*m ∧ y=k*n ∧ IsCoprime m n := by
  let k : ℤ := Int.gcd x y
  obtain ⟨m,ex⟩ : k∣x := Int.gcd_dvd_left x y
  obtain ⟨n,ey⟩ : k∣y := Int.gcd_dvd_right x y
  have kp : 0 < k := lt_of_le_of_ne (by dsimp [k];positivity) (by intro h; rw [←h,zero_mul] at ex;omega)
  have gcd : k=x*x.gcdA y+y*x.gcdB y := Int.gcd_eq_gcd_ab x y
  have cop : x.gcdA y*m+x.gcdB y*n=1 := by
    apply mul_left_cancel₀ kp.ne'
    conv_lhs => rw [mul_add]
    linear_combination -(x.gcdA y)*ex-(x.gcdB y)*ey-gcd
  exact ⟨k,m,n,kp,pos_of_mul_pos_right (ex ▸ xp) kp.le,pos_of_mul_pos_right (ey ▸ yp) kp.le,ex,ey,_,_,cop⟩

structure Column where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ
  A : ℤ
  B : ℤ
  xp : 0 < x
  xy : x < y
  yz : y < z
  dp : 0 < d
  a : y^3-x^3=A*d^3
  b : z^3-x^3=B*d^3

structure Data extends Column where
  g : ℤ
  m : ℤ
  n : ℤ
  e : ℤ
  c : ℤ
  gp : 0 < g
  mp : 0 < m
  mn : m < n
  ep : 0 < e
  cp : 0 < c
  u : y-x=g*m
  w : z-x=g*n
  v : c*((y-x)*(z-x)*(z-y))=e*d^3
  cop : IsCoprime m n
  frac : IsCoprime e c

theorem data_exists (b : Column) : ∃ t : Data,t.toColumn=b := by
  obtain ⟨g,m,n,gp,mp,np,u,w,cop⟩ := reduced (sub_pos.mpr b.xy) (sub_pos.mpr (b.xy.trans b.yz))
  obtain ⟨k,e,c,kp,ep,cp,ve,vd,frac⟩ := reduced
    (mul_pos (mul_pos (sub_pos.mpr b.xy) (sub_pos.mpr (b.xy.trans b.yz))) (sub_pos.mpr b.yz)) (pow_pos b.dp 3)
  exact ⟨⟨b,g,m,n,e,c,gp,mp,(mul_lt_mul_iff_right₀ gp).1 (by linarith only [b.yz,u,w]),ep,cp,u,w,
    by rw [ve,vd];ring,cop,frac⟩,rfl⟩

variable (t : Data)
local notation "x" => t.x
local notation "y" => t.y
local notation "z" => t.z
local notation "d" => t.d
local notation "A" => t.A
local notation "B" => t.B
local notation "g" => t.g
local notation "m" => t.m
local notation "n" => t.n
local notation "e" => t.e
local notation "c" => t.c

theorem sizes : 0 < A ∧ A < B ∧ e < B*c := by
  have xp := t.xp; have p := t.xy; have q := t.yz; have dp := pow_pos t.dp 3
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have va : 0 < A*d^3 := by rw [←t.a];exact sub_pos.mpr (mono p)
  have vb : A*d^3 < B*d^3 := by rw [←t.a,←t.b];linarith only [mono q]
  have zpos := xp.trans (p.trans q)
  have small : (y-x)*(z-x)*(z-y) < z^3-x^3 := by
    have q1 : y-x < z := by omega
    have q2 : z-y < z := by omega
    have g1 := mul_lt_mul_of_pos_right q1 (sub_pos.mpr q)
    have g2 := mul_lt_mul_of_pos_left q2 zpos
    have g3 := mul_lt_mul_of_pos_right (g1.trans g2) (sub_pos.mpr (p.trans q))
    nlinarith only [g3,mul_pos (sub_pos.mpr (p.trans q)) (mul_pos xp zpos),mul_pos (sub_pos.mpr (p.trans q)) (sq_pos_of_pos xp)]
  refine ⟨pos_of_mul_pos_left va dp.le,(mul_lt_mul_iff_left₀ dp).1 vb,?_⟩
  apply (mul_lt_mul_iff_left₀ dp).1
  have h := mul_lt_mul_of_pos_left small t.cp
  rw [t.v,t.b] at h;linear_combination h

theorem differences : z-y=g*(n-m) := by linear_combination t.w-t.u

theorem spread_bounds : A*n≤B*m ∧ (B-A)*n≤3*B*(n-m) := by
  have v := differences t
  have xp := t.xp; have yp := xp.trans t.xy; have zp := yp.trans t.yz
  have f1 : (y-x)*(y^2+y*x+x^2)=A*d^3 := by linear_combination t.a
  have f2 : (z-x)*(z^2+z*x+x^2)=B*d^3 := by linear_combination t.b
  have f3 : (z-y)*(z^2+z*y+y^2)=(B-A)*d^3 := by linear_combination t.b-t.a
  rw [t.u] at f1; rw [t.w] at f2; rw [v] at f3
  have nz : 0 < n := t.mp.trans t.mn
  have mn : 0 < n-m := sub_pos.mpr t.mn
  have a1 : 0≤z^2+z*x+x^2-(y^2+y*x+x^2) := by
    nlinarith only [mul_pos (sub_pos.mpr t.yz) (show 0 < z+y+x by linarith)]
  have a2 : 0≤3*(z^2+z*x+x^2)-(z^2+z*y+y^2) := by
    nlinarith only [mul_pos (sub_pos.mpr t.yz) (show 0 < 2*z+y by linarith),mul_pos zp xp,sq_nonneg x]
  constructor
  · apply (mul_le_mul_iff_left₀ (pow_pos t.dp 3)).1
    have q := mul_nonneg (mul_nonneg (mul_nonneg t.gp.le t.mp.le) nz.le) a1
    linear_combination (norm := (ring_nf; omega)) q-n*f1+m*f2
  · apply (mul_le_mul_iff_left₀ (pow_pos t.dp 3)).1
    have q := mul_nonneg (mul_nonneg (mul_nonneg t.gp.le nz.le) mn.le) a2
    linear_combination (norm := (ring_nf; omega)) q-n*f3+3*(n-m)*f2

/-- Elimination on the chart s=(y-x)/(z-x), U=(y-x)(z-x)(z-y)/d³.
After homogenization its leading coefficient is B²c²+Bec+e². -/
theorem conic : (B^2*c^2+B*e*c+e^2)*m^2 +
    (-2*A*B*c^2+2*A*e*c-2*B*e*c-e^2)*m*n +(A^2*c^2-A*e*c+e^2)*n^2=0 := by
  have bu : B*c*(y-x)-A*c*(z-x)=e*(3*x+(z-x)+(y-x)) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 t.dp.ne')
    linear_combination -c*(y-x)*t.b+c*(z-x)*t.a+(3*x+(z-x)+(y-x))*t.v
  have es : e*(3*x^2+3*x*(z-x)+(z-x)^2)=B*c*(y-x)*(z-y) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 t.dp.ne')
    linear_combination -(3*x^2+3*x*(z-x)+(z-x)^2)*t.v+c*(y-x)*(z-y)*t.b
  rw [t.u,t.w] at bu
  rw [t.w,t.u,differences t] at es
  apply mul_right_cancel₀ (pow_ne_zero 2 t.gp.ne')
  linear_combination (B*c*g*m-A*c*g*n+3*e*x+2*e*g*n-e*g*m)*bu+3*e*es

theorem denominator_bound : n ≤ 3*B^2*c^2 := by
  let a := B^2*c^2+B*e*c+e^2
  have div : n∣a*m^2 := ⟨-((-2*A*B*c^2+2*A*e*c-2*B*e*c-e^2)*m+(A^2*c^2-A*e*c+e^2)*n),by linear_combination conic t⟩
  have nd : n∣a := (t.cop.symm.pow_right).dvd_of_dvd_mul_right div
  have bp := (sizes t).1.trans (sizes t).2.1
  have ep := t.ep
  have cp := t.cp
  have ap : 0 < a := by dsimp [a]; positivity
  have h := Int.le_of_dvd ap nd
  have b := (sizes t).2.2
  have e1 := mul_lt_mul_of_pos_left b (mul_pos bp t.cp)
  have e2 := mul_lt_mul_of_pos_right b t.ep
  dsimp [a] at h; nlinarith only [h,e1,e2]

#print axioms reduced
#print axioms data_exists
#print axioms sizes
#print axioms differences
#print axioms spread_bounds
#print axioms conic
#print axioms denominator_bound
end OMA.SemiMagicCubes.WholeSquareRunge
