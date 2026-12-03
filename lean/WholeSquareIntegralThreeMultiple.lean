import WholeSquareIntegralFour

/-! The changed ramified branch for integral s = 3t with t = 4 mod 9. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralThreeMultiple
open WholeSquareDiscriminantPair
open WholeSquareIntegralFour (AtLeast)
open WholeSquareIntegralSumDescent (val_add_lt)

local notation "ord₃" => padicValRat 3

def scaled (t e x y : ℚ) : Prop := y^2=x^3-3*((t*x-e)/2)^2

theorem scaled_model {t e u v : ℚ}
    (he : t^3-1=9*e) (h : v^2=discriminant (3*t) 1 u) :
    scaled t e ((u+3*t^2)/9) (v/54) := by
  unfold scaled
  have eq := WholeSquareIntegralFour.general_dual_model h
  linear_combination eq/729 + ((2*t*u+5*t^3-9*e+1)/108)*he

theorem scaled_factor (t e : ℤ) (ht : t%9=4)
    (he : t^3-1=9*e) : t%3=1 ∧ e%3=1 := by
  let m := t/9
  have h : t=4+9*m := by dsimp [m]; omega
  have ec : e=(1+3*m)+3*(1+3*m)^2+3*(1+3*m)^3 := by
    apply sub_eq_zero.mp
    have eq : 9*(e-((1+3*m)+3*(1+3*m)^2+3*(1+3*m)^3))=0 := by
      rw [h] at he
      linear_combination -he
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  constructor
  · omega
  · rw [ec]
    omega

/-- If the scaled coordinates are integral over three, the residue of x
is 1, the ordinate is a unit, and the ramified coefficient is divisible by 3. -/
theorem integral_scaled_residues :
    ∀ x y z : ZMod 9, (z.val+1)%3=x.val%3 →
      4*y^2+3*z^2=4*x^3 → x.val%3=1 ∧ y.val%3≠0 ∧ z.val%3=0 := by
  decide +kernel

/-- In the pole branch of the scaled model the leading cubic term gives
the ordinate depth, and the linear coefficient has the abscissa depth. -/
theorem scaled_pole_depth {t e x y : ℚ} (ht : t≠0) (he : e≠0)
    (vt : ord₃ t=0) (ve : ord₃ e=0)
    (hx : ord₃ x<0) (h : scaled t e x y) :
    2*ord₃ y=3*ord₃ x ∧ ord₃ ((t*x-e)/2)=ord₃ x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have xn : x≠0 := by intro z; rw [z,padicValRat.zero] at hx; omega
  have vx : ord₃ (t*x)=ord₃ x := by rw [padicValRat.mul ht xn,vt,zero_add]
  have low : ord₃ (t*x)<ord₃ (-e) := by rw [vx,padicValRat.neg,ve]; exact hx
  have c := val_add_lt (p:=3) (mul_ne_zero ht xn) (neg_ne_zero.mpr he) low
  rw [←sub_eq_add_neg,vx] at c
  have cn : (t*x-e)/2≠0 := div_ne_zero c.1 (by norm_num)
  have vc : ord₃ ((t*x-e)/2)=ord₃ x := by
    rw [padicValRat.div c.1 (by norm_num),c.2,show ord₃ (2:ℚ)=0 by decide +kernel,sub_zero]
  have cv : ord₃ ((-3)*((t*x-e)/2)^2)=1+2*ord₃ x := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ cn),padicValRat.pow,vc,
      show ord₃ (-3:ℚ)=1 by decide +kernel]
    norm_num
  have high : ord₃ (x^3)<ord₃ ((-3)*((t*x-e)/2)^2) := by
    rw [padicValRat.pow,cv]
    push_cast
    omega
  have ans := (val_add_lt (p:=3) (pow_ne_zero 3 xn)
    (mul_ne_zero (by norm_num : (-3:ℚ)≠0) (pow_ne_zero 2 cn)) high).2
  have eq : x^3+(-3)*((t*x-e)/2)^2=y^2 := by
    unfold scaled at h
    linear_combination -h
  rw [eq,padicValRat.pow,padicValRat.pow] at ans
  push_cast at ans
  exact ⟨ans,vc⟩

theorem scaled_pole_residue {t e x y : ℚ} (ht : t≠0) (he : e≠0)
    (vt : ord₃ t=0) (ve : ord₃ e=0)
    (hx : ord₃ x<0) (h : scaled t e x y) :
    ∃ n : ℕ, 0<n ∧ ord₃ ((3:ℚ)^(3*n)*y)=0 ∧
      ord₃ ((3:ℚ)^(3*n)*((t*x-e)/2))=n := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨slope,c⟩ := scaled_pole_depth ht he vt ve hx h
  have yn : y≠0 := by intro z; rw [z,padicValRat.zero] at slope; omega
  have cn : (t*x-e)/2≠0 := by intro z; rw [z,padicValRat.zero] at c; omega
  let n : ℕ := (-ord₃ x/2).toNat
  have xn : ord₃ x= -2*(n:ℤ) := by dsimp [n]; omega
  have yp : ord₃ y= -3*(n:ℤ) := by omega
  let W : ℚ := 3^(3*n)
  have wn : W≠0 := pow_ne_zero _ (by norm_num)
  have vw : ord₃ W=3*(n:ℤ) := by
    dsimp [W]; rw [padicValRat.pow,show ord₃ (3:ℚ)=1 by decide +kernel]
    push_cast
    ring
  refine ⟨n,by omega,?_,?_⟩
  · change ord₃ (W*y)=0
    rw [padicValRat.mul wn yn,vw,yp]
    omega
  · change ord₃ (W*((t*x-e)/2))=n
    rw [padicValRat.mul wn cn,vw,c,xn]
    omega

def reductions (s p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap (fun x =>
    ((List.range p).filter (fun y =>
      (y*y+s*x*y+y+5*s*x+(s^3+7))%p=x^3%p)).map (fun y => (x,y)))

theorem twelve_factors :
    (12:ℕ)^3-27=3^5*7 ∧ Nat.Prime 7 ∧ 7%3=1 ∧
    ((12:ℕ)^3-27)%2≠0 ∧ ((12:ℕ)^3-27)%5≠0 := by norm_num

theorem twelve_reductions :
    (reductions 12 2).length=2 ∧ (reductions 12 5).length=2 := by decide

theorem twelve_points :
    (189:ℚ)^2=discriminant 12 1 15 ∧ (-189:ℚ)^2=discriminant 12 1 15 := by
  norm_num [discriminant]

theorem seven_splits {K : Type*} [Field K] [CharZero K] (z : K) (hz : z^2+z+1=0) :
    (2+3*z)*(2+3*z^2)=7 := by
  linear_combination (9*z-3)*hz

theorem twelve_torsion_class {K : Type*} [Field K] [CharZero K] (z : K) (hz : z^2+z+1=0) :
    (7/2:K)+(1+2*z)*(21/2:K)=(2+3*z)^2*(2+3*z^2) := by
  rw [pow_two,mul_assoc,seven_splits z hz]
  ring

theorem six_control :
    (6:ℕ)^3-27=3^3*7 ∧ (1:ℚ)^3+2^3+3^3=6*(1*2*3) ∧
    (7:ℚ)^2=discriminant 6 1 (-5) ∧
    (1817:ℚ)^3+3258^3+5275^3=6*(1817*3258*5275) := by norm_num [discriminant]

#print axioms scaled_model
#print axioms scaled_factor
#print axioms integral_scaled_residues
#print axioms scaled_pole_depth
#print axioms scaled_pole_residue
#print axioms twelve_factors
#print axioms twelve_reductions
#print axioms twelve_torsion_class
#print axioms six_control
end OMA.SemiMagicCubes.WholeSquareIntegralThreeMultiple
