import WholeSquareHesseCuspQuartic

/-! The two synchronized integral Hesse triples at the split degeneration. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCusp

structure Scores (k u v p q r : ℤ) : Prop where
  kp : 0<k
  kp' : k<p
  pq : p≤q
  qu : q<u
  uv : u≤v
  vr : v<r
  prod : k*u*v=p*q*r
  cubes : k^3+u^3+v^3=p^3+q^3+r^3

def coeff (k D : ℤ) := 3*k^3+2*D^4+D^5
def norm (x D : ℤ) := 3*x^2+3*D*x+D^2
def first (k D x y : ℤ) := D^2*(x+2*D)-3*k^3*y^3
def second (k D x y p : ℤ) := p^3*first k D x y-k^3*D^2*(x-D)

theorem split_gap {k u v p q r : ℤ} (s : Scores k u v p q r) :
    let D := k*u-p*q
    0<D ∧ 3*D*v^3<k*u^4 := by
  let D := k*u-p*q
  have pp := s.kp.trans s.kp'
  have qp := pp.trans_le s.pq
  have up := qp.trans s.qu
  have vp := up.trans_le s.uv
  have rp := vp.trans s.vr
  have vr := s.vr
  have e : D*r=k*u*(r-v) := by dsimp [D]; linear_combination s.prod
  have dp : 0<D := pos_of_mul_pos_left (e ▸ mul_pos (mul_pos s.kp up) (sub_pos.mpr vr)) rp.le
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have cut : r^3-v^3<u^3 := by linarith only [s.cubes,mono s.kp',pow_pos qp 3]
  have p3 := mul_lt_mul_of_pos_left cut (mul_pos s.kp up)
  have w : D*r*(r^2+r*v+v^2)<k*u^4 := by
    calc _ = (k*u)*(r^3-v^3) := by rw [e]; ring
         _ < (k*u)*u^3 := p3
         _ = _ := by ring
  have low : 3*D*v^3≤D*r*(r^2+r*v+v^2) := by
    calc _ = D*v*(v^2+v*v+v^2) := by ring
         _ ≤ _ := by gcongr
  exact ⟨dp,low.trans_lt w⟩

theorem approximations {k u v p q r : ℤ} (s : Scores k u v p q r) :
    let x := p*q
    let D := k*u-x
    let y := r-v
    first k D x y * norm x D =
      D^2*(3*k^3*(p^3+q^3-k^3)-2*D^2*x-D^3) ∧
    second k D x y p * norm x D =
      D^2*(p^3-k^3)*(3*k^3*p^3-2*D^2*x-D^3) := by
  let x := p*q
  let D := k*u-x
  let y := r-v
  have ex : x+D=k*u := by dsimp [D]; ring
  have ev : D*v=x*y := by dsimp [D,x,y]; linear_combination s.prod
  have er : D*r=(x+D)*y := by dsimp [D,x,y]; linear_combination s.prod
  have er3 := congrArg (fun w : ℤ => w^3) er
  have ev3 := congrArg (fun w : ℤ => w^3) ev
  have ex3 := congrArg (fun w : ℤ => w^3) ex
  have dp : 0<D := (split_gap s).1
  have h : k^3*y^3*norm x D=D^2*((x+D)^3+k^6-k^3*(p^3+q^3)) := by
    apply mul_left_cancel₀ dp.ne'
    unfold norm
    linear_combination k^3*ev3 - k^3*er3 - D^3*ex3 - (k*D)^3*s.cubes
  have hl : first k D x y * norm x D =
      D^2*(3*k^3*(p^3+q^3-k^3)-2*D^2*x-D^3) := by
    dsimp [first,norm] at h ⊢
    linear_combination -3*h
  refine ⟨hl,?_⟩
  change second k D x y p * norm x D = _
  dsimp only [second]
  change (p^3*first k D x y-k^3*D^2*(x-D))*norm x D = D^2*(p^3-k^3)*(3*k^3*p^3-2*D^2*x-D^3)
  rw [sub_mul,mul_assoc,hl]
  dsimp [norm,x]; ring

/-- The second integer approximation forces q to be at most quadratic in p. -/
theorem smaller_pair {k D p q M : ℤ} (kp : 0<k) (dp : 0<D) (pk : k<p) (pq : p≤q)
    (eq : M*norm (p*q) D=D^2*(p^3-k^3)*(3*k^3*p^3-2*D^2*(p*q)-D^3)) :
    q≤coeff k D*p^2 := by
  have pp := kp.trans pk
  have qp := pp.trans_le pq
  let x := p*q
  have xp : 0<x := mul_pos pp qp
  have gap := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) pk)
  have hp : x^2<norm x D := by dsimp [norm]; nlinarith only [sq_nonneg x, mul_pos dp xp, sq_pos_of_pos dp]
  have np := (sq_nonneg x).trans_lt hp
  have d2 : 1≤D^2 := by have := pow_pos dp 2; omega
  by_contra! big
  have bound : coeff k D*p^3<x := by
    dsimp [x]; linear_combination mul_lt_mul_of_pos_left big pp
  have cb : 3*k^3≤coeff k D := by
    dsimp [coeff]; linarith only [pow_pos dp 4,pow_pos dp 5]
  have neg : 3*k^3*p^3-2*D^2*x-D^3<0 := by
    have := mul_le_mul_of_nonneg_right cb (pow_pos pp 3).le
    have dx : x≤D^2*x := by simpa using mul_le_mul_of_nonneg_right d2 xp.le
    linarith only [this,dx,bound,pow_pos dp 3,xp]
  have mn : M<0 := neg_of_mul_neg_left (eq ▸ mul_neg_of_pos_of_neg (mul_pos (pow_pos dp 2) gap) neg) np.le
  have lb : norm x D ≤ (-M)*norm x D := by
    simpa using mul_le_mul_of_nonneg_right (show 1≤ -M by omega) np.le
  have e : (-M)*norm x D=D^2*(p^3-k^3)*(2*D^2*x+D^3-3*k^3*p^3) := by linear_combination -eq
  have dx : D^3 ≤ D^3*x := by
    simpa using mul_le_mul_of_nonneg_left (show 1≤x by omega) (pow_pos dp 3).le
  have l1 : p^3-k^3 ≤ p^3 := by linarith only [pow_pos kp 3]
  have l2 : 2*D^2*x+D^3-3*k^3*p^3≤(2*D^2+D^3)*x := by
    linarith only [dx,show 0≤3*k^3*p^3 by positivity]
  have upper : (-M)*norm x D ≤ (coeff k D*p^3)*x := by
    rw [e]
    calc _ ≤ D^2*p^3*((2*D^2+D^3)*x) := by
           have n : 0≤2*D^2*x+D^3-3*k^3*p^3 := by linarith only [neg]
           gcongr
         _ ≤ _ := by
           dsimp [coeff]; nlinarith only [show 0≤3*k^3*p^3*x by positivity]
  nlinarith only [upper,lb,hp,mul_lt_mul_of_pos_right bound xp]

/-- At fixed coefficients the leftover curve has two rational branches at infinity. -/
theorem quartic_equation {k D p q L : ℤ}
    (eq : L*norm (p*q) D = D^2*(3*k^3*(p^3+q^3-k^3)-2*D^2*(p*q)-D^3)) :
    let x := p*q
    let a := 3*L
    let b := 3*D*L+2*D^4
    let c := D^2*(L+3*k^6+D^3)
    let d := 3*k^3*D^2
    (d*(q^3-p^3))^2 = (a*x^2+b*x+c)^2-4*d^2*x^3 := by
  dsimp only
  have f : 3*L*(p*q)^2+(3*D*L+2*D^4)*(p*q)+D^2*(L+3*k^6+D^3)=
      (3*k^3*D^2)*(p^3+q^3) := by dsimp [norm] at eq; linear_combination eq
  rw [f]; ring

#print axioms split_gap
#print axioms approximations
#print axioms smaller_pair
#print axioms quartic_equation
end OMA.SemiMagicCubes.WholeSquareHesseCusp
