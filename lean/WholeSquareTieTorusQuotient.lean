import WholeSquareTieTorusCover
import WholeSquareMixedCubicTieGeometry

/-! The inverse of the split double quotient and the projective tie model. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorusQuotient

section Algebra
variable {K : Type*} [Field K] [CharZero K]

def numerator (a b c : K) : K := a*b+a*c+b*c-a*b*c

def mixed (u v w : K) : K := (w*(1+u*v)-u-v)/(2*(1-w))

def relation (a b c : K) : Prop := a+b+c+a*b*c=0

omit [CharZero K] in
theorem denominator_nonzero {u v w : K} (hu : u ≠ 1) {h : K}
    (sq : h^2=u*v) (lin : 2*(1-w)*h=w*(1+u*v)-u-v) :
    1+h ≠ 0 := by
  intro hn
  have hh : h = -1 := by linear_combination hn
  rw [hh] at sq lin
  have uv : u*v=1 := by linear_combination -sq
  have su : u+v=2 := by
    rw [uv] at lin
    linear_combination lin
  have s : (u-1)^2=0 := by linear_combination u*su-uv
  exact hu (sub_eq_zero.mp ((mul_eq_zero.mp (by simpa only [pow_two] using s)).elim id id))

theorem mixed_recover {a b c u v w : K} (nw : w ≠ 1)
    (ha : a^2=u) (hb : b^2=v) (hc : c^2=w) (rel : relation a b c) :
    a*b = mixed u v w := by
  unfold relation at rel
  unfold mixed
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr nw.symm))).mpr
  have s : a+b = -c*(1+a*b) := by linear_combination rel
  have eq : u+v+2*(a*b) = w*(1+u*v+2*(a*b)) := by
    calc
      _ = (a+b)^2 := by rw [←ha,←hb]; ring
      _ = w*(1+a*b)^2 := by rw [s,mul_pow,neg_sq,hc]
      _ = _ := by rw [←ha,←hb]; ring
  linear_combination eq

omit [CharZero K] in
theorem elimination (u v w : K) :
    (w*(1+u*v)-u-v)^2-4*u*v*(1-w)^2 =
      numerator (1-u) (1-v) (1-w)^2-4*(1-u)*(1-v)*(1-w) := by
  unfold numerator
  ring

theorem quotient_equation {a b c u v w : K} (nw : w ≠ 1)
    (ha : a^2=u) (hb : b^2=v) (hc : c^2=w) (rel : relation a b c) :
    numerator (1-u) (1-v) (1-w)^2 = 4*(1-u)*(1-v)*(1-w) := by
  have t := (eq_div_iff (mul_ne_zero (by norm_num : (2:K) ≠ 0)
    (sub_ne_zero.mpr nw.symm))).mp (mixed_recover nw ha hb hc rel)
  have s := congrArg (fun x : K => x^2) t
  rw [show (a*b*(2*(1-w)))^2=4*(a^2*b^2)*(1-w)^2 by ring,ha,hb] at s
  linear_combination -elimination u v w-s

theorem mixed_square {u v w : K} (nw : w ≠ 1)
    (eq : numerator (1-u) (1-v) (1-w)^2 = 4*(1-u)*(1-v)*(1-w)) :
    mixed u v w ^ 2 = u*v := by
  unfold mixed
  rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num : (2:K) ≠ 0)
    (sub_ne_zero.mpr nw.symm)))]
  linear_combination elimination u v w+eq

theorem reconstruct {u v w a : K} (hu : u ≠ 1) (nw : w ≠ 1) (an : a ≠ 0)
    (ha : a^2=u)
    (eq : numerator (1-u) (1-v) (1-w)^2 = 4*(1-u)*(1-v)*(1-w)) :
    let b := mixed u v w/a
    let c := -(a+b)/(1+mixed u v w)
    b^2=v ∧ c^2=w ∧ relation a b c ∧ 1+mixed u v w ≠ 0 := by
  dsimp only
  let h := mixed u v w
  let b := h/a
  let c := -(a+b)/(1+h)
  have hsq := mixed_square nw eq
  have hl : 2*(1-w)*h=w*(1+u*v)-u-v := by
    rw [mul_comm (2*(1-w)) h]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2:K) ≠ 0) (sub_ne_zero.mpr nw.symm))
  have nn := denominator_nonzero hu hsq hl
  have ab : a*b = h := by dsimp [b]; field_simp [an]
  have bs : b^2=v := by
    dsimp [b]
    rw [div_pow,div_eq_iff (pow_ne_zero _ an),ha]
    exact hsq.trans (mul_comm u v)
  have lin : c*(1+h)=-(a+b) := div_mul_cancel₀ _ nn
  change b^2=v ∧ c^2=w ∧ relation a b c ∧ 1+h ≠ 0
  refine ⟨bs,?_,?_,nn⟩
  · have s := congrArg (fun x : K => x^2) lin
    rw [mul_pow,neg_sq] at s
    apply mul_right_cancel₀ (pow_ne_zero 2 nn)
    rw [s]
    calc
      _ = u+v+2*h := by rw [←ha,←bs,←ab]; ring
      _ = w*(1+u*v+2*h) := by linear_combination hl
      _ = _ := by rw [←hsq]; ring
  · unfold relation
    rw [ab]
    linear_combination lin

theorem lift_unique {u v w a b c a' b' c' : K} (hu : u ≠ 1) (nw : w ≠ 1) (an : a ≠ 0)
    (ha : a^2=u) (hb : b^2=v) (hc : c^2=w)
    (ha' : a'^2=u) (hb' : b'^2=v) (hc' : c'^2=w)
    (rel : relation a b c) (rel' : relation a' b' c') :
    (a'=a ∧ b'=b ∧ c'=c) ∨ (a' = -a ∧ b' = -b ∧ c' = -c) := by
  have prod := mixed_recover nw ha hb hc rel
  have prod' := mixed_recover nw ha' hb' hc' rel'
  have nz : 1+a*b ≠ 0 := by
    have j : (a*b)^2=u*v := by rw [mul_pow,ha,hb]
    have l := (eq_div_iff (mul_ne_zero (by norm_num : (2:K) ≠ 0)
      (sub_ne_zero.mpr nw.symm))).mp prod
    exact denominator_nonzero (w := w) hu j (by linear_combination l)
  have ss : (a'-a)*(a'+a)=0 := by linear_combination ha'-ha
  rcases mul_eq_zero.mp ss with h|h
  · have aa := sub_eq_zero.mp h
    have bb : b'=b := by
      apply mul_left_cancel₀ an
      simpa only [aa] using prod'.trans prod.symm
    refine Or.inl ⟨aa,bb,?_⟩
    unfold relation at rel rel'
    rw [aa,bb] at rel'
    apply mul_left_cancel₀ nz
    linear_combination rel'-rel
  · have aa : a' = -a := by linear_combination h
    have bb : b' = -b := by
      apply mul_left_cancel₀ an
      rw [aa] at prod'
      linear_combination -prod'+prod
    refine Or.inr ⟨aa,bb,?_⟩
    unfold relation at rel rel'
    rw [aa,bb] at rel'
    apply mul_left_cancel₀ nz
    linear_combination rel'+rel

omit [CharZero K] in
theorem cayley_model (u a b c : K) :
    (u+a+b+c)*u^2-(u+a)*(u+b)*(u+c)= -(a*b*c+u*(a*b+a*c+b*c)) := by ring

/-- On the nonzero affine part u=1 the gradient condition forces
the three opponent cubes to be one. -/
theorem affine_node {P Q R : K} (pn : P≠0) (rn : R≠0)
    (eq : P*Q*R+2=P+Q+R) (p : Q*R=1) (q : P*R=1) (r : P*Q=1) :
    P=1 ∧ Q=1 ∧ R=1 := by
  have e : P=Q := mul_right_cancel₀ rn (q.trans p.symm)
  have f : Q=R := mul_left_cancel₀ pn (r.trans q.symm)
  have h : P*Q*R=P := by rw [mul_assoc,p,mul_one]
  rw [h,e.symm,(e.trans f).symm] at eq
  have t : P=1 := by linear_combination -eq / 2
  exact ⟨t,e.symm.trans t,(e.trans f).symm.trans t⟩

end Algebra

/-- The projective tied profile normalized by k=1 is recovered without
choosing any root once the quotient equation is known. -/
theorem profile_inverse {x y z : ℚ} (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (h : numerator (x^3) (y^3) (z^3)^2 = 4*x^3*y^3*z^3) :
    let W := x*y*z
    let N := numerator (x^3) (y^3) (z^3)
    let u := 2*W/N
    u^2=(1/x)*(1/y)*(1/z) ∧ 1+2*u^3=(1/x)^3+(1/y)^3+(1/z)^3 := by
  dsimp only
  let W := x*y*z
  let N := numerator (x^3) (y^3) (z^3)
  let u := 2*W/N
  have Wn : W ≠ 0 := mul_ne_zero (mul_ne_zero xn yn) zn
  have rel : N^2=4*W^3 := by dsimp [W,N]; linear_combination h
  have Nn : N ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at rel
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ Wn)) rel.symm
  have usq : u^2 = 1/W := by
    dsimp [u]
    rw [div_pow,rel]
    field_simp [Wn]
    ring
  have uc : u^3=2/N := by
    rw [pow_succ,usq]
    dsimp [u]
    field_simp [Wn,Nn]
  have inv : 1/W=(1/x)*(1/y)*(1/z) := by dsimp [W]; field_simp [xn,yn,zn]
  have sum : (1/x)^3+(1/y)^3+(1/z)^3-1=N/W^3 := by
    dsimp [W,N,numerator]
    field_simp [xn,yn,zn]
    ring
  have last : N/W^3 = 4/N := by
    field_simp [Wn,Nn]
    exact rel.trans (mul_comm _ _)
  refine ⟨usq.trans inv,?_⟩
  rw [last] at sum
  rw [uc]
  linear_combination -sum

theorem profile_forward {p q r u : ℚ} (pn : p ≠ 0) (qn : q ≠ 0) (rn : r ≠ 0)
    (prod : u^2=p*q*r) (sum : 1+2*u^3=p^3+q^3+r^3) :
    numerator ((1/p)^3) ((1/q)^3) ((1/r)^3)^2 = 4*(1/p)^3*(1/q)^3*(1/r)^3 := by
  let W := p*q*r
  have nn : W ≠ 0 := mul_ne_zero (mul_ne_zero pn qn) rn
  have c : numerator ((1/p)^3) ((1/q)^3) ((1/r)^3) =
      (p^3+q^3+r^3-1)/W^3 := by
    dsimp [W,numerator]
    field_simp [pn,qn,rn]
    ring
  have aux : 4*(1/p)^3*(1/q)^3*(1/r)^3=4/W^3 := by
    dsimp [W]
    field_simp [pn,qn,rn]
  have h : p^3+q^3+r^3-1=2*u^3 := by linear_combination -sum
  rw [c,aux,h,div_pow,div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ nn)) (pow_ne_zero _ nn)]
  have up : (u^2)^3=W^3 := congrArg (fun z : ℚ => z^3) prod
  linear_combination 4*W^3*up

theorem profile_noncollision {p q r : ℚ} (pn : p ≠ 0) (p1 : p^3 ≠ 1)
    (rel : (p*q*r)^3+2=p^3+q^3+r^3) :
    q^3 ≠ 1/p^3 := by
  intro h
  have pq : p^3*q^3=1 :=
    (mul_comm _ _).trans ((eq_div_iff (pow_ne_zero _ pn)).mp h)
  have hc : (p*q*r)^3=r^3 := by rw [mul_pow,mul_pow,pq,one_mul]
  rw [hc] at rel
  have z : (p^3-1)^2=0 := by linear_combination (-p^3)*rel-pq
  exact p1 (sub_eq_zero.mp ((mul_eq_zero.mp (by simpa only [pow_two] using z)).elim id id))

/-- A nonzero normalized score triple determines the middle cube on
the aligned physical chart, before the four axis roots are extracted. -/
theorem profile_middle {p q r : ℚ} (pn : p ≠ 0) (rel : (p*q*r)^3+2=p^3+q^3+r^3)
    (rs : q^3 ≠ 1/p^3) :
    WholeSquareMixedCubicTieGeometry.middle (1/p^3) (q^3) = r^3 := by
  unfold WholeSquareMixedCubicTieGeometry.middle
  apply (div_eq_iff (sub_ne_zero.mpr rs)).mpr
  field_simp [pn]
  linear_combination -rel

/-- The strict odd ordering occurs on the geometric elliptic slice r³=2,
where the positive normalized p,q satisfy the reciprocal Fermat cubic. -/
theorem odd_slice {P Q : ℚ} :
    (2*P*Q+2=P+Q+2) ↔ P+Q=2*P*Q := by
  constructor <;> intro h <;> linear_combination -h

theorem odd_chamber :
    let P : ℚ := 3/2
    let Q : ℚ := 3/4
    let R : ℚ := 2
    let K := P*Q*R
    0<Q ∧ Q<1 ∧ 1<P ∧ P<R ∧ R<K ∧ K+2=P+Q+R := by norm_num

theorem no_rational_two_cube (r : ℚ) : r^3 ≠ 2 := by
  intro h
  have e : r^3+(0:ℚ)^3=2*(1:ℚ)^3 := by norm_num [h]
  rcases CubeProgressions.rational_cube_progression.mp e with ⟨_,h0⟩|⟨h0,_⟩ <;> norm_num at h0

theorem node_and_volume_counts :
    3^3+3*3=36 ∧ (27:ℚ)*(1/3)^2*6=18 ∧ (18:ℕ)/2=9 := by norm_num

#print axioms mixed_recover
#print axioms quotient_equation
#print axioms reconstruct
#print axioms lift_unique
#print axioms cayley_model
#print axioms affine_node
#print axioms profile_inverse
#print axioms profile_forward
#print axioms profile_noncollision
#print axioms profile_middle
#print axioms odd_slice
#print axioms odd_chamber
#print axioms no_rational_two_cube
#print axioms node_and_volume_counts

end OMA.SemiMagicCubes.WholeSquareTieTorusQuotient
