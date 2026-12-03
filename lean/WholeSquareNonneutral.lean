import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

variable {F : Type*} [Field F]

def theta (w a b : F) : F := (b-w*a)/(a-w*b)
def gap (a b : F) := b^3-a^3
def quad (a b : F) := b^2+b*a+a^2

private theorem wthree {w : F} (h : w^2+w+1=0) : w^3=1 := by
  linear_combination (w-1)*h

theorem cube_factor (w a b : F) (h : w^2+w+1=0) :
    (b-a)*(b-w*a)*(b-w^2*a)=gap a b := by
  unfold gap
  linear_combination (a^2*b - a^3*(w-1) - a*b^2 + a^2*b*(w-1))*h

theorem allowed_factors {w a b : F} (h : w^2+w+1=0) (d : gap a b≠0) :
    b-a≠0 ∧ b-w*a≠0 ∧ b-w^2*a≠0 ∧ a-w*b≠0 := by
  have prod := cube_factor w a b h
  have h1 : b-a≠0 := by intro e; rw [e,zero_mul,zero_mul] at prod; exact d prod.symm
  have h2 : b-w*a≠0 := by intro e; rw [e,mul_zero,zero_mul] at prod; exact d prod.symm
  have h3 : b-w^2*a≠0 := by intro e; rw [e,mul_zero] at prod; exact d prod.symm
  have w0 : w≠0 := by intro e; simp [e] at h
  have eq : a-w*b = -w*(b-w^2*a) := by linear_combination -a*(wthree h)
  exact ⟨h1,h2,h3,eq ▸ mul_ne_zero (neg_ne_zero.mpr w0) h3⟩

/-- Exact, oriented Eisenstein descent coordinate for a marked axial pair. -/
theorem descent_coordinate {w a b : F} (h : w^2+w+1=0) (d : gap a b≠0) :
    36*(b+a)*quad a b - 12*(1+2*w)*gap a b =
      (2*(1-w)*(b-w^2*a))^3 * theta w a b := by
  have nz := (allowed_factors h d).2.2.2
  unfold theta gap quad
  rw [← mul_div_assoc, eq_div_iff nz]
  have h2 : w^2 = -w-1 := by linear_combination h
  have h3 := wthree h
  have h4 : w^4=w := by rw [show (4:ℕ)=3+1 by decide,pow_add,h3];ring
  have h5 : w^5=-w-1 := by rw [show (5:ℕ)=3+2 by decide,pow_add,h3,one_mul,h2]
  have h6 : w^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,h3,one_pow]
  have h7 : w^7=w := by rw [show (7:ℕ)=6+1 by decide,pow_add,h6];ring
  have h8 : w^8=-w-1 := by rw [show (8:ℕ)=6+2 by decide,pow_add,h6,one_mul,h2]
  have h9 : w^9=1 := by rw [show (9:ℕ)=3*3 by decide,pow_mul,h3,one_pow]
  have h10 : w^10=w := by rw [show (10:ℕ)=9+1 by decide,pow_add,h9];ring
  ring_nf
  simp only [h2,h3,h4,h5,h6,h7,h8,h9,h10]
  ring

theorem reverse_theta {w a b : F} (h : w^2+w+1=0) (d : gap a b≠0) :
    theta w a b * theta w b a=1 := by
  obtain ⟨_,u,_,v⟩ := allowed_factors h d
  unfold theta
  rw [div_mul_div_comm, mul_comm (b-w*a), div_self (mul_ne_zero v u)]

theorem conjugate_theta {w a b : F} (h : w^2+w+1=0) (d : gap a b≠0) :
    theta (w^2) a b * theta w a b=1 := by
  obtain ⟨_,u,v,t⟩ := allowed_factors h d
  have e : a-w^2*b = -w^2*(b-w*a) := by linear_combination -a*(wthree h)
  have f : a-w*b = -w*(b-w^2*a) := by linear_combination -a*(wthree h)
  have w0 : w≠0 := by intro e; simp [e] at h
  unfold theta
  rw [e,f]
  have unit : (-w^2)*(-w)=1 := by linear_combination wthree h
  rw [div_mul_div_comm]
  apply (div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ w0)) u) (mul_ne_zero (neg_ne_zero.mpr w0) v))).2
  linear_combination -(b-w^2*a)*(b-w*a)*unit

/-- The same cell in two adjacent pairs gives this exact, twist-independent composition law. -/
theorem compose_theta {w a b c : F} (h : w^2+w+1=0)
    (ab : gap a b≠0) (bc : gap b c≠0) (ac : gap a c≠0) :
    theta w a c*(theta w a b+theta w b c-theta w a b*theta w b c)=
      theta w a b+theta w b c-1 := by
  have t := (allowed_factors h ab).2.2.2
  have u := (allowed_factors h bc).2.2.2
  have v := (allowed_factors h ac).2.2.2
  unfold theta
  generalize et : a-w*b = T at t ⊢
  generalize eu : b-w*c = U at u ⊢
  generalize ev : a-w*c = V at v ⊢
  field_simp [t,u,v]
  rw [←et,←eu,←ev]
  ring_nf
  have h2 : w^2 = -w-1 := by linear_combination h
  simp only [wthree h,h2]
  ring

theorem recover_endpoint {w a b : F} (h : w^2+w+1=0) (d : gap a b≠0) :
    (1+w*theta w a b)*b=(theta w a b+w)*a := by
  have nz := (allowed_factors h d).2.2.2
  unfold theta
  field_simp
  ring

/-- Cross-multiplied inverse Möbius ratios agree along the two paths around a rectangle. -/
theorem representatives_rectangle {w a b c d : F} (h : w^2+w+1=0) (a0 : a≠0) (d0 : d≠0)
    (ab : gap a b≠0) (ac : gap a c≠0) (bd : gap b d≠0) (cd : gap c d≠0) :
    (theta w a b+w)*(theta w b d+w)*(1+w*theta w a c)*(1+w*theta w c d) =
    (theta w a c+w)*(theta w c d+w)*(1+w*theta w a b)*(1+w*theta w b d) := by
  let N := fun x y => theta w x y+w
  let D := fun x y => 1+w*theta w x y
  have path (x : F) (e : gap a x≠0) (f : gap x d≠0) : N a x*N x d*a=D a x*D x d*d := by
    have q : D a x*x=N a x*a := recover_endpoint h e
    have r : D x d*d=N x d*x := recover_endpoint h f
    calc N a x*N x d*a = (N a x*a)*N x d := by ring
         _ = D a x*(N x d*x) := by rw [←q]; ring
         _ = D a x*D x d*d := by rw [←r]; ring
  change N a b*N b d*D a c*D c d=N a c*N c d*D a b*D b d
  apply mul_right_cancel₀ (mul_ne_zero a0 d0)
  calc N a b*N b d*D a c*D c d*(a*d) = (N a b*N b d*a)*(D a c*D c d*d) := by ring
       _ = (N a c*N c d*a)*(D a b*D b d*d) := by rw [path b ab bd,path c ac cd]; ring
       _ = N a c*N c d*D a b*D b d*(a*d) := by ring

/-- The multiplier under rotation of the terminal cell. -/
theorem rotate_right {w a b u : F} (h : w^2+w+1=0) (d : gap a b≠0) (u3 : u^3=gap a b) :
    theta w a (w*b) = (u/(b-w*a))^3 * theta w a b := by
  obtain ⟨_,l,m,_⟩ := allowed_factors h d
  have w0 : w≠0 := by intro e; simp [e] at h
  have e : a-w*(w*b) = -w^2*(b-w*a) := by linear_combination -a*(wthree h)
  have f : a-w*b = -w*(b-w^2*a) := by linear_combination -a*(wthree h)
  unfold theta
  rw [e,f,div_pow,u3,←cube_factor w a b h,show w*b-w*a=w*(b-a) by ring]
  generalize el : b-w*a = L at l ⊢
  generalize em : b-w^2*a = M at m ⊢
  field_simp [l,m,w0]

/-- The inverse rotation of the ratio arises by rotating the initial cell. -/
theorem rotate_left {w a b u : F} (h : w^2+w+1=0) (d : gap a b≠0) (u3 : u^3=gap a b) :
    theta w (w*a) b = ((b-w^2*a)/u)^3 * theta w a b := by
  have h3 := wthree h
  have d' : gap (w*a) b=gap a b := by simp [gap,mul_pow,h3]
  have eq := rotate_right (a:=w*a) (b:=b) h (d' ▸ d) (u3.trans d'.symm)
  have w0 : w≠0 := by intro e; simp [e] at h
  have u0 : u≠0 := by intro e; rw [e,zero_pow (by decide : 3≠0)] at u3; exact d u3.symm
  have nz := (allowed_factors h d).2.2.1
  have scale : theta w (w*a) (w*b)=theta w a b := by
    unfold theta
    rw [show w*b-w*(w*a)=w*(b-w*a) by ring,show w*a-w*(w*b)=w*(a-w*b) by ring]
    exact mul_div_mul_left _ _ w0
  rw [scale,show w*(w*a)=w^2*a by ring] at eq
  rw [eq]
  field_simp

/-- The two semilinear multipliers have commutator a primitive cube root of unity. -/
theorem pair_commutator {w a b u : F} (h : w^2+w+1=0) (d : gap a b≠0) (u0 : u≠0) :
    ((w*b-w^2*a)/u)*(u/(b-w*a)) =
      w*((u/(b-w*(w*a)))*((b-w^2*a)/u)) := by
  obtain ⟨_,l,r,_⟩ := allowed_factors h d
  rw [show w*(w*a)=w^2*a by ring]
  field_simp [l,r,u0]

#print axioms descent_coordinate
#print axioms reverse_theta
#print axioms conjugate_theta
#print axioms compose_theta
#print axioms recover_endpoint
#print axioms representatives_rectangle
#print axioms rotate_right
#print axioms rotate_left
#print axioms pair_commutator
end OMA.SemiMagicCubes.WholeSquareNonneutral
