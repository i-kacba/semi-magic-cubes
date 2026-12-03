import WholeSquareMatchedClassFibre

/-! A rational value arc with fixed matched level and bounded primitive
cube-gap gcd. Its cube roots at prescribed places are constructed by Hensel. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedCommonArc

open WholeSquareMatchedClassFibre (fourLevel)

def row₁ (a t : ℚ) := -a*t
def row₂ (a t : ℚ) := 2*a*(1-t)/(2-t)
def col₁ (b k t : ℚ) := -b*t/(2-k*t^2)
def col₂ (b k t : ℚ) := b*(2-t)/((2-k*t^2)*(1-t))

/-- The projective four-mark relation is exact, with the matched level
equal to two whenever the two cross-ratio denominators are nonzero. -/
theorem fixed_level (a b k t : ℚ) (eu : 2-t≠0) (ev : 1-t≠0) (ew : 2-k*t^2≠0) :
    let A := 1-row₁ a t*col₁ b k t
    let B := 1-row₁ a t*col₂ b k t
    let C := 1-row₂ a t*col₁ b k t
    let D := 1-row₂ a t*col₂ b k t
    (A-B)*(D-C)=2*((D-B)*(A-C)) ∧
      (D-B≠0 → A-C≠0 → fourLevel A B C D=2) := by
  dsimp only
  have E : ((1-row₁ a t*col₁ b k t)-(1-row₁ a t*col₂ b k t))*
      ((1-row₂ a t*col₂ b k t)-(1-row₂ a t*col₁ b k t)) =
      2*(((1-row₂ a t*col₂ b k t)-(1-row₁ a t*col₂ b k t))*
        ((1-row₁ a t*col₁ b k t)-(1-row₂ a t*col₁ b k t))) := by
    unfold row₁ row₂ col₁ col₂
    field_simp [eu,ev,ew]
    ring
  refine ⟨E,fun q r => ?_⟩
  unfold fourLevel
  rw [div_mul_eq_mul_div,div_div]
  exact (div_eq_iff (mul_ne_zero q r)).2 E

theorem boundary_marks (a b k : ℚ) :
    row₁ a 0=0 ∧ row₂ a 0=a ∧ col₁ b k 0=0 ∧ col₂ b k 0=b := by
  norm_num [row₁,row₂,col₁,col₂]

theorem matched_read (a b k t : ℚ) (an : a≠0) (bn : b≠0) (tn : t≠0)
    (eu : 2-t≠0) (ev : 1-t≠0) (ew : 2-k*t^2≠0) :
    (1-(1-row₁ a t*col₁ b k t))/(1-(1-row₁ a t*col₂ b k t))
      = -t*(1-t)/(2-t) := by
  have cq : 1-(1-row₁ a t*col₂ b k t)=row₁ a t*col₂ b k t := by ring
  have cp : 1-(1-row₁ a t*col₁ b k t)=row₁ a t*col₁ b k t := by ring
  rw [cp,cq]
  have dn : row₁ a t*col₂ b k t≠0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr an) tn)
      (div_ne_zero (mul_ne_zero bn eu) (mul_ne_zero ew ev))
  apply (div_eq_iff dn).2
  unfold row₁ col₁ col₂
  field_simp [eu,ev,ew] <;> ring

theorem boundary_gap_coprime : Int.gcd (2*(728:ℤ)^2) 999=1 := by decide

/-- Eliminate the parameter from the two vertical pole marks. The
identity is homogeneous in the three integral value coordinates. -/
theorem integral_axis_relation {U V T A B : ℤ} {t : ℚ}
    (un : (U:ℚ)≠0) (vn : (V:ℚ)≠0) (bn : (B:ℚ)≠0) (tn : 2-t≠0)
    (hu : 1-(T:ℚ)/U=row₁ ((A:ℚ)/B) t)
    (hv : 1-(T:ℚ)/V=row₂ ((A:ℚ)/B) t) :
    B*(V-T)*(2*A*U+B*(U-T))=2*A*V*(A*U+B*(U-T)) := by
  have e : (1-(T:ℚ)/V)*(2*((A:ℚ)/B)+(1-(T:ℚ)/U))=
      2*((A:ℚ)/B)*(((A:ℚ)/B)+(1-(T:ℚ)/U)) := by
    rw [hu,hv]
    unfold row₁ row₂
    field_simp [bn,tn]
    ring
  exact_mod_cast (show (B:ℚ)*(V-T)*(2*A*U+B*(U-T))=2*A*V*(A*U+B*(U-T)) by
    field_simp [un,vn,bn] at e
    linear_combination e)

/-- On the primitive integral value model every common axis divisor
is bounded uniformly along the arc, even at the bad reduction primes. -/
theorem primitive_cube_gap_divisor {G U V T A B : ℤ} (cop : IsCoprime G T)
    (hu : G ∣ U-T) (hv : G ∣ V-T)
    (e : B*(V-T)*(2*A*U+B*(U-T))=2*A*V*(A*U+B*(U-T))) :
    G ∣ 2*A^2 := by
  obtain ⟨u,eu⟩ := hu
  obtain ⟨v,ev⟩ := hv
  have eqU : U=T+G*u := by linarith only [eu]
  have eqV : V=T+G*v := by linarith only [ev]
  rw [eqU,eqV] at e
  have cop2 : IsCoprime G (T^2) := cop.pow_right
  apply cop2.dvd_of_dvd_mul_right
  refine ⟨B*v*(2*A*(T+G*u)+B*G*u)-2*A*(A*T*v+(T+G*v)*(A+B)*u),?_⟩
  linear_combination -e

/-- One rational parameter can have prescribed positive orders at
arbitrarily many good primes while tending to zero through negatives. -/
theorem simultaneous_parameter {p : ℕ} [hp : Fact p.Prime] {M n : ℤ}
    (mp : 0<M) (hn : 0≤n) (hm : (p:ℤ) ∣ M) :
    padicValRat p (-(M:ℚ)/(1+(n:ℚ)*M))=padicValInt p M := by
  let d : ℤ := 1+n*M
  have dp : 0<d := by dsimp [d]; nlinarith only [mul_nonneg hn mp.le]
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  have mq : (0:ℚ)<M := by exact_mod_cast mp
  have e : (d:ℚ)=1+(n:ℚ)*M := by simp [d]
  have nd : ¬ (p:ℤ) ∣ d := by
    intro q
    have q' : (p:ℤ) ∣ n*M := dvd_mul_of_dvd_right hm n
    have q'' := dvd_sub q q'
    have one : (p:ℤ) ∣ 1 := by simpa [d] using q''
    have le := Int.le_of_dvd (by decide : (0:ℤ)<1) one
    have min := hp.out.two_le
    omega
  rw [←e,padicValRat.div (neg_ne_zero.mpr mq.ne') dq.ne',padicValRat.neg,
    padicValRat.of_int,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero,sub_zero]

#print axioms fixed_level
#print axioms boundary_marks
#print axioms matched_read
#print axioms boundary_gap_coprime
#print axioms integral_axis_relation
#print axioms primitive_cube_gap_divisor
#print axioms simultaneous_parameter

end OMA.SemiMagicCubes.WholeSquareMatchedCommonArc
