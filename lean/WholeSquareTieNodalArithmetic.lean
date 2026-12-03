import WholeSquareSpectralDenominator
import WholeSquareTieTorusQuotient
import WholeSquareMixedCubicTieSquareClass

/-! Nodal reduction, the axial fibre, and simultaneous spectral valuations. -/
namespace OMA.SemiMagicCubes.WholeSquareTieNodalArithmetic

def second {K : Type*} [CommRing K] (a b c : K) := a*b+a*c+b*c

section Profile
variable {K : Type*} [Field K]

theorem same_characteristic {k u p q r : K}
    (hs : k+2*u=p+q+r) (he : second k u u=second p q r)
    (hp : k*u^2=p*q*r) (x : K) :
    (x-k)*(x-u)^2=(x-p)*(x-q)*(x-r) := by
  unfold second at he
  linear_combination -x^2*hs+x*he-hp

theorem repeated_residue {k u p q r : K}
    (hs : k+2*u=p+q+r) (he : second k u u=second p q r)
    (hp : k*u^2=p*q*r) :
    p=u ∨ q=u ∨ r=u := by
  have v := same_characteristic hs he hp u
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at v
  rcases mul_eq_zero.mp v.symm with j|j
  · rcases mul_eq_zero.mp j with f|f
    · exact Or.inl (sub_eq_zero.mp f).symm
    · exact Or.inr (Or.inl (sub_eq_zero.mp f).symm)
  · exact Or.inr (Or.inr (sub_eq_zero.mp j).symm)

theorem finite_node {k u p q r : K} (ku : k=u)
    (hs : k+2*u=p+q+r) (he : second k u u=second p q r)
    (hp : k*u^2=p*q*r) :
    p=u ∧ q=u ∧ r=u := by
  have one (x : K) (h : (x-p)*(x-q)*(x-r)=0) : x=u := by
    have e := same_characteristic hs he hp x
    have w : (x-u)^3=0 := by
      rw [ku,h] at e
      simpa only [pow_succ'] using e
    by_contra hn
    exact (pow_ne_zero _ (sub_ne_zero.mpr hn)) w
  exact ⟨one p (by simp),one q (by simp),one r (by simp)⟩

theorem boundary_node {k p q r : K}
    (hs : k=p+q+r) (he : second p q r=0) (hp : p*q*r=0) :
    (p=k ∧ q=0 ∧ r=0) ∨ (q=k ∧ p=0 ∧ r=0) ∨ (r=k ∧ p=0 ∧ q=0) := by
  have pair {x y : K} (sum : k=x+y) (prod : x*y=0) :
      (x=k ∧ y=0) ∨ (y=k ∧ x=0) := by
    rcases mul_eq_zero.mp prod with rfl|rfl
    · right; exact ⟨by simpa using sum.symm,rfl⟩
    · left; exact ⟨by simpa using sum.symm,rfl⟩
  rcases mul_eq_zero.mp hp with h|rfl
  · rcases mul_eq_zero.mp h with rfl|rfl
    · have hq : q*r=0 := by simpa [second] using he
      rcases pair (by simpa using hs) hq with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inr (Or.inl ⟨a,rfl,b⟩)
      · exact Or.inr (Or.inr ⟨a,rfl,b⟩)
    · have hq : p*r=0 := by simpa [second] using he
      rcases pair (by simpa using hs) hq with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨a,rfl,b⟩
      · exact Or.inr (Or.inr ⟨a,b,rfl⟩)
  · have hq : p*q=0 := by simpa [second] using he
    rcases pair (by simpa using hs) hq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a,b,rfl⟩
    · exact Or.inr (Or.inl ⟨a,b,rfl⟩)

/-- In the unit case, odd order rules out an opponent equal to u
whose residue differs from k. The characteristic identity then
forces one of the two nodal patterns. -/
theorem ramified_reduction {k u p q r : K}
    (hs : k+2*u=p+q+r) (he : second k u u=second p q r) (hp : k*u^2=p*q*r)
    (prim : k≠0 ∨ u≠0 ∨ p≠0 ∨ q≠0 ∨ r≠0)
    (odd : u≠0 → k≠u → p≠u ∧ q≠u ∧ r≠u) :
    (u≠0 ∧ k=u ∧ p=u ∧ q=u ∧ r=u) ∨
      (u=0 ∧ k≠0 ∧
        ((p=k ∧ q=0 ∧ r=0) ∨ (q=k ∧ p=0 ∧ r=0) ∨ (r=k ∧ p=0 ∧ q=0))) := by
  by_cases un : u=0
  · have kn : k≠0 := by
      intro hk
      obtain ⟨a,b,c⟩ := finite_node (hk.trans un.symm) hs he hp
      rcases prim with h|h|h|h|h
      · exact h hk
      · exact h un
      · exact h (a.trans un)
      · exact h (b.trans un)
      · exact h (c.trans un)
    exact Or.inr ⟨un,kn,boundary_node (by simpa [un] using hs)
      (by simpa [un,second] using he.symm) (by simpa [un] using hp.symm)⟩
  · have ku : k=u := by
      by_contra hn
      rcases repeated_residue hs he hp with h|h|h
      · exact (odd un hn).1 h
      · exact (odd un hn).2.1 h
      · exact (odd un hn).2.2 h
    exact Or.inl ⟨un,ku,finite_node ku hs he hp⟩

theorem defect_product {k p q r : K} (hs : k+2=p+q+r) (hp : k=p*q*r) :
    second k 1 1-second p q r=(p-1)*(q-1)*(r-1) := by
  unfold second
  linear_combination hs+hp

end Profile

theorem nodal_valuation {p : ℕ} [Fact p.Prime] {I s a b : ℚ}
    (sn : s≠0) (in' : I≠0) (an : a≠0) (bn : b≠0) (h : s^3*I=a*b^2) :
    3*padicValRat p s+padicValRat p I = padicValRat p a+2*padicValRat p b := by
  have e := congrArg (padicValRat p) h
  rw [padicValRat.mul (pow_ne_zero _ sn) in',padicValRat.mul an (pow_ne_zero _ bn),
    padicValRat.pow,padicValRat.pow] at e
  simpa using e

theorem odd_node_cost {e a b : ℤ} (h : e=a+2*b)
    (odd : e%2=1) (b₁ : 1≤b) (a₀ : 0≤a) : 1≤a ∧ 3≤e := by omega

theorem cone_contact_parity {a b c : ℤ} (h : 2*c=a+b) :
    min a (min b c)%2=a%2 := by omega

open WholeSquareMixedCubicTieGeometry (product)

theorem axis_from_profile {P Q : ℚ} (pn : P≠0) (p1 : P≠1) (n : 1-P*Q≠0) :
    WholeSquareMixedCubicTieGeometry.slope (1/P) Q=(1-Q)/(P-1) ∧ product (1/P) Q=(P-1)^2/(1-P*Q) := by
  have e : P-1 ≠ 0 := sub_ne_zero.mpr p1
  constructor
  · unfold WholeSquareMixedCubicTieGeometry.slope
    have f : 1-1/P=(P-1)/P := by field_simp [pn]
    rw [f]
    field_simp [pn,e]
  · unfold product
    have f : 1-1/P=(P-1)/P := by field_simp [pn]
    have h : 1/P-Q=(1-P*Q)/P := by field_simp [pn]
    rw [f,h]
    field_simp [pn,n]

theorem boundary_product_relation {P Q R : ℚ}
    (h : P*Q*R+2=P+Q+R) :
    (1-P*Q)*R=2-P-Q ∧ 1-P*Q=-(P-1+ (Q-1)+(P-1)*(Q-1)) := by
  constructor
  · linear_combination -h
  · ring

theorem odd_tie_control {h v : ℚ} (dn : 1+v+h*v≠0) :
    let P := 1+h
    let Q := 1+h*v
    let R := (1+v)/(1+v+h*v)
    P*Q*R+2=P+Q+R ∧
      R-1=-(h*v)/(1+v+h*v) ∧
      P*Q*R-1=h*(1+(1+h)*v*(1+v))/(1+v+h*v) := by
  dsimp only
  constructor
  · field_simp [dn]
    ring
  constructor
  · calc
      _ = ((1+v)-(1+v+h*v))/(1+v+h*v) := by rw [sub_div,div_self dn]
      _ = _ := by ring
  · field_simp [dn]
    ring

section Fourier
variable {K : Type*} [Field K]

/-- The product along a phase orbit is the three-term cubic norm. -/
theorem fourier_norm {ζ : K} (hz : ζ^2+ζ+1=0) (t a b : K) :
    (t+a+b)*(t+a*ζ+b*ζ^2)*(t+a*ζ^2+b*ζ) = t^3+a^3+b^3-3*t*a*b := by
  have z3 : ζ^3=1 := by linear_combination (ζ-1)*hz
  have z4 : ζ^4=ζ := by linear_combination ζ*z3
  have z12 : ζ+ζ^2 = -1 := by linear_combination hz
  have z21 : ζ^2+ζ = -1 := by linear_combination hz
  have e : (t+a*ζ+b*ζ^2)*(t+a*ζ^2+b*ζ) =
      t^2-t*(a+b)+a^2+b^2-a*b := by
    calc
      _ = t^2+t*(a+b)*(ζ+ζ^2)+(a^2+b^2)*ζ^3+a*b*(ζ^2+ζ^4) := by ring
      _ = _ := by
        rw [z3,z4,z12,z21]
        ring
  rw [mul_assoc,e]
  ring

def oddFourier {K : Type*} [CommRing K] (a b c d l : K) :=
  1+(a+d*l)^3+(b+c*l^2)^3-3*(a+d*l)*(b+c*l^2)

theorem odd_fourier {l : K} (hl : l^3=1) (a b c d : K) :
    oddFourier a b c d l =
      1+a^3+b^3+c^3+d^3-3*a*b-3*c*d+
        3*(a^2*d+b*c^2-b*d)*l+3*(a*d^2+b^2*c-a*c)*l^2 := by
  unfold oddFourier
  linear_combination (d^3-3*c*d+3*b*c^2*l+c^3*(l^3+1))*hl

theorem odd_balance {K : Type*} [CommRing K] {a d B C : K}
    (hb : B=1+B*d^3*C^2) (hc : C=1+a^3*B^2*C) :
    a^2*d+(a^2*B)*(d^2*C)^2-(a^2*B)*d=0 ∧
      a*d^2+(a^2*B)^2*(d^2*C)-a*(d^2*C)=0 := by
  constructor
  · linear_combination -(a^2*d)*hb
  · linear_combination -(a*d^2)*hc

end Fourier

open WholeSquareSpectralDenominator (parameter denominator)

private theorem div_min_factorization {a b : ℕ} (an : a≠0) (bn : b≠0) (p : ℕ) :
    (a / a.gcd b).factorization p = a.factorization p-b.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd an bn]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

private theorem div_gcd_pos {a b : ℕ} (ap : 0<a) : 0<a/a.gcd b :=
  Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ap)

theorem spectral_gcd {D a b : ℤ} (D0 : D≠0) (a0 : a≠0) (b0 : b≠0) :
    Nat.gcd (parameter D a).den (parameter D b).den =
      (Int.gcd a b)^2 / Nat.gcd ((Int.gcd a b)^2) (-4*D).natAbs := by
  let U := a.natAbs^2
  let V := b.natAbs^2
  let F := (-4*D).natAbs
  have un : U≠0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr a0)
  have vn : V≠0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr b0)
  have fn : F≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) D0)
  have gp : 0<U.gcd V := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero un)
  have aa : (parameter D a).den = U/U.gcd F := by
    rw [denominator a0,Int.gcd_def,Int.natAbs_pow]
  have bb : (parameter D b).den = V/V.gcd F := by
    rw [denominator b0,Int.gcd_def,Int.natAbs_pow]
  have gg : (Int.gcd a b)^2=U.gcd V := by
    simp [Int.gcd_def,U,V,Nat.pow_gcd_pow]
  rw [aa,bb,gg]
  have au := div_gcd_pos (b := F) (Nat.pos_of_ne_zero un)
  have bu := div_gcd_pos (b := F) (Nat.pos_of_ne_zero vn)
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ au).ne'
    (div_gcd_pos (b := F) gp).ne'
  intro p
  rw [Nat.factorization_gcd au.ne' bu.ne',div_min_factorization gp.ne' fn]
  simp only [Finsupp.inf_apply]
  rw [div_min_factorization un fn,div_min_factorization vn fn,Nat.factorization_gcd un vn]
  simp only [Finsupp.inf_apply]
  omega

theorem spectral_depth {p : ℕ} [Fact p.Prime] {D h : ℚ}
    (dn : D≠0) (hn : h≠0) (hv : padicValRat p (-4:ℚ)=0) :
    padicValRat p ((-4*D)/h^2)=padicValRat p D-2*padicValRat p h := by
  rw [padicValRat.div (mul_ne_zero (by decide) dn) (pow_ne_zero _ hn),
    padicValRat.mul (by decide : (-4:ℚ)≠0) dn,hv,zero_add,padicValRat.pow]
  simp

def eisenstein (a b : ℤ) := a^2-a*b+b^2

theorem spread_form (x y z : ℤ) :
    (x-y)^2+(x-z)^2+(y-z)^2=2*eisenstein (z-x) (z-y) := by
  unfold eisenstein
  ring

theorem norm_content {g a b : ℤ} (ha : g∣a) (hb : g∣b) :
    g^2 ∣ eisenstein a b := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  refine ⟨eisenstein A B,?_⟩
  unfold eisenstein
  ring

theorem inert_norm_even {p : ℕ} [hp : Fact p.Prime] (hinert : p%3=2)
    {a b : ℤ} (an : a≠0) :
    padicValInt p (eisenstein a b)%2=0 := by
  have gp : 0 < Int.gcd a b :=
    Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr an)
  obtain ⟨g,A,B,gn,gcd,ha,hb⟩ := Int.exists_gcd_one' gp
  have nd : ¬ (p:ℤ) ∣ eisenstein A B := by
    intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (eisenstein A B) p).mpr h
    have ee : (A:ZMod p)^2+(A:ZMod p)*(-(B:ZMod p))+(-(B:ZMod p))^2=0 := by
      unfold eisenstein at e
      push_cast at e
      linear_combination e
    obtain ⟨a0,b0⟩ := WholeSquareBlackboard.inert_norm_zero hinert ee
    have ad := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp a0
    have bd := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp (neg_eq_zero.mp b0)
    have c := Int.dvd_coe_gcd ad bd
    rw [gcd] at c
    exact (Nat.Prime.not_dvd_one hp.out) (by exact_mod_cast c)
  have no : eisenstein A B≠0 := by intro h; exact nd (h ▸ dvd_zero _)
  have g0 : (g:ℤ)≠0 := by exact_mod_cast gn.ne'
  have e : eisenstein a b=(g:ℤ)^2*eisenstein A B := by
    rw [ha,hb]
    unfold eisenstein
    ring
  rw [e,padicValInt.mul (pow_ne_zero _ g0) no,WholeSquareBlackboard.padicValInt_pow g0,
    padicValInt.eq_zero_of_not_dvd nd]
  omega

/-- If the invariant has odd order and the even norm form has even
order, the odd norm form is at least as shallow as the invariant. -/
theorem odd_spectral_contact {p : ℕ} [Fact p.Prime] {D O E : ℤ}
    (d0 : D≠0) (o0 : O≠0) (e0 : E≠0)
    (unit : padicValInt p (3:ℤ)=0) (he : padicValInt p E%2=0)
    (hd : padicValInt p D%2=1) (rel : 3*D=O-E) :
    padicValInt p O≤padicValInt p D := by
  have h3 : padicValInt p ((3:ℤ)*D)=padicValInt p D := by
    rw [padicValInt.mul (by decide : (3:ℤ)≠0) d0,unit,zero_add]
  by_contra! h
  have eq : O-3*D=E := by linear_combination -rel
  have e := WholeSquareMixedCubicTieContent.valuation_sub_int (p := p) o0
    (mul_ne_zero (by decide : (3:ℤ)≠0) d0) (eq.symm ▸ e0) (by omega)
  rw [eq,h3,min_eq_right h.le] at e
  omega

theorem orbifold_numbers :
    (63:ℚ)-36*(2-1/2)=9 ∧ (9:ℚ)-(63-36*(2-1/2))=0 ∧
      (9:ℚ)+36*(1/2)^2*(-2)=-9 ∧ (63:ℚ)-36*(1-1/2)*2=27 ∧
      (-9:ℚ)-27=-36 := by norm_num

theorem exceptional_segre_bound (a : ℚ) :
    (-54:ℚ)+72*a*(1-a) ≤ -36 := by
  nlinarith [sq_nonneg (a-1/2)]

theorem qs_deficit {h : ℚ} (hu : 6*h<1) : (-54:ℚ)+6*36*h < -18 := by
  linarith

#print axioms same_characteristic
#print axioms repeated_residue
#print axioms finite_node
#print axioms boundary_node
#print axioms ramified_reduction
#print axioms defect_product
#print axioms nodal_valuation
#print axioms odd_node_cost
#print axioms cone_contact_parity
#print axioms axis_from_profile
#print axioms boundary_product_relation
#print axioms odd_tie_control
#print axioms fourier_norm
#print axioms odd_fourier
#print axioms odd_balance
#print axioms spectral_gcd
#print axioms spectral_depth
#print axioms spread_form
#print axioms norm_content
#print axioms inert_norm_even
#print axioms odd_spectral_contact
#print axioms orbifold_numbers
#print axioms exceptional_segre_bound
#print axioms qs_deficit

end OMA.SemiMagicCubes.WholeSquareTieNodalArithmetic
