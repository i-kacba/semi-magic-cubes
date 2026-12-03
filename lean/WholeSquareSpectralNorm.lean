import WholeSquareMixedCubicBand

/-! Spectral coordinates for the two parity cubics off the double branch.
The genus, square-class independence and Diophantine finiteness inputs
are recorded in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralNorm

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (ratio rectangle_hit)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def e₂ (a b c : ℚ) := a*b+a*c+b*c
def invariant (a b c x y z : ℚ) := e₂ a b c-e₂ x y z

/-- The two characteristic polynomials differ in their linear term. -/
theorem characteristic {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) (t : ℚ) :
    (t-a)*(t-b)*(t-c)-(t-x)*(t-y)*(t-z)=invariant a b c x y z*t := by
  unfold invariant e₂
  linear_combination -t^2*hs-hp

theorem at_opposite {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) (xn : x≠0) :
    (1-a/x)*(x-b)*(x-c)=invariant a b c x y z := by
  have h := characteristic hs hp x
  field_simp [xn]
  linear_combination h

/-- A resultants calculation at a distinguished root of the first polynomial. -/
theorem at_branch {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) :
    (x-b)*(y-b)*(z-b)=invariant a b c x y z*b ∧
      (x-c)*(y-c)*(z-c)=invariant a b c x y z*c ∧
      (x-a)*(y-a)*(z-a)=invariant a b c x y z*a := by
  have hB := characteristic hs hp b
  have hC := characteristic hs hp c
  have hA := characteristic hs hp a
  constructor
  · linear_combination hB
  constructor
  · linear_combination hC
  · linear_combination hA

/-- Ordinary derivative of the split cubic, evaluated at a variable point. -/
def derivative (x y z t : ℚ) : ℚ :=
  (t-y)*(t-z)+(t-x)*(t-z)+(t-x)*(t-y)

theorem derivative_step {a b c x y z : ℚ} (hs : a+b+c=x+y+z) (t : ℚ) :
    derivative a b c t-derivative x y z t=invariant a b c x y z := by
  unfold derivative invariant e₂
  linear_combination -2*t*hs

theorem branch_derivatives {a b c x y z : ℚ} (hs : a+b+c=x+y+z) :
    derivative x y z b=(b-a)*(b-c)-invariant a b c x y z ∧
    derivative x y z c=(c-a)*(c-b)-invariant a b c x y z := by
  constructor
  · have e := derivative_step hs b
    unfold derivative at e ⊢
    linear_combination -e
  · have e := derivative_step hs c
    unfold derivative at e ⊢
    linear_combination -e

theorem derivative_coordinates {a b c x y z : ℚ} (hs : a+b+c=x+y+z) :
    derivative x y z b + derivative x y z c = (b-c)^2-2*invariant a b c x y z ∧
    derivative x y z b - derivative x y z c = (b-c)*(b+c-2*a) := by
  obtain ⟨hb,hc⟩ := branch_derivatives hs
  rw [hb,hc]
  constructor <;> ring

/-- The log derivative is the sum of the three spectral reciprocals. -/
theorem logarithmic_derivative {x y z b : ℚ} (h₁ : x≠b) (h₂ : y≠b) (h₃ : z≠b) :
    1/(x-b)+1/(y-b)+1/(z-b) = derivative x y z b/((x-b)*(y-b)*(z-b)) := by
  unfold derivative
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₂,sub_ne_zero.mpr h₃]
  ring

def centered (b c x : ℚ) := (2*x-b-c)/(b-c)
def normParameter (i b c : ℚ) := 4*i/(b-c)^2

theorem spectral_point {a b c x i : ℚ} (dn : b-c≠0) (xn : x≠0)
    (h : (1-a/x)*(x-b)*(x-c)=i) :
    (1-a/x)*((centered b c x)^2-1)=normParameter i b c := by
  unfold centered normParameter
  field_simp [xn,dn] at h ⊢
  linear_combination 4*h

theorem hyperelliptic_form {x z R : ℚ} (h : (1-x^3)*(z^2-1)=R) :
    ((1-x^3)*z)^2=(1-x^3)*(1+R-x^3) := by
  linear_combination (1-x^3)*h

theorem exceptional_parameter {x z : ℚ} (xp : 0<x)
    (h : (1-x^3)*(z^2-1) = -1) :
    0<1/x ∧ 1/x<1 ∧ (1/x)^3+(1/z)^2=1 := by
  have hp := pow_pos xp 3
  have e : (x^3-1)*z^2=x^3 := by linear_combination -h
  have zn : z≠0 := by
    intro n
    rw [n,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at e
    exact hp.ne' e.symm
  have posp : 0<(x^3-1)*z^2 := by rw [e]; exact hp
  have gt := pos_of_mul_pos_left posp (sq_nonneg z)
  have hi : 1<x := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    (by simpa using sub_pos.mp gt)
  refine ⟨one_div_pos.mpr xp,(div_lt_one xp).mpr hi,?_⟩
  field_simp [xp.ne',zn]
  linear_combination -e

/-- The two branch evaluations produce a norm-one triple after scaling
by a root of their ratio of resultants. -/
theorem norm_one_triple {a b c x y z i l : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) (ei : i=invariant a b c x y z)
    (en : i*c≠0) (el : l^3*c=b) :
    ((x-b)/(x-c))*((y-b)/(y-c))*((z-b)/(z-c))=l^3 := by
  obtain ⟨hb,hc,_⟩ := at_branch hs hp
  rw [←ei] at hb hc
  rw [div_mul_div_comm,div_mul_div_comm,hb,hc,←el]
  apply (div_eq_iff en).mpr
  ring

theorem defect_product {a b c x y z : ℚ} (hs : a+b+c=x+y+z)
    (hp : a*b*c=x*y*z) (an : a≠0) (bn : b≠0) (cn : c≠0)
    (xn : x≠0) (yn : y≠0) (zn : z≠0) :
    (1-a/x)*(1-a/y)*(1-a/z)=invariant a b c x y z/(b*c) := by
  obtain ⟨_,_,h⟩ := at_branch hs hp
  have e₁ : 1-a/x=(x-a)/x := by field_simp [xn]
  have e₂' : 1-a/y=(y-a)/y := by field_simp [yn]
  have e₃ : 1-a/z=(z-a)/z := by field_simp [zn]
  rw [e₁,e₂',e₃,div_mul_div_comm,div_mul_div_comm,h,←hp]
  field_simp [an,bn,cn]

/-- Recover both distinguished branches relative to the pivot after
two distinct spectral points have been supplied. -/
theorem recover_branches {a b c x y : ℚ} (an : a≠0) (dn : b-c≠0) (xy : x≠y) :
    (b-c)/a=2*(x/a-y/a)/(centered b c x-centered b c y) ∧
    (b+c)/a=2*(x/a)-((b-c)/a)*centered b c x := by
  have hz : centered b c x-centered b c y≠0 := by
    intro e
    unfold centered at e
    field_simp [dn] at e
    exact xy (by linarith)
  constructor
  · apply (eq_div_iff hz).mpr
    unfold centered
    field_simp [an,dn]
    ring
  · unfold centered
    field_simp [an,dn]
    ring

theorem square_class_product {b c l R J : ℚ} (cn : c≠0) (ln : l≠0)
    (e : b=l^3*c) (j : J=R*(b-c)^2/(4*b*c)) :
    J=R*(l^3-1)^2/(4*l^3) := by
  rw [j,e]
  field_simp [ln,cn]

theorem one_twist_product {I D e x b c t : ℚ} (en : e≠0)
    (cl : I=D*e^2) (eq : (1-t^3)*(x-b)*(x-c)=I) :
    (1-t^3)*((x-b)/e)*((x-c)/e)=D := by
  field_simp [en]
  linear_combination eq+cl

theorem scaled_fourth_model {R L t x z : ℚ} (tn : t≠0)
    (eq : (1-x^3)*(z^2-1)=R) (cl : R=L/t^4) :
    (1-x^3)*((z*t^2)^2-t^4)=L := by
  have e : R*t^4=L := (eq_div_iff (pow_ne_zero _ tn)).mp cl
  linear_combination t^4*eq+e

/-- Arithmetic parity test on the three row-gap divisors and a nonpivot cell. -/
theorem square_class_independence {I a b c : ℤ}
    (h₀ : (I+a)%2=0) (h₁ : (I+b)%2=0) (h₂ : (I+c)%2=0) (pole : a%2=0) :
    I%2=0 ∧ a%2=0 ∧ b%2=0 ∧ c%2=0 := by omega

def specAbscissae (R : ℚ) : Set ℚ :=
  {x | 0<x ∧ x≠1 ∧ ∃ y : ℚ, y^2=(1-x^3)*(1+R-x^3)}

/-- Faltings for the nondegenerate spectral sextic. -/
def SpectralFiniteness : Prop := ∀ R : ℚ, R≠0 → R≠-1 → (specAbscissae R).Finite

def branchCard (R : ℚ) (g : Grid ℤ) (i j : Fin 3) : Prop :=
  ratio g i j ∈ specAbscissae R ∨ (ratio g i j)⁻¹ ∈ specAbscissae R

/-- Two of the three physical rectangles under one spectral parameter
suffice to transfer fixed-fiber finiteness to the primitive root grids. -/
theorem finite_from_norm_menu (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T : Set ℚ} (ft : T.Finite) (nondeg : ∀ R ∈ T, R≠0 ∧ R≠-1) :
    {g ∈ candidates | ∃ R ∈ T, ∃ i j p q : Fin 3, (i,j)≠(p,q) ∧
      branchCard R g i j ∧ branchCard R g p q}.Finite := by
  let U := ⋃ R ∈ T, specAbscissae R ∪ ((fun x : ℚ => x⁻¹) '' specAbscissae R)
  have uf : U.Finite := ft.biUnion fun R h =>
    let f := G R (nondeg R h).1 (nondeg R h).2
    f.union (f.image _)
  apply (WholeSquareTwoRectangleLines.finite_two_distinct RF SF uf).subset
  rintro g ⟨hg,R,rt,i,j,p,q,ne,h,h'⟩
  have hit {i j : Fin 3} (m : branchCard R g i j) : ratio g i j ∈ U := by
    apply Set.mem_iUnion₂.mpr
    refine ⟨R,rt,?_⟩
    rcases m with m|m
    · exact Or.inl m
    · exact Or.inr ⟨_,m,inv_inv _⟩
  exact ⟨hg,(i,j),(p,q),ne,rectangle_hit hg (hit h),rectangle_hit hg (hit h')⟩

/-- Values of the second characteristic polynomial coincide at the two
roots of `(X-b)(X-c)=i`. -/
theorem shifted_value {K : Type*} [CommRing K] {a b c p q r i w : K}
    (char : (w-a)*(w-b)*(w-c)-(w-p)*(w-q)*(w-r)=i*w)
    (shift : (w-b)*(w-c)=i) : (p-w)*(q-w)*(r-w)=i*a := by
  linear_combination char-(w-a)*shift

def cayley {K : Type*} [Field K] (x u v : K) := (x-u)/(x-v)

/-- The two equal characteristic values give one multiplicative relation
over the quadratic splitting field of the shifted branch polynomial. -/
theorem shifted_cayley_product {K : Type*} [Field K] {p q r u v A : K}
    (en : A≠0) (pu : (p-u)*(q-u)*(r-u)=A) (pv : (p-v)*(q-v)*(r-v)=A) :
    cayley p u v*cayley q u v*cayley r u v=1 := by
  unfold cayley
  rw [div_mul_div_comm,div_mul_div_comm,pu,pv,div_self en]

theorem cayley_trace {K : Type*} [Field K] {x u v : K}
    (un : x-u≠0) (vn : x-v≠0) :
    cayley x u v+(cayley x u v)⁻¹-2=(u-v)^2/((x-u)*(x-v)) := by
  unfold cayley
  rw [inv_div]
  field_simp [un,vn]
  ring

theorem shifted_root_equation {K : Type*} [CommRing K] {x a b c u v i : K}
    (hs : u+v=b+c) (hp : u*v=b*c-i) (e : (x-a)*(x-b)*(x-c)=i*x) :
    (x-a)*(x-u)*(x-v)=i*a := by
  linear_combination e-(x-a)*x*hs+(x-a)*hp

/-- On the opposite roots the Cayley trace recovers the ratio to the pivot
with the shared moving coefficient `i/(u-v)^2`. -/
theorem shifted_trace_scale {K : Type*} [Field K] {x a u v i : K}
    (an : a≠0) (dn : u-v≠0) (un : x-u≠0) (vn : x-v≠0)
    (e : (x-a)*(x-u)*(x-v)=i*a) :
    x/a=1+(i/(u-v)^2)*(cayley x u v+(cayley x u v)⁻¹-2) := by
  rw [cayley_trace un vn]
  have h : (i/(u-v)^2)*((u-v)^2/((x-u)*(x-v)))=i/((x-u)*(x-v)) := by
    field_simp [dn,un,vn]
  rw [h]
  field_simp [an,un,vn]
  linear_combination e

theorem deformed_ordinate {D e x b c t : ℚ} (en : e≠0) (cn : x-c≠0)
    (eq : (1-t^3)*(x-b)*(x-c)=D*e^2) :
    D*(e/(x-c))^2 = (1-t^3)*(1-((b-c)/e)*(e/(x-c))) := by
  field_simp [en,cn]
  linear_combination -eq

/-- The deformed Cayley relation specializes to the known tie equation. -/
theorem deformed_cayley {t D x y z : ℚ} (tn : t≠0)
    (h : (1-t*x)*(1-t*y)*(1-t*z)=1+t*D*x*y*z) :
    x+y+z-t*e₂ x y z+(D+t^2)*x*y*z=0 := by
  apply mul_left_cancel₀ tn
  unfold e₂
  linear_combination -h

def traceDefect {K : Type*} [Field K] (t : K) := t+t⁻¹-2

/-- Square multiplication within the norm-one group changes the trace
defect by a square, with a square root invariant under conjugation. -/
theorem trace_unit_square {K : Type*} [Field K] {t u : K}
    (tn : t≠0) (un : u≠0) (t1 : t≠1) :
    traceDefect (t*u^2)=traceDefect t*((t*u^2-1)/(u*(t-1)))^2 := by
  unfold traceDefect
  field_simp [tn,un,sub_ne_zero.mpr t1]
  ring

theorem trace_root_conjugation {K : Type*} [Field K] {t u : K}
    (tn : t≠0) (un : u≠0) (t1 : t≠1) :
    (t⁻¹*(u⁻¹)^2-1)/(u⁻¹*(t⁻¹-1))=(t*u^2-1)/(u*(t-1)) := by
  have h : t⁻¹-1≠0 := by
    intro e
    field_simp [tn] at e
    exact t1 (by linear_combination -e)
  field_simp [tn,un,sub_ne_zero.mpr t1,h]
  ring

/-- The extra fourth-power scaling changes only the explicit denominator
balances at primes away from the constants. -/
theorem scaled_denominator_test {vD vI vW vt vY : ℤ}
    (ht : 4*vt=2*vD-vI) (hy : vY=vW+2*vt-vD) :
    (0≤vt ↔ vI≤2*vD) ∧ (0≤vY ↔ vI≤2*vW) := by omega

#print axioms characteristic
#print axioms at_opposite
#print axioms at_branch
#print axioms derivative_step
#print axioms branch_derivatives
#print axioms derivative_coordinates
#print axioms logarithmic_derivative
#print axioms spectral_point
#print axioms hyperelliptic_form
#print axioms exceptional_parameter
#print axioms norm_one_triple
#print axioms defect_product
#print axioms recover_branches
#print axioms square_class_product
#print axioms one_twist_product
#print axioms scaled_fourth_model
#print axioms square_class_independence
#print axioms finite_from_norm_menu
#print axioms shifted_value
#print axioms shifted_cayley_product
#print axioms cayley_trace
#print axioms shifted_root_equation
#print axioms shifted_trace_scale
#print axioms deformed_ordinate
#print axioms deformed_cayley
#print axioms trace_unit_square
#print axioms trace_root_conjugation
#print axioms scaled_denominator_test

end OMA.SemiMagicCubes.WholeSquareSpectralNorm
