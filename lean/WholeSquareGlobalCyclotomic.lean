import WholeSquareCornerComplementProduct
import WholeSquareScalarBoundaryArc

/-! Horizontal cyclotomic divisors and the smallest presentation of the
relative axial class by actual oriented rectangle complements. -/
namespace OMA.SemiMagicCubes.WholeSquareGlobalCyclotomic
open ResearchClaims (Grid)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareVandermondeDirection (alt)
open WholeSquareMixedCubicBand (ratio mixed verticalGap horizontalGap)
open WholeSquareScalarBoundaryArc (axialQuotient)
open WholeSquareTransversalThreeClasses (axisProduct)
open WholeSquareCornerComplementProduct (level)

def eV {K : Type*} [CommRing K] (x z w : K) :=
  alt ((x-1)*(w-z)) (z-x) (-z*(w-1))
def oV {K : Type*} [CommRing K] (x z w : K) :=
  alt ((x-z)*(w-1)) (z-w) (-z*(x-1))

theorem row_tie {K : Type*} [CommRing K] (x z : K) :
    oV x z x=eV x z x ∧ eV x z x=x^3*(x-z)*(x-1)*(z-1) := by
  dsimp [oV,eV,alt]; constructor <;> ring

theorem col_tie {K : Type*} [CommRing K] (x w : K) :
    oV x 1 w= -eV x 1 w ∧ eV x 1 w=x*w*(x-1)*(w-1)*(w-x) := by
  dsimp [oV,eV,alt]; constructor <;> ring

def slope {K : Type*} [CommRing K] (x z : K) := x*z+x+z^2-4*z+1
theorem shared_variation {K : Type*} [CommRing K] (x z w : K) :
    oV x z w-eV x z w=w*x*(x-w)*(w*slope x z+
      x*z^2-4*x*z+x-2*z^3+3*z^2+3*z-2) := by dsimp [oV,eV,alt,slope]; ring

theorem pivot_slope {K : Type*} [CommRing K] : slope (0:K) 0=1 := by simp [slope]

theorem oriented_complement {K : Type*} [Field K] {x : K} (n : 1-x≠0) :
    1-(1-x)⁻¹=x/(x-1) := by
  have n' : x-1≠0 := by intro h; exact n (by linear_combination -h)
  field_simp [n,n']; ring

/-- The polarised second moment recovers each row/column pair
multiplicity in a monic product of translated cell values. -/
theorem cell_moment {K : Type*} [CommRing K] (x y : K) :
    (x+y)^2-x^2-y^2=2*x*y := by ring

/-- The actual two pair levels using disjoint row and column stars. -/
def qv (g : Grid ℤ) := level (ratio g 1 0) (ratio g 2 0)
def qh (g : Grid ℤ) := level (ratio g 0 1) (ratio g 0 2)

theorem complement {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    ∃ t : ℚ,t≠0 ∧ 1-ratio g i j^3=mixed g i j*t^3 := by
  obtain ⟨t,h⟩ := WholeSquareMixedCubicBand.ratio_cubic hg
    (d:=mixed g i j) ⟨1,one_ne_zero,by ring⟩
  refine ⟨t,?_,h⟩
  intro zero
  have hlt := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (WholeSquareMixedCubicBand.ratio_range hg i j).2
  rw [zero] at h
  norm_num at h hlt
  linarith

theorem physical_transfer {g : Grid ℤ} (hg : g∈candidates) :
    ∃ t : ℚ,t≠0 ∧ qv g/qh g=axialQuotient g*t^3 := by
  obtain ⟨a,an,ha⟩ := complement hg 1 0
  obtain ⟨b,bn,hb⟩ := complement hg 2 0
  obtain ⟨c,cn,hc⟩ := complement hg 0 1
  obtain ⟨d,dn,hd⟩ := complement hg 0 2
  have v (i : Fin 3) : verticalGap g i≠0 :=
    (mul_ne_zero_iff.mp (WholeSquareMixedCubicBand.mixed_pos hg i 0).ne').1
  have h (i : Fin 3) : horizontalGap g i≠0 :=
    (mul_ne_zero_iff.mp (WholeSquareMixedCubicBand.mixed_pos hg 0 i).ne').2
  refine ⟨horizontalGap g 0*a*b/(verticalGap g 0*c*d),div_ne_zero
    (mul_ne_zero (mul_ne_zero (h 0) an) bn) (mul_ne_zero (mul_ne_zero (v 0) cn) dn),?_⟩
  unfold qv qh level
  rw [ha,hb,hc,hd]
  unfold mixed axialQuotient axisProduct
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  field_simp [h 0,h 1,h 2,v 0,cn,dn]

theorem supported_pair_quotient (integral : WholeSquareScalarBoundaryArc.GoodReductionSupport)
    {A B : ℤ} (good : WholeSquareScalarBoundaryArc.badInteger A B≠0) {g : Grid ℤ}
    (hg : g∈candidates) (lev : WholeSquareScalarBoundaryArc.level A B g) :
    WholeSquareTwistCouplingEscape.supported (WholeSquareScalarBoundaryArc.badPrimes A B)
      (qv g/qh g) := by
  obtain ⟨t,tn,eq⟩ := physical_transfer hg
  rw [eq]
  intro p pp out
  have : Fact p.Prime := ⟨pp⟩
  by_cases z : axialQuotient g=0
  · simp [z]
  rw [padicValRat.mul z (pow_ne_zero _ tn),padicValRat.pow]
  have hv := integral A B good g hg lev p pp out
  push_cast
  omega

/-- In three nonzero rows an expression using at most three cells must
have one digit per row. The three opposite column digits cannot then
all be two. -/
def marginsPossible (i j k : Fin 9) (a b c : Fin 3) : Bool :=
  let v (pos : Fin 9) (side : Bool) := if side then pos.val/3 else pos.val%3
  let sum (side : Bool) (n : ℕ) := ((if v i side=n then a.val else 0)+
    (if v j side=n then b.val else 0)+(if v k side=n then c.val else 0))%3
  [0,1,2].all fun n => sum true n==1 && sum false n==2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem three_cells_insufficient : ∀ i j k : Fin 9,∀ a b c : Fin 3,
    marginsPossible i j k a b c=false := by decide +kernel

/-- The centered four-flag quotient after matching the two inner
denominator cells has a rational conic parametrization. -/
theorem direction_quotient {K : Type*} [Field K] {u v : K}
    (un : u≠0) (vn : v≠0) (um : u-1≠0) (vm : v-1≠0) :
    (v-1)^2*u/(v*(u-1)^2)=(u*(u-1)/(v*(v-1)))*((v-1)/(u-1))^3 := by
  field_simp [un,vn,um,vm]

theorem conic_recovery {K : Type*} [Field K] {u v L t : K}
    (relation : L*v*(u-1)^2=u*(v-1)^2) (tangent : t*(u-1)=v-1)
    (u1 : u-1≠0) (den : L*t-t^2≠0) :
    u=L*(t-1)/(L*t-t^2) := by
  have h : (L*v-u*t^2)*(u-1)^2=0 := by linear_combination relation-u*((v-1)+t*(u-1))*tangent
  have eq := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ u1)
  apply (eq_div_iff den).2
  linear_combination eq+L*tangent

theorem matched_quotient {K : Type*} [Field K] {x w z : K}
    (zm : z-x≠0) (wn : w-1≠0) (zn : z≠0) (wx : w-x≠0) :
    ((1-((-z)*(x-1)/(z-x)))*(1-((z-w)/(-z*(w-1))))) /
      ((1-(w-z)/(x-z))*(1-(x-1)/(w-1))) = x*w*(z-1)^2/(z*(w-x)^2) := by
  have xz : x-z≠0 := by intro h; exact zm (by linear_combination -h)
  have xw : x-w≠0 := by intro h; exact wx (by linear_combination -h)
  field_simp [zm,wn,zn,wx,xz,xw]
  ring

theorem matched_ties {K : Type*} [CommRing K] (x w z : K) :
    x*w*(z-1)^2-z*(w-x)^2=(z*x-w)*(z*w-x) := by ring

/-- Rational parametrization of the four anchored cube ratios.
The fourth coordinate recovers the missing inner root once its two axes
and pivot are present. All four equations are stated without division. -/
theorem four_root_chart {K : Type*} [Field K] {t s L x u v : K}
    (lt : L-t≠0) (t0 : t≠0) (tm : t-1≠0) (L0 : L≠0)
    (ts : t*s-L≠0)
    (eu : u*t*(L-t)=L*(t-1)) (ev : v*L=u*t^2)
    (ex : x*(t*s-L)=t*(s-t)) :
    (1-x)*(t*s-L)=t^2-L ∧
    (1-x/v)*(t*s-L)*(1-t)=(t^2-L)*(1-s) ∧
    (1-u*x)*(t*s-L)*(L-t)=(t^2-L)*(L-s) ∧
    (1-u*x/v)*(t*s-L)*t=(t^2-L)*s := by
  have uk : u=L*(t-1)/(t*(L-t)) := by apply (eq_div_iff (mul_ne_zero t0 lt)).2; linear_combination eu
  have vk : v=u*t^2/L := (eq_div_iff L0).2 ev
  have xk : x=t*(s-t)/(t*s-L) := (eq_div_iff ts).2 ex
  rw [vk,uk,xk]
  constructor
  · field_simp [ts]; ring
  constructor
  · field_simp [lt,t0,tm,L0,ts]; ring
  constructor <;> field_simp [lt,t0,tm,L0,ts] <;> ring

/-- Norm of a + bθ + cθ² for θ³=d. -/
def cubicNorm {K : Type*} [CommRing K] (d a b c : K) :=
  a^3+d*b^3+d^2*c^3-3*d*a*b*c

/-- Reciprocal norm over the original constant field. The three
coefficients in each norm are expressed in the basis 1, ∛r, (∛r)². -/
theorem reciprocal_norm {K : Type*} [CommRing K] (d a b c : K) :
    let r := cubicNorm d a b c
    let j := a^2-d*b*c
    let h := b^2-a*c
    cubicNorm r (j^2-a*r) (r-a*j) (d*b*c) =
      d*cubicNorm r (d*h^2) (-d*c*h) (d*c^2) := by
  dsimp [cubicNorm]
  ring

theorem reciprocal_denominator {K : Type*} [Field K] {d a b c : K}
    (dn : d≠0) (nonscalar : b≠0 ∨ c≠0) :
    d*(b^2-a*c)^2≠0 ∨ d*c^2≠0 := by
  by_cases z : c=0
  · have bn := nonscalar.resolve_right (not_not_intro z)
    left
    simp [z,dn,bn]
  · exact Or.inr (mul_ne_zero dn (pow_ne_zero _ z))

theorem chart_ninth_iff {K : Type*} [Field K] {B d s t : K}
    (bn : B≠0) (tn : t≠0) (eq : d*t=B^3*s) :
    (∃ h : K,d=h^3) ↔ ∃ z : K,s=t*z^3 := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨h/B,?_⟩
    field_simp [bn]
    linear_combination -eq
  · rintro ⟨z,rfl⟩
    refine ⟨B*z,?_⟩
    apply mul_right_cancel₀ tn
    linear_combination eq

#print axioms reciprocal_norm
#print axioms reciprocal_denominator
#print axioms chart_ninth_iff
#print axioms matched_quotient
#print axioms matched_ties
#print axioms four_root_chart
#print axioms row_tie
#print axioms col_tie
#print axioms shared_variation
#print axioms pivot_slope
#print axioms oriented_complement
#print axioms cell_moment
#print axioms complement
#print axioms physical_transfer
#print axioms supported_pair_quotient
#print axioms three_cells_insufficient
#print axioms direction_quotient
#print axioms conic_recovery
end OMA.SemiMagicCubes.WholeSquareGlobalCyclotomic
