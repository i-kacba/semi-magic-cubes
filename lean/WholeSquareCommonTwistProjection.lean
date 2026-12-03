import WholeSquareCommonTwistIncidence

/-! The six read functions, their character relation and the generic rank
of their coordinate triples. Rational functions are evaluated on the ordered chart. -/
namespace OMA.SemiMagicCubes.WholeSquareCommonTwistProjection

open WholeSquareMatchedAxisBridge WholeSquareMatchedAxisOrbits
open WholeSquareTwistCouplingProducts (prodGap axis)
open WholeSquareTwistCouplingBounds (gap)
open ResearchClaims (Grid)

def columns (x y z : ℚ) : Fin 3 → ℚ :=
  let u := (x-y)/(x-z)
  ![u*(1-z)/(1-y),u,u*z/y]

theorem column_products {x y z : ℚ} (xy : y<x) (yz : z<y) (zp : 0<z) (x1 : x<1) :
    let C := columns x y z
    let Δ := (x-y)*(y-z)/(x-z)^2
    C 0*(1-C 0)=Δ*(1-x)*(1-z)/(1-y)^2 ∧ C 1*(1-C 1)=Δ ∧
    C 2*(1-C 2)=Δ*x*z/y^2 := by
  dsimp [columns]
  have xz := (sub_pos.mpr (yz.trans xy)).ne'
  have y1 := (sub_pos.mpr (xy.trans x1)).ne'
  have yn := (zp.trans yz).ne'
  constructor
  · field_simp [xz,y1]; ring
  constructor <;> field_simp [xz,yn] <;> ring

theorem transpose_reads {x y z : ℚ} (xy : y<x) (yz : z<y) (zp : 0<z) (x1 : x<1) :
    let A := (1-x)/(1-y)
    let B := A*y/x
    let C := (1-x)/(1-z)
    let D := C*z/x
    profileRead A C B D = columns x y z := by
  have xz := (sub_pos.mpr (yz.trans xy)).ne'
  have y1 := (sub_pos.mpr (xy.trans x1)).ne'
  have z1 := (sub_pos.mpr (yz.trans (xy.trans x1))).ne'
  have xn := (zp.trans (yz.trans xy)).ne'
  have yn := (zp.trans yz).ne'
  have q : 1-(1-x)/(1-z)=(x-z)/(1-z) := by field_simp [z1]; ring
  funext i; fin_cases i <;> dsimp [profileRead,columns] <;> rw [q] <;>
    field_simp [xz,y1,z1,xn,yn,(sub_pos.mpr x1).ne'] <;> ring

theorem axis_scale (g : Grid ℚ) {k : ℚ} (nk : k≠0) :
    prodGap (fun i j => k*g i j)=k^9*prodGap g ∧
    axis (fun i j => k*g i j)=axis g ∧
    ∀ i, line (fun i j => k*g i j) i=line g i := by
  have gap' (i j : Fin 3) : gap i j (fun a b => k*g a b)=k^3*gap i j g := by
    unfold gap; ring
  have ax : axis (fun i j => k*g i j)=axis g := by
    unfold axis; simp only [gap']; exact mul_div_mul_left _ _ (pow_ne_zero _ nk)
  refine ⟨?_,ax,?_⟩
  · simp only [prodGap,gap']; ring
  · intro i; simp only [line,ax,mul_div_mul_left _ _ nk]

/-- At x=3/4,y=1/2,z=1/4 these three equations are the derivatives
of (x-z)u=x-y, (1-y)c₀=(1-z)u and y c₂=zu. -/
theorem witness_differential {a b c e f g : ℚ}
    (mid : (1/2:ℚ)*f+(a-c)/2=a-b)
    (left : e/2-3*b/4=3*f/4-c/2) (right : g/2+b/4=f/4+c/2) :
    2*e=3*a-3*b+c ∧ f=a-2*b+c ∧ 2*g=a-3*b+3*c := by
  constructor <;> [skip; constructor] <;> linarith

def grad : Fin 6 → Fin 3 → ℚ :=
  ![![1,0,0],![0,1,0],![0,0,1],![3/2,-3/2,1/2],![1,-2,1],![1/2,-3/2,3/2]]

def minor {K : Type*} [CommRing K] (a b c : Fin 3 → K) :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

theorem all_triples : ∀ i j k : Fin 6, i<j → j<k → minor (grad i) (grad j) (grad k)≠0 := by
  decide +kernel

/-- Kummer character restrictions from x,y,z=0,1 and x=y.
The exponents in each coordinate have been reduced modulo three. -/
def trivialChar (a : Fin 6 → ZMod 3) : Prop :=
  a 0+a 5=0 ∧ a 0+a 3=0 ∧ a 1+a 5=0 ∧ a 1+a 3=0 ∧
  a 2+a 5=0 ∧ a 2+a 3=0 ∧ a 3+a 4+a 5=0

theorem character_relation (a : Fin 6 → ZMod 3) : trivialChar a ↔
    a 1=a 0 ∧ a 2=a 0 ∧ a 3= -a 0 ∧ a 4= -a 0 ∧ a 5= -a 0 := by
  unfold trivialChar
  revert a
  decide +kernel

def weight (i j k : Fin 6) (p : Fin 6) : ZMod 3 :=
  (if i=p then 1 else 0)+(if j=p then 1 else 0)+(if k=p then 1 else 0)

theorem mixed_characters : ∀ i j k u v w : Fin 6, i<j → j<k → u<v → v<w →
    trivialChar (fun p => weight i j k p-weight u v w p) →
    (i=u ∧ j=v ∧ k=w) ∨ (i=0 ∧ j=1 ∧ k=2 ∧ u=3 ∧ v=4 ∧ w=5) ∨
    (u=0 ∧ v=1 ∧ w=2 ∧ i=3 ∧ j=4 ∧ k=5) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> unfold trivialChar <;> decide +kernel

/-- Pure row and column minors cannot be the only nonzero Plücker coordinates
of a three-plane if both pure minors are nonzero. -/
theorem mixed_basis {K : Type*} [Field K] (a b c d : Fin 3 → K)
    (basis : minor a b c≠0) (p : minor d b c=0) (q : minor a d c=0)
    (r : minor a b d=0) : d=0 := by
  funext i
  apply mul_left_cancel₀ basis
  change minor a b c*d i=minor a b c*0
  fin_cases i
  · change minor a b c*d 0=minor a b c*0
    unfold minor at *
    linear_combination a 0*p+b 0*q+c 0*r
  · change minor a b c*d 1=minor a b c*0
    unfold minor at *
    linear_combination a 1*p+b 1*q+c 1*r
  · change minor a b c*d 2=minor a b c*0
    unfold minor at *
    linear_combination a 2*p+b 2*q+c 2*r

#print axioms column_products
#print axioms transpose_reads
#print axioms axis_scale
#print axioms witness_differential
#print axioms all_triples
#print axioms character_relation
#print axioms mixed_characters
#print axioms mixed_basis
end OMA.SemiMagicCubes.WholeSquareCommonTwistProjection
