import Mathlib

/-! The nine pole tests on the nine independent cube-class entries.
The coefficient calculations apply separately to every rational prime. -/
namespace OMA.SemiMagicCubes.WholeSquareQuinticCross
open Matrix
set_option maxHeartbeats 1500000
abbrev K := ZMod 3
abbrev Cell := Fin 3 × Fin 3
abbrev M := Matrix Cell Cell K
abbrev V := Cell → K

/-- Class of center divided by the four arms. -/
def star : M := fun p q =>
  if p=q then 1 else if p.1=q.1 ∨ p.2=q.2 then -1 else 0

def rowcol : M := fun p q =>
  -(if p.1=q.1 then 1 else 0) - (if p.2=q.2 then 1 else 0)

theorem row_column_formula : star=rowcol := by decide +kernel

/-- Evaluate monomials of bidegree at most (2,2) on F₃ × F₃. -/
def evalM : M := fun p q =>
  (p.1.val:K)^q.1.val * (p.2.val:K)^q.2.val

def interp : Matrix (Fin 3) (Fin 3) K :=
  !![1,0,0; 0,-1,1; -1,-1,-1]

def coeffM : M := fun p q => interp p.1 q.1 * interp p.2 q.2

theorem interpolate : evalM*coeffM=1 ∧ coeffM*evalM=1 := by decide +kernel

/-- The output polynomial has coefficients A20+A02, A12, A21,
and the same A22 at the two square monomials. -/
def imageM : M := fun p q =>
  if (p=(0,0) ∧ (q=(2,0) ∨ q=(0,2))) ∨ (p=(1,0) ∧ q=(1,2)) ∨
    (p=(0,1) ∧ q=(2,1)) ∨ ((p=(2,0) ∨ p=(0,2)) ∧ q=(2,2)) then 1 else 0

theorem conjugate_star : coeffM*star*evalM=imageM := by decide +kernel

theorem recover (z : V) : coeffM *ᵥ (evalM *ᵥ z)=z := by
  rw [Matrix.mulVec_mulVec,interpolate.2,Matrix.one_mulVec]

theorem evaluate (z : V) : evalM *ᵥ (coeffM *ᵥ z)=z := by
  rw [Matrix.mulVec_mulVec,interpolate.1,Matrix.one_mulVec]

theorem image_coeff (v : V) :
    coeffM *ᵥ (star *ᵥ v) = imageM *ᵥ (coeffM *ᵥ v) := by
  rw [←conjugate_star, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (coeffM*star) evalM coeffM,interpolate.1,Matrix.mul_one]

def kernelPoly (g a b h k : K) : V := fun p =>
  g+a*(p.1.val:K)+b*(p.2.val:K)+h*((p.1.val:K)^2-(p.2.val:K)^2)+
    k*(p.1.val:K)*(p.2.val:K)

/-- The coefficient projector onto the explicit five-parameter kernel. -/
def project : M := fun p q =>
  if p=q ∧ (p=(0,0) ∨ p=(1,0) ∨ p=(0,1) ∨ p=(2,0) ∨ p=(1,1)) then 1
  else if p=(0,2) ∧ q=(2,0) then -1 else 0

/-- Reconstruct the four complementary coefficients from the output. -/
def restore : M := fun p q =>
  if (p=(0,2) ∧ q=(0,0)) ∨ (p=(1,2) ∧ q=(1,0)) ∨
     (p=(2,1) ∧ q=(0,1)) ∨ (p=(2,2) ∧ q=(2,0)) then 1 else 0

theorem projection_identities :
    project+restore*imageM=1 ∧ imageM*project=0 := by decide +kernel

theorem image_zero_iff (v : V) :
    imageM *ᵥ v=0 ↔ project *ᵥ v=v := by
  constructor
  · intro h
    have eq := congrArg (fun m : M => m *ᵥ v) projection_identities.1
    simpa [Matrix.add_mulVec,←Matrix.mulVec_mulVec,h] using eq
  · intro h
    rw [←h,Matrix.mulVec_mulVec,projection_identities.2,Matrix.zero_mulVec]

theorem star_zero_iff (v : V) :
    star *ᵥ v=0 ↔ project *ᵥ (coeffM *ᵥ v)=coeffM *ᵥ v := by
  rw [←image_zero_iff,←image_coeff]
  constructor
  · intro h; rw [h,Matrix.mulVec_zero]
  · intro h
    have eq := congrArg (fun z : V => evalM *ᵥ z) h
    change evalM *ᵥ (coeffM *ᵥ (star *ᵥ v))=evalM *ᵥ (0 : V) at eq
    rwa [evaluate,Matrix.mulVec_zero] at eq

def parameters (g a b h k : K) : V := fun p =>
  !![g,b,-h; a,k,0; h,0,0] p.1 p.2

theorem physical_kernel (g a b h k : K) :
    evalM *ᵥ parameters g a b h k=kernelPoly g a b h k := by
  funext p
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,
      evalM,parameters,kernelPoly] <;> ring_nf

theorem projected_parameters (w : V) :
    project *ᵥ w=parameters (w (0,0)) (w (1,0)) (w (0,1)) (w (2,0)) (w (1,1)) := by
  funext p
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec,dotProduct,project,parameters]

theorem exact_kernel (v : V) : star *ᵥ v=0 ↔
    ∃ g a b h k, v=kernelPoly g a b h k := by
  constructor
  · intro hz
    let w := coeffM *ᵥ v
    have hp : project *ᵥ w=w := (star_zero_iff v).mp hz
    refine ⟨w (0,0),w (1,0),w (0,1),w (2,0),w (1,1),?_⟩
    rw [←physical_kernel,←projected_parameters,hp]
    unfold w
    rw [Matrix.mulVec_mulVec,interpolate.1,Matrix.one_mulVec]
  · rintro ⟨g,a,b,h,k,rfl⟩
    rw [star_zero_iff,←physical_kernel,recover,
      projected_parameters]
    rfl

/-- Five independent coefficients on the kernel. -/
theorem kernel_injective :
    Function.Injective (fun w : Fin 5 → K => kernelPoly (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  intro u v e
  dsimp only at e
  rw [←physical_kernel,←physical_kernel] at e
  have ep := congrArg (fun z : V => coeffM *ᵥ z) e
  change coeffM *ᵥ (evalM *ᵥ _) = coeffM *ᵥ (evalM *ᵥ _) at ep
  rw [recover,recover] at ep
  funext i
  fin_cases i
  · exact congrFun ep (0,0)
  · exact congrFun ep (1,0)
  · exact congrFun ep (0,1)
  · exact congrFun ep (2,0)
  · exact congrFun ep (1,1)

/-- Axial equality at one pivot eliminates exactly three residual classes.
One mixed rectangle, or full axial equality at any other pivot, kills k. -/
def axes (v : V) (p : Cell) := (∀ i, v (i,p.2)=v p) ∧ (∀ j, v (p.1,j)=v p)
def mixed (v : V) := v (1,1)-v (1,0)-v (0,1)+v (0,0)

theorem surviving_axes : ∀ g a b h k : K,
    axes (kernelPoly g a b h k) (0,0) ↔ a=0 ∧ b=0 ∧ h=0 := by unfold axes; decide +kernel

theorem mixed_kernel (g a b h k : K) : mixed (kernelPoly g a b h k)=k := by
  simp [mixed,kernelPoly]
  ring

theorem remaining_rectangle : ∀ g k : K, mixed (kernelPoly g 0 0 0 k)=k := by decide +kernel

theorem second_pivot : ∀ (g k : K) (p : Cell), p≠(0,0) →
    (axes (kernelPoly g 0 0 0 k) p ↔ k=0) := by unfold axes; decide +kernel

theorem all_tests_and_torsor (v : V) (hz : star *ᵥ v=0) (ha : axes v (0,0))
    (hm : mixed v=0) : ∀ p : Cell, v p=v (0,0) := by
  obtain ⟨g,a,b,h,k,rfl⟩ := (exact_kernel v).mp hz
  obtain ⟨rfl,rfl,rfl⟩ := (surviving_axes g a b h k).mp ha
  rw [remaining_rectangle] at hm
  subst k
  simp [kernelPoly]

theorem eight_missing (p : Cell) :
    (Finset.univ.filter (fun q : Cell => star q p≠0)).card=5 ∧
    (Finset.univ.filter (fun q : Cell => star q p=0)).card=4 := by
  revert p; decide +kernel

#print axioms row_column_formula
#print axioms interpolate
#print axioms conjugate_star
#print axioms image_coeff
#print axioms projection_identities
#print axioms image_zero_iff
#print axioms star_zero_iff
#print axioms physical_kernel
#print axioms projected_parameters
#print axioms recover
#print axioms evaluate
#print axioms exact_kernel
#print axioms kernel_injective
#print axioms surviving_axes
#print axioms remaining_rectangle
#print axioms mixed_kernel
#print axioms all_tests_and_torsor
#print axioms second_pivot
#print axioms eight_missing
end OMA.SemiMagicCubes.WholeSquareQuinticCross
