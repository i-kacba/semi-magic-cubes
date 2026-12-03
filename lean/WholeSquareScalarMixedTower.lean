import WholeSquareScalarCharacters

/-! Further Kummer characters on the nonsplit exact Vandermonde surface.
The nine digits below are ordered by rows of mixed planes. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarMixedTower
open WholeSquareDirectionCharacters (F)
abbrev I := Fin 3
abbrev M := I → I → F

def row (w : M) (i : I) := w i 0+w i 1+w i 2
def col (w : M) (j : I) := w 0 j+w 1 j+w 2 j
def charge (w : M) := row w 0+row w 1+row w 2
def defect (w : M) (i j : I) := 2*w i j+w (i+1) (j+1)+w (i+1) (j+2)+
  w (i+2) (j+1)+w (i+2) (j+2)

theorem defect_margins (w : M) (i j : I) :
    defect w i j=charge w-row w i-col w j := by
  have tr (z : F) : 3*z=0 := by rw [show (3:F)=0 by decide,zero_mul]
  fin_cases i <;> fin_cases j <;> dsimp [defect,charge,row,col] <;>
    first | linear_combination tr (w 0 0) | linear_combination tr (w 0 1) |
      linear_combination tr (w 0 2) | linear_combination tr (w 1 0) |
      linear_combination tr (w 1 1) | linear_combination tr (w 1 2) |
      linear_combination tr (w 2 0) | linear_combination tr (w 2 1) |
      linear_combination tr (w 2 2)

theorem unramified_iff (w : M) (total : charge w=0) :
    (∀ i j,defect w i j=0) ↔ ∃ k : F,(∀ i,row w i=k) ∧ (∀ j,col w j= -k) := by
  constructor
  · intro h
    have e (i j : I) : row w i+col w j=0 := by
      have t := h i j
      rw [defect_margins,total] at t
      linear_combination -t
    refine ⟨row w 0,fun i => ?_,fun j => ?_⟩
    · linear_combination e i 0-e 0 0
    · linear_combination e 0 j
  · rintro ⟨k,a,b⟩ i j
    rw [defect_margins,total,a,b]; ring

/-- All 3-power roots built from these same mixed functions reduce to
exponent three if the original simple branch order is three. -/
theorem power_reduction {m z : ℕ} (h : 3^(m+1) ∣ 3*z) : 3^m ∣ z := by
  rw [pow_succ,mul_comm (3^m) 3] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h

/-- A fixed margin vector is specified by four free entries in the
upper left block. -/
theorem margins_injective {w v : M} (r : ∀ i,row w i=row v i) (c : ∀ j,col w j=col v j)
    (a : w 0 0=v 0 0) (b : w 0 1=v 0 1) (d : w 1 0=v 1 0) (e : w 1 1=v 1 1) :
    w=v := by
  have x := r 0; have y := r 1; have p := c 0; have q := c 1; have l := r 2
  unfold row at x y l
  unfold col at p q
  rw [a,b] at x
  rw [d,e] at y
  rw [a,d] at p
  rw [b,e] at q
  have f : w 0 2=v 0 2 := by linear_combination x
  have g : w 1 2=v 1 2 := by linear_combination y
  have h : w 2 0=v 2 0 := by linear_combination p
  have i : w 2 1=v 2 1 := by linear_combination q
  rw [h,i] at l
  have j : w 2 2=v 2 2 := by linear_combination l
  funext k n
  fin_cases k <;> fin_cases n <;> assumption

theorem matching_defect : ∀ (p : Fin 6) (i j : I),
    defect (fun k l => if WholeSquareDirectionCharacters.ppm p k=l then 1 else 0) i j=1 := by
  decide +kernel

/-- The anticanonical quadric section in its two degree-three ruling maps. -/
theorem residual_branch {K : Type*} [Field K] {R v : K}
    (away : R^2≠1) (zero : R+v^3=0) : 1+R*v^3≠0 := by
  intro pole
  apply away
  linear_combination R*zero-pole

/-- Direct finite certificate for the residual interpolation sequence.
Each projective character has total digit sum divisible by three. -/
def jet (s : ℕ) := s/3-1

def cert (a b c d e f g h i : Fin 3) : Bool := Id.run do
  let a := a.val
  let b := b.val
  let c := c.val
  let d := d.val
  let e := e.val
  let f := f.val
  let g := g.val
  let h := h.val
  let i := i.val
  let u := a+b+c+d+e+f+g+h+i
  if u%3≠0 then return true
  let n := u/3
  let m := [jet (a+e+f+h+i),jet (b+d+f+g+i),jet (c+d+e+g+h),
    jet (d+b+c+h+i),jet (e+a+c+g+i),jet (f+a+b+g+h),
    jet (g+b+c+e+f),jet (h+a+c+d+f),jet (i+a+b+d+e)]
  let s := m.sum
  let dd := m.count 2
  if n≤1 then return s==0
  if n==2 then
    let matching := [max a (max b c),max d (max e f),max g (max h i),
      max a (max d g),max b (max e h),max c (max f i)].all (·==2)
    return dd==0 && (s≤1 || (matching && s==3))
  return s<6*(n-2) && (n != 3 || dd≤1) && (n != 4 || dd≤2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem interpolation_table : ∀ a b c d e f g h i : Fin 3,cert a b c d e f g h i=true := by
  decide +kernel

theorem linear_budget (n : ℕ) : jet n≤2 ↔ n<12 := by unfold jet; omega

def affine (a b k i j : F) := a*i+b*j+k

private theorem triple_table : ∀ x y z : F,x+y+z=0 → ∀ i : Fin 3,
    (if i=0 then x else if i=1 then y else z)=x+(y-x)*(i.val : F) := by decide +kernel

theorem affine_margins (f : Fin 3 → F) (zero : f 0+f 1+f 2=0) (i : Fin 3) :
    f i=f 0+(f 1-f 0)*(i.val : F) := by
  have h := triple_table (f 0) (f 1) (f 2) zero i
  fin_cases i <;> exact h

theorem affine_defect (w : M) (zero : charge w=0) :
    ∃ a b k : F,∀ i j,defect w i j=affine a b k (i.val : F) (j.val : F) := by
  have cz : col w 0+col w 1+col w 2=0 := by
    unfold charge row at zero
    unfold col
    linear_combination zero
  refine ⟨-(row w 1-row w 0),-(col w 1-col w 0),-row w 0-col w 0,fun i j => ?_⟩
  rw [defect_margins,zero]
  unfold affine
  linear_combination -affine_margins (row w) zero i-affine_margins (col w) cz j

/-- All affine forms vanishing on a given affine line are proportional.
This is the relative étale test after a first nonconstant mixed radical. -/
theorem one_more_ratio : ∀ a b k x y z : F,(a≠0 ∨ b≠0) →
    ((∀ i j : F,affine a b k i j=0 → affine x y z i j=0) ↔
      ∃ t : F,x=t*a ∧ y=t*b ∧ z=t*k) := by decide +kernel

/-- Above a marked crossing, (1,3−t) kills the first inertia but
retains a second pure mixed radical. At t=0 use the generic divisor. -/
theorem residual_valuations : ∀ t d : F,d≠0 →
    ∃ g : F,t+g=0 ∧ d+0*g≠0 := by decide +kernel

theorem absolute_intersection (x u z : ℚ) :
    (3*(1+x*u)^2+(x*z)^2/4)-(3+x^2/4)=x*(6*u+x*(3*u^2+(z^2-1)/4)) := by ring

/-- Valuation digits of all six physical score products have a common
margin. This is the row and column product formula modulo cubes. -/
def commonMargin (w : M) := (∀ i,row w i=row w 0) ∧ (∀ j,col w j=row w 0)
instance (w : M) : Decidable (commonMargin w) := by unfold commonMargin; infer_instance

def lineDigits (i : I) (a b c : F) (transpose : Bool) : M := fun m n =>
  let x := if transpose then n else m
  let y := if transpose then m else n
  if x=i then (if y=0 then a else if y=1 then b else c) else 0

theorem single_line_neutral : ∀ i : I,∀ a b c : F,∀ tr : Bool,
    commonMargin (lineDigits i a b c tr) → a=0 ∧ b=0 ∧ c=0 := by decide +kernel

def centerDigits (k s extra : F) (i j : Fin 2) : M := fun m n =>
  if m=2 ∧ n=2 then s else if m=2 ∨ n=2 then 0 else
    k+(if m.val=i.val ∧ n.val=j.val then extra else 0)

def horizontalDigit (w : M) := w 0 0+w 1 1+w 2 2

theorem unequal_depth : ∀ k s : F,
    let w := centerDigits k s 0 0 0
    commonMargin w → s=2*k ∧ horizontalDigit w=k ∧ horizontalDigit w+row w 0=0 := by
  decide +kernel

theorem equal_depth : ∀ k extra : F,∀ i j : Fin 2,
    commonMargin (centerDigits k k extra i j) → k=0 ∧ extra=0 := by decide +kernel

/-- At good residue characteristic the four repeated-pair slopes are
distinct for z other than 0,1,-1. Two cannot cancel the same unit. -/
theorem four_slopes {K : Type*} [Field K] {z : K}
    (two : (2:K)≠0) (nz : z≠0) (plus : z+1≠0) (minus : z-1≠0) :
    z+1≠z-1 ∧ z+1≠-z+1 ∧ z+1≠-z-1 ∧ z-1≠-z+1 ∧ z-1≠-z-1 ∧ -z+1≠-z-1 := by
  have z2 := mul_ne_zero two nz
  have p2 := mul_ne_zero two plus
  have m2 := mul_ne_zero two minus
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h
  · apply two; linear_combination h
  · apply z2; linear_combination h
  · apply p2; linear_combination h
  · apply m2; linear_combination h
  · apply z2; linear_combination h
  · apply two; linear_combination h

/-- The extra divisor is the Fourier quadric G through all nine
centers, tangent at the singleton. The second blowup corresponds to
that infinitely near point. The table bounds both residual sequences. -/
def absoluteTable (a b c d t k : Fin 3) : Bool := Id.run do
  if k.val=0 then return true
  let ks := List.finRange 3
  let us := fun (i : Fin 3) => if i=0 then 0 else if i=1 then a.val else b.val
  let vs := fun (j : Fin 3) => if j=0 then c.val else if j=1 then d.val
    else (12-(a.val+b.val+c.val+d.val))%3
  let w := fun (i j : Fin 3) => (us i+vs j+
    t.val*((if i=j then 1 else 0)+(if i=0 then 1 else 0))+
    k.val*((if i=0 ∧ j=0 then 1 else 0)+(if j=0 then 2 else 0)))%3
  let mut mass := 2*k.val
  let mut trace := 0
  let mut residual := 0
  let mut doubles := 0
  for i in ks do
    for j in ks do
      let x := w i j
      mass := mass+x
      let s₁ := k.val+x+w (i+1) (j+1)+w (i+1) (j+2)+w (i+2) (j+1)+w (i+2) (j+2)
      let m := jet s₁
      let infinitelyNear := jet (s₁%3+x+k.val)
      let primary := if m=0 then infinitelyNear else m
      trace := trace+m+infinitelyNear
      residual := residual+(primary-1)
      if primary≥3 then doubles := doubles+1
  let n := mass/3
  if mass%3!=0 then return false
  if n≤2 then return trace==0
  let special := a.val==1 && b.val==1 && c.val==0 && d.val==2 && t.val==0 && k.val==2
  let traceOK := trace<6*(n-2) || (special && n==4 && trace==12)
  let residualOK := match n with
    | 3 => residual≤1
    | 4 => residual≤2 && doubles==0
    | 5 => doubles==0
    | _ => doubles≤1 || (residual<6*(n-4) && (n≥7 || doubles≤2))
  return traceOK && residualOK

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem absolute_interpolation : ∀ a b c d t k : Fin 3,absoluteTable a b c d t k=true := by
  decide +kernel

#print axioms absolute_interpolation
#print axioms single_line_neutral
#print axioms unequal_depth
#print axioms equal_depth
#print axioms four_slopes
#print axioms affine_margins
#print axioms affine_defect
#print axioms one_more_ratio
#print axioms residual_valuations
#print axioms absolute_intersection
#print axioms defect_margins
#print axioms unramified_iff
#print axioms power_reduction
#print axioms margins_injective
#print axioms matching_defect
#print axioms residual_branch
#print axioms interpolation_table
#print axioms linear_budget
end OMA.SemiMagicCubes.WholeSquareScalarMixedTower
