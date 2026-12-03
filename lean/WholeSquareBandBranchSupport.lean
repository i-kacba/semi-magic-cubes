import WholeSquarePivotDenominatorEscape
import WholeSquareFourBranchParameter

/-! The exact band compatibility and simple branch contacts for all
independently oriented pairs of distinct rectangles on the eight-root ellipse. -/
namespace OMA.SemiMagicCubes.WholeSquareBandBranchSupport

open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareFourBranchParameter (shifted shifted_homogeneous)
open WholeSquareMovingUnits (rawRoot)

section Field

variable {K : Type*} [Field K]

def bandRatio (a b : Fin 3 → K) (i j : Fin 3) : K := (b i/a i)/(b j/a j)

theorem band_triangle {a b : Fin 3 → K} (ha : ∀ i, a i≠0) (hb : ∀ i, b i≠0)
    (i j k : Fin 3) :
    bandRatio a b i j * bandRatio a b j k = bandRatio a b i k := by
  unfold bandRatio
  field_simp [ha,hb]

theorem band_complement {a b c : Fin 3 → K}
    (ha : ∀ i, a i≠0) (hb : ∀ i, b i≠0) (hc : ∀ i, c i≠0) (i j : Fin 3) :
    bandRatio b c i j = bandRatio a c i j / bandRatio a b i j := by
  unfold bandRatio
  field_simp [ha,hb,hc]

theorem band_row_power {x y z d e : K} (xn : x≠0) (dn : d≠0)
    (hy : y^3-x^3=d) (hz : z^3-x^3=e) :
    (z/x)^3=1+e/d*((y/x)^3-1) := by
  rw [div_pow,div_pow]
  field_simp [xn,dn]
  linear_combination d*hz-e*hy

theorem band_twist {x y d : K} (xn : x≠0) (yn : y≠0) :
    (d/x^3)*(d/y^3)*(d/y^3-d/x^3)=(d/(x^2*y^2))^3*(x^3-y^3) := by
  field_simp [xn,yn]

/-- After the two already observed column steps agree over the first two
rows, the last root is the only further extraction in the band equations. -/
theorem ninth_iff {x y d e : K} (xn : x≠0) (dn : d≠0) (hy : y^3-x^3=d) :
    (∃ z : K, z^3=x^3+e) ↔ (∃ w : K, w^3=1+e/d*((y/x)^3-1)) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z/x,band_row_power xn dn hy (by linear_combination hz)⟩
  · rintro ⟨w,hw⟩
    refine ⟨x*w,?_⟩
    rw [mul_pow,hw,div_pow]
    field_simp [xn,dn]
    linear_combination e*hy

theorem pair_parameter {a b c d : K} (bn : b≠0) (dn : d≠0) :
    (1-a/b)*(1-c/d)=((b-a)*(d-c))/(b*d) := by
  field_simp [bn,dn]

theorem cube_pair {u v w z : K} (vn : v≠0) (zn : z≠0) :
    (1-(u/v)^3)*(1-(w/z)^3)=((v^3-u^3)*(z^3-w^3))/(v^3*z^3) := by
  rw [div_pow,div_pow]
  exact pair_parameter (pow_ne_zero 3 vn) (pow_ne_zero 3 zn)

end Field

abbrev I := Fin 3
abbrev Rectangle := Fin 9

private def edge : Fin 3 → I × I := ![(0,1),(0,2),(1,2)]

def rows (e : Rectangle) : I × I := edge (Fin.ofNat 3 (e.val/3))
def cols (e : Rectangle) : I × I := edge (Fin.ofNat 3 (e.val%3))

/-- The order on the pair is numerator first, denominator second. -/
def products {R : Type*} [Mul R] (F : I → I → R) (e : Rectangle) (flip : Bool) : R×R :=
  let i := (rows e).1
  let k := (rows e).2
  let j := (cols e).1
  let l := (cols e).2
  let a := F i j * F k l
  let b := F i l * F k j
  if flip then (b,a) else (a,b)

def pairParts {R : Type*} [CommRing R] (F : I → I → R) (e f : Rectangle)
    (a b : Bool) : R×R :=
  let p := products F e a
  let q := products F f b
  ((p.2-p.1)*(q.2-q.1),p.2*q.2)

theorem parts_of_cube_grid {g : I → I → ℚ} (e f : Rectangle) (a b : Bool)
    (p : (products g e a).2≠0) (q : (products g f b).2≠0) :
    let F := fun i j => g i j^3
    let x := products g e a
    let y := products g f b
    (1-(x.1/x.2)^3)*(1-(y.1/y.2)^3) = (pairParts F e f a b).1/(pairParts F e f a b).2 := by
  have P (i : Rectangle) (o : Bool) :
      products (fun a b => g a b^3) i o =
        ((products g i o).1^3,(products g i o).2^3) := by
    cases o <;> simp [products,mul_pow]
  dsimp only [pairParts]
  rw [P,P]
  exact cube_pair p q

theorem cover_value {N W : ℚ} (wn : W≠0) (h₁ : N+4*W≠0) (h₂ : 5*W-N≠0) :
    shifted (N/W) = ((N+W)*(2*W-N))/((N+4*W)*(5*W-N)) :=
  shifted_homogeneous wn h₁ h₂

structure Contact where
  p : ℕ
  n : ℤ
  r : ℤ
  d : ℤ

/-- Lexicographic `e<f`, then two independent orientation bits. -/
private def contactData : Array Contact := #[
  ⟨19,8,5,18⟩, ⟨17,16,2,13⟩, ⟨17,6,5,13⟩, ⟨23,13,5,1⟩,
  ⟨17,6,5,15⟩, ⟨19,9,5,11⟩, ⟨17,6,2,2⟩, ⟨17,6,-1,16⟩,
  ⟨19,9,5,8⟩, ⟨17,6,2,6⟩, ⟨17,16,5,14⟩, ⟨23,5,2,11⟩,
  ⟨23,5,-4,5⟩, ⟨23,2,-1,19⟩, ⟨23,8,5,8⟩, ⟨23,0,-4,22⟩,
  ⟨17,16,-1,14⟩, ⟨17,6,2,8⟩, ⟨23,9,5,3⟩, ⟨23,0,-1,14⟩,
  ⟨17,6,-4,16⟩, ⟨19,8,5,1⟩, ⟨17,16,2,10⟩, ⟨17,16,-1,12⟩,
  ⟨17,6,-1,13⟩, ⟨17,16,2,6⟩, ⟨23,1,5,3⟩, ⟨23,1,2,8⟩,
  ⟨23,6,-4,19⟩, ⟨23,2,-1,17⟩, ⟨23,0,-1,11⟩, ⟨23,12,-4,17⟩,
  ⟨19,4,5,18⟩, ⟨23,0,-1,3⟩, ⟨17,16,-1,16⟩, ⟨17,16,5,16⟩,
  ⟨23,5,-4,5⟩, ⟨23,2,2,16⟩, ⟨23,3,2,16⟩, ⟨23,5,-4,11⟩,
  ⟨17,16,-1,13⟩, ⟨13,3,-4,8⟩, ⟨19,4,5,17⟩, ⟨13,3,-4,5⟩,
  ⟨17,16,2,5⟩, ⟨13,3,-4,7⟩, ⟨19,4,5,16⟩, ⟨13,3,-4,6⟩,
  ⟨23,2,-4,3⟩, ⟨17,16,5,11⟩, ⟨23,1,5,3⟩, ⟨17,6,2,5⟩,
  ⟨23,9,-1,9⟩, ⟨17,16,-4,11⟩, ⟨17,6,5,12⟩, ⟨23,10,-1,17⟩,
  ⟨17,6,-1,12⟩, ⟨17,6,-4,15⟩, ⟨23,2,2,14⟩, ⟨23,0,5,14⟩,
  ⟨23,1,2,22⟩, ⟨23,9,5,3⟩, ⟨17,6,5,9⟩, ⟨17,16,2,8⟩,
  ⟨19,4,2,5⟩, ⟨13,3,-4,9⟩, ⟨19,4,5,13⟩, ⟨13,3,-4,6⟩,
  ⟨19,4,2,6⟩, ⟨13,3,-4,8⟩, ⟨17,6,5,8⟩, ⟨13,3,-4,7⟩,
  ⟨23,0,-1,16⟩, ⟨23,2,2,14⟩, ⟨23,3,2,14⟩, ⟨23,6,-4,19⟩,
  ⟨23,6,5,5⟩, ⟨17,6,-4,15⟩, ⟨23,1,2,16⟩, ⟨17,6,2,7⟩,
  ⟨23,2,-1,11⟩, ⟨23,3,5,17⟩, ⟨23,10,2,7⟩, ⟨23,5,5,11⟩,
  ⟨17,6,-1,6⟩, ⟨13,8,-4,1⟩, ⟨19,7,5,11⟩, ⟨13,8,-4,12⟩,
  ⟨23,0,-4,3⟩, ⟨17,6,-4,9⟩, ⟨17,6,-4,7⟩, ⟨23,6,-4,15⟩,
  ⟨19,7,5,15⟩, ⟨23,11,2,16⟩, ⟨17,6,-1,10⟩, ⟨17,6,5,10⟩,
  ⟨17,6,2,1⟩, ⟨13,8,-4,9⟩, ⟨19,7,5,7⟩, ⟨13,8,-4,4⟩,
  ⟨17,16,-1,9⟩, ⟨17,6,-1,15⟩, ⟨23,2,-1,16⟩, ⟨23,0,-1,18⟩,
  ⟨7,2,2,5⟩, ⟨7,2,-4,4⟩, ⟨7,2,-4,2⟩, ⟨13,8,5,12⟩,
  ⟨19,7,2,1⟩, ⟨19,7,5,14⟩, ⟨13,8,-4,6⟩, ⟨13,8,-4,4⟩,
  ⟨7,2,2,2⟩, ⟨7,2,-4,3⟩, ⟨7,2,-4,5⟩, ⟨13,3,5,5⟩,
  ⟨17,6,2,6⟩, ⟨23,1,-1,3⟩, ⟨23,5,-4,3⟩, ⟨17,6,2,2⟩,
  ⟨23,14,5,5⟩, ⟨23,3,5,9⟩, ⟨17,6,-1,15⟩, ⟨17,6,5,5⟩,
  ⟨17,6,2,6⟩, ⟨7,2,-4,5⟩, ⟨7,2,-4,2⟩, ⟨13,3,5,10⟩,
  ⟨7,2,2,5⟩, ⟨7,2,-4,2⟩, ⟨7,2,-4,4⟩, ⟨13,3,5,5⟩,
  ⟨19,7,2,5⟩, ⟨13,8,-4,1⟩, ⟨17,16,5,6⟩, ⟨13,8,-4,9⟩,
  ⟨23,0,-4,6⟩, ⟨23,2,5,17⟩, ⟨23,0,5,19⟩, ⟨23,11,5,8⟩,
  ⟨7,2,2,2⟩, ⟨7,2,-4,5⟩, ⟨7,2,-4,3⟩, ⟨13,8,5,12⟩
]

def sample (e f : Rectangle) (a b : Bool) : Contact :=
  let i := e.val
  let j := f.val
  let k := 4*(i*(17-i)/2+(j-i-1)) + (if a then 2 else 0) + (if b then 1 else 0)
  (contactData[k]?).getD ⟨0,0,0,0⟩

def contact (e f : Rectangle) (a b : Bool) (r n : ℤ) : ℤ :=
  let P := pairParts (ellipse n) e f a b
  P.1-r*P.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_contacts : ∀ e f : Rectangle, e<f → ∀ a b : Bool,
    let w := sample e f a b
    let p : ℤ := w.p
    w.p.Prime ∧ 5<p ∧ (w.r = -4 ∨ w.r = -1 ∨ w.r = 2 ∨ w.r = 5) ∧
    (∀ i j : I, ellipse w.n i j % p ≠ 0) ∧
    contact e f a b w.r w.n % p=0 ∧
    (contact e f a b w.r (w.n+p)-contact e f a b w.r w.n) % (p^2)=p*w.d ∧
    0<w.d ∧ w.d<p := by
  intro e
  fin_cases e <;> decide +kernel

/-- On the eight-root chart the omitted corner lies in precisely four
rectangles. The other five give ten unordered pairs and forty orientations. -/
def observed (e : Rectangle) : Prop :=
  (rows e).2 ≠ 2 ∨ (cols e).2 ≠ 2

instance (e : Rectangle) : Decidable (observed e) := by unfold observed; infer_instance

theorem observed_count :
    (Finset.univ.filter (fun e : Rectangle => observed e)).card = 5 ∧
    (Finset.univ.filter (fun p : Rectangle × Rectangle => p.1 < p.2 ∧
      observed p.1 ∧ observed p.2)).card = 10 := by
  decide +kernel

/-- Every branch function is a unit at a generic point of the missing-corner
divisor. This additive specialization checks the required nonvanishing. -/
def missingSample (i j : I) : ℤ := ![100,101,0] i + ![103,109,0] j

theorem missing_sample : missingSample 2 2=0 ∧
    ∀ i j : I, (i,j)≠(2,2) → missingSample i j≠0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem missing_units : ∀ e f : Rectangle, e<f → ∀ a b : Bool,
    let P := pairParts missingSample e f a b
    (P.1+P.2)*(2*P.2-P.1)*(P.1+4*P.2)*(5*P.2-P.1) ≠ 0 := by
  intro e
  fin_cases e <;> decide +kernel

/-- A simple zero of the ellipse's missing value, with eight unit cells. -/
theorem ellipse_missing_contact :
    (71:ℕ).Prime ∧ ellipse 40 2 2 % 71=0 ∧
      (ellipse 111 2 2-ellipse 40 2 2) % (71^2)=71*7 ∧
      ∀ i j : I, (i,j)≠(2,2) → ellipse 40 i j % 71≠0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ellipse_missing_contact_units : ∀ e f : Rectangle, e<f → ∀ a b : Bool,
    let P := pairParts (ellipse 40) e f a b
    ((P.1+P.2)*(2*P.2-P.1)*(P.1+4*P.2)*(5*P.2-P.1)) % 71 ≠ 0 := by
  intro e
  fin_cases e <;> decide +kernel

/-- In additive notation for a multiplicative group, a unit relation in
the cyclic Kummer kernel descends to the original group. -/
theorem unit_class_descends {G : Type*} [AddCommGroup G]
    (ord : G →+ ℤ) {f m c : G} {k : ℤ} (vf : ord f=0) (vm : ord m=1)
    (h : f=k•m+(3:ℤ)•c) : ∃ t : G, f=(3:ℤ)•t := by
  have e := congrArg ord h
  simp only [map_add,map_zsmul,zsmul_eq_mul,vf,vm,mul_one] at e
  norm_num at e
  have key : k=3*(-ord c) := by linarith
  refine ⟨(-ord c)•m+c,?_⟩
  rw [h,key,mul_smul,smul_add]

/-- In characteristic five the missing sextic splits into three quadratic
factors after adjoining the cube roots of two. -/
theorem missing_mod_five (n : ℤ) :
    let t : ZMod 5 := n
    (ellipse n 2 2 : ZMod 5)=2*(t^2+2*t)^3-(3*t^2+3*t+1)^3 := by
  have coeff : (181596:ZMod 5)=1 ∧ (414252:ZMod 5)=2 ∧ (220335:ZMod 5)=0 ∧
      (140676:ZMod 5)=1 ∧ (1332:ZMod 5)=2 ∧ (20535:ZMod 5)=0 ∧
      (26048:ZMod 5)=3 ∧ (21904:ZMod 5)= -1 := by decide
  obtain ⟨a,b,c,d,e,f,g,h⟩ := coeff
  simp [ellipse,rawRoot]
  simp only [a,b,c,d,e,f,g,h,sub_neg_eq_add]
  ring

theorem mod_five_discriminants {F : Type*} [Field F] (h5 : (5:F)=0)
    {l : F} (h : l^3=2) : 4*l^2-8*l-3≠0 := by
  intro d
  have fact : (l-3)*(l^2+3*l+4)=0 := by linear_combination h-(l+2)*h5
  rcases mul_eq_zero.mp fact with e | e
  · rw [sub_eq_zero.mp e] at d
    exact one_ne_zero (show (1:F)=0 by linear_combination 2*h5-d)
  · exact one_ne_zero (show (1:F)=0 by linear_combination d-4*e+(4*l+4)*h5)

#print axioms band_triangle
#print axioms band_complement
#print axioms band_row_power
#print axioms band_twist
#print axioms ninth_iff
#print axioms pair_parameter
#print axioms cube_pair
#print axioms parts_of_cube_grid
#print axioms cover_value
#print axioms all_contacts
#print axioms observed_count
#print axioms missing_sample
#print axioms missing_units
#print axioms ellipse_missing_contact
#print axioms ellipse_missing_contact_units
#print axioms unit_class_descends
#print axioms missing_mod_five
#print axioms mod_five_discriminants
end OMA.SemiMagicCubes.WholeSquareBandBranchSupport
