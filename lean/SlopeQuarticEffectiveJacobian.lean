import Mathlib

/-! Boundary sections of the elliptic quartic quotient and their independent reductions. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffectiveJacobian

theorem quartic_to_cubic {F : Type*} [Field F] {a b c d e k y : F}
    (hk : k≠0) (he : 2*e≠0) (h : y^2=e^2+d*k+c*k^2+b*k^3+a*k^4) :
    let X := (2*e*(y+e)+d*k)/k^2
    let V := ((X^2-4*e^2*a)*k-d*X-2*e^2*b)/(2*e)
    V^2 = X^3+c*X^2+(d*b-4*e^2*a)*X+(e^2*b^2+a*d^2-4*e^2*a*c) := by
  let X := (2*e*(y+e)+d*k)/k^2
  have defX : X*k^2=2*e*(y+e)+d*k := div_mul_cancel₀ _ (pow_ne_zero _ hk)
  have f : (X^2-4*e^2*a)*k^2-2*(d*X+2*e^2*b)*k+d^2-4*e^2*X-4*e^2*c=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hk)
    linear_combination (X*k^2-d*k-2*e^2+2*e*y)*defX + 4*e^2*h
  change (((X^2-4*e^2*a)*k-d*X-2*e^2*b)/(2*e))^2=_
  rw [div_pow,div_eq_iff (pow_ne_zero 2 he)]
  change ((X^2-4*e^2*a)*k-d*X-2*e^2*b)^2=
    (X^3+c*X^2+(d*b-4*e^2*a)*X+(e^2*b^2+a*d^2-4*e^2*a*c))*(2*e)^2
  linear_combination (X^2-4*e^2*a)*f

def prime : Fin 4 → ℕ := ![41,67,197,199]
instance (i : Fin 4) : Fact (prime i).Prime := ⟨(by decide +kernel : ∀ i, (prime i).Prime) i⟩
def multiplier : Fin 4 → ℕ := ![4,6,16,16]
def digit : Matrix (Fin 4) (Fin 4) (ZMod 13) := ![![1,0,9,1],![1,11,9,9],![1,1,6,0],![1,2,1,12]]

/-- Model Y²=X³+cX²+BX+C of the quotient at the indicated place. -/
def data (i : Fin 4) :=
  let q : ZMod (prime i) := 1/8
  let r : ZMod (prime i) := 31/182
  let m := fun s : ZMod (prime i) => 6*s*(2-3*s+2*s^2)
  let n := fun s : ZMod (prime i) => -3*s^4
  let d := -3*(m q+m r)
  let c := m q*m r-3*(n q+n r)
  let b := m q*n r+m r*n q
  let a := n q*n r
  let B := d*b-36*a
  let C := 9*b^2+a*d^2-36*a*c
  (q,r,d,c,b,a,B,C)

abbrev Pt (p : ℕ) := Option (ZMod p × ZMod p)

def points (i : Fin 4) : Fin 4 → Pt (prime i) :=
  let (q,r,d,c,b,a,_,_) := data i
  let x0 := d^2/36-c
  let xinf := 18*q^2*r^2
  let image := fun (k y : ZMod (prime i)) =>
    let x := (6*(y+3)+d*k)/k^2
    some (x,((x^2-36*a)*k-d*x-18*b)/6)
  ![some (x0,-(d*x0+18*b)/6),some (xinf,(d*xinf+18*b)/6),
    image 1 (3*(1-q)^2*(1-r)^2),
    image (65624/1147) ((209739/23569)*(74361/9176))]

/-- Chord and tangent addition on the smooth reduction. -/
def addP {p : ℕ} [Fact p.Prime] (c B : ZMod p) : Pt p → Pt p → Pt p
  | none, P => P
  | P, none => P
  | some (x,y),some (u,v) =>
    if x=u ∧ y+v=0 then none else
    let m := if x=u then (3*x^2+2*c*x+B)/(2*y) else (v-y)/(u-x)
    let z := m^2-c-x-u
    some (z,m*(x-z)-y)

def mult {p : ℕ} [Fact p.Prime] (c B : ZMod p) (P : Pt p) : ℕ → Pt p
  | 0 => none
  | n+1 => addP c B P (mult c B P n)

def generator (i : Fin 4) : Pt (prime i) :=
  let nums : Fin 4 → ℕ × ℕ := ![(5,40),(57,32),(62,67),(33,49)]
  some ((nums i).1,(nums i).2)

def onCurve {p : ℕ} (c B C : ZMod p) : Pt p → Prop
  | none => False
  | some (x,y) => y^2=x^3+c*x^2+B*x+C

instance {p : ℕ} (c B C : ZMod p) (P : Pt p) : Decidable (onCurve c B C P) := by
  cases P <;> unfold onCurve <;> infer_instance

theorem reductions : ∀ (i : Fin 4),
    let (_,_,_,c,_,_,B,C) := data i
    c^2*B^2-4*B^3-4*c^3*C-27*C^2+18*c*B*C≠0 ∧
    mult c B (generator i) 13=none ∧ onCurve c B C (generator i) ∧
    ∀ j, onCurve c B C (points i j) ∧
         mult c B (points i j) (multiplier i)=mult c B (generator i) ((digit i j).val) := by
  decide +kernel

theorem independent_digits : IsUnit digit.det := by decide +kernel

#print axioms quartic_to_cubic
#print axioms reductions
#print axioms independent_digits
end OMA.SemiMagicCubes.SlopeQuarticEffectiveJacobian

