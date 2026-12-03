import SlopeQuarticEffectiveJacobian
import SlopeQuarticFibers

/-! A positive two-row strip with four independent elliptic reductions and a
marked point reducing into the tame cubic ramification at eleven. -/
namespace OMA.SemiMagicCubes.SlopeQuarticEffectivePrym
open OMA.SemiMagicCubes.SlopeQuarticEffectiveJacobian

abbrev D0 : ℚ := 1330

-- Positive columns as rational multiples on y³−x³=1330.
def rqAdd (P Q : ℚ × ℚ) : ℚ × ℚ :=
  let (x,y) := P
  let (u,v) := Q
  let m := if x=u then 3*x^2/(2*y) else (v-y)/(u-x)
  let t := m^2-x-u
  (t,m*(x-t)-y)

def column (j : Fin 3) : ℚ × ℚ :=
  let a := (12*D0/(11-1),36*D0*(1+11)/(11-1))
  let b := rqAdd a a
  let d := rqAdd b b
  let g := rqAdd (rqAdd a b) d
  let (x,y) := (![a,d,g] : Fin 3 → ℚ × ℚ) j
  ((y-36*D0)/(6*x),(y+36*D0)/(6*x))

def root (j : Fin 3) (side : Bool) : ℚ := if side then (column j).1 else (column j).2
def sl (side : Bool) := (root 1 side-root 0 side)/(root 2 side-root 0 side)
def ratio := (root 2 true^3-root 0 true^3)/(root 1 true^3-root 0 true^3)
def ordinate (side : Bool) :=
  let s := sl side
  6*(ratio*s-1)*root 0 side/(root 2 side-root 0 side)+3*(ratio*s^2-1)

theorem physical :
    (∀ j, (column j).2^3-(column j).1^3=D0) ∧
    (∀ side, 0<root 0 side ∧ root 0 side<root 1 side ∧ root 1 side<root 2 side) ∧
    0<sl false ∧ sl false<sl true ∧ sl true<1 ∧ (sl true)^3<sl false := by decide +kernel

theorem cube_lift :
    (∀ side, SlopeQuarticFibers.OnBranch ratio (sl side) (ordinate side)) ∧
    (root 2 true-root 0 true)^3 * SlopeQuarticFibers.firstGap ratio (sl true) (ordinate true)=
    (root 2 false-root 0 false)^3 * SlopeQuarticFibers.firstGap ratio (sl false) (ordinate false) := by
  dsimp only [SlopeQuarticFibers.OnBranch]
  decide +kernel

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def red (p : ℕ) [Fact p.Prime] (z : ℚ) : ZMod p := (z.num : ZMod p)/(z.den : ZMod p)
def discr {p : ℕ} (k s : ZMod p) := -3+6*s*(2-3*s+2*s^2)*k-3*s^4*k^2

theorem tame_mark :
    (∀ v ∈ [sl true,sl false,ratio,ordinate true,ordinate false], ¬11∣v.den) ∧
    red 11 (sl true)=8 ∧ red 11 (sl false)=6 ∧ red 11 ratio=7 ∧
    red 11 (ordinate true)=1 ∧ red 11 (ordinate false)=2 ∧
    (7:ZMod 11)*8=1 ∧ (1:ZMod 11)=3*(1-8) ∧
    (∀ s ∈ ([8,6] : List (ZMod 11)), s*(1-s)*(s^2-s+1)≠0) ∧
    (8:ZMod 11)^4≠6^4 ∧
    (∀ k : ZMod 11, ¬(discr k 8=0 ∧ discr k 6=0)) ∧
    discr ((1:ZMod 11)/8) 6≠0 ∧ discr ((1:ZMod 11)/6) 8≠0 := by decide +kernel

def places : Fin 4 → ℕ := ![239,401,761,857]
instance (i : Fin 4) : Fact (places i).Prime := ⟨(by decide +kernel : ∀ i, (places i).Prime) i⟩
def hmul : Fin 4 → ℕ := ![20,32,60,64]
def digits : Matrix (Fin 4) (Fin 4) (ZMod 13) :=
  ![![1,7,10,4],![1,5,9,6],![1,8,7,6],![1,5,3,10]]

def reducedValue (i : Fin 4) : Fin 4 → ZMod (places i) :=
  let v : Fin 4 → Fin 4 → ℕ :=
    ![![3,135,80,227],![348,304,346,199],![164,459,500,740],![419,720,820,322]]
  fun j => (v i j : ℕ)

theorem reduce_mark : ∀ i : Fin 4,
    let p := places i
    (∀ v ∈ [sl true,sl false,ratio,ordinate true,ordinate false], ¬p∣v.den) ∧
    red p (sl true)=reducedValue i 0 ∧ red p (sl false)=reducedValue i 1 ∧
    red p ratio=reducedValue i 2 ∧ red p (ordinate true * ordinate false)=reducedValue i 3 := by
  decide +kernel

def roster (i : Fin 4) :=
  let p := places i
  let q := reducedValue i 0
  let r := reducedValue i 1
  let k := reducedValue i 2
  let w := reducedValue i 3
  let m := fun s : ZMod p => 6*s*(2-3*s+2*s^2)
  let n := fun s : ZMod p => -3*s^4
  let d := -3*(m q+m r)
  let c := m q*m r-3*(n q+n r)
  let b := m q*n r+m r*n q
  let a := n q*n r
  let B := d*b-36*a
  let C := 9*b^2+a*d^2-36*a*c
  let x0 := d^2/36-c
  let xinf := 18*q^2*r^2
  let img := fun (k y : ZMod p) =>
    let x := (6*(y+3)+d*k)/k^2
    some (x,((x^2-36*a)*k-d*x-18*b)/6)
  let pts : Fin 4 → Pt p :=
    ![some (x0,-(d*x0+18*b)/6),some (xinf,(d*xinf+18*b)/6),
      img 1 (3*(1-q)^2*(1-r)^2),img k w]
  (c,B,C,pts)

def gen (i : Fin 4) : Pt (places i) :=
  let pair : Fin 4 → ℕ × ℕ := ![(83,227),(321,260),(389,45),(443,216)]
  some ((pair i).1,(pair i).2)

theorem four_reductions : ∀ i : Fin 4,
    let (c,B,C,pts) := roster i
    reducedValue i 2≠0 ∧
    c^2*B^2-4*B^3-4*c^3*C-27*C^2+18*c*B*C≠0 ∧
    mult c B (gen i) 13=none ∧ onCurve c B C (gen i) ∧
    ∀ j, onCurve c B C (pts j) ∧ mult c B (pts j) (hmul i)=mult c B (gen i) ((digits i j).val) := by
  decide +kernel

theorem independent : IsUnit digits.det := by decide +kernel

#print axioms physical
#print axioms cube_lift
#print axioms tame_mark
#print axioms reduce_mark
#print axioms four_reductions
#print axioms independent
end OMA.SemiMagicCubes.SlopeQuarticEffectivePrym

