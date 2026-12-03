import WholeSquareMovingUnits
import WholeSquareCommonTwistProjection

/-! Geometric character and differential certificates on the eight-rational-root
ellipse. A jet records the value and first derivative in the parameter n. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadEllipse

def coeff : Fin 8 → ℤ × ℤ × ℤ :=
  ![(26048,26048,-21904),(136456,168424,46546),(113220,178932,45177),
    (103452,80364,-12321),(181596,414252,220335),(195064,418840,221038),
    (140676,1332,-20535),(157048,35224,-2738)]

def root {K : Type*} [CommRing K] (n : K) (i : Fin 8) : K × K :=
  let (a,b,c) := coeff i
  (a*n^2+b*n+c,2*a*n+b)

theorem root_spec (n : ℤ) (i : Fin 8) :
    (root n i).1=WholeSquareMovingUnits.rawRoot n i := by
  fin_cases i <;> rfl

def mul {K : Type*} [CommRing K] (u v : K × K) : K × K :=
  (u.1*v.1,u.2*v.1+u.1*v.2)
def sub {K : Type*} [CommRing K] (u v : K × K) : K × K :=
  (u.1-v.1,u.2-v.2)
def quot {K : Type*} [Field K] (u v : K × K) : K × K :=
  (u.1/v.1,(u.2*v.1-u.1*v.2)/v.1^2)

def cell {K : Type*} [CommRing K] (n : K) (i : Fin 8) : K × K :=
  let q := root n i
  (q.1^3,3*q.1^2*q.2)

def gapProduct {K : Type*} [CommRing K] (n : K) (i j : Fin 8) : K × K :=
  let f := cell n
  mul (mul (sub (f i) (f 0)) (sub (f j) (f i))) (sub (f j) (f 0))

def signature {K : Type*} [CommRing K] (n : K) : Fin 3 → K × K :=
  ![gapProduct n 3 4,gapProduct n 2 6,
    sub ((cell n 4).1+(cell n 6).1,(cell n 4).2+(cell n 6).2) (cell n 0)]

theorem private_zeros :
    signature (1 : ZMod 11) = ![(0,4),(3,0),(9,6)] ∧
    signature (7 : ZMod 11) = ![(3,0),(0,7),(9,5)] ∧
    signature (2 : ZMod 5) = ![(1,0),(1,3),(0,4)] := by
  decide +kernel

/-- All denominators in the packet and its derivative must be units at the
chosen evaluation. Rows and columns both start at root index zero. -/
def axisJet {K : Type*} [Field K] (n : K) (i j : Fin 8) : K × K :=
  quot (sub (cell n i) (cell n 0)) (sub (cell n j) (cell n 0))

def differential {K : Type*} [Field K] (n : K) (theta : K × K) (i j k : Fin 8) : K :=
  let T := quot (mul theta (cell n k)) (cell n j)
  let q := (root n i).1*(root n k).1/(root n j).1^2
  T.2/q^2

def packet {K : Type*} [Field K] (n : K) (horizontal : Bool) : Fin 3 → K :=
  if horizontal then
    let t := axisJet n 3 4
    ![t.2,differential n t 0 3 4,differential n t 2 1 5]
  else
    let t := axisJet n 2 6
    ![t.2,differential n t 0 2 6,differential n t 3 1 7]

def regular (n : ZMod 101) := (∀ i, (root n i).1≠0) ∧
    (cell n 4).1≠(cell n 0).1 ∧ (cell n 6).1≠(cell n 0).1 ∧
    (gapProduct n 3 4).1≠0 ∧ (gapProduct n 2 6).1≠0

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem differential_witness :
    (∀ n ∈ ([0,2,3] : List (ZMod 101)), regular n) ∧
    ∀ axis : Bool, WholeSquareCommonTwistProjection.minor
      (packet (0 : ZMod 101) axis) (packet (2 : ZMod 101) axis)
      (packet (3 : ZMod 101) axis) ≠ 0 := by
  unfold regular; decide +kernel

/-- The incomplete row and column each receive the same extra class W.
The two completed packets and the two incomplete singletons then occupy
four distinct character spaces. -/
def characters : Fin 4 → Fin 3 → ZMod 3 :=
  ![![1,0,0],![0,1,0],![1,0,1],![0,1,1]]

theorem different_characters : Function.Injective characters := by decide +kernel

def bezoutH : List (ZMod 101) := [61,67,87,18,79,18,99,79,5,18,15,47,64,62,19,44,84,52]
def bezoutV : List (ZMod 101) := [6,24,42,65,77,59,27,97,46,51,79,80,42,20,49,44,23,77]
def horner (a : List (ZMod 101)) (n : ZMod 101) := a.foldl (fun x c => x*n+c) 0

/-- The displayed Bezout expression has degree at most 35. Agreement at
all 101 residues therefore determines its reduction as a polynomial. -/
theorem gap_bezout : ∀ n : ZMod 101,
    horner bezoutH n*(gapProduct n 3 4).1 +
    horner bezoutV n*(gapProduct n 2 6).1=1 := by decide +kernel

theorem leading_units :
    let a : Fin 8 → ZMod 101 := fun i => ((coeff i).1 : ZMod 101)^3
    (a 3-a 0)*(a 4-a 3)*(a 4-a 0)=59 ∧ (a 2-a 0)*(a 6-a 2)*(a 6-a 0)=23 := by
  decide +kernel

#print axioms gap_bezout
#print axioms leading_units
#print axioms root_spec
#print axioms private_zeros
#print axioms differential_witness
#print axioms different_characters
end OMA.SemiMagicCubes.WholeSquareSixReadEllipse
