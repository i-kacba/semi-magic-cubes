import WholeSquareAffineJointCollision
import WholeSquareRectangleCofactorCover
import WholeSquareInertSecantCofactor

/-! An obstruction in the full primary cofactor valuation budget, in units of log Z / 66.
Pairs are indexed by their omitted node. The p-adic interpretations of the
finite residue tests are given in WholeSquarePaidPacketCone.md. -/
namespace OMA.SemiMagicCubes.WholeSquarePaidPacketCone

open ResearchClaims
open scoped Matrix
abbrev I := Fin 3

structure Packet where
  gap : Bool → I → ℕ := fun _ _ => 0
  step : Bool → I → I → ℕ := fun _ _ _ => 0
  box : Grid ℕ := fun _ _ => 0
  affine : Bool → I → ℕ := fun _ _ => 0
  root : Grid ℕ := fun _ _ => 0
  mixed : Grid ℕ := fun _ _ => 0
  det : ℕ := 0
  mixedDet : ℕ := 0
  inert : Bool := false

def line : Packet where
  gap a i := if a = false ∨ i = 2 then 3 else 0
  step a i j := if a then if i = 2 then 1 else 0 else if j = 2 then 3 else 1
  box _ j := if j = 2 then 2 else 1
  affine a i := if a then if i = 2 then 2 else 4 else 1
  root _ j := if j = 2 then 0 else 1
  mixed _ _ := 1
  det := 2
  mixedDet := 2
  inert := true

def splitGap (a : Bool) (i : I) := if a = false ∧ i = 2 then 1 else (0 : ℕ)
def distinct : Packet where
  gap := splitGap
  step a i j := if a = false ∧ i = 2 ∧ j = 0 then 1 else 0
def repeated : Packet where
  gap := splitGap
  box i j := if i = 2 ∧ j = 2 then 1 else 0
def stripe : Packet where
  gap := splitGap
  box i _ := if i = 2 then 1 else 0
  affine := splitGap
  det := 1
def crossing : Packet where
  gap _ i := if i = 1 then 1 else 0
  step _ i j := if i = 1 ∧ j = 0 then 1 else 0
  box i j := if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0
def offMixedDet : Packet where
  mixedDet := 1
def offRoot : Packet where
  root i j := if i = 0 ∧ j = 0 then 1 else 0
def offMixed : Packet where
  mixed i j := if i = 2 ∧ j = 2 then 1 else 0

def pair : I → I × I := ![(1,2), (0,2), (0,1)]
def diff {R : Type} [Ring R] (g : Grid R) (i j : I) := g (pair i).2 j - g (pair i).1 j
def trans {R : Type} (g : Grid R) : Grid R := fun i j => g j i
def along {R : Type} (g : Grid R) (a : Bool) : Grid R := if a then trans g else g
def mixed {R : Type} [Ring R] (g : Grid R) (i j : I) :=
  diff g i (pair j).2 - diff g i (pair j).1
def affine {R : Type} [Ring R] (g : Grid R) (a : Bool) (i : I) :=
  diff (along g (!a)) 2 (pair i).1 * diff (along g (!a)) 0 (pair i).2 -
  diff (along g (!a)) 2 (pair i).2 * diff (along g (!a)) 0 (pair i).1
def box {R : Type} [Ring R] (g : Grid R) (i j : I) :=
  g (pair i).1 (pair j).1 * g (pair i).2 (pair j).2 -
  g (pair i).2 (pair j).1 * g (pair i).1 (pair j).2
def kDet {R : Type} [Ring R] (g : Grid R) :=
  mixed g 2 2 * mixed g 0 0 - mixed g 2 0 * mixed g 0 2
def cubed {R : Type} [Ring R] (g : Grid R) : Grid R := fun i j => g i j ^ 3

def unitMask {R : Type} [CommRing R] (g : Grid R) (p : Packet) : Prop :=
  (∀ a i, diff (along (cubed g) a) i 0 = 0 ↔ p.gap a i ≠ 0) ∧
  (∀ a i j, diff (along g a) i j = 0 ↔ p.step a i j ≠ 0) ∧
  (∀ a i, affine g a i = 0 ↔ p.affine a i ≠ 0) ∧
  (∀ i j, (g i j = 0 ↔ p.root i j ≠ 0) ∧
    (box g i j = 0 ↔ p.box i j ≠ 0) ∧ (mixed g i j = 0 ↔ p.mixed i j ≠ 0)) ∧
  ((Matrix.of g).det = 0 ↔ p.det ≠ 0) ∧ (kDet g = 0 ↔ p.mixedDet ≠ 0)

def additiveAt {R : Type} [Ring R] (g : Grid R) (b : R) (u v : I → R) : Prop :=
  ∀ i j, g i j ^ 3 = b + u i + v j

def equalSeed : Grid (ZMod 43) := ![![17,41,6],![16,31,36],![24,32,17]]
def kSeed : Grid (ZMod 17) := ![![1,7,2],![8,13,15],![7,11,3]]
def rootSeed : Grid (ZMod 41) := ![![0,27,12],![1,25,24],![5,20,2]]
def mixedSeed : Grid (ZMod 29) := ![![1,2,15],![27,28,26],![22,17,19]]

theorem exact_zero_masks :
    unitMask (WholeSquareCrossNormSparse.sparseResidue true) distinct ∧
    unitMask (WholeSquareCrossNormSparse.sparseResidue false) repeated ∧
    unitMask equalSeed stripe ∧
    unitMask (fun i j => (WholeSquareAffineJointCollision.seed i j : ZMod 31)) crossing ∧
    unitMask kSeed offMixedDet ∧ unitMask rootSeed offRoot ∧ unitMask mixedSeed offMixed := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold unitMask <;>
    simp only [Matrix.det_fin_three, Matrix.of_apply] <;> decide +kernel

theorem remaining_seed_values :
    additiveAt equalSeed 0 ![0,0,10] ![11,35,1] ∧
    additiveAt kSeed 1 ![0,1,2] ![0,2,7] ∧
    additiveAt rootSeed 0 ![0,1,2] ![0,3,6] ∧
    additiveAt mixedSeed 1 ![0,-9,4] ![0,7,10] := by
  unfold additiveAt
  decide +kernel

theorem exact_leading_affine_and_mixed :
    affine (![equalSeed 0, ![7,22,12], equalSeed 2] : Grid (ZMod 43)) false 2 ≠ 0 ∧
    (∀ j, (3 * equalSeed 1 j ^ 2) * (![7,22,12] : I → ZMod 43) j = 1) ∧
    (3 * (mixedSeed 0 0)^2)⁻¹ ≠ (3 * (mixedSeed 0 1)^2)⁻¹ := by
  decide +kernel

def linePrime (i : Fin 6) : ℕ := ![11,47,53,59,71,83] i
def lineB (i : Fin 6) : I → ℤ :=
  ![![7,4,8],![21,32,6],![18,29,46],![38,41,22],![49,36,52],![50,38,68]] i
def lineA (i : I) : ℤ := i.val + 1
def lineLeading := WholeSquareInertSecantCofactor.leading (R := ℤ)

theorem line_units (k : Fin 6) :
    let p : ℤ := linePrime k
    let a := lineA
    let b := lineB k
    (linePrime k).Prime ∧ linePrime k % 3 = 2 ∧
    (∀ i, b i ^ 3 % p = (a i ^ 3+1) % p ∧ b i % p ≠ 0 ∧ (b i-a i) % p ≠ 0) ∧
    (∀ i, b (pair i).1 % p ≠ b (pair i).2 % p ∧
      a (pair i).1 ^ 3 % p ≠ a (pair i).2 ^ 3 % p ∧
      (b (pair i).1-a (pair i).1) % p ≠ (b (pair i).2-a (pair i).2) % p ∧
      (a (pair i).1 * b (pair i).2-a (pair i).2 * b (pair i).1) % p ≠ 0) ∧
    lineLeading a b % p ≠ 0 ∧
    lineLeading a (fun i => a i ^ 3) % p ≠ 0 ∧
    lineLeading b (fun i => a i ^ 3) % p ≠ 0 := by
  fin_cases k <;> decide +kernel

namespace Packet

def rotate (p : Packet) (r c : I) : Packet where
  gap a i := p.gap a (i + if a then c else r)
  step a i j := if a then p.step a (i+c) (j+r) else p.step a (i+r) (j+c)
  box i j := p.box (i+r) (j+c)
  affine a i := p.affine a (i + if a then c else r)
  root i j := p.root (i+r) (j+c)
  mixed i j := p.mixed (i+r) (j+c)
  det := p.det
  mixedDet := p.mixedDet
  inert := p.inert

def flip (p : Packet) : Packet where
  gap a := p.gap (!a)
  step a := p.step (!a)
  box := trans p.box
  affine a := p.affine (!a)
  root := trans p.root
  mixed := trans p.mixed
  det := p.det
  mixedDet := p.mixedDet
  inert := p.inert

def axialNorm (p : Packet) (a : Bool) (i j : I) := p.gap a i - p.step a i j
def boxNorm (p : Packet) (i j : I) := p.gap false i+p.gap true j-p.box i j
def total (f : Bool → I → ℕ) := f false 0+f false 1+f false 2+f true 0+f true 1+f true 2
def delta (p : Packet) := total p.gap
def paid (p : Packet) := min p.delta (p.det+p.mixedDet)
def retained (p : Packet) := if p.inert then 0 else p.delta-p.paid
def removed (p : Packet) := p.delta-p.paid-p.retained
def unused (p : Packet) := p.det+p.mixedDet-p.paid
def rectSum (f : Grid ℕ) := (List.ofFn fun i : I => (List.ofFn (f i)).sum).sum
def cover (p : Packet) := min p.retained
  (rectSum fun i j => p.box i j+min (p.gap false i) (p.gap true j))
def uncover (p : Packet) := p.retained-p.cover
def strip (p : Packet) (a : Bool) (i : I) :=
  ((List.ofFn fun j : I => min (along p.root a (pair i).1 j)
    (along p.root a (pair i).2 j)).foldl min (p.delta+1))
def axisContent (p : Packet) (a : Bool) := min (p.gap a 0) (min (p.gap a 1) (p.gap a 2))
def stepGcd (p : Packet) (a : Bool) (i : I) :=
  min (p.step a i 0) (min (p.step a i 1) (p.step a i 2))
def normGcd (p : Packet) (a : Bool) (i : I) :=
  min (p.axialNorm a i 0) (min (p.axialNorm a i 1) (p.axialNorm a i 2))
def stepMed (p : Packet) (a : Bool) (i : I) :=
  let x := p.step a i 0
  let y := p.step a i 1
  let z := p.step a i 2
  max (min x y) (max (min x z) (min y z))
def normPacket (p : Packet) := total fun a i =>
  2*p.normGcd a i+(p.gap a i-p.normGcd a i)-p.stepMed a i
def normCancel (p : Packet) := min p.normPacket (total p.stepGcd+2*(p.det+p.mixedDet))
def normNumerator (p : Packet) := p.normPacket-p.normCancel
def djGcd (p : Packet) (i j : I) :=
  min (p.box (pair i).1 (pair j).1+p.box (pair i).2 (pair j).2)
    (p.box (pair i).1 (pair j).2+p.box (pair i).2 (pair j).1)

end Packet

def axes (p : Packet) := [p, p.flip]
def fullOrbit (p : Packet) : List Packet :=
  (List.ofFn fun i : I => List.ofFn fun j : I => p.rotate i j).flatten
def bands (p : Packet) (onlyAxis : Bool) : List Packet :=
  ((List.ofFn fun i : I => if onlyAxis then [p.rotate i 0]
    else List.ofFn fun j : I => p.rotate i j).flatten).flatMap axes

def packets : List (ℕ × Packet) :=
  (bands line.flip true).map (fun p => (9,p)) ++
  (bands distinct false).map (fun p => (10,p)) ++
  (bands repeated false).map (fun p => (13,p)) ++
  (bands stripe true).map (fun p => (15,p)) ++
  (fullOrbit crossing).map (fun p => (2,p)) ++ [(24,offMixedDet)] ++
  (fullOrbit offRoot).map (fun p => (30,p)) ++ (fullOrbit offMixed).map (fun p => (12,p))

def mass (f : Packet → ℕ) := (packets.map fun (w,p) => w*f p).sum

def LocalBudgets (p : Packet) : Prop :=
      (∀ a i j, p.step a i j+p.axialNorm a i j = p.gap a i) ∧
      (∀ i j, p.box i j+p.boxNorm i j = p.gap false i+p.gap true j) ∧
      (∀ a, p.gap a 1 ≥ min (p.gap a 0) (p.gap a 2) ∧
        p.gap a 0 ≥ min (p.gap a 1) (p.gap a 2) ∧
        p.gap a 2 ≥ min (p.gap a 1) (p.gap a 0)) ∧
      (∀ i j, p.djGcd i j ≤ p.det+p.root i j) ∧
      p.paid+p.removed+p.retained = p.delta ∧ p.paid+p.unused = p.det+p.mixedDet ∧
      p.cover+p.uncover = p.retained ∧ (p.retained = 0 ∨ p.unused = 0) ∧
      2*p.removed ≤ Packet.total (fun a i => (List.ofFn (p.step a i)).sum) ∧
      8*p.normNumerator+6*p.normCancel+
        Packet.total (fun a i => p.stepMed a i-p.stepGcd a i)+2*Packet.rectSum p.boxNorm
        ≤ 7*Packet.total (fun a i => (List.ofFn (p.axialNorm a i)).sum)

instance (p : Packet) : Decidable (LocalBudgets p) := by
  unfold LocalBudgets
  infer_instance

theorem local_budgets (x : ℕ × Packet) (hx : x ∈ packets) : LocalBudgets x.2 := by
  have h : (packets.all fun y => decide (LocalBudgets y.2)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) x hx)

theorem all_entries :
    (∀ a i, mass (fun p => p.gap a i) = 198 ∧ mass (fun p => p.affine a i) = 132 ∧
      mass (fun p => p.stepGcd a i) = 36 ∧ mass (fun p => p.normGcd a i) = 72 ∧
      mass (fun p => p.stepMed a i) = 36 ∧ mass (fun p => p.strip a i) = 9) ∧
    (∀ a i j, mass (fun p => p.step a i j) = 66 ∧ mass (fun p => p.axialNorm a i j) = 132) ∧
    (∀ i j, mass (fun p => p.box i j) = 132 ∧ mass (fun p => p.boxNorm i j) = 264 ∧
      mass (fun p => p.root i j) = 66 ∧ mass (fun p => p.mixed i j) = 66 ∧
      mass (fun p => p.djGcd i j) = 204) ∧
    (∀ a, mass (fun p => p.axisContent a) = 81) ∧
    mass (fun p => min (p.axisContent false) (p.axisContent true)) = 0 := by
  decide +kernel

theorem perpendicular_contents :
    ∀ i j, mass (fun p => min (p.gap false i) (p.gap true j)) = 56 := by
  decide +kernel

theorem gap_contents :
    ∀ a i, mass (fun p => min (p.gap a i) (p.det+p.mixedDet)) = 123 ∧
      mass (fun p => p.gap a i-p.axisContent a) = 117 := by
  decide +kernel

theorem paid_totals :
    mass Packet.det = 198 ∧ mass Packet.mixedDet = 132 ∧
    mass Packet.paid = 306 ∧ mass Packet.removed = 432 ∧
    mass Packet.cover = 270 ∧ mass Packet.uncover = 180 ∧
    mass Packet.retained = 450 ∧ mass Packet.unused = 24 ∧
    mass Packet.normNumerator = 684 ∧ mass Packet.normCancel = 720 := by
  decide +kernel

theorem ratio_obstruction :
    mass Packet.retained-mass Packet.unused = 426 ∧
    4*66 < mass Packet.retained-mass Packet.unused ∧ 3*66 < mass Packet.retained := by
  decide +kernel

/-- A subquartic paid ratio, or a cubic retained cofactor, bounds height
in any region where the gap product has a uniform degree-eighteen floor. -/
theorem comparable_floor {Z A D K R E N : ℝ} (z : 0 < Z) (ep : 0 < E)
    (np : 0 < N) (k0 : 0 ≤ K) (r0 : 0 ≤ R)
    (d : D ≤ 3*Z^3) (k : K ≤ Z^2) (r : R ≤ Z^9)
    (fac : E*(D*K*R) = A*N) {c : ℝ} (a : c*Z^18 ≤ A) :
    c*Z^4*N ≤ 3*E := by
  have cap : D*K*R ≤ 3*Z^14 := calc
    _ ≤ (3*Z^3*Z^2)*Z^9 := by gcongr
    _ = _ := by ring
  have h : (c*Z^4*N)*Z^14 ≤ (3*E)*Z^14 := calc
    _ = (c*Z^18)*N := by ring
    _ ≤ A*N := mul_le_mul_of_nonneg_right a np.le
    _ = E*(D*K*R) := fac.symm
    _ ≤ E*(3*Z^14) := mul_le_mul_of_nonneg_left cap ep.le
    _ = _ := by ring
  exact le_of_mul_le_mul_right h (pow_pos z 14)

#print axioms exact_zero_masks
#print axioms remaining_seed_values
#print axioms exact_leading_affine_and_mixed
#print axioms line_units
#print axioms local_budgets
#print axioms all_entries
#print axioms perpendicular_contents
#print axioms gap_contents
#print axioms paid_totals
#print axioms ratio_obstruction
#print axioms comparable_floor

end OMA.SemiMagicCubes.WholeSquarePaidPacketCone
