import WitnessShiftProductParabolas
import WitnessCubeClassJoin

/-! A finite sequence of chord operations based at the rational branch flexes. -/

namespace OMA.WitnessShiftProductWords

open OMA.WitnessShiftGenusTwoContacts (Band Pt bands)
open OMA.WitnessShiftProductParabolas (H K product projection mark)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

def residual (b : Band) (p q : Pt) : Option Pt :=
  let (x,v) := p
  let (y,w) := q
  if y=x ∧ (w ≠ v ∨ v=0) then none else
    let m := if y=x then (3*x^2+2*(H b+K b)*x+H b*K b)/(3*v^2) else (w-v)/(y-x)
    if m=1 then none else
      let c := v-m*x
      let z := (3*m^2*c-H b-K b)/(1-m^3)-x-y
      some (z,m*z+c)

def origin (b : Band) (i : Fin 3) : Pt := ![(0,0),(-H b,0),(-K b,0)] i

def move (b : Band) (o : Pt) (p q : Pt) : Option Pt := do
  let r ← residual b p q
  residual b o r

def word (b : Band) (i : Fin 3) (j : Fin 2) (twice neg : Bool) : Option Pt := do
  let o := origin b i
  let p := mark b j
  let q := mark b (1-j)
  let a ← if twice then move b o p p else some p
  let c ← if neg then residual b o q else some q
  move b o a c

def labels : List (Fin 3 × Fin 2 × Bool × Bool) :=
  (List.finRange 3).flatMap fun i => (List.finRange 2).flatMap fun j =>
    [false,true].flatMap fun t => [false,true].map fun n => (i,j,t,n)

theorem labels_exact (i : Fin 3) (j : Fin 2) (t n : Bool) : (i,j,t,n)∈labels := by
  cases t <;> cases n <;> simp [labels]

def isNew (b : Band) (t : ℚ) : Prop :=
  0 < t ∧ t ≠ (b.1 0)^3 ∧ t ≠ (b.2 0)^3

instance (b : Band) (t : ℚ) : Decidable (isNew b t) := by
  unfold isNew
  infer_instance

def fullCheck (b : Band) (p : Pt) : Bool :=
  decide (p.2^3=product (H b) (K b) p.1) &&
    (if isNew b p.1 then !(cubeRat p.1 && cubeRat (p.1+H b)) else true)

def options (b : Band) : List (Option Pt) :=
  labels.map fun (i,j,t,n) => word b i j t n

def scan (b : Band) (n : ℕ) : Prop :=
  let l := options b
  let pts := l.filterMap id
  l.length=24 ∧ pts.length=24 ∧
    (pts.filter fun p => decide (isNew b p.1)).length=n ∧ pts.all (fullCheck b)=true

instance (b : Band) (n : ℕ) : Decidable (scan b n) := by
  unfold scan
  infer_instance

def band (k : Fin 4) : Band := bands[k.val]!

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem scan_0 : scan (band 0) 10 := by decide +kernel
theorem scan_1 : scan (band 1) 3 := by decide +kernel
theorem scan_2 : scan (band 2) 6 := by decide +kernel
theorem scan_3 : scan (band 3) 6 := by decide +kernel

theorem scanned (k : Fin 4) : scan (band k) (![10,3,6,6] k) := by
  fin_cases k
  · exact scan_0
  · exact scan_1
  · exact scan_2
  · exact scan_3

theorem no_lift (k : Fin 4) (i : Fin 3) (j : Fin 2) (t n : Bool) {p : Pt}
    (hw : word (band k) i j t n=some p) (hnew : isNew (band k) p.1) :
    p.2^3=product (H (band k)) (K (band k)) p.1 ∧
      ¬ ∃ x y : ℚ, x^3=p.1 ∧ y^3=p.1+H (band k) := by
  have hp : p∈(options (band k)).filterMap id := by
    refine List.mem_filterMap.mpr ⟨some p,?_,rfl⟩
    exact List.mem_map.mpr ⟨(i,j,t,n),labels_exact i j t n,hw⟩
  have h := List.all_eq_true.mp (scanned k).2.2.2 p hp
  simp only [fullCheck,if_pos hnew,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  rintro ⟨x,y,hx,hy⟩
  have cx : cubeRat p.1=true := by rw [← hx]; exact cubeRat_of_cube x
  have cy : cubeRat (p.1+H (band k))=true := by rw [← hy]; exact cubeRat_of_cube y
  simpa [cx,cy] using h.2

theorem common_class_lift {t H K x r s : ℚ} (ht : t ≠ 0) (hx : x^3=t)
    (hr : r^3=(t+H)/t) (hs : s^3=(t+K)/t) :
    (x*r)^3=t+H ∧ (x*s)^3=t+K := by
  constructor
  · rw [mul_pow,hx,hr,mul_comm,div_mul_cancel₀ _ ht]
  · rw [mul_pow,hx,hs,mul_comm,div_mul_cancel₀ _ ht]

def control : Pt := (word (band 0) 0 0 true true).getD (0,0)

def ratios (b : Band) (t : ℚ) : ℚ × ℚ := ((t+H b)/t,(t+K b)/t)

theorem control_ratios : isNew (band 0) control.1 ∧
    cubeRat (ratios (band 0) control.1).1=true ∧
    cubeRat (ratios (band 0) control.1).2=true ∧ cubeRat control.1=false := by
  decide +kernel

theorem control_residue : control.1.num % 43=11 ∧ control.1.den % 43=3 ∧
    (3*18 : ℕ)%43=11 ∧ ∀ z : Fin 43, z.val^3%43 ≠ 18 := by
  decide +kernel

end OMA.WitnessShiftProductWords

#print axioms OMA.WitnessShiftProductWords.labels_exact
#print axioms OMA.WitnessShiftProductWords.scanned
#print axioms OMA.WitnessShiftProductWords.no_lift
#print axioms OMA.WitnessShiftProductWords.common_class_lift
#print axioms OMA.WitnessShiftProductWords.control_ratios
#print axioms OMA.WitnessShiftProductWords.control_residue
