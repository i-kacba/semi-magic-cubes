import WitnessShiftGenusTwoContacts
import WitnessCubeClassJoin

/-! Exact coefficient replay of the marked even-sextic reduction. -/

namespace OMA.WitnessShiftMumford

open OMA.WitnessOffAxisBandJoin (I)
open OMA.WitnessShiftGenusTwoContacts (Band Pt bands goodBand alpha beta project inverse rootsFast rootsFast_cover)
open OMA.WitnessNinthContacts (Quadratic nonzero)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

abbrev Poly := List ℚ
def trim (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse
def coeff (p : Poly) (k : ℕ) : ℚ := p[k]?.getD 0
def eval (x : ℚ) : Poly → ℚ
  | [] => 0
  | a::p => a+x*eval x p

def plus (p q : Poly) : Poly :=
  trim ((List.range (max p.length q.length)).map fun i => coeff p i+coeff q i)

def scale (a : ℚ) (p : Poly) : Poly := trim (p.map (a*·))
def minus (p q : Poly) : Poly := plus p (scale (-1) q)

def times : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus (scale a q) (0::times p q)

def shift (k : ℕ) (p : Poly) : Poly := List.replicate k 0 ++ p
def monic (p : Poly) : Bool := p.getLast? == some 1

def divLoop (d : Poly) : ℕ → Poly → Poly → Poly × Poly
  | 0,q,r => (q,r)
  | fuel+1,q,r =>
    if d.length ≤ r.length then
      let k := r.length-d.length
      let c := coeff r (r.length-1)
      divLoop d fuel (plus q (shift k [c])) (minus r (shift k (scale c d)))
    else (q,r)

def divide (p d : Poly) : Poly × Poly := divLoop d p.length [] p

def goodDivision (p d q r : Poly) : Bool :=
  monic d && decide (r.length < d.length) && (p == plus (times d q) r)

structure State where
  u : Poly
  v : Poly
  n : ℤ

abbrev Word := ℤ × ℤ
def words : List Word := [(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]

theorem words_exact (m n : ℤ) :
    (m,n)∈words ↔ 0 < m ∧ n ≠ 0 ∧ m+abs n ≤ 3 := by
  simp only [words,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq]
  by_cases hn : 0 ≤ n
  · rw [abs_of_nonneg hn]; omega
  · rw [abs_of_neg (by omega)]; omega

def seed (A : ℚ) (p r : Pt) (w : Word) : State :=
  let (a,b) := p
  let (c,e) := r
  let d := if w.2 < 0 then -e else e
  let X := [-a,1]
  let Z := [-c,1]
  let h := c-a
  let dr := fun x y : ℚ => 3*x^2*(x^3-A)/y
  let tangent := fun (y k s : ℚ) (v : Poly) => plus [y] (times v (plus [k] (scale s v)))
  let V := if w.1=2 then
      tangent b (dr a b) ((d-b-dr a b*h)/h^2) X
    else if w.2.natAbs=2 then
      tangent d (dr c d) ((b-d+dr c d*h)/h^2) Z
    else plus [b] (scale ((d-b)/h) X)
  let U := times (if w.1=2 then times X X else X)
    (if w.2.natAbs=2 then times Z Z else Z)
  ⟨U,V,(-w.1-(if w.2 < 0 then -w.2 else 0))⟩

def sextic (A B : ℚ) : Poly := [A^2-4*B,0,0,-2*A,0,0,1]
def balanced (s : State) : Bool := decide (s.u.length ≤ 3 ∧ -1 ≤ s.n ∧ s.n ≤ 2-(s.u.length:ℤ))

def step (A : ℚ) (F : Poly) (s : State) : Option State := do
  let high := s.u.length > 3
  let positive := high ∨ s.n > 2-(s.u.length:ℤ)
  let B0 : Poly := if positive then [-A,0,0,1] else [A,0,0,-1]
  let base := minus s.v B0
  let (q,r) := divide base s.u
  let W := if high then plus s.v s.u else plus B0 r
  let T := minus F (times W W)
  let (t,rest) := divide T s.u
  let c := t.getLast?.getD 0
  let U := scale (1/c) t
  let (g,V) := divide (scale (-1) W) U
  let e : ℤ := if positive then (T.length:ℤ)-4 else 3
  if (high || goodDivision base s.u q r) &&
      goodDivision T s.u t rest && rest.isEmpty &&
      (t == scale c U) && decide (U.length ≤ 3) &&
      goodDivision (scale (-1) W) U g V then
    some ⟨U,V,(s.n+e+1-(U.length:ℤ))⟩
  else none

def reduce (A : ℚ) (F : Poly) : ℕ → State → Option (State × ℕ)
  | 0,s => if balanced s then some (s,0) else none
  | fuel+1,s => do
    if balanced s then return (s,0)
    let t ← step A F s
    let (z,k) ← reduce A F fuel t
    return (z,k+1)

def band : Band := bands[0]!

def run (i : I) (w : Word) : Option (State × ℕ) :=
  let a := alpha band i
  let b := beta band i
  let p := project band i band.1
  let r := project band i band.2
  let F := sextic (a+b) (a*b)
  let s := seed (a+b) p r w
  let T := minus F (times s.v s.v)
  let (q,e) := divide T s.u
  if p.1 != r.1 && p.2 != 0 && r.2 != 0 && goodDivision T s.u q e && e.isEmpty
      && decide (s.v.length < s.u.length) then
    reduce (a+b) F 3 s
  else none

def quadratic (p : Poly) : Quadratic := ⟨coeff p 0,coeff p 1,coeff p 2⟩

theorem eval_quadratic (p : Poly) (h : p.length ≤ 3) (x : ℚ) :
    eval x p=(quadratic p).eval x := by
  rcases p with _|⟨a,_|⟨b,_|⟨c,_|⟨d,r⟩⟩⟩⟩
  all_goals simp [eval,quadratic,Quadratic.eval,coeff] at *
  all_goals first | omega | ring

def liftCheck (i : I) (u v : ℚ) : Bool :=
  let a := alpha band i
  let b := beta band i
  let t := inverse a b u v
  decide (u ≤ 0 ∨ t ≤ 0 ∨ t+a ≤ 0 ∨ t+b ≤ 0 ∨ t=(band.1 i)^3 ∨ t=(band.2 i)^3) ||
    !cubeRat t || !cubeRat (t+a)

def check (i : I) (w : Word) : Bool :=
  match run i w with
  | none => false
  | some (s,k) =>
    let q := quadratic s.u
    let roots := rootsFast q
    decide (s.u.length=3 ∧ nonzero q ∧ (w=(1,1) ∧ k=0 ∧ roots.length=2 ∨
      w ≠ (1,1) ∧ 0 < k ∧ roots.isEmpty=true)) &&
    roots.all (fun u => liftCheck i u (eval u s.v) && liftCheck i u (-eval u s.v))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem selected_good : goodBand band := by decide +kernel
theorem checked_0 : words.all (check 0)=true := by decide +kernel
theorem checked_1 : words.all (check 1)=true := by decide +kernel
theorem checked_2 : words.all (check 2)=true := by decide +kernel

theorem checked (i : I) (m n : ℤ) (hm : 0 < m) (hn : n ≠ 0) (h : m+abs n ≤ 3) :
    check i (m,n)=true := by
  have hw := (words_exact m n).mpr ⟨hm,hn,h⟩
  fin_cases i
  · exact List.all_eq_true.mp checked_0 _ hw
  · exact List.all_eq_true.mp checked_1 _ hw
  · exact List.all_eq_true.mp checked_2 _ hw

theorem run_cover (i : I) (m n : ℤ) (hm : 0 < m) (hn : n ≠ 0) (h : m+abs n ≤ 3) :
    ∃ (s : State) (k : ℕ), run i (m,n)=some (s,k) := by
  have hc := checked i m n hm hn h
  cases hr : run i (m,n) with
  | none => simp [check,hr] at hc
  | some p =>
    obtain ⟨s,k⟩ := p
    exact ⟨s,k,rfl⟩

theorem no_support_other_words (i : I) (m n : ℤ) (hm : 0 < m) (hn : n ≠ 0)
    (h : m+abs n ≤ 3) (hw : (m,n) ≠ (1,1))
    {s : State} {k : ℕ} (hr : run i (m,n)=some (s,k)) (u : ℚ) :
    eval u s.u ≠ 0 := by
  have hc := checked i m n hm hn h
  simp only [check,hr,Bool.and_eq_true,decide_eq_true_eq] at hc
  have empty := (hc.1.2.2.resolve_left fun hl => hw hl.1).2.2
  intro hu
  have root := rootsFast_cover hc.1.2.1 ((eval_quadratic s.u hc.1.1.le u).symm.trans hu)
  rw [List.isEmpty_iff.mp empty] at root
  exact List.not_mem_nil root

theorem no_new_lift (i : I) (m n : ℤ) (hm : 0 < m) (hn : n ≠ 0) (h : m+abs n ≤ 3)
    {s : State} {k : ℕ} (hr : run i (m,n)=some (s,k))
    (u v x y : ℚ) (hu : eval u s.u=0)
    (hv : v=eval u s.v ∨ v= -eval u s.v)
    (up : 0 < u) (tp : 0 < inverse (alpha band i) (beta band i) u v)
    (ap : 0 < inverse (alpha band i) (beta band i) u v+alpha band i)
    (bp : 0 < inverse (alpha band i) (beta band i) u v+beta band i)
    (hx : x^3=inverse (alpha band i) (beta band i) u v)
    (hy : y^3=inverse (alpha band i) (beta band i) u v+alpha band i) :
    inverse (alpha band i) (beta band i) u v=(band.1 i)^3 ∨
    inverse (alpha band i) (beta band i) u v=(band.2 i)^3 := by
  have hc := checked i m n hm hn h
  simp only [check,hr,Bool.and_eq_true,decide_eq_true_eq] at hc
  have root := rootsFast_cover hc.1.2.1 ((eval_quadratic s.u hc.1.1.le u).symm.trans hu)
  have both := List.all_eq_true.mp hc.2 u root
  simp only [Bool.and_eq_true] at both
  have hl : liftCheck i u v=true := by
    rcases hv with a|a
    · exact a ▸ both.1
    · exact a ▸ both.2
  have cx : cubeRat (inverse (alpha band i) (beta band i) u v)=true := by
    rw [← hx]
    exact cubeRat_of_cube x
  have cy : cubeRat (inverse (alpha band i) (beta band i) u v+alpha band i)=true := by
    rw [← hy]
    exact cubeRat_of_cube y
  simpa [liftCheck,not_le.mpr up,not_le.mpr tp,not_le.mpr ap,not_le.mpr bp,cx,cy] using hl

end OMA.WitnessShiftMumford

#print axioms OMA.WitnessShiftMumford.words_exact
#print axioms OMA.WitnessShiftMumford.eval_quadratic
#print axioms OMA.WitnessShiftMumford.selected_good
#print axioms OMA.WitnessShiftMumford.checked
#print axioms OMA.WitnessShiftMumford.run_cover
#print axioms OMA.WitnessShiftMumford.no_support_other_words
#print axioms OMA.WitnessShiftMumford.no_new_lift
