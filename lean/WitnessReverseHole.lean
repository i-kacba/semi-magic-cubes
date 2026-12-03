import WitnessReverseHoleCatalogue
import WitnessMixedDoubles

/-! Transpose the R47 seeds, move the omitted cell, and test both offsets. -/

namespace OMA.WitnessReverseHole

open OMA.WitnessCubeClassJoin (Group Point profiles offset pairLess signedOutputs cubeRat cubeRat_of_cube)

abbrev Row := ℚ × ℚ × ℚ

structure Strip where
  first : Row
  second : Row
  prior : Point
  oldMissing : ℚ
  deriving DecidableEq

def transpose (a b : Point × ℚ) (w : Point) : Strip :=
  ⟨(a.1.2,b.1.2,w.2),(a.1.1,b.1.1,w.1),(a.2,b.2),w.2^3+offset a.1 a.2⟩

def stripReady (a b : Point × ℚ) (w : Point) : Bool :=
  let eight := [a.1.2,a.1.1,a.2,b.1.2,b.1.1,b.2,w.2,w.1]
  let N := w.2^3+offset a.1 a.2
  decide (a.1.2<b.1.2 ∧ offset a.1 a.2=offset b.1 b.2 ∧ 0<N ∧ eight.Nodup) &&
    eight.all (fun r => decide (0<r)) && !(eight.map (fun r => r^3)).contains N

def stripsFrom (g : Group) : List Strip :=
  let L := profiles g
  (OMA.WitnessMixedDoubles.fresh g).flatMap fun w =>
    L.flatMap fun a => L.filterMap fun b => if stripReady a b w then some (transpose a b w) else none

def strips : List Strip := OMA.WitnessMixedDoubles.scope.flatMap stripsFrom

theorem strips_exact {s : Strip} : s ∈ strips ↔
    ∃ g ∈ OMA.WitnessMixedDoubles.scope, ∃ w ∈ OMA.WitnessMixedDoubles.fresh g,
      ∃ a ∈ profiles g, ∃ b ∈ profiles g, stripReady a b w=true ∧ transpose a b w=s := by
  simp only [strips,stripsFrom,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨g,hg,w,hw,a,ha,b,hb,h⟩
    by_cases ok : stripReady a b w=true
    · exact ⟨g,hg,w,hw,a,ha,b,hb,ok,by simpa [ok] using h⟩
    · simp [ok] at h
  · rintro ⟨g,hg,w,hw,a,ha,b,hb,h,e⟩
    exact ⟨g,hg,w,hw,a,ha,b,hb,by simp [h,e]⟩

def atCol (r : Row) (i : Fin 3) : ℚ := ![r.1,r.2.1,r.2.2] i
abbrev Placement := Fin 3 × Fin 3 × Fin 3
def placements : List Placement := [(0,1,2),(0,2,1),(1,2,0)]

theorem pair_covered {i j k : Fin 3} (h : i<j) (hi : i≠k) (hj : j≠k) :
    (i,j,k) ∈ placements := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [placements]

structure Attempt where
  left : Point
  right : Point
  gap : ℚ
  other : ℚ
  priorPoint : Option Point
  deriving DecidableEq

def attempt (s : Strip) (c : Placement) : Attempt :=
  let (u,v,k) := c
  let (i,j) := if atCol s.first u < atCol s.first v then (u,v) else (v,u)
  let x := atCol s.first i
  let y := atCol s.first j
  let z := atCol s.first k
  ⟨(y,x),(atCol s.second j,atCol s.second i),y^3-x^3,z^3-x^3,
    if (i,j)=(0,1) then some (s.prior.2,s.prior.1) else none⟩

def candidates (c : Attempt) : List Point :=
  let known := cataloguePoints c.gap
  let pool := ([c.left,c.right] ++ known).eraseDups
  let chords := pool.flatMap fun p => pool.flatMap fun q =>
    if pairLess p q && decide (p=c.left ∨ p=c.right ∨ q=c.left ∨ q=c.right)
    then signedOutputs p q else []
  (known ++ chords).eraseDups.filter fun w =>
    !([c.left,c.right] ++ c.priorPoint.toList).contains w

theorem candidate_exact {c : Attempt} {w : Point} : w ∈ candidates c ↔
    w ∉ ([c.left,c.right] ++ c.priorPoint.toList) ∧
    (w ∈ cataloguePoints c.gap ∨
      ∃ p ∈ [c.left,c.right] ++ cataloguePoints c.gap,
        ∃ q ∈ [c.left,c.right] ++ cataloguePoints c.gap,
          pairLess p q = true ∧ (p=c.left ∨ p=c.right ∨ q=c.left ∨ q=c.right) ∧
          w ∈ signedOutputs p q) := by
  have no_old : ([c.left,c.right] ++ c.priorPoint.toList).contains w=false ↔
      w ∉ ([c.left,c.right] ++ c.priorPoint.toList) := by simp
  simp only [candidates,List.mem_filter,List.mem_eraseDups,List.mem_append,List.mem_flatMap,
    Bool.not_eq_true']
  have e (p q : Point) :
      w ∈ (if pairLess p q && decide (p=c.left ∨ p=c.right ∨ q=c.left ∨ q=c.right)
        then signedOutputs p q else []) ↔
      pairLess p q=true ∧ (p=c.left ∨ p=c.right ∨ q=c.left ∨ q=c.right) ∧ w ∈ signedOutputs p q := by
    by_cases h : pairLess p q=true <;> by_cases k : p=c.left ∨ p=c.right ∨ q=c.left ∨ q=c.right <;>
      simp [h,k]
  simp only [e,no_old,List.mem_append,and_comm]

theorem simultaneous_offsets {a b d X Y Z : ℚ} (h : Y^3-X^3=b^3-a^3) :
    (Y^3-X^3=b^3-a^3 ∧ Z^3-X^3=d^3-a^3) ↔ Z^3=X^3+(d^3-a^3) := by
  constructor
  · intro hn
    linear_combination hn.2
  · intro hn
    exact ⟨h,by linear_combination hn⟩

def noCube (c : Attempt) : Bool := (candidates c).all fun p =>
  decide (p.1≤0 ∨ p.2≤0 ∨ p.2^3+c.other≤0) || !(cubeRat (p.2^3+c.other))

def testStrip (s : Strip) : Bool := placements.all fun c =>
  let a := attempt s c
  (!(catalogueOffsets a.gap).contains a.other) && noCube a

theorem forced_failure {c : Attempt} (h : noCube c=true) {w : Point} (hw : w∈candidates c)
    (hx : 0<w.2) (hy : 0<w.1) (hn : 0<w.2^3+c.other) :
    ¬ ∃ t : ℚ, t^3=w.2^3+c.other := by
  intro ⟨t,ht⟩
  have e := List.all_eq_true.mp h w hw
  have e' : cubeRat (w.2^3+c.other)=true := ht ▸ cubeRat_of_cube t
  simp [not_le.mpr hx,not_le.mpr hy,not_le.mpr hn,e'] at e

end OMA.WitnessReverseHole

#print axioms OMA.WitnessReverseHole.strips_exact
#print axioms OMA.WitnessReverseHole.pair_covered
#print axioms OMA.WitnessReverseHole.candidate_exact
#print axioms OMA.WitnessReverseHole.simultaneous_offsets
#print axioms OMA.WitnessReverseHole.forced_failure
