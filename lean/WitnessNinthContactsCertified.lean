import WitnessNinthContacts
import WitnessProjectiveShiftControl
import WholeSquareShiftLift

/-! Replay the four cubic contact types on three charts of each chosen pair. -/

namespace OMA.WitnessNinthContacts

open OMA.WitnessProjectiveShift (Pair Triple controlCases)
open OMA.WitnessProjectiveShift.Control (examplePair)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.SemiMagicCubes.WholeSquareShiftCurve (QuotientAt Sextic sextic_iff)
open OMA.SemiMagicCubes.WholeSquareShiftLift (startOf)

abbrev Point := ℚ × ℚ

structure Chart where
  D : ℚ
  E : ℚ
  first : ℚ
  second : ℚ
  P : Point
  R : Point

def mark (D : ℚ) (line : Triple) : Point :=
  let (x,y,z) := line
  let u := x*y/z
  (u,2*x^3+D-u^3)

def chart (a b : Triple) : Chart :=
  let D := a.2.1^3-a.1^3
  let E := a.2.2^3-a.1^3
  ⟨D,E,a.1^3,b.1^3,mark D a,mark D b⟩

def charts (c : Pair) : List Chart :=
  let first (r : Triple) : Triple := (r.2.1,r.2.2,r.1)
  let middle (r : Triple) : Triple := (r.1,r.2.2,r.2.1)
  [chart (first c.first) (first c.second),chart (middle c.first) (middle c.second),
    chart c.first c.second]

def inputs : List Pair := controlCases ++ [examplePair]

def shifted (x a b c d : ℚ) : Cubic :=
  ⟨a-b*x+c*x^2-d*x^3,b-2*c*x+3*d*x^2,c-3*d*x,d⟩

def jet (D E : ℚ) (p : Point) : Point :=
  let (x,y) := p
  let c := 4*E-2*D
  let v := (6*x^5+3*c*x^2)/(2*y)
  (v,(15*x^4+3*c*x-v^2)/(2*y))

structure Contact where
  poly : Cubic
  forced : Quartic

def intervals (D E : ℚ) (p q : Point) : List Contact :=
  let (a,b) := p
  let (c,d) := q
  let h := c-a
  let (v,w) := jet D E p
  let (f,g) := jet D E q
  let z := (d-b-v*h)/h^2
  let k := (f-v-2*z*h)/h^2
  let atZero (value : ℚ) : Contact :=
    let m := (b-value)/a^2
    let n := (d-value)/c^2
    let c3 := (n-m)/h
    ⟨⟨value,0,m-c3*a,c3⟩,factor 0 0 a c⟩
  [⟨shifted a b v (z-h*k) k,factor a a c c⟩,
   ⟨shifted a b v w ((d-b-v*h-w*h^2)/h^3),factor a a a c⟩,
   ⟨shifted c d f g ((b-d+f*h-g*h^2)/(-h)^3),factor a c c c⟩,atZero D,atZero (-D)]

def contacts (c : Chart) : List Contact :=
  intervals c.D c.E c.P c.R ++ intervals c.D c.E c.P (c.R.1,-c.R.2)

def checkContact (c : Chart) (p : Contact) : Bool :=
  let q := residual p.poly p.forced
  decide (lowCoefficients c.D c.E p.poly p.forced ∧ nonzero q ∧ roots q = [])

def eligible (c : Chart) (x y : ℚ) : Prop :=
  let t := startOf c.D x y
  0<x ∧ 0<t ∧ 0<t+c.D ∧ 0<t+c.E ∧ t≠c.first ∧ t≠c.second

instance (c : Chart) (x y : ℚ) : Decidable (eligible c x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def checkMark (c : Chart) (p : Point) : Bool :=
  let t := startOf c.D p.1 p.2
  !(decide (eligible c p.1 p.2) && cubeRat t && cubeRat (t+c.D))

def markedBranches (c : Chart) : List Point := [c.P,(c.P.1,-c.P.2),c.R,(c.R.1,-c.R.2)]

def checkChart (c : Chart) : Bool :=
  decide (0<c.P.1 ∧ 0<c.R.1 ∧ c.P.1≠c.R.1 ∧ c.P.2≠0 ∧ c.R.2≠0 ∧ c.D≠0 ∧
    c.P.2^2=sextic c.D c.E c.P.1 ∧ c.R.2^2=sextic c.D c.E c.R.1 ∧
    startOf c.D c.P.1 c.P.2=c.first ∧ startOf c.D c.R.1 c.R.2=c.second) &&
  ((contacts c).all (checkContact c) && (markedBranches c).all (checkMark c))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_controls : controlCases.all (fun c => (charts c).all checkChart) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_catalogue : (charts examplePair).all checkChart = true := by decide +kernel

theorem contact_count : ((inputs.flatMap charts).flatMap contacts).length = 90 := by
  decide +kernel

def markedCounts (c : Pair) : ℕ × ℕ :=
  let probes := (charts c).flatMap fun g => (markedBranches g).map fun p => (g,p)
  (probes.length,(probes.filter fun (g,p) => decide (eligible g p.1 p.2)).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem marked_counts : inputs.map markedCounts = [(12,2),(12,2),(12,2)] := by
  decide +kernel

theorem input_scope {c : Pair} : c ∈ inputs ↔ c ∈ controlCases ∨ c = examplePair := by
  simp [inputs]

theorem all_checked {c : Chart} (hc : c ∈ inputs.flatMap charts) : checkChart c = true := by
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
  rcases input_scope.mp hp with h | rfl
  · exact List.all_eq_true.mp (List.all_eq_true.mp checked_controls _ h) _ hc
  · exact List.all_eq_true.mp checked_catalogue _ hc

theorem forced_abscissa {c : Chart} {p : Contact} (hp : p ∈ contacts c) {x : ℚ}
    (hz : x≠0) (ha : x≠c.P.1) (hb : x≠c.R.1) : p.forced.eval x ≠ 0 := by
  simp only [contacts,List.mem_append] at hp
  rcases hp with hp | hp <;>
    simp only [intervals,List.mem_cons,List.mem_nil_iff,or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [factor_eval,hz,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]

theorem no_residual_abscissa {c : Chart} (hc : c ∈ inputs.flatMap charts)
    {p : Contact} (hp : p ∈ contacts c) {x : ℚ}
    (hz : x≠0) (ha : x≠c.P.1) (hb : x≠c.R.1) :
    sextic c.D c.E x ≠ (p.poly.eval x)^2 := by
  have h := (Bool.and_eq_true_iff.mp (all_checked hc)).2
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 _ hp
  obtain ⟨low,nz,empty⟩ := of_decide_eq_true test
  intro he
  have eq := contact_identity low x
  rw [he,sub_self] at eq
  have root := roots_cover nz ((mul_eq_zero.mp eq.symm).resolve_left (forced_abscissa hp hz ha hb))
  rw [empty] at root
  exact List.not_mem_nil root

theorem signs {x y : ℚ} (h : x^2=y^2) : x=y ∨ x= -y := by
  have eq : (x-y)*(x+y)=0 := by linear_combination h
  rcases mul_eq_zero.mp eq with a | b
  · exact Or.inl (sub_eq_zero.mp a)
  · exact Or.inr (eq_neg_of_add_eq_zero_left b)

/-- Every contact away from zero is at an old abscissa. Both ordinates
are tested there, and a distinct positive line fails the two-cube criterion. -/
theorem no_ninth_lift {c : Chart} (hc : c ∈ inputs.flatMap charts)
    {p : Contact} (hp : p ∈ contacts c) {x y : ℚ} (pos : eligible c x y)
    (intersect : (p.poly.eval x)^2=sextic c.D c.E x) (ordinate : y^2=sextic c.D c.E x) :
    ¬ ∃ a b : ℚ, a^3=startOf c.D x y ∧ b^3=startOf c.D x y+c.D := by
  have checked := Bool.and_eq_true_iff.mp (all_checked hc)
  have shape := of_decide_eq_true checked.1
  have base : x=c.P.1 ∨ x=c.R.1 := by
    by_contra! h
    exact no_residual_abscissa hc hp pos.1.ne' h.1 h.2 intersect.symm
  have mem : (x,y) ∈ markedBranches c := by
    rcases base with h | h
    · subst x
      rcases signs (ordinate.trans shape.2.2.2.2.2.2.1.symm) with rfl | rfl <;>
        simp [markedBranches]
    · subst x
      rcases signs (ordinate.trans shape.2.2.2.2.2.2.2.1.symm) with rfl | rfl <;>
        simp [markedBranches]
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked.2).2 _ mem
  rintro ⟨a,b,ha,hb⟩
  change (!(decide (eligible c x y) && cubeRat (startOf c.D x y) &&
    cubeRat (startOf c.D x y+c.D))) = true at test
  rw [decide_eq_true pos,←hb,←ha,cubeRat_of_cube,cubeRat_of_cube] at test
  cases test

theorem no_complete_line {c : Chart} (hc : c ∈ inputs.flatMap charts)
    {p : Contact} (hp : p ∈ contacts c) {a b d : ℚ}
    (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (gapB : b^3=a^3+c.D) (gapD : d^3=a^3+c.E)
    (first : a^3≠c.first) (second : a^3≠c.second)
    (intersect : (p.poly.eval (a*b/d))^2=sextic c.D c.E (a*b/d)) : False := by
  let u := a*b/d
  let v := 2*a^3+c.D-u^3
  have onCover : QuotientAt c.D c.E (a^3) u := by
    unfold QuotientAt u
    rw [←gapB,←gapD,div_pow,mul_pow,div_mul_cancel₀ _ (pow_ne_zero 3 hd.ne')]
  have onCurve : Sextic c.D c.E u v := sextic_iff.mpr onCover
  have start : startOf c.D u v=a^3 := by unfold startOf v; ring
  have pos : eligible c u v := by
    unfold eligible
    dsimp only
    rw [start,←gapB,←gapD]
    exact ⟨div_pos (mul_pos ha hb) hd,pow_pos ha _,pow_pos hb _,pow_pos hd _,first,second⟩
  exact no_ninth_lift hc hp pos intersect onCurve ⟨a,b,start.symm,gapB.trans (by rw [start])⟩

end OMA.WitnessNinthContacts

#print axioms OMA.WitnessNinthContacts.checked_controls
#print axioms OMA.WitnessNinthContacts.checked_catalogue
#print axioms OMA.WitnessNinthContacts.contact_count
#print axioms OMA.WitnessNinthContacts.marked_counts
#print axioms OMA.WitnessNinthContacts.input_scope
#print axioms OMA.WitnessNinthContacts.no_residual_abscissa
#print axioms OMA.WitnessNinthContacts.no_ninth_lift
#print axioms OMA.WitnessNinthContacts.no_complete_line
