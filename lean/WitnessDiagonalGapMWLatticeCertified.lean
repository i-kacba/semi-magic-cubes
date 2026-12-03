import WitnessDiagonalGapMWLattice

/-! The two fixed fibers, their complete CRT intersections, and the bounded boxes. -/

namespace OMA.WitnessDiagonalGapMWLattice

open OMA.WitnessDiagonalRatios (Seed fromRect)
open OMA.WitnessFixedDiagonalGapRatio (OnCurve gapRatio mark add torsion PositiveEight)
open OMA.WitnessDiagonalGapMWSieve (Place atPlace residue)

structure Fiber where
  seed : Seed
  second : ℚ × ℚ
  minJ : ℕ

def first : Fiber := ⟨fromRect 17 54 225 226,(103/36,2107/396),3⟩
def second : Fiber := ⟨fromRect 24 55 225 226,(1591/93,342307/3131),1⟩

abbrev Spec := ℕ × ℕ × ℕ × ℕ × ℕ

def row (f : Fiber) : Spec → Row
  | (p,m,n,d,e) =>
    let l := atPlace f.seed p m
    ⟨l,{l with order := n, mark := (residue p f.second.1,residue p f.second.2)},d,e⟩

def firstRows : List Row := ([
  (19,2,3,2,3),(31,16,4,8,4),(211,96,12,6,1),(1153,24,36,1,3),(1051,128,8,4,2)
  ] : List Spec).map (row first)

def secondRows : List Row := ([
  (13,5,10,5,10),(307,10,40,2,4),(67,20,40,2,1),(157,10,80,1,2),
  (151,40,80,2,1),(163,40,16,1,1),(379,10,200,1,5),(181,100,4,5,1),
  (283,75,25,3,1),(571,48,16,2,1),(457,60,3,1,3),(127,20,30,1,1),
  (103,60,15,1,1),(109,30,12,1,1),(853,30,30,1,1),(619,320,2,4,1),
  (277,144,9,3,3),(211,54,108,3,3)] : List Spec).map (row second)

def extraRows : List Row := [row first (421,40,10,1,1),row first (67,40,10,1,1)]

def periodTest (l : Place) : Bool :=
  let pts := orbitTable l
  (decide (0<l.order) && (pts[l.order]?.getD none).isNone) &&
    (List.range' 1 (l.order-1)).all (fun n => (pts[n]?.getD none).isSome)

theorem period_sound (l : Place) (h : periodTest l=true) :
    0<l.order ∧ l.orbit l.order=none ∧ ∀ n, 0<n → n<l.order → l.orbit n≠none := by
  simp only [periodTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hend⟩,hfirst⟩ := h
  refine ⟨hp,?_,?_⟩
  · simpa [orbit_lookup l l.order (Nat.le_refl _)] using hend
  · intro n hn hlt
    have hn' : n∈List.range' 1 (l.order-1) := List.mem_range'_1.mpr (by omega)
    have he := List.all_eq_true.mp hfirst n hn'
    rw [orbit_lookup l n hlt.le] at he
    intro hz
    simp [hz] at he

def verified (f : Fiber) (r : Row) : Bool :=
  let p := r.left.p
  let h := r.left.h
  decide (3<p ∧ Nat.Prime p ∧ (gapRatio f.seed).den%p≠0 ∧
      (mark f.seed).1.den%p≠0 ∧ (mark f.seed).2.den%p≠0 ∧
      f.second.1.den%p≠0 ∧ f.second.2.den%p≠0 ∧
      h^2%p≠1 ∧ (1+h^2+h^4)%p≠0) &&
    periodTest r.left && periodTest r.right

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem marks_checked :
    gapRatio first.seed=9/11 ∧ gapRatio second.seed=85/101 ∧
    OnCurve (gapRatio first.seed) (mark first.seed) ∧
    OnCurve (gapRatio first.seed) first.second ∧
    OnCurve (gapRatio second.seed) (mark second.seed) ∧
    OnCurve (gapRatio second.seed) second.second := by decide +kernel

theorem periods_checked :
    (firstRows++extraRows).all (verified first)=true ∧
    secondRows.all (verified second)=true := by decide +kernel

theorem valid_rows : Valid 1 1 firstRows ∧ Valid 1 1 secondRows := by decide +kernel

def stats (tr : Bool) (rs : List Row) : ℕ × ℕ × ℕ :=
  let s := scan tr rs
  (s.m,s.n,s.classes.length)

theorem first_intersection :
    stats false firstRows=(384,72,570) ∧ stats true firstRows=(384,72,442) := by
  decide +kernel

theorem second_intersection :
    stats false secondRows=(43200,10800,120) ∧ stats true secondRows=(43200,10800,57) := by
  decide +kernel

def Profile (tr : Bool) (rs : List Row) : Prop :=
  0<(scan tr rs).m ∧ 0<(scan tr rs).n ∧
    ∀ r ∈ rs, r.left.order∣(scan tr rs).m ∧ r.right.order∣(scan tr rs).n

theorem profiles (tr : Bool) : Profile tr firstRows ∧ Profile tr secondRows := by
  unfold Profile
  cases tr <;> decide +kernel

abbrev Word := ℤ × ℤ × Bool

def axis : List ℤ := (List.range 17).map (fun n : ℕ => (n:ℤ)-8)

theorem axis_exact (n : ℤ) : n∈axis ↔ -8≤n ∧ n≤8 := by
  unfold axis
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have := List.mem_range.mp hi
    omega
  · rintro ⟨hl,hu⟩
    exact ⟨(n+8).toNat,List.mem_range.mpr (by omega),by omega⟩

def box (f : Fiber) : List Word :=
  axis.flatMap fun j =>
    if f.minJ≤j.natAbs then axis.flatMap fun n => [(n,j,false),(n,j,true)]
    else []

theorem box_exact (f : Fiber) (n j : ℤ) (tr : Bool) :
    (n,j,tr)∈box f ↔ (-8≤n ∧ n≤8) ∧ (-8≤j ∧ j≤8) ∧ f.minJ≤j.natAbs := by
  constructor
  · intro hm
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
    split at hm
    · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hm
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
      rcases hm with hm | hm <;> rcases hm with ⟨rfl,rfl,_⟩ <;>
        exact ⟨(axis_exact _).mp hu,(axis_exact _).mp hv,by assumption⟩
    · simp at hm
  · rintro ⟨hn,hj,hmin⟩
    refine List.mem_flatMap.mpr ⟨j,(axis_exact _).mpr hj,?_⟩
    rw [if_pos hmin]
    refine List.mem_flatMap.mpr ⟨n,(axis_exact _).mpr hn,?_⟩
    cases tr <;> simp

def passesBox (rs : List Row) (w : Word) : Bool :=
  rs.all fun r => r.localPass w.2.2 (rem w.1 r.left.order) (rem w.2.1 r.right.order)

def restrictBox (A : List Word) : List Row → List Word
  | [] => A
  | r::rs =>
    let a := cachedPass r false
    let b := cachedPass r true
    restrictBox (A.filter fun w => (if w.2.2 then b else a)
      (rem w.1 r.left.order,rem w.2.1 r.right.order)) rs

def boxAfter (f : Fiber) (rs : List Row) : List Word :=
  restrictBox (box f) rs

theorem rem_mod_self (x : ℤ) (m : ℕ) : rem x m % m=rem x m := by
  by_cases hm : m=0
  · simp [hm]
  · exact rem_mod x (Nat.pos_of_ne_zero hm) (dvd_refl m)

theorem mem_restrictBox (A : List Word) (rs : List Row) (w : Word) :
    w∈restrictBox A rs ↔ w∈A ∧ passesBox rs w=true := by
  induction rs generalizing A with
  | nil => simp [restrictBox,passesBox]
  | cons r rs ih =>
    rw [restrictBox,ih]
    cases h : w.2.2 <;> simp [passesBox,h,cached_eq,Row.accepts,rem_mod_self,and_assoc]

theorem mem_boxAfter (f : Fiber) (rs : List Row) (w : Word) :
    w∈boxAfter f rs ↔ w∈box f ∧ passesBox rs w=true := by
  exact mem_restrictBox (box f) rs w

theorem box_results :
    (box first).length=408 ∧ (box second).length=544 ∧
    (boxAfter first firstRows).length=8 ∧
    ((boxAfter first firstRows).filter (passesBox (extraRows.take 1))).length=1 ∧
    ((boxAfter first firstRows).filter (passesBox extraRows))=[] ∧
    boxAfter second secondRows=[] := by decide +kernel

theorem no_first_box (n j : ℤ) (tr : Bool) (hn : -8≤n ∧ n≤8) (hj : -8≤j ∧ j≤8)
    (hm : 3≤j.natAbs) :
    ¬ (passesBox firstRows (n,j,tr)=true ∧ passesBox extraRows (n,j,tr)=true) := by
  rintro ⟨hmain,hextra⟩
  have hb : (n,j,tr)∈box first := (box_exact first n j tr).mpr ⟨hn,hj,hm⟩
  have h := (mem_boxAfter first firstRows _).mpr ⟨hb,hmain⟩
  have he := List.mem_filter.mpr ⟨h,hextra⟩
  rw [box_results.2.2.2.2.1] at he
  simp at he

theorem no_second_box (n j : ℤ) (tr : Bool) (hn : -8≤n ∧ n≤8) (hj : -8≤j ∧ j≤8)
    (hm : 1≤j.natAbs) :
    passesBox secondRows (n,j,tr)≠true := by
  intro hc
  have hb : (n,j,tr)∈box second := (box_exact second n j tr).mpr ⟨hn,hj,hm⟩
  have h := (mem_boxAfter second secondRows _).mpr ⟨hb,hc⟩
  rw [box_results.2.2.2.2.2] at h
  simp at h

end OMA.WitnessDiagonalGapMWLattice

#print axioms OMA.WitnessDiagonalGapMWLattice.marks_checked
#print axioms OMA.WitnessDiagonalGapMWLattice.period_sound
#print axioms OMA.WitnessDiagonalGapMWLattice.periods_checked
#print axioms OMA.WitnessDiagonalGapMWLattice.first_intersection
#print axioms OMA.WitnessDiagonalGapMWLattice.second_intersection
#print axioms OMA.WitnessDiagonalGapMWLattice.profiles
#print axioms OMA.WitnessDiagonalGapMWLattice.box_exact
#print axioms OMA.WitnessDiagonalGapMWLattice.box_results
#print axioms OMA.WitnessDiagonalGapMWLattice.no_first_box
#print axioms OMA.WitnessDiagonalGapMWLattice.no_second_box

