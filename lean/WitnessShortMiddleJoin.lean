import WholeSquareAxialSecantArchiveGap3Data
import WholeSquareAxialSecantArchiveGap4Data
import WholeSquareAxialSecantArchiveGap5Data
import WholeSquareAxialSecantArchiveGap6Data
import WholeSquareAxialSecantArchiveGap7Data
import WitnessSingleSecantCosetsGeometry

/-! R92: ordered halves, normalized column joins, and the missing cube. -/

namespace OMA.WitnessShortMiddleJoin

open OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
  (GapRecord Mark rankCheck validMarks decade3Blocks decade4Blocks decade5Blocks decade6Blocks decade7Blocks)
open OMA.WitnessMovingEdgeTwists (Pair encode decode arm)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessBandCosetJoin (affineCoords affineCoords_add affineCoords_neg affineCoords_injective)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessSingleSecantCosets (Strip physical corner values six_sums avoids avoids_sound axisDet)

abbrev Rows := Pair × Pair × Pair
abbrev Word := ℤ × ℤ

theorem ordered_half_relation {G : Type*} [AddCommGroup G] {P Q R H : G}
    (hp : P=(2:ℕ) • H) (hq : Q=R+H) : P+(2:ℕ) • R=(2:ℕ) • Q := by
  rw [hp,hq]
  abel

theorem half_recovery {G : Type*} [AddCommGroup G] {P Q R : G}
    (h : P+(2:ℕ) • R=(2:ℕ) • Q) : P=(2:ℕ) • (Q-R) ∧ Q=R+(Q-R) := by
  constructor
  · calc P = (P+(2:ℕ) • R)-(2:ℕ) • R := by abel
         _ = _ := by rw [h]; abel
  · abel

def archive : List GapRecord :=
  (decade3Blocks++decade4Blocks++decade5Blocks++decade6Blocks++decade7Blocks).flatMap (·.2.2)

def oldGaps : List ℕ :=
  [1080^3-564^3,792^3-564^3,2344^3-708^3,2354^3-708^3,82348059456]

def allowed (D : ℕ) : Bool := oldGaps.all (fun e => !cubeRat ((D:ℚ)/e))

def gap (p : Pair) : ℚ := p.2^3-p.1^3

def affinePair (D : ℚ) (p : Option Pair) : Option Pair := do
  let a ← p
  if a.1=0 then none else some (decode D a)

def ordered (p q r : Pair) : Bool :=
  decide (0<p.1 ∧ p.1<q.1 ∧ q.1<r.1 ∧ [p.1,p.2,q.1,q.2,r.1,r.2].Nodup)

def make (D : ℚ) (h t : Pair) : Option Rows := do
  if h.2^3 ≥ 2*h.1^3 then none else
    let H := some (encode D h)
    let p ← affinePair D (mordellAdd H H)
    let q ← affinePair D (mordellAdd (some (encode D t)) H)
    if ordered p q t then some (p,q,t) else none

def fromMarks (D : ℕ) : List Mark → Option Rows
  | [h,t] => make D (h.1,h.2) (t.1,t.2)
  | _ => none

def fromGap (g : GapRecord) : List Rows :=
  if allowed g.1 then (g.2.sublistsLen 2).filterMap (fromMarks g.1) else []

def formed : List Rows := archive.flatMap fromGap

theorem archive_coverage {D : ℕ} {m : List Mark} (ha : (D,m)∈archive)
    (hd : allowed D=true) {h t : Mark} (ht : [h,t].Sublist m)
    {r : Rows} (hr : make D (h.1,h.2) (t.1,t.2)=some r) : r∈formed := by
  have hm : [h,t]∈m.sublistsLen 2 := List.mem_sublistsLen.mpr ⟨ht,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨(D,m),ha,?_⟩
  simp only [fromGap,hd,if_true]
  exact List.mem_filterMap.mpr ⟨[h,t],hm,hr⟩

def exactType (r : Rows) : Bool :=
  let D := gap r.1
  let p := encode D r.1
  let q := encode D r.2.1
  let t := encode D r.2.2
  let s := mordellAdd (some q) (some (t.1,-t.2))
  decide (mordellAdd s s = some p)

theorem actual_half {B : ℚ} (r : Rows) {P Q R : (curve B).toAffine.Point}
    (hp : affineCoords P=some (encode (gap r.1) r.1))
    (hq : affineCoords Q=some (encode (gap r.1) r.2.1))
    (hr : affineCoords R=some (encode (gap r.1) r.2.2))
    (h : exactType r=true) : P=(2:ℕ) • (Q-R) := by
  let t := encode (gap r.1) r.2.2
  have d : affineCoords (Q-R)=mordellAdd (some (encode (gap r.1) r.2.1)) (some (t.1,-t.2)) := by
    rw [sub_eq_add_neg,affineCoords_add,hq,affineCoords_neg,hr]
    rfl
  apply affineCoords_injective
  rw [hp,two_nsmul,affineCoords_add,d]
  exact (of_decide_eq_true h).symm

def exchange (p : Pair) : Pair := (p.2,p.1)
def orient (b : Bool) (r : Rows) : Rows :=
  if b then (exchange r.1,exchange r.2.1,exchange r.2.2) else r

def normalized (r : Rows) : Rows :=
  let div (p : Pair) := (p.1/r.1.1,p.2/r.1.1)
  (div r.1,div r.2.1,div r.2.2)

def profile (r : Rows) : Pair := (r.2.1.1,r.2.2.1)

def profiles : List Rows :=
  (formed.flatMap fun r => [normalized (orient false r),normalized (orient true r)]).eraseDups

def profileTest : Bool := profiles.all (fun r => profiles.all
  (fun s => decide (profile r≠profile s ∨ r=s)))

def words : List Word := [(2,0),(0,2),(2,-1),(-1,2),(2,1),(1,2)]

def strip (r : Rows) (b : Bool) : Strip :=
  let (p,q,t) := r
  let (u,v) := if b then (t,q) else (q,t)
  ⟨p.1,p.2,u.1,u.2,v.1,v.2⟩

def trial (r : Rows) (b : Bool) (w : Word) : Option Pair :=
  let s := strip r b
  arm (s.a,s.d) (s.b,s.e) w

def eligible (r : Rows) (b : Bool) (w : Word) : Bool :=
  ((trial r b w).map (physical (strip r b))).getD false

def zeroTest (s : Strip) (p : Pair) : Bool :=
  decide (∀ (a : Bool) (i : Fin 3) (j : Fin 4), avoids s p a i j=true)

def zeroHit (r : Rows) (b : Bool) (w : Word) : Bool :=
  ((trial r b w).map (fun p => physical (strip r b) p && zeroTest (strip r b) p)).getD false

def test (r : Rows) (b : Bool) (w : Word) : Bool :=
  let s := strip r b
  ((trial r b w).map (fun p =>
      decide (p.2^3-p.1^3=s.gap) && (!physical s p || !cubeRat (corner s p)))).getD true

def checkFrames (frames : List Rows) : Bool := frames.all (fun r =>
  decide (gap r.1=gap r.2.1 ∧ gap r.1=gap r.2.2) &&
    [false,true].all (fun b => words.all (test r b)))

def count (frames : List Rows) (p : Rows → Bool → Word → Bool) : ℕ :=
  (frames.flatMap (fun r => [false,true].flatMap (fun b => words.map (p r b)))).count true

def zeroFrames : List Rows :=
  [((62,285),(243,334),(2763,2764)),((59,762),(176,765),(699,922))]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem survey_checked :
    archive.length=125 ∧ archive.all (fun g => validMarks g.1 g.2)=true ∧
    formed.length=26 ∧ profiles.length=30 ∧ profileTest=true ∧
    formed.all exactType=true := by
  decide +kernel

theorem no_distinct_join {r s : Rows} (hr : r∈formed) (hs : s∈formed) (b c : Bool)
    (h : profile (normalized (orient b r))=profile (normalized (orient c s))) :
    normalized (orient b r)=normalized (orient c s) := by
  have mem (r : Rows) (hr : r∈formed) (b : Bool) : normalized (orient b r)∈profiles := by
    apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨r,hr,by cases b <;> simp⟩
  have e := List.all_eq_true.mp (List.all_eq_true.mp survey_checked.2.2.2.2.1 _
    (mem r hr b)) _ (mem s hs c)
  exact (of_decide_eq_true e).resolve_left (fun hn => hn h)

theorem completion_checked :
    checkFrames formed=true ∧ count formed eligible=39 ∧ count formed zeroHit=39 ∧
    checkFrames zeroFrames=true ∧ count zeroFrames eligible=2 ∧ count zeroFrames zeroHit=2 := by
  decide +kernel

private theorem trial_facts {r : Rows} (hr : r∈formed ∨ r∈zeroFrames) (b : Bool) {w : Word}
    (hw : w∈words) {p : Pair} (hp : trial r b w=some p) (hphys : physical (strip r b) p=true) :
    (strip r b).e^3-(strip r b).d^3=(strip r b).horizontal ∧
    (strip r b).v^3-(strip r b).u^3=(strip r b).horizontal ∧
    p.2^3-p.1^3=(strip r b).gap ∧ cubeRat (corner (strip r b) p)=false := by
  have hf : r∈formed → checkFrames formed=true := fun _ => completion_checked.1
  have hg : r∈zeroFrames → checkFrames zeroFrames=true := fun _ => completion_checked.2.2.2.1
  have e := hr.elim
    (fun h => List.all_eq_true.mp (hf h) _ h)
    (fun h => List.all_eq_true.mp (hg h) _ h)
  have he := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).2 b
    (by cases b <;> simp)) _ hw
  have hgaps := of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
  have hs : p.2^3-p.1^3=(strip r b).gap ∧ cubeRat (corner (strip r b) p)=false := by
    simpa [test,hp,hphys,Bool.and_eq_true_iff] using he
  refine ⟨?_,?_,hs⟩
  · rcases r with ⟨a,d,u⟩
    cases b
    · exact hgaps.1.symm
    · exact hgaps.2.symm
  · rcases r with ⟨a,d,u⟩
    cases b
    · exact hgaps.2.symm
    · exact hgaps.1.symm

theorem no_completion {r : Rows} (hr : r∈formed ∨ r∈zeroFrames) (b : Bool) {w : Word}
    (hw : w∈words) {p : Pair} (hp : trial r b w=some p) (hphys : physical (strip r b) p=true) :
    ¬ ∃ x : ℚ, x^3=corner (strip r b) p := by
  rintro ⟨x,hx⟩
  have hc := cubeRat_of_cube x
  rw [hx,(trial_facts hr b hw hp hphys).2.2.2] at hc
  contradiction

theorem trial_sums {r : Rows} (hr : r∈formed ∨ r∈zeroFrames) (b : Bool) {w : Word}
    (hw : w∈words) {p : Pair} (hp : trial r b w=some p) (hphys : physical (strip r b) p=true) :
    (∀ i, ∑ j, values (strip r b) p i j = ∑ j, values (strip r b) p 0 j) ∧
      (∀ j, ∑ i, values (strip r b) p i j = ∑ j, values (strip r b) p 0 j) := by
  have h := trial_facts hr b hw hp hphys
  exact six_sums _ _ h.1 h.2.1 h.2.2.1

theorem zero_sound {s : Strip} {p : Pair} (h : zeroTest s p=true)
    {x : ℝ} (hx : x^3=(corner s p:ℝ)) (a : Bool) (i : Fin 3) (j : Fin 4) :
    axisDet s p a i j x ≠ 0 :=
  avoids_sound (of_decide_eq_true h a i j) hx

def noArchivedType (g : GapRecord) : Bool :=
  (g.2.sublistsLen 3).all (fun ps => match ps with
    | [p,q,t] => !exactType ((p.1,p.2),(q.1,q.2),(t.1,t.2))
    | _ => false)

theorem no_saved_small_type : archive.all noArchivedType=true := by decide +kernel

theorem near_control :
    ¬ exactType ((248,11052),(1140,11056),(167694,167710)) = true ∧
    ¬ exactType ((248,167694),(11052,167710),(2602869,2603101)) = true ∧
    (0:ℤ)<17634247548137291917-2602869^3 ∧
    10000*(17634247548137291917-2602869^3)<2602870^3-2602869^3 := by
  decide +kernel

theorem pivot_rank_data :
    rankCheck 22910797 [(62,285),(243,334),(2763,2764)] [(7,1),(13,1),(223,1),(1129,1)]
      [(5,2,[0,1,1]),(11,3,[1,1,0]),(17,14,[1,0,0])] = true ∧
    rankCheck 442245349 [(59,762),(176,765),(699,922)] [(7,1),(13,1),(19,1),(31,1),(37,1),(223,1)]
      [(5,3,[1,0,1]),(11,5,[1,0,0]),(23,16,[0,1,0])] = true := by
  decide +kernel

theorem pivot_control :
    let r : Rows := ((62,285),(243,334),(2763,2764))
    let p : Pair := (66479797/13578,66482461/13578)
    r∈zeroFrames ∧ trial r false (-1,2)=some p ∧ physical (strip r false) p=true ∧
    zeroTest (strip r false) p=true ∧ corner (strip r false) p=346613044587748279120261/2503268376552 := by
  decide +kernel

end OMA.WitnessShortMiddleJoin

#print axioms OMA.WitnessShortMiddleJoin.ordered_half_relation
#print axioms OMA.WitnessShortMiddleJoin.half_recovery
#print axioms OMA.WitnessShortMiddleJoin.archive_coverage
#print axioms OMA.WitnessShortMiddleJoin.survey_checked
#print axioms OMA.WitnessShortMiddleJoin.no_distinct_join
#print axioms OMA.WitnessShortMiddleJoin.completion_checked
#print axioms OMA.WitnessShortMiddleJoin.no_completion
#print axioms OMA.WitnessShortMiddleJoin.zero_sound
#print axioms OMA.WitnessShortMiddleJoin.actual_half
#print axioms OMA.WitnessShortMiddleJoin.trial_sums
#print axioms OMA.WitnessShortMiddleJoin.no_saved_small_type
#print axioms OMA.WitnessShortMiddleJoin.near_control
#print axioms OMA.WitnessShortMiddleJoin.pivot_rank_data
#print axioms OMA.WitnessShortMiddleJoin.pivot_control
