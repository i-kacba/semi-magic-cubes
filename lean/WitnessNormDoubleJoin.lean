import WitnessSingleSecantCosetsGeometry
import WholeSquareBiaxialDescentMap

/-! R93: two norm-constrained doubles joined at one adjacent corner. -/

namespace OMA.WitnessNormDoubleJoin

open OMA.WitnessSingleSecantCosets (Strip physical corner values six_sums)
open OMA.WitnessMovingEdgeTwists (Pair encode decode arm multiple)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.SemiMagicCubes.WholeSquareBiaxialDescent (doubled)

abbrev Label := ℕ × ℕ × ℕ
abbrev Frame := Label × ℕ × Strip
abbrev Word := ℤ × ℤ

deriving instance DecidableEq for Strip

def denominator (c : ℕ) (t : ℚ) : ℚ :=
  if c=1 then 1-t^2 else 3*t^2-1

def ratio (c : ℕ) (t : ℚ) : ℚ :=
  (if c=1 then 2*t-t^2 else 6*t^2-6*t+1)/denominator c t

def normWitness (c : ℕ) (t : ℚ) : ℚ :=
  if c=1 then 1+t*(ratio c t-1) else 1+t*(ratio c t-2)

def eisenstein (a b : ℚ) : ℚ := a^2-a*b+b^2

private theorem norm_of_quotient {n d t b c u : ℚ} (hd : d≠0)
    (h : n^2-n*d+d^2=c*(d+t*(n-b*d))^2) :
    eisenstein u (u*(n/d))=c*(u*(1+t*(n/d-b)))^2 := by
  have hl : d^2*eisenstein u (u*(n/d))=u^2*(n^2-n*d+d^2) := by
    calc
      _ = u^2*((n/d*d)^2-(n/d*d)*d+d^2) := by unfold eisenstein; ring
      _ = _ := by rw [div_mul_cancel₀ _ hd]
  have hr : d*(1+t*(n/d-b))=d+t*(n-b*d) := by
    calc
      _ = d+t*(n/d*d-b*d) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [hl,h,←hr]
  ring

theorem norm_identity {c : ℕ} (hc : c=1 ∨ c=3) {t : ℚ}
    (hd : denominator c t≠0) (u : ℚ) :
    eisenstein u (u*ratio c t)=(c:ℚ)*(u*normWitness c t)^2 := by
  rcases hc with rfl|rfl
  · have hd' : 1-t^2≠0 := by simpa [denominator] using hd
    simpa [ratio,normWitness,denominator] using
      norm_of_quotient (n := 2*t-t^2) (t := t) (b := 1) (c := 1) (u := u) hd' (by ring)
  · have hd' : 3*t^2-1≠0 := by simpa [denominator] using hd
    simpa [ratio,normWitness,denominator] using
      norm_of_quotient (n := 6*t^2-6*t+1) (t := t) (b := 2) (c := 3) (u := u) hd' (by ring)

def slope (l : Label) : ℚ := (l.2.1:ℚ)/l.2.2
def reading (l : Label) : ℚ := ratio l.1 (slope l)

def Label.InScope (l : Label) : Prop :=
  (l.1=1 ∨ l.1=3) ∧ 0<l.2.1 ∧ l.2.1≤l.2.2 ∧ l.2.2≤24 ∧ l.2.1.Coprime l.2.2 ∧
    denominator l.1 (slope l)≠0 ∧ 1<reading l ∧ reading l^3<2

instance (l : Label) : Decidable l.InScope := by unfold Label.InScope; infer_instance

def labels : List Label :=
  ([1,3].flatMap fun c => (List.range 25).flatMap fun n =>
    (List.range 25).map (fun m => (c,m,n))).filter (fun l => decide l.InScope)

theorem labels_exact (l : Label) : l∈labels ↔ l.InScope := by
  unfold labels
  rw [List.mem_filter]
  constructor
  · exact fun h => of_decide_eq_true h.2
  · intro h
    rcases l with ⟨c,m,n⟩
    have hc : c∈[1,3] := by simpa [Label.InScope] using h.1
    have hmn : m≤n := h.2.2.1
    have hn' : n≤24 := h.2.2.2.1
    have hm : m∈List.range 25 := List.mem_range.mpr (by omega)
    have hn : n∈List.range 25 := List.mem_range.mpr (by omega)
    exact ⟨List.mem_flatMap.mpr ⟨c,hc,List.mem_flatMap.mpr
      ⟨n,hn,List.mem_map.mpr ⟨m,hm,rfl⟩⟩⟩,decide_eq_true h⟩

def tails : List ℕ := [6,7,8]

def affinePair (D : ℚ) (p : Option Pair) : Option Pair := do
  let T ← p
  if T.1=0 then none else some (decode D T)

def frame (l : Label) (k : ℕ) : Option Strip := do
  let r := reading l
  let D := r^3-1
  let H := encode D (1,r)
  let p ← affinePair D (mordellAdd (some H) (some H))
  let t ← affinePair D (multiple H (-(k:ℤ)))
  if 0<p.1 ∧ p.1<1 ∧ 1<t.1 ∧ [p.1,p.2,1,r,t.1,t.2].Nodup then
    some ⟨p.1,p.2,1,r,t.1,t.2⟩
  else none

def frames : List Frame :=
  labels.flatMap fun l => tails.filterMap (fun k => (frame l k).map (fun s => (l,k,s)))

theorem frame_coverage {l : Label} (hl : l.InScope) {k : ℕ} (hk : k∈tails)
    {s : Strip} (hs : frame l k=some s) : (l,k,s)∈frames := by
  exact List.mem_flatMap.mpr ⟨l,(labels_exact l).mpr hl,List.mem_filterMap.mpr
    ⟨k,hk,by simp [hs]⟩⟩

def doubleRatio (r : ℚ) : ℚ := (2*r^3-1)/(r*(2-r^3))

def primitiveNorm (r : ℚ) : ℕ := r.den^2+r.num.natAbs^2-r.den*r.num.natAbs

def splitPart (r : ℚ) : ℕ :=
  let L := primitiveNorm r
  if 3∣L then L/3 else L

def splitCheck (r : ℚ) : Bool :=
  let B := splitPart r
  let q := doubleRatio r
  decide (1<B ∧ (primitiveNorm r=B ∨ primitiveNorm r=3*B) ∧
    (∀ p∈B.primeFactors, p%3=1) ∧
    B^3∣q.den^2+q.den*q.num.natAbs+q.num.natAbs^2)

def lastRoot (s : Strip) (l : Label) : ℚ := s.b*doubleRatio (reading l)
def middle (s : Strip) (z : ℚ) : ℚ := z^3+s.d^3-s.a^3
def last (s : Strip) (z : ℚ) : ℚ := z^3+s.u^3-s.a^3

def secondHalf (s : Strip) (l : Label) : Pair :=
  let r := reading l
  let α := s.b/(doubled 1 r).2
  (α,α*r)

def commonSplit (s : Strip) (l : Label) : Bool :=
  let z := lastRoot s l
  let M := s.a.den.lcm (s.b.den.lcm z.den)
  let A := s.a.num.natAbs*(M/s.a.den)
  let B := s.b.num.natAbs*(M/s.b.den)
  let C := z.num.natAbs*(M/z.den)
  decide ((splitPart s.e).gcd (splitPart (reading l)) ^ 3∣(C-A)*(A+B+C))

def sharedAnchor (s : Strip) (l : Label) : Bool :=
  let z := lastRoot s l
  let h := secondHalf s l
  let D := z^3-s.b^3
  let P := some (encode D h)
  splitCheck s.e && splitCheck (reading l) && commonSplit s l &&
    decide (0<h.1 ∧ h.1<h.2 ∧ s.b<z ∧ h.2^3-h.1^3=D ∧
    eisenstein h.1 h.2=(l.1:ℚ)*(h.1*normWitness l.1 (slope l))^2 ∧
    affinePair D (mordellAdd P P)=some (s.b,z))

def primary (s : Strip) (l : Label) : Bool :=
  let z := lastRoot s l
  sharedAnchor s l && !cubeRat (middle s z) && !cubeRat (last s z)

def words : List Word := [(1,1),(1,-1),(-1,1),(2,0),(0,2),(2,-1),(-1,2),(2,1),(1,2)]

def transverse (s : Strip) (w : Word) : Option Pair := arm (s.a,s.d) (s.b,s.e) w

def validTransverse (s : Strip) (w : Word) : Bool :=
  ((transverse s w).map (physical s)).getD false

def fallbackTest (s : Strip) (w : Word) : Bool :=
  ((transverse s w).map (fun p =>
    decide (p.2^3-p.1^3=s.gap) && (!physical s p || !cubeRat (corner s p)))).getD true

def frameTest (f : Frame) : Bool :=
  let (l,_,s) := f
  let r := reading l
  let D := r^3-1
  let T := some (encode D (s.u,s.v))
  decide (0<s.a ∧ s.a<s.d ∧ s.d<s.u ∧ s.d=1 ∧ s.e=r ∧
    (s.a,s.b)=((doubled 1 r).2,(doubled 1 r).1) ∧
    s.e^3-s.d^3=s.horizontal ∧ s.v^3-s.u^3=s.horizontal ∧ mordellAdd T T≠none) &&
    labels.all (primary s) && words.all (fallbackTest s)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem split_checked : labels.all (fun l => splitCheck (reading l))=true := by
  decide +kernel

theorem checked :
    (labels.filter (fun l => l.1==1)).length=15 ∧ (labels.filter (fun l => l.1==3)).length=5 ∧
    labels.length=20 ∧ frames.length=17 ∧ words.length=9 ∧
    (frames.flatMap (fun f => words.map (validTransverse f.2.2))).count true=34 ∧
    frames.all frameTest=true := by
  decide +kernel

theorem distinct_from_middle {G : Type*} [AddCommGroup G] {H T : G} (h : (2:ℕ) • T≠0) :
    (2:ℕ) • H+(2:ℕ) • T≠(2:ℕ) • H := by
  intro e
  apply h
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem primary_result {l : Label} {k : ℕ} {s : Strip} (h : (l,k,s)∈frames)
    {t : Label} (ht : t∈labels) :
    sharedAnchor s t=true ∧
    (¬ ∃ x : ℚ, x^3=middle s (lastRoot s t)) ∧ (¬ ∃ y : ℚ, y^3=last s (lastRoot s t)) := by
  have he := List.all_eq_true.mp checked.2.2.2.2.2.2 _ h
  have hp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp he).1).2 _ ht
  have e := Bool.and_eq_true_iff.mp hp
  have hmid := Bool.and_eq_true_iff.mp e.1
  refine ⟨hmid.1,?_,?_⟩
  · rintro ⟨x,hx⟩
    have hc := cubeRat_of_cube x
    rw [hx] at hc
    simp [hc] at hmid
  · rintro ⟨x,hx⟩
    have hc := cubeRat_of_cube x
    rw [hx] at hc
    simp [hc] at e

theorem transverse_result {l : Label} {k : ℕ} {s : Strip} (h : (l,k,s)∈frames) {w : Word}
    (hw : w∈words) {p : Pair} (hp : transverse s w=some p) (hphys : physical s p=true) :
    ((∀ i, ∑ j, values s p i j = ∑ j, values s p 0 j) ∧
      (∀ j, ∑ i, values s p i j = ∑ j, values s p 0 j)) ∧ ¬ ∃ x : ℚ, x^3=corner s p := by
  have he := List.all_eq_true.mp checked.2.2.2.2.2.2 _ h
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp he).2 _ hw
  have hx : p.2^3-p.1^3=s.gap ∧ cubeRat (corner s p)=false := by
    simpa [fallbackTest,hp,hphys,Bool.and_eq_true_iff] using ht
  refine ⟨six_sums s p hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hx.1,?_⟩
  rintro ⟨x,e⟩
  have hc := cubeRat_of_cube x
  rw [e,hx.2] at hc
  contradiction

def controlStrip : Strip := (frame (3,4,9) 6).getD ⟨0,0,0,0,0,0⟩
def controlPair : Pair := (1787958131/1197657216,21461820913/13174229376)

theorem control_verified :
    ((3,4,9),6,controlStrip)∈frames ∧ transverse controlStrip (1,-1)=some controlPair ∧
    physical controlStrip controlPair=true ∧
    controlStrip.a=2015/12936 ∧ controlStrip.b=1021/1176 ∧
    controlStrip.d=1 ∧ controlStrip.e=13/11 ∧
    eisenstein 1 (13/11)=3*(7/11:ℚ)^2 ∧ splitPart (13/11)=49 := by
  decide +kernel

open WeierstrassCurve
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (curve coords coords_nsmul mulN)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int equation_c eqn_c)

def secondGap : ℚ := controlPair.1^3-controlStrip.b^3
def coefficient : ℚ := -432*secondGap^2
def markCoords : Pair := encode secondGap (controlStrip.b,controlPair.1)
abbrev E := (curve coefficient).toAffine

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem smooth : (curve coefficient).Δ≠0 := by decide +kernel
theorem mark_equation : markCoords.2^2=markCoords.1^3+coefficient := by decide +kernel

noncomputable def mark : E.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (equation_c mark_equation))

theorem good11 : Good 11 coefficient (coefficient:ZMod 11) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem reduce_mark : coords (redHom good11 mark)=some (3,2) := by
  have hx : Intg 11 markCoords.1 := by decide +kernel
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP good11 mark)=some (3,2)
  unfold mark
  rw [redP_some_int good11 _ hx]
  change some (((markCoords.1:ZMod 11).val),((markCoords.2:ZMod 11).val))=some (3,2)
  decide +kernel

theorem local_no_half (x y : ZMod 11) :
    y^2=x^3+(coefficient:ZMod 11) →
      mulN 11 (some (x.val,y.val)) 2≠some (3,2) := by
  revert x y
  decide +kernel

theorem control_no_second_half (T : E.Point) : (2:ℕ) • T≠mark := by
  intro h
  have hr := congrArg (redHom good11) h
  rw [map_nsmul] at hr
  have hc := congrArg coords hr
  have hm := coords_nsmul (by decide : (11:ℕ)≠2)
    (rfl : coords (redHom good11 T)=coords (redHom good11 T)) 2
  rw [reduce_mark,hm] at hc
  cases he : redHom good11 T with
  | zero =>
    rw [he] at hc
    exact (by decide : mulN 11 none 2≠some (3,2)) hc
  | some x y hT =>
    rw [he] at hc
    exact local_no_half x y (eqn_c hT.1) hc

end OMA.WitnessNormDoubleJoin

#print axioms OMA.WitnessNormDoubleJoin.norm_identity
#print axioms OMA.WitnessNormDoubleJoin.labels_exact
#print axioms OMA.WitnessNormDoubleJoin.frame_coverage
#print axioms OMA.WitnessNormDoubleJoin.checked
#print axioms OMA.WitnessNormDoubleJoin.split_checked
#print axioms OMA.WitnessNormDoubleJoin.distinct_from_middle
#print axioms OMA.WitnessNormDoubleJoin.primary_result
#print axioms OMA.WitnessNormDoubleJoin.transverse_result
#print axioms OMA.WitnessNormDoubleJoin.control_verified
#print axioms OMA.WitnessNormDoubleJoin.local_no_half
#print axioms OMA.WitnessNormDoubleJoin.control_no_second_half
