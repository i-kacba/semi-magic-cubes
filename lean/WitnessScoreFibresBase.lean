import WitnessScoreFibres

/-! The 16 marked multiples and the bounded single-axis parameter pool. -/

namespace OMA.WitnessScoreFibres

open OMA.WitnessCubeClassJoin (Point)

def mordellAdd : Option Point → Option Point → Option Point
  | none, p => p
  | p, none => p
  | some (x,y), some (u,v) =>
    if x=u ∧ (y≠v ∨ y=0) then none else
      let m := if x=u then 3*x^2/(2*y) else (v-y)/(u-x)
      let X := m^2-x-u
      some (X,m*(x-X)-y)

def marker : Point := (36,108)

def multiple : ℕ → Option Point
  | 0 => none
  | n+1 => mordellAdd (multiple n) (some marker)

def toScore (p : Point) : Option Point :=
  if p.1=0 then none else
    let x := (324+p.2)/(6*p.1)
    let y := (324-p.2)/(6*p.1)
    some (min x y,max x y)

def allScores : List (ℕ × Point) := (List.range 16).filterMap fun n =>
  ((multiple (n+1)).bind toScore).map (fun p => (n+1,p))

theorem orbit_exact {n : ℕ} {p : Point} : (n,p) ∈ allScores ↔
    ∃ i < 16, n=i+1 ∧ (multiple (i+1)).bind toScore=some p := by
  simp only [allScores,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,q,hq,h₁,h₂⟩
    exact ⟨i,hi,h₁.symm,h₂ ▸ hq⟩
  · rintro ⟨i,hi,rfl,h⟩
    exact ⟨i,hi,p,h,rfl,rfl⟩

def strictScores : List (ℕ × Point) := allScores.filter fun (_,x,y) => decide (1<x ∧ x<y ∧ y<2)

def baseShapes : List Shape := strictScores.flatMap fun (_,x,y) =>
  [fixedShape 2 2 x y,fixedShape 2 2 y x]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem base_scope : strictScores.map Prod.fst=[6,13] ∧
    allScores.all (fun (_,x,y) => decide (x^3+y^3=9))=true := by decide +kernel

def properFractions : List ℚ := (List.range 65).flatMap fun d =>
  ((List.range d).filter fun n => 0<n && Nat.Coprime n d).map fun (n : ℕ) => (n:ℚ)/d

theorem proper_mem {q : ℚ} (hp : 0<q) (hq : q<1) (hd : q.den≤64) : q ∈ properFractions := by
  have hdQ : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  have e := Rat.num_div_den q
  have hn : (0:ℚ)<q.num := (div_pos_iff_of_pos_right hdQ).mp (by rwa [e])
  have hn' : 0<q.num := by exact_mod_cast hn
  have hc : (q.num.natAbs:ℚ)=q.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hn'.le]
  have hlt : (q.num.natAbs:ℚ)<q.den := by
    rw [hc]
    exact (div_lt_one hdQ).mp (by rwa [e])
  unfold properFractions
  refine List.mem_flatMap.mpr ⟨q.den,List.mem_range.mpr (by omega),?_⟩
  have cop : q.num.natAbs.Coprime q.den := q.reduced
  have mem : q.num.natAbs ∈ (List.range q.den).filter (fun n => 0<n && Nat.Coprime n q.den) := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by exact_mod_cast hlt),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.natAbs_pos.mpr hn'.ne'),decide_eq_true cop⟩⟩
  exact (List.mem_map (f := fun n : ℕ => (n:ℚ)/(q.den:ℚ))).mpr ⟨q.num.natAbs,mem,by rw [hc,e]⟩

def smallAnchors : List ℚ :=
  (properFractions.filter (fun q => decide (1/9<q^3 ∧ q^3<1/8))).map (fun q => 1-q^3)

def intrinsicAnchors : List ℚ :=
  (((allScores.flatMap fun (_,x,y) => [x,y]).filter fun z => decide (8<z^3 ∧ z^3<9)).map
    (fun z => 1-1/z^3)).eraseDups

def freeAnchors : List ℚ := (smallAnchors++intrinsicAnchors).eraseDups

theorem positive_band {t a : ℚ} (ht : 0<t) (ha : a^3=1-t)
    (hu : 0<1-(9/8:ℚ)*t) (hv : 0<1-(7/8:ℚ)/t) : 1/9<a^3 ∧ a^3<1/8 := by
  have e := (div_lt_iff₀ ht).mp (sub_pos.mp hv)
  constructor <;> linarith only [ha,hu,e]

theorem bounded_in_pool {a : ℚ} (ha : 0<a) (ha' : a<1) (hd : a.den≤64)
    (lo : 1/9<a^3) (hi : a^3<1/8) : 1-a^3 ∈ freeAnchors := by
  have h : a ∈ properFractions.filter (fun q => decide (1/9<q^3 ∧ q^3<1/8)) :=
    List.mem_filter.mpr ⟨proper_mem ha ha' hd,decide_eq_true ⟨lo,hi⟩⟩
  apply List.mem_eraseDups.mpr
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a,h,rfl⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem base_free_checked :
    smallAnchors.length=23 ∧ intrinsicAnchors.length=2 ∧
    baseShapes.all (fun s => freeAnchors.all (fails s))=true := by decide +kernel

theorem no_base_free {s : Shape} (hs : s ∈ baseShapes) {t : ℚ} (ht : t ∈ freeAnchors) :
    ¬ ∀ q ∈ fibre s t, ∃ r : ℚ, 0<r ∧ r^3=q := by
  exact failure_sound (List.all_eq_true.mp (List.all_eq_true.mp base_free_checked.2.2 _ hs) _ ht)

end OMA.WitnessScoreFibres

#print axioms OMA.WitnessScoreFibres.orbit_exact
#print axioms OMA.WitnessScoreFibres.base_scope
#print axioms OMA.WitnessScoreFibres.positive_band
#print axioms OMA.WitnessScoreFibres.bounded_in_pool
#print axioms OMA.WitnessScoreFibres.base_free_checked
#print axioms OMA.WitnessScoreFibres.no_base_free
