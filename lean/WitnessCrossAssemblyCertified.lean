import WitnessCrossAssemblyData

/-! Completeness of the recorded rectangle joins and independent-corner tests. -/

namespace OMA.WitnessCrossAssembly

open Data
open OMA.WitnessIndependentAxes
  (Key Code Mask MaskOK RootCode PairCode encode encodeRoot onePass cube_pass Cubical force)

def disjoint (a b : List ℕ) : Bool := a.all fun x => !(b.contains x)

theorem disjoint_sound {a b : List ℕ} (h : disjoint a b=true) {x : ℕ} (ha : x ∈ a) :
    x ∉ b := by
  have t := List.all_eq_true.mp h x ha
  simpa using t

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem rect_codes : oldRectangles.map fingerprint=oldRectangleCodes ∧
    newRectangles.map fingerprint=newRectangleCodes := by decide +kernel

theorem band_codes : oldBands.map bandFingerprint=oldBandCodes ∧
    newBands.map bandFingerprint=newBandCodes := by decide +kernel

theorem new_class_counts :
    oldRectangleCodes.length=432 ∧ newRectangleCodes.length=132 ∧
    oldBandCodes.length=183 ∧ newBandCodes.length=60 ∧
    disjoint newRectangleCodes oldRectangleCodes=true ∧ disjoint newBandCodes oldBandCodes=true ∧
    newRectangleCodes.Nodup ∧ newBandCodes.Nodup := by decide +kernel

theorem no_archive_rectangle {k : ℚ × ℚ × ℚ} (h : k ∈ newRectangles) : k ∉ oldRectangles := by
  intro ho
  have hn : fingerprint k ∈ newRectangles.map fingerprint := List.mem_map.mpr ⟨k,h,rfl⟩
  have ha : fingerprint k ∈ oldRectangles.map fingerprint := List.mem_map.mpr ⟨k,ho,rfl⟩
  rw [rect_codes.2] at hn
  rw [rect_codes.1] at ha
  exact disjoint_sound new_class_counts.2.2.2.2.1 hn ha

theorem no_archive_band {k : List ℚ} (h : k ∈ newBands) : k ∉ oldBands := by
  intro ho
  have hn : bandFingerprint k ∈ newBands.map bandFingerprint := List.mem_map.mpr ⟨k,h,rfl⟩
  have ha : bandFingerprint k ∈ oldBands.map bandFingerprint := List.mem_map.mpr ⟨k,ho,rfl⟩
  rw [band_codes.2] at hn
  rw [band_codes.1] at ha
  exact disjoint_sound new_class_counts.2.2.2.2.2.1 hn ha

def pairsOf (a : Record) : List Record := records.filter fun b => decide (admissible a b)

theorem record_bounds :
    (List.range 48).all (fun n => (records.filter fun r => r.site==n).length==5) = true ∧
    records.all (fun r => decide (r.site<48 ∧ r.shape<newRectangles.length ∧
      r.row≤arms.length ∧ r.col≤arms.length))=true := by
  decide +kernel

theorem checked_joins :
    records.length=240 ∧ (records.map fun a => (pairsOf a).length).sum=120 ∧
    records.all (fun a => (pairsOf a).all (pairing records a))=true := by
  decide +kernel

theorem all_rectangle_joins_replay {a b : Record} (ha : a ∈ records) (hb : b ∈ records)
    {k : ℚ × ℚ × ℚ} (hka : shapeOf newRectangles a=some k)
    (hkb : shapeOf newRectangles b=some k) (different : a.site≠b.site)
    (ar : 0<a.row) (bc : 0<b.col) :
    ∃ c ∈ records, shapeOf newRectangles c=some k ∧
      armOf arms c.row=armOf arms a.row ∧ armOf arms c.col=armOf arms b.col := by
  have hd : newRectangles.Nodup := by
    apply List.Nodup.of_map fingerprint
    rw [rect_codes.2]
    exact new_class_counts.2.2.2.2.2.2.1
  have hj : admissible a b := ⟨different,same_shape_id hd hka hkb,ar,bc⟩
  have hp : b ∈ pairsOf a := List.mem_filter.mpr ⟨hb,decide_eq_true hj⟩
  have test := List.all_eq_true.mp (List.all_eq_true.mp checked_joins.2.2 a ha) b hp
  obtain ⟨c,hc,he⟩ := resolve_pairing test hj
  have eq := replay_coordinates he newRectangles arms
  exact ⟨c,hc,eq.1.symm.trans hka,eq.2.1.symm,eq.2.2.symm⟩

def select {α : Type} (p : α × α) (second : Bool) : α := if second then p.2 else p.1

theorem select_encode (m : ℕ) (a : Key) (i : Bool) :
    select (encodeRoot m a.1,encodeRoot m a.2) i=encodeRoot m (select a i) := by
  cases i <;> rfl

def cornerPass : List Mask → Code → Code → Bool → Bool → Bool
  | m::ms,a::as,b::bs,i,j =>
    onePass m (select a i) (select b j) && cornerPass ms as bs i j
  | [],[],[],_,_ => true
  | _,_,_,_,_ => false

theorem passes_cube {M : List Mask} (good : ∀ m ∈ M, MaskOK m)
    {a b : Key} (i j : Bool) (h : Cubical (force (select a i) (select b j))) :
    cornerPass M (encode M a) (encode M b) i j=true := by
  induction M with
  | nil => rfl
  | cons m ms ih =>
    have tail := ih (fun q hq => good q (by simp [hq]))
    simp only [encode] at tail
    simp only [encode,List.map_cons,cornerPass,select_encode]
    rw [cube_pass (good m (by simp)) h,tail]
    rfl

def fourRejected (a b : Code) : Bool :=
  !cornerPass masks a b false false && !cornerPass masks a b false true &&
    !cornerPass masks a b true false && !cornerPass masks a b true true

def groupRejected (g : List Code × List Code) : Bool :=
  g.1.all fun a => g.2.all (fourRejected a)

def groupCode (g : List Key × List Key) : List Code × List Code :=
  (g.1.map (encode masks),g.2.map (encode masks))

set_option synthInstance.maxSize 512 in
theorem axis_codes : axisGroups.map groupCode=codeGroups := by decide +kernel

theorem valid_masks : ∀ m ∈ masks, MaskOK m := by
  intro m hm
  have test : masks.all (fun m => decide (MaskOK m))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test m hm)

theorem pairs_count : (codeGroups.map fun g => g.1.length*g.2.length).sum=648 := by
  decide +kernel

theorem every_cross_rejected : codeGroups.all groupRejected=true := by decide +kernel

theorem no_cross_corner {a b : Key} {L R : List Key} (hg : (L,R) ∈ axisGroups)
    (ha : a ∈ L) (hb : b ∈ R) (i j : Bool) :
    ¬ Cubical (force (select a i) (select b j)) := by
  have g : groupCode (L,R) ∈ codeGroups := by
    rw [←axis_codes]
    exact List.mem_map.mpr ⟨(L,R),hg,rfl⟩
  have test := List.all_eq_true.mp every_cross_rejected _ g
  have e := List.all_eq_true.mp
    (List.all_eq_true.mp test _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) _
    (List.mem_map.mpr ⟨b,hb,rfl⟩)
  intro h
  have yes := passes_cube valid_masks i j h
  cases i <;> cases j <;> simp [fourRejected,yes] at e

end OMA.WitnessCrossAssembly

#print axioms OMA.WitnessCrossAssembly.rect_codes
#print axioms OMA.WitnessCrossAssembly.band_codes
#print axioms OMA.WitnessCrossAssembly.no_archive_rectangle
#print axioms OMA.WitnessCrossAssembly.no_archive_band
#print axioms OMA.WitnessCrossAssembly.record_bounds
#print axioms OMA.WitnessCrossAssembly.checked_joins
#print axioms OMA.WitnessCrossAssembly.all_rectangle_joins_replay
#print axioms OMA.WitnessCrossAssembly.passes_cube
#print axioms OMA.WitnessCrossAssembly.axis_codes
#print axioms OMA.WitnessCrossAssembly.pairs_count
#print axioms OMA.WitnessCrossAssembly.every_cross_rejected
#print axioms OMA.WitnessCrossAssembly.no_cross_corner
