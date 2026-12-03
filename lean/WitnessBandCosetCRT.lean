import WitnessBandCosetJoin
import WitnessAdjacentMordellJoin

/-! Full coefficient periods and the exact CRT intersection in the R82 coset. -/

namespace OMA.WitnessBandCosetCRT

open OMA.WitnessBandCosetJoin (D H coefficient mark)
open OMA.WitnessDriftMordellSearch (RP orbitTable orbit_lookup midPoly)
open OMA.WitnessAdjacentMordellJoin (modRat)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (addN mulN)
open OMA.WitnessDiagonalGapMWLattice
  (Pair State Reduced liftPairs lift_exact₂ mem_liftPairs lifted_lt rem rem_mod cubeMask)

structure Place where
  p : ℕ
  m : ℕ
  n : ℕ
  d : ℕ
  e : ℕ

def places : List Place :=
  [⟨73,9,9,9,9⟩, ⟨19,9,9,1,1⟩, ⟨271,27,9,3,1⟩, ⟨739,3,63,1,7⟩,
   ⟨811,21,21,7,1⟩, ⟨67,7,21,1,1⟩, ⟨79,42,6,2,2⟩, ⟨277,42,14,1,1⟩]

def redMark (p : ℕ) (i : Fin 3) : RP :=
  let (x,y) := mark i
  some ((modRat p x).val,(modRat p y).val)

def Place.redWord (r : Place) : Pair → RP :=
  let A := orbitTable r.p (redMark r.p 0) r.m
  let B := orbitTable r.p (redMark r.p 1) r.n
  fun w => addN r.p (redMark r.p 2)
    (addN r.p (A[w.1%r.m]?.getD none) (B[w.2%r.n]?.getD none))

def Place.poly (r : Place) (x y : ℕ) : ℤ :=
  midPoly D ((modRat r.p H).val:ℤ) (x:ℤ) (y:ℤ)

def Place.passes (r : Place) : Pair → Bool :=
  let mask := cubeMask r.p
  fun w => match r.redWord w with
    | none => true
    | some (x,y) => mask.testBit (r.poly x y % (r.p:ℤ)).toNat

def Place.valid (r : Place) : Prop :=
  r.p.Prime ∧ 3 < r.p ∧ coefficient%(r.p:ℤ) ≠ 0 ∧ H.den%r.p ≠ 0 ∧
  ∀ i : Fin 3, (mark i).1.den%r.p ≠ 0

instance (r : Place) : Decidable r.valid := by unfold Place.valid; infer_instance

def fullOrder (p : ℕ) (A : RP) (n : ℕ) : Bool :=
  let L := orbitTable p A n
  (L[n]?.getD none == none) &&
    (List.range (n-1)).all (fun i => (L[i+1]?.getD none).isSome)

def Place.periods (r : Place) : Prop :=
  0 < r.m ∧ 0 < r.n ∧ fullOrder r.p (redMark r.p 0) r.m=true ∧
    fullOrder r.p (redMark r.p 1) r.n=true

instance (r : Place) : Decidable r.periods := by unfold Place.periods; infer_instance

theorem Place.annihilates {r : Place} (h : r.periods) :
    mulN r.p (redMark r.p 0) r.m=none ∧ mulN r.p (redMark r.p 1) r.n=none := by
  have a := (Bool.and_eq_true_iff.mp h.2.2.1).1
  have b := (Bool.and_eq_true_iff.mp h.2.2.2).1
  rw [orbit_lookup _ _ _ _ le_rfl,beq_iff_eq] at a b
  exact ⟨a,b⟩

def Place.support (r : Place) : ℕ :=
  (liftPairs 1 1 r.m r.n [(0,0)] |>.filter r.passes).length

def step (s : State) (r : Place) : State :=
  ⟨s.m*r.d,s.n*r.e,(liftPairs s.m s.n r.d r.e s.classes).filter r.passes⟩

def admissible (s : State) (r : Place) : Prop :=
  0 < r.d ∧ 0 < r.e ∧ r.m ∣ s.m*r.d ∧ r.n ∣ s.n*r.e

instance (s : State) (r : Place) : Decidable (admissible s r) := by
  unfold admissible
  infer_instance

def run (s : State) (rs : List Place) : State := rs.foldl step s

def Valid (s : State) : List Place → Prop
  | [] => True
  | r::rs => admissible s r ∧ Valid (step s r) rs

instance (s : State) (rs : List Place) : Decidable (Valid s rs) := by
  induction rs generalizing s with
  | nil => exact isTrue trivial
  | cons r rs ih => unfold Valid; letI := ih (step s r); infer_instance

theorem step_reduced {s : State} (h : Reduced s.m s.n s.classes) (r : Place) :
    Reduced (step s r).m (step s r).n (step s r).classes := by
  rintro ⟨x,y⟩ hn
  obtain ⟨a,ha,hx,hy⟩ := mem_liftPairs.mp (List.mem_filter.mp hn).1
  exact ⟨lifted_lt (h a ha).1 hx,lifted_lt (h a ha).2 hy⟩

theorem step_exact {s : State} (hm : 0<s.m) (hn : 0<s.n)
    (hr : Reduced s.m s.n s.classes) {r : Place} (hv : admissible s r) (x y : ℕ) :
    (x%(step s r).m,y%(step s r).n) ∈ (step s r).classes ↔
      (x%s.m,y%s.n) ∈ s.classes ∧ r.passes (x,y)=true := by
  have eq : r.redWord (x%(s.m*r.d),y%(s.n*r.e))=r.redWord (x,y) := by
    simp [Place.redWord,Nat.mod_mod_of_dvd _ hv.2.2.1,Nat.mod_mod_of_dvd _ hv.2.2.2]
  simp [step,List.mem_filter,lift_exact₂ hm hn hv.1 hv.2.1 hr,Place.passes,eq]

theorem run_exact (s : State) (rs : List Place) (hm : 0 < s.m) (hn : 0 < s.n)
    (hr : Reduced s.m s.n s.classes) (hv : Valid s rs) (x y : ℕ) :
    (x%(run s rs).m,y%(run s rs).n) ∈ (run s rs).classes ↔
      (x%s.m,y%s.n) ∈ s.classes ∧ ∀ r ∈ rs, r.passes (x,y)=true := by
  induction rs generalizing s with
  | nil => simp [run]
  | cons r rs ih =>
    obtain ⟨h,hs⟩ := hv
    change ((x%(run (step s r) rs).m,y%(run (step s r) rs).n) ∈
      (run (step s r) rs).classes) ↔ _
    rw [ih _ (Nat.mul_pos hm h.1) (Nat.mul_pos hn h.2.1) (step_reduced hr r) hs,
      step_exact hm hn hr h]
    simp [and_assoc]

def initial : State := ⟨1,1,[(0,0)]⟩
def final : State := run initial places

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem place_checked :
    places.all (fun r => decide (r.valid ∧ r.periods))=true := by decide +kernel

theorem support_checked :
    places.map Place.support = [21,54,117,45,126,42,90,168] := by decide +kernel

theorem place_verified {r : Place} (h : r∈places) : r.valid ∧ r.periods :=
  of_decide_eq_true (List.all_eq_true.mp place_checked r h)

theorem final_checked : Valid initial places ∧ final.m=378 ∧ final.n=126 ∧
    final.classes=[] ∧ places.all (fun r => decide (r.m∣378 ∧ r.n∣126))=true := by
  decide +kernel

theorem remainder_lt (x : ℤ) {m : ℕ} (hm : 0 < m) : rem x m < m := by
  have h := Int.emod_lt_of_pos x (show (0:ℤ) < m by exact_mod_cast hm)
  unfold rem
  omega

theorem excludes_signed (n j : ℤ) :
    ¬ (∀ r ∈ places, r.passes (rem n r.m,rem j r.n)=true) := by
  intro h
  have hp (r : Place) (hr : r∈places) : r.passes (rem n 378,rem j 126)=true := by
    have dv : r.m∣378 ∧ r.n∣126 := of_decide_eq_true (List.all_eq_true.mp final_checked.2.2.2.2 r hr)
    have vp := (place_verified hr).2
    have e : r.redWord (rem n 378,rem j 126)=r.redWord (rem n r.m,rem j r.n) := by
      simp [Place.redWord,rem_mod n (by decide : 0 < 378) dv.1,
        rem_mod j (by decide : 0 < 126) dv.2,
        Nat.mod_eq_of_lt (remainder_lt n vp.1),Nat.mod_eq_of_lt (remainder_lt j vp.2.1)]
    simpa only [Place.passes,e] using h r hr
  have e := (run_exact initial places (by decide) (by decide) (by simp [initial,Reduced])
    final_checked.1 (rem n 378) (rem j 126)).mpr ⟨by simp [initial,Nat.mod_one],hp⟩
  have he : (rem n 378 % final.m,rem j 126 % final.n) ∈ final.classes := e
  simp only [final_checked.2.2.2.1,List.not_mem_nil] at he

end OMA.WitnessBandCosetCRT

#print axioms OMA.WitnessBandCosetCRT.place_checked
#print axioms OMA.WitnessBandCosetCRT.support_checked
#print axioms OMA.WitnessBandCosetCRT.run_exact
#print axioms OMA.WitnessBandCosetCRT.final_checked
#print axioms OMA.WitnessBandCosetCRT.excludes_signed
