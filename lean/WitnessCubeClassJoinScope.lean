import WitnessCubeClassJoinControls
import WitnessAnchoredOrbitData

/-! Marks, normalized classes, and the complete two-point chord scope. -/

namespace OMA.WitnessCubeClassJoin

open OMA.WitnessAnchoredOrbit (flip)

structure Mark where
  x : ℕ
  y : ℕ
  z : Option ℕ
  deriving DecidableEq, Inhabited

def Mark.gap (m : Mark) : ℕ := m.y^3-m.x^3

def rowMarks : List ℕ → List Mark
  | [x,y,z] => [⟨x,y,some z⟩,⟨x,z,some y⟩,⟨y,z,some x⟩]
  | [x,y] => [⟨x,y,none⟩]
  | _ => []

def controlMarks (g : Fin 3 → Fin 3 → ℕ) : List Mark :=
  let indices := List.finRange 3
  let rows := indices.map (fun i => indices.map (g i))
  let cols := indices.map (fun j => indices.map (fun i => g i j))
  (rows ++ cols).flatMap fun coords =>
    let s := (coords.filter (· != 0)).mergeSort
    rowMarks (s.map (· / s.foldl Nat.gcd 0))

def archive : List Mark :=
  (OMA.WitnessAnchoredOrbit.Data.rows.flatMap fun a => rowMarks [a.1.toNat,a.2.1.toNat,a.2.2.toNat]) ++
    Data.controls.flatMap controlMarks

structure Member where
  index : ℕ
  scale : ℚ
  mark : Mark
  deriving DecidableEq

structure Group where
  key : ℕ
  gap : ℕ
  members : List Member

def Group.refs (g : Group) : List (ℕ × Mark) := g.members.map (fun u => (u.index,u.mark))

def keyOf (d : ℕ) : ℕ := (signature d).foldl (fun acc n => 300*acc+n) 0

def scaleOK (D : ℕ) (u : Member) : Prop :=
  let d := u.mark.gap
  0 < d ∧ 0 < D ∧ 0 < u.scale ∧ (d:ℚ)*u.scale^3=D

instance (D : ℕ) (u : Member) : Decidable (scaleOK D u) := by
  unfold scaleOK
  infer_instance

def valid (g : Group) : Bool :=
  (g.key == keyOf g.gap) && g.members.all (fun u => decide (scaleOK g.gap u))

theorem scales_of_valid {g : Group} (h : valid g = true) {u : Member}
    (hu : u ∈ g.members) : scaleOK g.gap u := by
  have hm := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true (List.all_eq_true.mp hm _ hu)

theorem key_of_valid {g : Group} (h : valid g = true) : g.key = keyOf g.gap :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem same_key {g h : Group} (hg : valid g = true) (hh : valid h = true)
    {u v : Member} (hu : u ∈ g.members) (hv : v ∈ h.members)
    (he : SameClass u.mark.gap v.mark.gap) : g.key=h.key := by
  obtain ⟨hu₀, hg₀, hsu, eu⟩ := scales_of_valid hg hu
  obtain ⟨hv₀, hh₀, hsv, ev⟩ := scales_of_valid hh hv
  have e₁ := class_signature hu₀.ne' hg₀.ne' ⟨u.scale,hsu,eu⟩
  have e₂ := class_signature hv₀.ne' hh₀.ne' ⟨v.scale,hsv,ev⟩
  have e := class_signature hu₀.ne' hv₀.ne' he
  rw [key_of_valid hg, key_of_valid hh, keyOf, keyOf, ← e₁, ← e₂, e]

def scaled (u : Member) : Point :=
  let m := u.mark
  (u.scale*m.y,u.scale*m.x)

def profile (u : Member) : Option (Point × ℚ) :=
  u.mark.z.map (fun z => (scaled u,u.scale*z))

def profiles (g : Group) : List (Point × ℚ) :=
  (g.members.filterMap (profile)).eraseDups

def points (g : Group) : List Point :=
  (g.members.map (scaled)).eraseDups

def offset (p : Point) (z : ℚ) : ℚ := z^3-p.2^3

def pairLess (p q : Point) : Bool := decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)

theorem distinct_has_order {p q : Point} (h : p ≠ q) :
    pairLess p q = true ∨ pairLess q p = true := by
  rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
  · exact Or.inl (decide_eq_true (Or.inl h₁))
  · rcases lt_trichotomy p.2 q.2 with h₂ | h₂ | h₂
    · exact Or.inl (decide_eq_true (Or.inr ⟨h₁,h₂⟩))
    · exact (h (Prod.ext h₁ h₂)).elim
    · exact Or.inr (decide_eq_true (Or.inr ⟨h₁.symm,h₂⟩))
  · exact Or.inr (decide_eq_true (Or.inl h₁))

def signedOutputs (p q : Point) : List Point :=
  [false,true].flatMap fun b => (chord p q b).toList.flatMap fun r => [r,flip r]

def outputs (g : Group) : List Point :=
  let L := points g
  (L.flatMap fun p => L.flatMap fun q => if pairLess p q then signedOutputs p q else []).eraseDups

theorem flip_involution (p : Point) : flip (flip p) = p := by simp [OMA.WitnessAnchoredOrbit.flip]

theorem reflected_pair (p q : Point) : q ∈ [p,flip p] ↔ q ∈ [flip p,flip (flip p)] := by
  simp [flip_involution,or_comm]

theorem chord_enumerated {g : Group} {u v : Member}
    (hu : u ∈ g.members) (hv : v ∈ g.members) (h : pairLess (scaled u) (scaled v) = true)
    (b : Bool) {r : Point} (e : chord (scaled u) (scaled v) b = some r)
    {q : Point} (hq : q ∈ [r,flip r]) : q ∈ outputs g := by
  simp only [outputs,List.mem_eraseDups,List.mem_flatMap]
  have hp (w : Member) (hw : w ∈ g.members) : scaled w ∈ points g := by
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)
  refine ⟨_, hp u hu, _, hp v hv, ?_⟩
  simp only [h, if_true, signedOutputs,List.mem_flatMap]
  exact ⟨b,by cases b <;> simp,by simpa [e] using hq⟩

def existing (g : Group) : List (Point × ℚ) :=
  (profiles g).map fun (p,z) => (p,offset p z)

def safe (g : Group) (q : Point) (e : ℚ) : Bool :=
  let f := q.2^3+e
  decide (q.1 ≤ 0 ∨ q.2 ≤ 0 ∨ f ≤ 0) || !(cubeRat f) ||
    (existing g).contains (q,e)

def exhausted (g : Group) : Bool :=
  let offsets := ((existing g).map Prod.snd).eraseDups
  (outputs g).all fun q => offsets.all fun e => safe g q e

theorem returned_line {g : Group} (test : exhausted g = true)
    {q : Point} (hq : q ∈ outputs g) (hy : 0 < q.1) (hx : 0 < q.2)
    {p : Point} {z t : ℚ} (hp : (p,z) ∈ profiles g) (ht : 0 < t)
    (hc : t^3=q.2^3+offset p z) : (q,t) ∈ profiles g := by
  have he : offset p z ∈ ((existing g).map Prod.snd).eraseDups := by
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨(p,offset p z),List.mem_map.mpr ⟨(p,z),hp,rfl⟩,rfl⟩
  have hd := List.all_eq_true.mp (List.all_eq_true.mp test q hq) _ he
  have hpos : 0 < q.2^3+offset p z := hc ▸ pow_pos ht 3
  have hb : cubeRat (q.2^3+offset p z) = true := hc ▸ cubeRat_of_cube t
  have hm : (q, offset p z) ∈ existing g := by
    simpa [safe, not_le.mpr hy, not_le.mpr hx, not_le.mpr hpos, hb] using hd
  obtain ⟨⟨r,w⟩,hr,heq⟩ := List.mem_map.mp hm
  have eq : r=q := congrArg Prod.fst heq
  subst r
  have hw : q.2^3 + offset p z = w^3 := by
    have e : offset q w=offset p z := congrArg Prod.snd heq
    rw [← e, offset]
    ring
  have et : w = t := by
    have e : w^3=t^3 := hw.symm.trans hc.symm
    exact (Odd.pow_injective (by decide : Odd (3:ℕ))) e
  simpa [et] using hr

end OMA.WitnessCubeClassJoin

#print axioms OMA.WitnessCubeClassJoin.same_key
#print axioms OMA.WitnessCubeClassJoin.distinct_has_order
#print axioms OMA.WitnessCubeClassJoin.reflected_pair
#print axioms OMA.WitnessCubeClassJoin.chord_enumerated
#print axioms OMA.WitnessCubeClassJoin.returned_line
