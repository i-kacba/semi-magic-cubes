import WitnessCrossSectionsCertified

/-! Extra R24 lines as seeds, and a necessary residue key for a shared abscissa. -/

namespace OMA.WitnessCrossAttachments

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (third third_preserves value)
open OMA.WitnessVaryingTrades (Grid baseLines extraLines chordInputs)
open OMA.WitnessCrossSections (Setup setup swap reps sectionPoints section_preserves
  trivial old positive setupOK)
open OMA.WitnessCrossDiagonal (total)

abbrev Roots := ℚ × ℚ × ℚ

def line (t : Roots) : Finset ℚ := {t.1,t.2.1,t.2.2}

def sourceTriples (p : ℚ) (P Q : Point) : List Roots :=
  (chordInputs P Q).flatMap fun (U,V) =>
    [V,swap V].filterMap fun W => (third (1,-1) U W).bind fun (a,b) =>
      let t : Roots := (p,a,b)
      if 0 < a ∧ 0 < b ∧ (line t).card=3 then some t else none

def triples (g : Grid) : List Roots :=
  sourceTriples g.e (g.w,g.f) (g.u,g.h) ++ sourceTriples g.f (g.w,g.e) (g.v,g.i) ++
  sourceTriples g.h (g.z,g.i) (g.u,g.e) ++ sourceTriples g.i (g.z,g.h) (g.v,g.f)

def ordered (p : Point) : Point := if p.1 < p.2 then p else swap p

def complementAt (a : ℚ) (t : Roots) : Option Point :=
  if a=t.1 then some (ordered (t.2.1,t.2.2))
  else if a=t.2.1 then some (ordered (t.1,t.2.2))
  else if a=t.2.2 then some (ordered (t.1,t.2.1)) else none

def alternatives (g : Grid) (a : ℚ) : List Point :=
  ((triples g).filterMap fun t =>
    if line t ∈ baseLines g then none else complementAt a t).eraseDups

def extraAt (g : Grid) (a : ℚ) : List (Finset ℚ) :=
  (extraLines g).filter fun E => decide (a ∈ E ∧ E ∉ baseLines g)

def attachmentCoverage (g : Grid) (a : ℚ) : Prop :=
  ((alternatives g a).map (fun q => line (a,q.1,q.2))).toFinset = (extraAt g a).toFinset

instance (g : Grid) (a : ℚ) : Decidable (attachmentCoverage g a) := by
  unfold attachmentCoverage
  infer_instance

theorem attachments_complete {g : Grid} {a : ℚ} (h : attachmentCoverage g a) {E : Finset ℚ} :
    (∃ q ∈ alternatives g a, line (a,q.1,q.2)=E) ↔ E ∈ extraAt g a := by
  rw [← List.mem_map,← List.mem_toFinset,h,List.mem_toFinset]

def oriented (A : List Point) : List Point := A.flatMap fun q => [q,swap q]
def mixed (P Q : Point) (A : List Point) : List Point :=
  (reps P Q).flatMap fun U => (oriented A).filterMap (third (1,-1) U)

def expanded (P Q : Point) (A : List Point) : List Point :=
  (sectionPoints P Q ++ oriented A ++ mixed P Q A).eraseDups

theorem mem_expanded {P Q W : Point} {A : List Point} :
    W ∈ expanded P Q A ↔
      W ∈ sectionPoints P Q ∨ W ∈ oriented A ∨
        ∃ U ∈ reps P Q, ∃ V ∈ oriented A, third (1,-1) U V=some W := by
  simp [expanded,mixed,List.mem_filterMap]

theorem swap_value (q : Point) : value (1,-1) (swap q) = value (1,-1) q := by
  unfold value swap
  dsimp
  ring

theorem expanded_preserves {P Q : Point} {A : List Point} {D : ℚ}
    (hP : value (1,-1) P=D) (hQ : value (1,-1) Q=D)
    (hA : ∀ q ∈ A, value (1,-1) q=D) :
    ∀ q ∈ expanded P Q A, value (1,-1) q=D := by
  have ho : ∀ q ∈ oriented A, value (1,-1) q=D := by
    intro q hq
    obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
    simp at hq
    rcases hq with rfl | rfl
    · exact hA _ hr
    · exact (swap_value r).trans (hA r hr)
  have hs : ∀ q ∈ reps P Q, value (1,-1) q=D := by
    intro q hq
    simp [reps] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hP
    · exact (swap_value P).trans hP
    · exact hQ
    · exact (swap_value Q).trans hQ
  intro q hq
  rcases mem_expanded.mp hq with h | h | ⟨U,hU,V,hV,h⟩
  · exact section_preserves hP hQ q h
  · exact ho q h
  · exact third_preserves (hs U hU) (ho V hV) h

def left (g : Grid) (E : Setup) : List Point :=
  expanded (trivial E).1 (old E).1 (alternatives g E.cross.c)
def right (g : Grid) (E : Setup) : List Point :=
  expanded (trivial E).2 (old E).2 (alternatives g E.cross.a)

def eligible (E : Setup) (L : List Point) : List Point :=
  L.filter fun q => positive q && decide (q.1 ≠ E.cross.p ∧ q.1 ≠ E.x₀)

theorem mem_eligible {E : Setup} {L : List Point} {q : Point} :
    q ∈ eligible E L ↔ q ∈ L ∧ 0 < q.1 ∧ 0 < q.2 ∧ q.1 ≠ E.cross.p ∧ q.1 ≠ E.x₀ := by
  simp [eligible,positive,and_assoc]

def key (q : ℚ) : ℕ × ℕ := (q.num.natAbs % 65521,q.den % 65519)
def keys (L : List Point) : List (ℕ × ℕ) := L.map (fun q => key q.1)
def screen (L R : List Point) : List (ℕ × ℕ) :=
  (keys L).flatMap fun k => (keys R).filter (fun j => j == k)

theorem shared_coordinate_screened {L R : List Point} {P Q : Point}
    (hL : P ∈ L) (hR : Q ∈ R) (h : P.1=Q.1) : key P.1 ∈ screen L R := by
  have hp : key P.1 ∈ keys L := List.mem_map.mpr ⟨P,hL,rfl⟩
  have hq : key P.1 ∈ keys R := List.mem_map.mpr ⟨Q,hR,congrArg key h.symm⟩
  exact List.mem_flatMap.mpr ⟨_,hp,List.mem_filter.mpr ⟨hq,by simp⟩⟩

def metrics (g : Grid) (E : Setup) : List ℕ :=
  let L := left g E
  let R := right g E
  let A := eligible E L
  let B := eligible E R
  [(alternatives g E.cross.c).length,(alternatives g E.cross.a).length,
    L.length,R.length,A.length,B.length,(screen A B).length]

def seedsOK (g : Grid) (E : Setup) : Bool :=
  setupOK E &&
   (alternatives g E.cross.c).all (fun q => decide (value (1,-1) q=total E.cross-E.cross.c^3)) &&
   (alternatives g E.cross.a).all (fun q => decide (value (1,-1) q=total E.cross-E.cross.a^3))

theorem expanded_sections {g : Grid} {E : Setup} (h : seedsOK g E=true) :
    (∀ q ∈ left g E, q.1^3+q.2^3=total E.cross-E.cross.c^3) ∧
    (∀ q ∈ right g E, q.1^3+q.2^3=total E.cross-E.cross.a^3) := by
  simp only [seedsOK,Bool.and_eq_true] at h
  have hsetup := OMA.WitnessCrossSections.setup_values h.1.1
  have mem_seed (P Q : Point) : P ∈ sectionPoints P Q ∧ Q ∈ sectionPoints P Q := by
    exact ⟨OMA.WitnessCrossSections.mem_section.mpr (.inl
      (OMA.WitnessRankTwoGap.mem_advance.mpr (.inl (by simp [reps])))),
      OMA.WitnessCrossSections.mem_section.mpr (.inl
      (OMA.WitnessRankTwoGap.mem_advance.mpr (.inl (by simp [reps]))))⟩
  have hl := mem_seed (trivial E).1 (old E).1
  have hr := mem_seed (trivial E).2 (old E).2
  constructor
  · intro q hq
    have hP : value (1,-1) (trivial E).1=total E.cross-E.cross.c^3 := by
      simpa [value] using hsetup.2.2.1 _ hl.1
    have hQ : value (1,-1) (old E).1=total E.cross-E.cross.c^3 := by
      simpa [value] using hsetup.2.2.1 _ hl.2
    simpa [value] using expanded_preserves hP hQ
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp h.1.2 p hp)) q hq
  · intro q hq
    have hP : value (1,-1) (trivial E).2=total E.cross-E.cross.a^3 := by
      simpa [value] using hsetup.2.2.2 _ hr.1
    have hQ : value (1,-1) (old E).2=total E.cross-E.cross.a^3 := by
      simpa [value] using hsetup.2.2.2 _ hr.2
    simpa [value] using expanded_preserves hP hQ
      (fun p hp => of_decide_eq_true (List.all_eq_true.mp h.2 p hp)) q hq

end OMA.WitnessCrossAttachments

#print axioms OMA.WitnessCrossAttachments.attachments_complete
#print axioms OMA.WitnessCrossAttachments.mem_expanded
#print axioms OMA.WitnessCrossAttachments.expanded_preserves
#print axioms OMA.WitnessCrossAttachments.mem_eligible
#print axioms OMA.WitnessCrossAttachments.shared_coordinate_screened
#print axioms OMA.WitnessCrossAttachments.expanded_sections
