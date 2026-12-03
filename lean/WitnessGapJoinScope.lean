import WitnessGapJoin
import Mathlib.Data.List.Sublists

/-! Ordered pair joins into every three-representation row pair. -/

namespace OMA.WitnessGapJoin

open OMA.WitnessTaxicabGraph (bucket Entry table ratioKey joined generated_covered)

abbrev Mark := Roots × Roots

def marks (R : List Roots) : List Mark :=
  (List.sublistsLen 2 R).filterMap fun
    | [a,b] => some (a,b)
    | _ => none

theorem marks_complete {R : List Roots} {a b : Roots} (h : List.Sublist [a,b] R) : (a,b) ∈ marks R :=
  List.mem_filterMap.mpr ⟨[a,b],List.mem_sublistsLen.mpr ⟨h,rfl⟩,rfl⟩

def pairs (R : Roster) : List Mark := R.flatMap (fun entry => marks entry.2)
def triples (R : Roster) : List (List Roots) :=
  R.flatMap (fun entry => List.sublistsLen 3 entry.2)
def queries (R : Roster) : List Mark := (triples R).flatMap marks

theorem pairs_complete {R : Roster} {b : ℕ} {S : List Roots} {a c : Roots}
    (h : (b,S) ∈ R) (hp : List.Sublist [a,c] S) : (a,c) ∈ pairs R :=
  List.mem_flatMap.mpr ⟨(b,S),h,marks_complete hp⟩

theorem queries_complete {R : Roster} {b : ℕ} {S T : List Roots} {a c : Roots}
    (h : (b,S) ∈ R) (ht : List.Sublist T S) (htl : T.length=3) (hp : List.Sublist [a,c] T) :
    (a,c) ∈ queries R :=
  List.mem_flatMap.mpr ⟨T,List.mem_flatMap.mpr ⟨(b,S),h,
    List.mem_sublistsLen.mpr ⟨ht,htl⟩⟩,marks_complete hp⟩

def ratio (m : Mark) : ℚ := (m.2.1 : ℚ)/m.1.1
def shift (m : Mark) : ℚ := ((m.1.2 : ℚ)/m.1.1)^3-1

def archivedAbsent (q : ℚ) : Bool :=
  (bucket table (ratioKey q)).all (fun e => e.u != ratioKey q)

theorem absent_no_join {q v : ℚ} (h : archivedAbsent q=true) : ¬ joined q v := by
  rintro ⟨a,ha,harc⟩
  obtain ⟨e,he,hcode⟩ := List.any_eq_true.mp
    (generated_covered (q := (q,v)) ha harc)
  have hn := List.all_eq_true.mp h e he
  have heq : e.u=ratioKey q := congrArg Prod.fst (beq_iff_eq.mp hcode)
  exact (bne_iff_ne.mp hn) heq

def markCheck (P : List Mark) (m : Mark) : Bool :=
  decide (P.filter (fun n => decide (ratio n=ratio m)) = [m]) && archivedAbsent (ratio m)

def JoinCheck (R : Roster) : Prop :=
  (triples R).length=3 ∧ (queries R).length=9 ∧
    (queries R).all (markCheck (pairs R))=true

instance (R : Roster) : Decidable (JoinCheck R) := by
  unfold JoinCheck
  infer_instance

theorem only_self {R : Roster} (h : JoinCheck R) {m n : Mark}
    (hm : m ∈ queries R) (hn : n ∈ pairs R) (he : ratio n=ratio m) : n=m := by
  have hc := List.all_eq_true.mp h.2.2 m hm
  simp only [markCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hf : n ∈ (pairs R).filter (fun k => decide (ratio k=ratio m)) :=
    List.mem_filter.mpr ⟨hn,decide_eq_true_eq.mpr he⟩
  simpa [hc.1] using hf

theorem no_checkpoint_match {R : Roster} (h : JoinCheck R) {m : Mark}
    (hm : m ∈ queries R) (v : ℚ) : ¬ joined (ratio m) v := by
  have hc := List.all_eq_true.mp h.2.2 m hm
  simp only [markCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact absent_no_join hc.2

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.pairs_complete
#print axioms OMA.WitnessGapJoin.queries_complete
#print axioms OMA.WitnessGapJoin.only_self
#print axioms OMA.WitnessGapJoin.no_checkpoint_match
