import WitnessRankTwoGap
import WitnessRationalSupport

/-! Changing common sums along two disjoint transversal pairs. -/

namespace OMA.WitnessVaryingTrades

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance advance_preserves value third cubeRat cubeRat_pow)
open OMA.WitnessRationalSupport (Peels line no_grid_on_peels)

structure Grid where
  u : ℚ
  v : ℚ
  w : ℚ
  e : ℚ
  f : ℚ
  z : ℚ
  h : ℚ
  i : ℚ

def roots (g : Grid) : List ℚ := [g.u,g.v,g.w,g.e,g.f,g.z,g.h,g.i]
def total (g : Grid) : ℚ := g.w^3+g.e^3+g.f^3
def corner (g : Grid) : ℚ := total g-g.u^3-g.v^3
def balance (g : Grid) : Prop :=
  g.u^3+g.v^3=g.w^3+g.z^3 ∧ g.e^3-g.i^3=g.v^3-g.w^3 ∧ g.f^3-g.h^3=g.u^3-g.w^3

def sixSums (g : Grid) : Prop :=
  corner g+g.u^3+g.v^3=total g ∧ g.w^3+g.e^3+g.f^3=total g ∧
  g.z^3+g.h^3+g.i^3=total g ∧ corner g+g.w^3+g.z^3=total g ∧
  g.u^3+g.e^3+g.h^3=total g ∧ g.v^3+g.f^3+g.i^3=total g

theorem six_sums {g : Grid} (hg : balance g) : sixSums g := by
  obtain ⟨hb,he,hf⟩ := hg
  unfold sixSums corner total
  refine ⟨by ring,rfl,?_,?_,?_,?_⟩
  · linear_combination -hb-he-hf
  · linear_combination -hb
  · linear_combination -hf
  · linear_combination -he

def reflected (p : Point) : Point := (-p.2,-p.1)
def pairs (p : Point) : List Point := advance (1,1) (advance (1,1) [p,reflected p])

theorem pairs_preserve (p : Point) : ∀ q ∈ pairs p, value (1,1) q=value (1,1) p := by
  apply advance_preserves
  apply advance_preserves
  intro q hq
  simp at hq
  rcases hq with rfl | rfl
  · rfl
  · unfold reflected value
    ring

def shifted (g : Grid) (p q : Point) : Grid :=
  {g with e := p.1, i := p.2, f := q.1, h := q.2}

def generated (g : Grid) : List Grid :=
  (pairs (g.e,g.i)).flatMap fun p => (pairs (g.f,g.h)).map (shifted g p)

theorem mem_generated {g base : Grid} :
    g ∈ generated base ↔
      ∃ p ∈ pairs (base.e,base.i), ∃ q ∈ pairs (base.f,base.h), shifted base p q=g := by
  simp [generated,List.mem_flatMap,List.mem_map]

theorem generated_balance {base g : Grid} (hb : balance base) (hg : g ∈ generated base) :
    balance g := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_generated.mp hg
  refine ⟨hb.1,?_,?_⟩
  · simpa [shifted,value] using (pairs_preserve (base.e,base.i) p hp).trans
      (show value (1,1) (base.e,base.i)=base.v^3-base.w^3 by simpa [value] using hb.2.1)
  · simpa [shifted,value] using (pairs_preserve (base.f,base.h) q hq).trans
      (show value (1,1) (base.f,base.h)=base.u^3-base.w^3 by simpa [value] using hb.2.2)

def admissible (g : Grid) : Bool :=
  decide (roots g).Nodup && (roots g).all (fun r => decide (0<r)) && decide (0<corner g)

def candidates (base : Grid) : List Grid := (generated base).filter admissible

def fresh : Grid := ⟨16904,34596,24273,1001970,17463,31727,24550,1001961⟩
def p193 : Grid := ⟨94581,848160,277140,3889260,5300,838581,273419,3876240⟩
def r12 : Grid := ⟨74655,1341025,420280,5143137,43575,1327200,419650,5113512⟩
def bases : List Grid := [fresh,p193,r12]
def allCandidates : List Grid := bases.flatMap candidates

theorem base_balance : ∀ base ∈ bases, balance base := by
  intro b hb
  simp [bases] at hb
  rcases hb with rfl | rfl | rfl <;> norm_num [balance,fresh,p193,r12]

theorem allCandidates_sums {g : Grid} (h : g ∈ allCandidates) : sixSums g := by
  obtain ⟨b,hb,hg⟩ := List.mem_flatMap.mp h
  exact six_sums (generated_balance (base_balance b hb) (List.mem_filter.mp hg).1)

def baseLines (g : Grid) : List (Finset ℚ) :=
  [{g.w,g.e,g.f},{g.z,g.h,g.i},{g.u,g.e,g.h},{g.v,g.f,g.i}]

def chordInputs (p q : Point) : List (Point × Point) :=
  [(p,q)] ++ (third (1,-1) q q).toList.map (fun d => (p,d)) ++
    (third (1,-1) p p).toList.map (fun d => (q,d))

def attach (p : ℚ) (u v : Point) : List (Finset ℚ) :=
  (chordInputs u v).flatMap fun (P,Q) =>
    [Q,(Q.2,Q.1)].filterMap fun R => (third (1,-1) P R).bind fun (a,b) =>
      let E : Finset ℚ := {p,a,b}
      if 0<a ∧ 0<b ∧ E.card=3 then some E else none

def extraLines (g : Grid) : List (Finset ℚ) :=
  attach g.e (g.w,g.f) (g.u,g.h) ++ attach g.f (g.w,g.e) (g.v,g.i) ++
  attach g.h (g.z,g.i) (g.u,g.e) ++ attach g.i (g.z,g.h) (g.v,g.f)

def atSum (S : ℚ) : List Grid := allCandidates.filter fun g => total g == S
def markedAt (S : ℚ) : List (Finset ℚ) := (atSum S).flatMap baseLines
def roster (S : ℚ) : List (Finset ℚ) := ((atSum S).flatMap extraLines ++ markedAt S).eraseDups
def sums : List ℚ := (allCandidates.map total).eraseDups

def contacts (E : Finset ℚ) (L : List (Finset ℚ)) : Finset ℚ :=
  E.filter fun x => L.any (fun F => decide (F≠E ∧ x ∈ F)) = true

theorem mem_contacts {E F : Finset ℚ} {L : List (Finset ℚ)} {x : ℚ}
    (hx : x ∈ E) (hF : F ∈ L) (hne : F≠E) (hxf : x∈F) : x ∈ contacts E L := by
  exact Finset.mem_filter.mpr ⟨hx,List.any_eq_true.mpr ⟨F,hF,decide_eq_true ⟨hne,hxf⟩⟩⟩

end OMA.WitnessVaryingTrades

#print axioms OMA.WitnessVaryingTrades.six_sums
#print axioms OMA.WitnessVaryingTrades.pairs_preserve
#print axioms OMA.WitnessVaryingTrades.mem_generated
#print axioms OMA.WitnessVaryingTrades.generated_balance
#print axioms OMA.WitnessVaryingTrades.base_balance
#print axioms OMA.WitnessVaryingTrades.allCandidates_sums
#print axioms OMA.WitnessVaryingTrades.mem_contacts
