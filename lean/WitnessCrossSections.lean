import WitnessCrossDiagonalCertified

/-! Two known representations on each of the two sections of a fixed cross. -/

namespace OMA.WitnessCrossSections

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance advance_preserves third third_preserves value)
open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessCrossDiagonal (Cross total balanced fixedRoots inputs scaledCube scaledCube_of_cube positive_rest)
open OMA.WitnessPairClosure (scaled scaled_den_pos scaled_values)

structure Setup where
  cross : Cross
  x₀ : ℚ
  y₀ : ℚ
  z₀ : ℚ

def setup (g : Grid) : Fin 4 → Setup :=
  ![⟨⟨g.e,g.f,g.w,g.h,g.u⟩,g.i,g.z,g.v⟩,
    ⟨⟨g.f,g.e,g.w,g.i,g.v⟩,g.h,g.z,g.u⟩,
    ⟨⟨g.h,g.i,g.z,g.e,g.u⟩,g.f,g.w,g.v⟩,
    ⟨⟨g.i,g.h,g.z,g.f,g.v⟩,g.e,g.w,g.u⟩]

def swap (q : Point) : Point := (q.2,q.1)
def reps (P Q : Point) : List Point := [P,swap P,Q,swap Q]
def firstRound (P Q : Point) : List Point := advance (1,-1) (reps P Q)
def sectionPoints (P Q : Point) : List Point :=
  let F := firstRound P Q
  (F ++ F.filterMap (fun q => third (1,-1) q q)).eraseDups

theorem mem_section {P Q W : Point} :
    W ∈ sectionPoints P Q ↔ W ∈ firstRound P Q ∨
      ∃ U ∈ firstRound P Q, third (1,-1) U U = some W := by
  simp [sectionPoints,List.mem_filterMap]

theorem section_preserves {P Q : Point} {D : ℚ}
    (hP : value (1,-1) P=D) (hQ : value (1,-1) Q=D) :
    ∀ q ∈ sectionPoints P Q, value (1,-1) q=D := by
  have swap_eq (q : Point) : value (1,-1) (swap q) = value (1,-1) q := by
    unfold value swap
    dsimp
    ring
  have hF : ∀ q ∈ firstRound P Q, value (1,-1) q=D := by
    apply advance_preserves
    intro q hq
    simp [reps] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hP
    · exact (swap_eq P).trans hP
    · exact hQ
    · exact (swap_eq Q).trans hQ
  intro q hq
  rcases mem_section.mp hq with h | ⟨U,hU,h⟩
  · exact hF q h
  · exact third_preserves (hF U hU) (hF U hU) h

abbrev Match := Point × Point

def trivial (E : Setup) : Match :=
  ((E.cross.p,E.cross.d),(E.cross.p,E.cross.b))
def old (E : Setup) : Match := ((E.x₀,E.y₀),(E.x₀,E.z₀))
def left (E : Setup) : List Point := sectionPoints (trivial E).1 (old E).1
def right (E : Setup) : List Point := sectionPoints (trivial E).2 (old E).2
def positive (q : Point) : Bool := decide (0 < q.1 ∧ 0 < q.2)

def matchedPoints (E : Setup) : List Match :=
  (left E).flatMap fun P =>
    ((right E).filter fun Q => positive P && positive Q && decide (P.1=Q.1)).map fun Q => (P,Q)

theorem mem_matches {E : Setup} {P Q : Point} :
    (P,Q) ∈ matchedPoints E ↔
    P ∈ left E ∧ Q ∈ right E ∧ (0 < P.1 ∧ 0 < P.2) ∧ (0 < Q.1 ∧ 0 < Q.2) ∧ P.1=Q.1 := by
  simp [matchedPoints,positive,List.mem_flatMap,List.mem_map,and_assoc] <;> aesop

def setupOK (E : Setup) : Bool :=
  let C := E.cross
  OMA.WitnessCrossDiagonal.crossOK C &&
  decide (E.x₀^3+E.y₀^3=total C-C.c^3 ∧ E.x₀^3+E.z₀^3=total C-C.a^3)

theorem setup_values {E : Setup} (h : setupOK E=true) :
    balanced E.cross ∧ (∀ r ∈ fixedRoots E.cross, 0<r) ∧
      (∀ q ∈ left E, q.1^3+q.2^3=total E.cross-E.cross.c^3) ∧
      (∀ q ∈ right E, q.1^3+q.2^3=total E.cross-E.cross.a^3) := by
  simp only [setupOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hb,_,hp⟩ := OMA.WitnessCrossDiagonal.valid_cross_of_check h.1
  refine ⟨hb,hp,?_,?_⟩
  · have hP : value (1,-1) (trivial E).1=total E.cross-E.cross.c^3 := by
      unfold balanced at hb
      simp [value,trivial,total] <;> linarith only [hb]
    have hQ : value (1,-1) (old E).1=total E.cross-E.cross.c^3 := by
      simpa [value,old] using h.2.1
    intro q hq
    simpa [value] using section_preserves hP hQ q hq
  · have hP : value (1,-1) (trivial E).2=total E.cross-E.cross.a^3 := by
      simp [value,trivial,total] <;> ring
    have hQ : value (1,-1) (old E).2=total E.cross-E.cross.a^3 := by
      simpa [value,old] using h.2.2
    intro q hq
    simpa [value] using section_preserves hP hQ q hq

def eight (E : Setup) (M : Match) : List ℚ :=
  fixedRoots E.cross ++ [M.1.1,M.1.2,M.2.2]

def diagonal (E : Setup) (M : Match) : ℚ := total E.cross-E.cross.d^3-M.2.2^3
def positiveDiagonal (E : Setup) (M : Match) : Bool :=
  decide (0 < (scaled (total E.cross) (E.cross.d,M.2.2)).rest)
def isOpen (E : Setup) (M : Match) : Bool :=
  decide (eight E M).Nodup && positiveDiagonal E M
def opened (E : Setup) : List Match := (matchedPoints E).filter (isOpen E)

def metrics (E : Setup) : List ℕ :=
  [(left E).length,(right E).length,((left E).filter positive).length,
    ((right E).filter positive).length,(matchedPoints E).length,(opened E).length]

def testDiagonal (E : Setup) (M : Match) : Bool :=
  scaledCube (total E.cross) (E.cross.d,M.2.2)

def sixSums (E : Setup) (M : Match) : Prop :=
  let C := E.cross
  let x := M.1.1
  let y := M.1.2
  let z := M.2.2
  C.p^3+C.a^3+C.b^3=total C ∧ C.c^3+x^3+y^3=total C ∧
  C.d^3+z^3+diagonal E M=total C ∧ C.p^3+C.c^3+C.d^3=total C ∧
  C.a^3+x^3+z^3=total C ∧ C.b^3+y^3+diagonal E M=total C

theorem matching_sums {E : Setup} {P Q : Point}
    (h : setupOK E=true) (hm : (P,Q) ∈ matchedPoints E) :
    sixSums E (P,Q) ∧ diagonal E (P,Q)=P.1^3+E.cross.a^3-E.cross.d^3 := by
  obtain ⟨hb,_,hA,hB⟩ := setup_values h
  obtain ⟨hP,hQ,_,_,hx⟩ := mem_matches.mp hm
  have hY := hA P hP
  have hZ := hB Q hQ
  rw [← hx] at hZ
  unfold sixSums diagonal
  dsimp
  unfold balanced at hb
  refine ⟨⟨rfl,by linarith only [hY],by ring,?_,by linarith only [hZ],?_⟩,?_⟩
  · unfold total
    linarith only [hb]
  · unfold total at *
    linarith only [hY,hZ,hb]
  · linarith only [hZ]

theorem opened_positive {E : Setup} {M : Match} (h : setupOK E=true) (hm : M ∈ opened E) :
    (∀ x ∈ eight E M, 0<x) ∧ (eight E M).Nodup ∧ 0<diagonal E M := by
  obtain ⟨hmatch,hopen⟩ := List.mem_filter.mp hm
  obtain ⟨_,_,⟨hx,hy⟩,⟨_,hz⟩,_⟩ := mem_matches.mp (show (M.1,M.2) ∈ matchedPoints E from hmatch)
  have hk := (setup_values h).2.1
  simp only [isOpen,positiveDiagonal,Bool.and_eq_true,decide_eq_true_eq] at hopen
  refine ⟨?_,hopen.1,?_⟩
  · intro x hx'
    rcases List.mem_append.mp hx' with h0 | h0
    · exact hk x h0
    · simp at h0
      rcases h0 with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
  · let r := scaled (total E.cross) (E.cross.d,M.2.2)
    have hd : 0 < (r.den:ℚ) := by exact_mod_cast scaled_den_pos (total E.cross) (E.cross.d,M.2.2)
    have hr : 0 < (r.rest:ℚ) := by exact_mod_cast hopen.2
    have he : (r.den:ℚ)*diagonal E M=(r.rest:ℚ) := (scaled_values (total E.cross) (E.cross.d,M.2.2)).1
    exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hr)

end OMA.WitnessCrossSections

#print axioms OMA.WitnessCrossSections.mem_section
#print axioms OMA.WitnessCrossSections.section_preserves
#print axioms OMA.WitnessCrossSections.mem_matches
#print axioms OMA.WitnessCrossSections.setup_values
#print axioms OMA.WitnessCrossSections.matching_sums
#print axioms OMA.WitnessCrossSections.opened_positive
