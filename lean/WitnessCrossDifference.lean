import WitnessCrossSectionsCertified

/-! Fixed-cross section compatibility from the difference of the off-diagonal cubes. -/

namespace OMA.WitnessCrossDifference

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (advance advance_preserves third third_preserves value)
open OMA.WitnessCrossDiagonal (balanced total signs reflected_value scaledCube scaledCube_of_cube positive_rest)
open OMA.WitnessCrossSections (Setup setupOK positive sixSums diagonal)
open OMA.WitnessPairClosure (scaled)

def anchor (E : Setup) : Point := (E.cross.a,E.cross.c)
def firstPair (E : Setup) : Point := (E.cross.d,E.cross.b)
def secondPair (E : Setup) : Point := (E.y₀,E.z₀)
def gap (E : Setup) : ℚ := E.cross.a^3-E.cross.c^3
def seeds (E : Setup) : List Point := [anchor E,firstPair E,secondPair E].flatMap signs
def initial (E : Setup) : List Point := advance (1,1) (seeds E)
def generated (E : Setup) : List Point :=
  let F := initial E
  (F ++ (signs (anchor E)).flatMap (fun P => F.filterMap (third (1,1) P))).eraseDups

theorem mem_generated {E : Setup} {q : Point} :
    q ∈ generated E ↔ q ∈ initial E ∨
      ∃ P ∈ signs (anchor E), ∃ Q ∈ initial E, third (1,1) P Q=some q := by
  simp [generated,List.mem_filterMap]

theorem on_curve {E : Setup} (he : setupOK E=true) {q : Point} (hq : q ∈ generated E) :
    q.1^3-q.2^3=gap E := by
  have hv := (OMA.WitnessCrossSections.setup_values he).1
  simp only [setupOK,Bool.and_eq_true,decide_eq_true_eq] at he
  have base (r : Point) (hr : r∈[anchor E,firstPair E,secondPair E]) :
      value (1,1) r=gap E := by
    simp at hr
    rcases hr with rfl | rfl | rfl
    · simp [value,anchor,gap]
    · unfold balanced at hv
      simp [value,firstPair,gap] <;> linarith only [hv]
    · simp [value,secondPair,gap] <;> linarith only [he.2.1,he.2.2]
  have signed (r s : Point) (hr : r ∈ signs s) (hs : value (1,1) s=gap E) :
      value (1,1) r=gap E := by
    simp [signs] at hr
    rcases hr with rfl | rfl
    · exact hs
    · exact (reflected_value s).trans hs
  have hinitial : ∀ r ∈ initial E, value (1,1) r=gap E := by
    apply advance_preserves
    intro r hr
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr
    exact signed r s hr (base s hs)
  rcases mem_generated.mp hq with h | ⟨P,hP,Q,hQ,h⟩
  · simpa [value] using hinitial q h
  · have hh := third_preserves (signed P (anchor E) hP (base _ (by simp))) (hinitial Q hQ) h
    simpa [value] using hh

def forced (E : Setup) (q : Point) : ℚ := total E.cross-E.cross.c^3-q.1^3

theorem forced_agrees {E : Setup} (he : setupOK E=true) {q : Point} (hq : q ∈ generated E) :
    forced E q=total E.cross-E.cross.a^3-q.2^3 := by
  have h := on_curve he hq
  unfold gap at h
  unfold forced
  linarith only [h]

theorem lifted_sums {E : Setup} (he : setupOK E=true) {q : Point} (hq : q ∈ generated E)
    {x : ℚ} (hx : x^3=forced E q) :
    sixSums E ((x,q.1),(x,q.2)) ∧
      diagonal E ((x,q.1),(x,q.2)) = x^3+E.cross.a^3-E.cross.d^3 := by
  have hb := (OMA.WitnessCrossSections.setup_values he).1
  have hz : x^3=total E.cross-E.cross.a^3-q.2^3 := hx.trans (forced_agrees he hq)
  unfold balanced at hb
  unfold forced at hx
  unfold sixSums diagonal
  dsimp
  refine ⟨⟨rfl,by linarith only [hx],by ring,?_,by linarith only [hz],?_⟩,?_⟩
  · unfold total
    linarith only [hb]
  · linarith only [hx,hz,hb]
  · linarith only [hz]

def admissible (E : Setup) (q : Point) : Bool :=
  positive q && decide (0 < (scaled (total E.cross) (E.cross.c,q.1)).rest)

def lifts (E : Setup) : List Point :=
  (generated E).filter fun q => admissible E q && scaledCube (total E.cross) (E.cross.c,q.1)

theorem mem_lifts_of_cube {E : Setup} {q : Point} {x : ℚ} (hq : q ∈ generated E)
    (hy : 0 < q.1) (hz : 0 < q.2) (hx : 0 < x) (h : x^3=forced E q) : q ∈ lifts E := by
  have hpos : 0 < forced E q := by rw [← h]; exact pow_pos hx _
  have hs := positive_rest (S := total E.cross) (p := (E.cross.c,q.1)) hpos
  have ht := scaledCube_of_cube (S := total E.cross) (p := (E.cross.c,q.1)) h.symm
  apply List.mem_filter.mpr
  exact ⟨hq,by simp [admissible,positive,hy,hz,hs,ht]⟩

def metrics (E : Setup) : List ℕ :=
  [(initial E).length,(generated E).length,((generated E).filter positive).length,
    ((generated E).filter (admissible E)).length,(lifts E).length]

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.mem_generated
#print axioms OMA.WitnessCrossDifference.on_curve
#print axioms OMA.WitnessCrossDifference.forced_agrees
#print axioms OMA.WitnessCrossDifference.lifted_sums
#print axioms OMA.WitnessCrossDifference.mem_lifts_of_cube
