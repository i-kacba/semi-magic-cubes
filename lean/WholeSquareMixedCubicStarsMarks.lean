import WholeSquareMixedCubicMarks

/-! Four marks after one rectangle completion. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicStars

open WholeSquareMixedCubicMarks

def block (f : Flags) : Prop :=
  ∃ i j : I, ∀ k l, f k l = true ↔ k ≠ i ∧ l ≠ j

def stars (f : Flags) : Prop :=
  ∃ i j : I, ∀ k l, f k l = true ↔ (k = i ∧ l ≠ j) ∨ (k ≠ i ∧ l = j)

private abbrev Triple := Bool × Bool × Bool
private def row (t : Triple) : I → Bool := ![t.1,t.2.1,t.2.2]
private def table (a b c : Triple) : Flags := ![row a,row b,row c]

private instance bandDecidable (f : Flags) : Decidable (band f) := by
  unfold band
  infer_instance

private instance blockDecidable (f : Flags) : Decidable (block f) := by
  unfold block
  infer_instance

private instance starsDecidable (f : Flags) : Decidable (stars f) := by
  unfold stars
  infer_instance

private instance blockAndPointDecidable (f : Flags) : Decidable (blockAndPoint f) := by
  unfold blockAndPoint
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 512 in
private theorem tables : ∀ a b c : Triple, count (table a b c) = 4 →
    band (reach (table a b c)) ∨ block (table a b c) ∨ stars (table a b c) ∨
      (count (reach (table a b c)) = 5 ∧ blockAndPoint (reach (table a b c))) := by
  decide +kernel

/-- Four marks give a band after one completion, a complete block, or the
four arms through one omitted row and one omitted column. Three corners and
a disjoint card instead give a completed block and point. -/
theorem four_marks (f : Flags) (h : count f = 4) :
    band (reach f) ∨ block f ∨ stars f ∨
      (count (reach f) = 5 ∧ blockAndPoint (reach f)) := by
  let t (i : I) : Triple := (f i 0,f i 1,f i 2)
  have e : table (t 0) (t 1) (t 2) = f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [e] using tables (t 0) (t 1) (t 2) (e ▸ h)

theorem three_corners_and_point :
    let f := table (true,true,false) (true,false,false) (false,false,true)
    count f = 4 ∧ ¬band (reach f) ∧ ¬block f ∧ ¬stars f ∧
      count (reach f) = 5 ∧ blockAndPoint (reach f) := by decide +kernel

#print axioms four_marks
#print axioms three_corners_and_point

end OMA.SemiMagicCubes.WholeSquareMixedCubicStars
