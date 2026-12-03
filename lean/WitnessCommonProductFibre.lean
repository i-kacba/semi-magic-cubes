import WitnessCommonProductOrbit
import WholeSquareRectangleTorus

/-! Ordered interior products and finite physical boundary probes. -/

namespace OMA.WitnessCommonProduct

open OMA.WitnessCubeClassJoin (Point pairLess cubeRat cubeRat_of_cube)

structure Interior where
  L : ℚ
  M : ℚ
  N : ℚ
  P : ℚ

def fromFactors (a b : Point) : Interior :=
  let v := canon (1-a.1,1-a.2)
  let w := canon (1-b.1,1-b.2)
  if v.1 < w.1 then ⟨v.1,w.1,w.2,v.2⟩ else ⟨w.1,v.1,v.2,w.2⟩

def ratio (s : Interior) : ℚ := s.N/s.L

def radicands (s : Interior) (t : ℚ) : List ℚ :=
  [1-t,1-(ratio s)*t,1-s.L/t,1-s.M/t]

theorem physical_values {s : Interior} {t u v w : ℚ} (ht : t≠0) (hL : s.L≠0)
    (eL : s.L=t*v) (eM : s.M=t*w) (eN : s.N=u*v) (eP : s.P=u*w) :
    radicands s t=[1-t,1-u,1-v,1-w] := by
  obtain ⟨eu,ev,ew,_⟩ :=
    OMA.SemiMagicCubes.WholeSquareRectangleTorus.fibre_factors ht hL eL eM eN eP
  rw [radicands,← ev,← ew]
  exact congrArg (fun q => [1-t,1-q,1-v,1-w]) eu.symm

def fractions : List ℚ := [1/4,1/2,3/4]
def near (s : Interior) (q : ℚ) : ℚ := 1-q^3*(1-s.P)

def probes (s : Interior) : List ℚ :=
  (fractions.flatMap fun q => [near s q/(ratio s),s.M/near s q]).eraseDups

theorem probe_scope {s : Interior} {t : ℚ} : t ∈ probes s ↔
    ∃ q ∈ fractions, t=near s q/(ratio s) ∨ t=s.M/near s q := by
  simp [probes,List.mem_flatMap]

def physicalShapes (l : Level) : List Interior :=
  (known l).flatMap fun a => ((known l).filter (pairLess a)).map (fromFactors a)

theorem shape_in_scope {l : Level} {a b : Point} (ha : a ∈ known l) (hb : b ∈ known l)
    (h : pairLess a b = true) : fromFactors a b ∈ physicalShapes l :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,h⟩,rfl⟩⟩

def geometry (s : Interior) : Bool :=
  decide (0 < s.L ∧ s.L < s.M ∧ s.M ≤ s.N ∧ s.N < s.P ∧ s.P < 1 ∧ s.L*s.P=s.M*s.N)

def fails (s : Interior) (t : ℚ) : Bool := (radicands s t).any fun r =>
  decide (r ≤ 0) || !(cubeRat r)

theorem failure_sound {s : Interior} {t : ℚ} (h : fails s t=true) :
    ¬ ∀ z ∈ radicands s t, ∃ r : ℚ, 0 < r ∧ r^3=z := by
  intro all
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp h
  obtain ⟨r,hr,hcube⟩ := all q hq
  rw [←hcube,cubeRat_of_cube] at e
  simp [not_le.mpr (pow_pos hr 3)] at e

end OMA.WitnessCommonProduct

#print axioms OMA.WitnessCommonProduct.physical_values
#print axioms OMA.WitnessCommonProduct.probe_scope
#print axioms OMA.WitnessCommonProduct.shape_in_scope
#print axioms OMA.WitnessCommonProduct.failure_sound

