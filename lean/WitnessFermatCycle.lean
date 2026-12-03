import Mathlib

/-! Four-cycle closure at the two R16 triples of cube sum one. -/

namespace OMA.WitnessFermatCycle

/-- The two pairs required for the fourth intersection and the one possible last cube. -/
theorem closes {a b c d e f g h i : ℚ}
    (hr : a^3+b^3+c^3=1) (hc : a^3+d^3+g^3=1) :
    (d^3+e^3+f^3=1 ∧ g^3+h^3+i^3=1 ∧ b^3+e^3+h^3=1 ∧ c^3+f^3+i^3=1) ↔
      (e^3+f^3=1-d^3 ∧ e^3+h^3=1-b^3 ∧ i^3=e^3+d^3-c^3) := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨by linear_combination h1, by linear_combination h3, by linear_combination h4-h1⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨by linear_combination h1, by linear_combination hc - hr + h2 + h3,
      by linear_combination h2, by linear_combination h1 + h3⟩

def anchor : ℚ := 1/2
def leaves (side : Bool) : ℚ × ℚ := if side then (2/3,5/6) else (4381019/9979560,9226981/9979560)
def firstLeaf (side order : Bool) : ℚ := if order then (leaves side).2 else (leaves side).1
def secondLeaf (side order : Bool) : ℚ := firstLeaf side (!order)

theorem anchor_triples (side order : Bool) :
    anchor ^ 3 + firstLeaf side order ^ 3 + secondLeaf side order ^ 3 = 1 := by
  cases side <;> cases order <;> norm_num [anchor, firstLeaf, secondLeaf, leaves]

private def wPoint (D u v : ℚ) : ℚ × ℚ := (12*D/(u+v), 36*D*(u-v)/(u+v))

theorem wPoint_on_curve {D u v : ℚ} (hD : u^3+v^3=D) (hs : u+v ≠ 0) :
    (wPoint D u v).2 ^ 2 = (wPoint D u v).1 ^ 3 - 432 * D ^ 2 := by
  rw [← hD]
  simp only [wPoint]
  field_simp
  ring

private def add : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x=u ∧ y = -v then none else
      let s := if x=u then 3*x^2/(2*y) else (v-y)/(u-x)
      let t := s^2-x-u
      some (t,s*(x-t)-y)

private def times (P : ℚ × ℚ) : ℕ → Option (ℚ × ℚ)
  | 0 => none
  | n+1 => add (times P n) (some P)

private def signedTimes (P : ℚ × ℚ) (n : ℤ) : Option (ℚ × ℚ) :=
  let U := times P n.natAbs
  if n<0 then U.map fun (x,y) => (x,-y) else U

private def rootPair (D : ℚ) : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (x,y) =>
    if x=0 then none else
    let u := (36*D+y)/(6*x)
    let v := (36*D-y)/(6*x)
    if 0<u ∧ 0<v then some (u,v) else none

def coeffs : List ℤ := (List.range 11).map fun (i : ℕ) => (i : ℤ)-5

theorem coeffs_complete {n : ℤ} (h1 : -5 ≤ n) (h2 : n ≤ 5) : n ∈ coeffs := by
  unfold coeffs
  refine List.mem_map.mpr ⟨(n+5).toNat, ?_, ?_⟩
  · apply List.mem_range.mpr
    omega
  · omega

/-- Positive affine pair from the two marked points on `u³+v³=1-z³`.
The second point is the signed Fermat section `(1,-z)`. -/
def orbitPair (z o : ℚ) (m n : ℤ) : Option (ℚ × ℚ) :=
  let D := 1-z^3
  rootPair D (add (signedTimes (wPoint D anchor o) m) (signedTimes (wPoint D 1 (-z)) n))

def eCoords (side order : Bool) : List ℚ :=
  let z := firstLeaf side order
  let o := secondLeaf side order
  coeffs.flatMap fun m => coeffs.filterMap fun n => (orbitPair z o m n).map Prod.fst

theorem orbit_in_eCoords {side order : Bool} {m n : ℤ} {e f : ℚ}
    (hm₁ : -5 ≤ m) (hm₂ : m ≤ 5) (hn₁ : -5 ≤ n) (hn₂ : n ≤ 5)
    (hp : orbitPair (firstLeaf side order) (secondLeaf side order) m n = some (e,f)) :
    e ∈ eCoords side order := by
  apply List.mem_flatMap.mpr
  refine ⟨m, coeffs_complete hm₁ hm₂, List.mem_filterMap.mpr ⟨n, coeffs_complete hn₁ hn₂, ?_⟩⟩
  simp [hp]

def onlyAnchorCheck (a b : Bool) : Bool :=
  (eCoords true a).all fun e => e == anchor || !(eCoords false b).contains e

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem onlyAnchorCheck_ok : ∀ a b, onlyAnchorCheck a b = true := by decide +kernel

theorem orbit_intersection {a b : Bool} {e : ℚ} (hr : e ∈ eCoords true a) (hc : e ∈ eCoords false b) :
    e = anchor := by
  have ht := List.all_eq_true.mp (onlyAnchorCheck_ok a b) e hr
  simpa [List.contains_iff_mem, hc] using ht

theorem orbit_no_new_intersection (a b : Bool) (e f h : ℚ) (m n r s : ℤ)
    (hm₁ : -5 ≤ m) (hm₂ : m ≤ 5) (hn₁ : -5 ≤ n) (hn₂ : n ≤ 5)
    (hr₁ : -5 ≤ r) (hr₂ : r ≤ 5) (hs₁ : -5 ≤ s) (hs₂ : s ≤ 5)
    (hrow : orbitPair (firstLeaf true a) (secondLeaf true a) m n = some (e,h))
    (hcol : orbitPair (firstLeaf false b) (secondLeaf false b) r s = some (e,f)) : e = anchor :=
  orbit_intersection (orbit_in_eCoords hm₁ hm₂ hn₁ hn₂ hrow) (orbit_in_eCoords hr₁ hr₂ hs₁ hs₂ hcol)

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.closes
#print axioms OMA.WitnessFermatCycle.anchor_triples
#print axioms OMA.WitnessFermatCycle.wPoint_on_curve
#print axioms OMA.WitnessFermatCycle.coeffs_complete
#print axioms OMA.WitnessFermatCycle.orbit_in_eCoords
#print axioms OMA.WitnessFermatCycle.onlyAnchorCheck_ok
#print axioms OMA.WitnessFermatCycle.orbit_intersection
#print axioms OMA.WitnessFermatCycle.orbit_no_new_intersection
