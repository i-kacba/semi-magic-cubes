import Fixed3367Rank

/-! Two local obstructions to the sum of the marked classes modulo two. -/
namespace OMA.SemiMagicCubes.Fixed3367Sieve

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩
local instance : Fact (Nat.Prime 379) := ⟨by decide⟩

private def red (p : ℕ) [Fact p.Prime] (n : ℤ) (d : ℕ) : ZMod p :=
  (n : ZMod p)/(d : ZMod p)

private def κ (p : ℕ) [Fact p.Prime] (h : ZMod p) : ZMod p := 4*(35929-h)/h

private def xCoord (p : ℕ) [Fact p.Prime] (h τ : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => none
  | some u => if u+τ = 0 then none else some (κ p h * τ*u/(u+τ)^2)

private def quadraticChar (p : ℕ) [Fact p.Prime] (h r : ZMod p) : Option (ZMod p) → ZMod p
  | none => 1
  | some x => (if x = r then 3*r^2 + 18*r - 6*κ p h else x-r)^((p-1)/2)

private def tests (p : ℕ) [Fact p.Prime] (h : ZMod p) : List (ZMod p × ZMod p) :=
  let residues : List (ZMod p) := (List.range p).map (fun n => (n : ZMod p))
  let places := residues.filter (fun τ => decide (τ^3 = h))
  let roots := residues.filter (fun r => decide (r^3+(3*r-κ p h)^2 = 0))
  places.flatMap (fun τ => roots.map (Prod.mk τ))

private def matchesSum (p : ℕ) [Fact p.Prime] (h u₀ u₁ : ZMod p)
    (pairs : List (ZMod p × ZMod p)) (u : Option (ZMod p)) : Bool :=
  pairs.all (fun (τ,r) =>
    let char := quadraticChar p h r ∘ xCoord p h τ
    decide (char u = char (some u₀) * char (some u₁)))

private def cubeResidue (p : ℕ) (x : ZMod p) : Bool := decide (x = 0 ∨ x^((p-1)/3) = 1)

private def matchingStarts (p : ℕ) [Fact p.Prime] (h u₀ u₁ : ZMod p) : List ℕ :=
  let same := matchesSum p h u₀ u₁ (tests p h)
  (List.range p).filter (fun n =>
    let t : ZMod p := n
    let y := t+h
    let z := t+35929
    cubeResidue p t && cubeResidue p y && cubeResidue p z &&
      (if z = 0 then same none else
        (List.range p).any (fun m =>
          let u : ZMod p := m
          decide (u^3*z = t*y) && same (some u))))

/-- The nonintegral-start disk and all integral-start residues at 79 fail
    the simultaneous quadratic characters of the two marked classes' sum. -/
theorem first_sum_obstruction :
    matchesSum 79 721 (red 79 6 11) (red 79 120 17) (tests 79 721) none = false ∧
    matchingStarts 79 721 (red 79 6 11) (red 79 120 17) = [] := by
  decide +kernel

/-- The same exclusion on the reflected extreme, using three embeddings at 379. -/
theorem reflected_sum_obstruction :
    matchesSum 379 35208 (red 379 (-297) 2) (red 379 (-544) 15) (tests 379 35208) none = false ∧
    matchingStarts 379 35208 (red 379 (-297) 2) (red 379 (-544) 15) = [] := by
  decide +kernel

#print axioms first_sum_obstruction
#print axioms reflected_sum_obstruction

end OMA.SemiMagicCubes.Fixed3367Sieve
