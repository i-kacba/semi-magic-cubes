import SeedUnitRows

namespace OMA.SemiMagicCubes.SeedUnitExample

open SeedUnitRows

def firstColumn (i : Fin 3) : ℕ := if i=0 then 1576 else if i=1 then 3196 else 8290
def secondColumn (i : Fin 3) : ℕ := if i=0 then 183 else if i=1 then 3063 else 8271

/-- All nine cross-column pairs are coprime. Each column has a noncoprime
pair, so the six numbers are not pairwise coprime. -/
theorem example_columns :
    Row 1 28730842560 565808358024 firstColumn ∧ Row 1 28730842560 565808358024 secondColumn ∧
    (∀ i j, (firstColumn i).Coprime (secondColumn j)) ∧
    (firstColumn 0).gcd (firstColumn 1)=4 ∧ (secondColumn 0).gcd (secondColumn 1)=3 := by
  unfold Row
  decide +kernel

#print axioms example_columns

end OMA.SemiMagicCubes.SeedUnitExample
