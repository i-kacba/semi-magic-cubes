import SeedUnitCoverage

-- Each prefix uses the preceding proof. Checking prefixes in order keeps only
-- one block's kernel reductions in memory.
set_option Elab.async false

/-! The elaborator proposes per-block totals. The kernel checks each block
against the input and uses the prefix theorem to prove complete coverage. -/

namespace OMA.SemiMagicCubes.SeedUnitCoverage

private theorem prefix_zero : countedPrefix 0=some (0,0) := rfl

open Lean Elab Command in
elab "check_seed_blocks " resultName:ident : command => do
  let mut previous := mkIdent `prefix_zero
  let mut total := 0
  let mut passed := 0
  for (block, i) in chunks.zipIdx do
    let some (a,b) := blockStats block | throwError "invalid decimal input in block {i}"
    let next := mkIdent (Name.mkSimple s!"seed_prefix_{i+1}")
    let j := quote i
    let na := quote a
    let nb := quote b
    total := total+a
    passed := passed+b
    let idx := quote (i+1)
    let nt := quote total
    let np := quote passed
    elabCommand (← `(private theorem $next : countedPrefix $idx=some ($nt,$np) :=
      extend (i := $j) (c := $na) (d := $nb) $previous (by decide +kernel)))
    previous := next
  let size := quote chunks.length
  elabCommand (← `(theorem $resultName : counts=some (6355,789) := by
    rw [counts_eq_prefix, show chunks.length = $size by decide +kernel]
    exact $previous))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
check_seed_blocks saved_counts

#print axioms saved_counts

end OMA.SemiMagicCubes.SeedUnitCoverage
