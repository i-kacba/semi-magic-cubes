import SlopeDenominatorSieve
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-! Six bounded diagonal checks, split by the outer root for kernel evaluation. -/

namespace OMA.SemiMagicCubes.SlopeDenominatorSieve

def bound : Nat := 1000000000000

private def block (a b c i : Nat) : Bool :=
  let inner := terms bound b
  ((terms bound c).filter fun z => z.1/6%32 == i).all fun z => inner.all (misses a z)

private theorem from_blocks {a b c : Nat}
    (h : ∀ i : Fin 32, block a b c i = true) : check bound a b c = true := by
  apply List.all_eq_true.mpr
  intro z hz
  have hit := h ⟨z.1/6%32,Nat.mod_lt _ (by decide)⟩
  exact List.all_eq_true.mp hit z (List.mem_filter.mpr ⟨hz,beq_self_eq_true _⟩)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem case65624 : check bound 1147 64477 65624 = true := by decide +kernel
#print axioms case65624

theorem case4921 : check bound 1 4921 8 = true := by
  apply from_blocks; intro i; fin_cases i <;> decide +kernel
#print axioms case4921

theorem case182 : check bound 31 151 182 = true := by
  apply from_blocks; intro i; fin_cases i <;> decide +kernel
#print axioms case182

theorem case26 : check bound 1 151 26 = true := by
  apply from_blocks; intro i; fin_cases i <;> decide +kernel
#print axioms case26

theorem case38 : check bound 1 37 38 = true := by
  apply from_blocks; intro i; fin_cases i <;> decide +kernel
#print axioms case38

theorem case8 : check bound 1 7 8 = true := by
  apply from_blocks; intro i; fin_cases i <;> decide +kernel
#print axioms case8

end OMA.SemiMagicCubes.SlopeDenominatorSieve
