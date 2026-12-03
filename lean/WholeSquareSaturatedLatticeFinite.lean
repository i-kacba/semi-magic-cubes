import WholeSquareSaturatedLattice

/-! Kernel replay of the finite rectangle-form certificate. -/

namespace OMA.SemiMagicCubes.WholeSquareSaturatedLattice

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem finite_certificate : Batches := by
  intro a b
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

/-- All positive modulus tables have exact fixed divisor after saturation. -/
theorem saturated_exact (n : WholeSquareMixedLattice.Table) (hn : ∀ i j, 0 < n i j) :
    fixed n WholeSquareMixedLattice.Q = WholeSquareMixedDivisors.combined (saturated n) :=
  saturated_exact_of_batches finite_certificate n hn

#print axioms finite_certificate
#print axioms saturated_exact

end OMA.SemiMagicCubes.WholeSquareSaturatedLattice
