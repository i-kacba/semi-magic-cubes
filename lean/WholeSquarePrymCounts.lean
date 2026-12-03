import WholeSquarePrymPacked

namespace OMA.SemiMagicCubes.WholeSquarePrymCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem traces_two :
    block false 2 4 0 122 = -32 ∧ block false 2 8 0 122 = -32 := by decide +kernel

theorem packed_two : WholeSquarePrymPacked.sumPacked false 2 4 = -32 ∧
    WholeSquarePrymPacked.sumPacked false 2 8 = -32 := by decide +kernel

theorem trace_four_first : WholeSquarePrymPacked.sumPacked true 2 4 = -516 := by decide +kernel
theorem trace_four_second : WholeSquarePrymPacked.sumPacked true 2 8 = -228 := by decide +kernel

#print axioms traces_two
#print axioms packed_two
#print axioms trace_four_first
#print axioms trace_four_second
end OMA.SemiMagicCubes.WholeSquarePrymCount

