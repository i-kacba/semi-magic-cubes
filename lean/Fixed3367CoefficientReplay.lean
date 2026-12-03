import Fixed3367CoefficientCore

/-! Complete finite replay on the primes that cut the original sieve. -/
namespace OMA.SemiMagicCubes.Fixed3367Coefficient

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def first18 : List (Place × Table) := [
  (⟨721, 5, 9, 1, 2, 2, 0, 0⟩, ⟨9, 1, [(8, 0, 3)], [0, 3, 4, 8]⟩),
  (⟨721, 11, 6, 2, 1, 2, 10, 0⟩, ⟨6, 2, [(2, 6, 2)], [0, 2, 3, 5, 6, 8]⟩),
  (⟨721, 23, 18, 1, 3, 2, 0, 0⟩, ⟨18, 1, [(11, 13, 12)], [0, 1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩),
  (⟨721, 53, 24, 2, 7, 11, 38, 0⟩, ⟨6, 2, [(11, 6, 4)], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]⟩),
  (⟨721, 71, 36, 2, 7, 31, 65, 0⟩, ⟨18, 2, [(20, 21, 12)], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 31, 35]⟩),
  (⟨721, 73, 81, 1, 5, 28, 0, 0⟩, ⟨9, 1, [(6, 3, 0), (3, 3, 0), (0, 3, 0)], [0, 57, 249, 273, 513, 546]⟩),
  (⟨721, 79, 48, 2, 10, 38, 61, 0⟩, ⟨6, 2, [(9, 6, 2), (0, 9, 2), (9, 3, 2)], [0, 78, 117, 513, 870, 936, 975, 1305, 1338, 1404]⟩),
  (⟨721, 83, 36, 2, 1, 7, 73, 0⟩, ⟨18, 2, [(19, 20, 6)], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 35]⟩),
  (⟨721, 197, 90, 2, 6, 67, 93, 0⟩, ⟨18, 2, [(23, 16, 12)], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩),
  (⟨721, 223, 84, 3, 2, 90, 201, 204⟩, ⟨6, 3, [(4, 4, 2), (1, 1, 2), (1, 1, 2)], [0, 57, 346, 397, 686, 743, 975, 1026, 1315, 1661, 1712]⟩),
  (⟨721, 283, 144, 2, 7, 84, 259, 0⟩, ⟨18, 2, [(6, 18, 6), (6, 21, 6), (6, 15, 6)], [0, 894, 4779, 5094, 7998, 8874, 12111, 12444, 12882, 16101, 19776, 20109, 20547, 23469, 23574, 24099, 27774, 28089, 31449, 32079, 32184, 35124, 35562, 38904, 39237, 39534, 39867, 43419, 43857]⟩),
  (⟨721, 313, 72, 4, 7, 91, 246, 312⟩, ⟨18, 2, [(9, 3, 12), (24, 27, 12), (21, 24, 12)], [0, 1209, 4884, 8331, 8769, 12549, 15996, 16557, 19671, 19986, 27249, 27459, 27564, 31239, 31869, 35754, 35859, 36192, 43227, 43524]⟩)]
private def reflected18 : List (Place × Table) := [
  (⟨35208, 5, 6, 1, 1, 1, 0, 0⟩, ⟨6, 1, [(1, 2, 2)], [0, 1, 2]⟩),
  (⟨35208, 11, 9, 1, 1, 1, 0, 0⟩, ⟨9, 1, [(0, 5, 6)], [0, 1, 5, 6, 7, 8]⟩),
  (⟨35208, 29, 18, 2, 1, 8, 23, 0⟩, ⟨18, 2, [(32, 32, 6)], [0, 2, 4, 6, 7, 10, 11, 13, 14, 17, 19, 20, 22, 23, 28, 32]⟩),
  (⟨35208, 71, 36, 2, 2, 4, 52, 0⟩, ⟨18, 2, [(29, 20, 6)], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 29, 31, 34, 35]⟩),
  (⟨35208, 73, 72, 1, 2, 3, 0, 0⟩, ⟨18, 1, [(9, 15, 6), (3, 15, 6), (6, 6, 6)], [0, 69, 171, 1089, 1242, 2058, 2109, 2229, 2925, 2976, 3078, 4863, 4983, 5136]⟩),
  (⟨35208, 109, 18, 6, 7, 51, 90, 98⟩, ⟨18, 6, [(66, 66, 36), (6, 54, 36), (54, 6, 36)], [0, 75882, 77166, 506896, 507217, 576232, 577195, 611221, 611863, 630570, 636990, 770526, 775662]⟩),
  (⟨35208, 131, 72, 2, 3, 18, 116, 0⟩, ⟨18, 2, [(17, 34, 12)], [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35]⟩),
  (⟨35208, 223, 36, 6, 17, 84, 216, 216⟩, ⟨18, 6, [(26, 106, 6), (20, 52, 6), (80, 94, 6)], [0, 70638, 146841, 147162, 147483, 236168, 241946, 305504, 311924, 377105, 381599, 411773, 416588, 442144, 442465, 616786, 618070, 736197, 742296, 771186, 776964, 806175, 811632, 901619, 901940, 935306, 935948, 1102138, 1107916, 1135504, 1142245, 1170493, 1176913, 1242094, 1246588]⟩),
  (⟨35208, 397, 126, 3, 4, 191, 369, 238⟩, ⟨18, 3, [(43, 29, 24), (37, 20, 24), (46, 23, 24)], [0, 8922, 9399, 35157, 59591, 59909, 68177, 68654, 68831, 68990, 85667, 85826, 94589, 95225, 103334, 103811, 110260, 110419, 119005, 127432, 127591, 127750, 127909, 136177, 136495]⟩)]
private def first6 : List (Place × Table) := [
  (⟨721, 11, 6, 2, 1, 2, 10, 0⟩, ⟨6, 2, [(2, 6, 2)], [0, 2, 3, 5, 6, 8]⟩),
  (⟨721, 53, 24, 2, 7, 11, 38, 0⟩, ⟨6, 2, [(11, 6, 4)], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]⟩),
  (⟨721, 79, 48, 2, 10, 38, 61, 0⟩, ⟨6, 2, [(9, 6, 2), (0, 9, 2), (9, 3, 2)], [0, 78, 117, 513, 870, 936, 975, 1305, 1338, 1404]⟩),
  (⟨721, 223, 84, 3, 2, 90, 201, 204⟩, ⟨6, 3, [(4, 4, 2), (1, 1, 2), (1, 1, 2)], [0, 57, 346, 397, 686, 743, 975, 1026, 1315, 1661, 1712]⟩),
  (⟨721, 379, 123, 3, 1, 178, 178, 323⟩, ⟨3, 3, [(0, 8, 8), (0, 8, 8), (0, 8, 8)], [0, 728]⟩)]

private def exactTables (m : ℕ) (data : List (Place × Table)) : Bool :=
  data.all fun (d,t) => decide (finiteTable d m = some t)

/-- Local arithmetic validation, evaluated by Lean's pinned compiler. The
    coefficient theorems below are kernel reductions of the displayed lists. -/
def localTablesAgree : Bool :=
  exactTables 18 first18 && exactTables 18 reflected18 && exactTables 6 first6

/-- info: true -/
#guard_msgs in
#eval localTablesAgree

theorem first_survivors_mod18 :
    survivors 18 (first18.map Prod.snd) =
      [(0,0,0), (0,1,0), (0,12,0), (1,0,0), (1,6,0), (6,0,0), (6,6,0)] := by
  decide +kernel

theorem reflected_survivors_mod18 :
    survivors 18 (reflected18.map Prod.snd) = [(0,0,0), (0,1,0), (1,0,0), (6,7,0)] := by
  decide +kernel

theorem first_survivors_mod6 :
    survivors 6 (first6.map Prod.snd) =
      [(0,0,0), (0,1,0), (0,3,0), (1,0,0), (1,4,0), (3,0,0), (3,4,0), (4,4,0)] := by
  decide +kernel

/-- The nonintegral-start chart contributes the zero tuple at every used prime. -/
theorem pole_in_all_tables :
    (first18 ++ reflected18 ++ first6).all (fun (_,tab) => tab.allowed.contains 0) = true := by
  decide +kernel

/-- If the start is in the pole disk at 223, its simultaneous signature there is zero. -/
theorem first_mod6_pole_at_223 :
    ((survivors 6 (first6.map Prod.snd)).filter fun c =>
      (first6.filter (fun (d,_) => d.p == 223)).all (fun (_,tab) => signature tab c == 0)) =
        [(0,0,0)] := by
  decide +kernel

private def zeroCoefficients (m : ℕ) (data : List (Place × Table)) : List Coefficients :=
  (allCoefficients m).filter fun c => data.all (fun (_,tab) => signature tab c == 0)

/-- The selected signatures distinguish all represented coefficients modulo 18.
    Applying this to a rational group requires the geometric reduction homomorphisms. -/
theorem first_zero_kernel_mod18 : zeroCoefficients 18 first18 = [(0,0,0)] := by
  decide +kernel

theorem reflected_zero_kernel_mod18 : zeroCoefficients 18 reflected18 = [(0,0,0)] := by
  decide +kernel

#print axioms localTablesAgree
#print axioms first_zero_kernel_mod18
#print axioms reflected_zero_kernel_mod18
#print axioms first_survivors_mod18
#print axioms reflected_survivors_mod18
#print axioms first_survivors_mod6
#print axioms pole_in_all_tables
#print axioms first_mod6_pole_at_223

end OMA.SemiMagicCubes.Fixed3367Coefficient
