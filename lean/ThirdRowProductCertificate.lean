import ThirdRowProductData

namespace OMA.SemiMagicCubes.ThirdRowProduct

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def xs464 : List Nat := [
  103,109,127,133,139,151,157,163,169,181,193,199,211,217,223,
  229,241,247,259,271,277,283,301,307,313,331,337,343,349,361,
  367,373,379,397,403,409,421,427,433,439,457,463]
private theorem inputs464 : candidates 464 = xs464 := by decide +kernel

private def xs1000 : List Nat := [
  103,109,127,133,139,151,157,163,169,181,193,199,211,217,223,
  229,241,247,259,271,277,283,301,307,313,331,337,343,349,361,
  367,373,379,397,403,409,421,427,433,439,457,463,469,481,487,
  499,511,523,541,547,553,559,571,577,589,601,607,613,619,631,
  637,643,661,673,679,691,703,709,721,727,733,739,751,757,763,
  769,787,793,811,817,823,829,853,859,871,877,883,889,907,919,
  931,937,949,961,967,973,991,997]
private theorem inputs1000 : candidates 1000 = xs1000 := by decide +kernel

private def fastLane (op : Nat → Nat → Nat) (a b c : Nat) :=
  xs464.all (fun x => xs1000.all (fun y => !fits op a b c x y))

private theorem lane_eq (op : Nat → Nat → Nat) (a b c : Nat) :
    lane op a b c = fastLane op a b c := by simp only [lane,fastLane,inputs464,inputs1000]

private theorem c0_0 : fastLane (·+·) 1 151 26 = true := by decide +kernel
private theorem c0_1 : fastLane (·+·) 151 1 26 = true := by decide +kernel
private theorem c0_2 : fastLane (fun u v => v-u) 1 26 151 = true := by decide +kernel
private theorem c0_3 : fastLane (·-·) 26 1 151 = true := by decide +kernel
private theorem c0_4 : fastLane (fun u v => v-u) 151 26 1 = true := by decide +kernel
private theorem c0_5 : fastLane (·-·) 26 151 1 = true := by decide +kernel
private theorem c0 : clearClass 1 151 26 = true := by
  simp only [clearClass,lane_eq,c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,Bool.true_and]
#print axioms c0

private theorem c1_0 : fastLane (·+·) 7 1 8 = true := by decide +kernel
private theorem c1_1 : fastLane (·+·) 1 7 8 = true := by decide +kernel
private theorem c1_2 : fastLane (fun u v => v-u) 7 8 1 = true := by decide +kernel
private theorem c1_3 : fastLane (·-·) 8 7 1 = true := by decide +kernel
private theorem c1_4 : fastLane (fun u v => v-u) 1 8 7 = true := by decide +kernel
private theorem c1_5 : fastLane (·-·) 8 1 7 = true := by decide +kernel
private theorem c1 : clearClass 7 1 8 = true := by
  simp only [clearClass,lane_eq,c1_0,c1_1,c1_2,c1_3,c1_4,c1_5,Bool.true_and]
#print axioms c1

private theorem c2_0 : fastLane (·+·) 1 7 8 = true := by decide +kernel
private theorem c2_1 : fastLane (·+·) 7 1 8 = true := by decide +kernel
private theorem c2_2 : fastLane (fun u v => v-u) 1 8 7 = true := by decide +kernel
private theorem c2_3 : fastLane (·-·) 8 1 7 = true := by decide +kernel
private theorem c2_4 : fastLane (fun u v => v-u) 7 8 1 = true := by decide +kernel
private theorem c2_5 : fastLane (·-·) 8 7 1 = true := by decide +kernel
private theorem c2 : clearClass 1 7 8 = true := by
  simp only [clearClass,lane_eq,c2_0,c2_1,c2_2,c2_3,c2_4,c2_5,Bool.true_and]
#print axioms c2

private theorem c3_0 : fastLane (·+·) 31 151 182 = true := by decide +kernel
private theorem c3_1 : fastLane (·+·) 151 31 182 = true := by decide +kernel
private theorem c3_2 : fastLane (fun u v => v-u) 31 182 151 = true := by decide +kernel
private theorem c3_3 : fastLane (·-·) 182 31 151 = true := by decide +kernel
private theorem c3_4 : fastLane (fun u v => v-u) 151 182 31 = true := by decide +kernel
private theorem c3_5 : fastLane (·-·) 182 151 31 = true := by decide +kernel
private theorem c3 : clearClass 31 151 182 = true := by
  simp only [clearClass,lane_eq,c3_0,c3_1,c3_2,c3_3,c3_4,c3_5,Bool.true_and]
#print axioms c3

private theorem c4_0 : fastLane (·+·) 37 1 38 = true := by decide +kernel
private theorem c4_1 : fastLane (·+·) 1 37 38 = true := by decide +kernel
private theorem c4_2 : fastLane (fun u v => v-u) 37 38 1 = true := by decide +kernel
private theorem c4_3 : fastLane (·-·) 38 37 1 = true := by decide +kernel
private theorem c4_4 : fastLane (fun u v => v-u) 1 38 37 = true := by decide +kernel
private theorem c4_5 : fastLane (·-·) 38 1 37 = true := by decide +kernel
private theorem c4 : clearClass 37 1 38 = true := by
  simp only [clearClass,lane_eq,c4_0,c4_1,c4_2,c4_3,c4_4,c4_5,Bool.true_and]
#print axioms c4

private theorem c5_0 : fastLane (·+·) 4921 1 8 = true := by decide +kernel
private theorem c5_1 : fastLane (·+·) 1 4921 8 = true := by decide +kernel
private theorem c5_2 : fastLane (fun u v => v-u) 4921 8 1 = true := by decide +kernel
private theorem c5_3 : fastLane (·-·) 8 4921 1 = true := by decide +kernel
private theorem c5_4 : fastLane (fun u v => v-u) 1 8 4921 = true := by decide +kernel
private theorem c5_5 : fastLane (·-·) 8 1 4921 = true := by decide +kernel
private theorem c5 : clearClass 4921 1 8 = true := by
  simp only [clearClass,lane_eq,c5_0,c5_1,c5_2,c5_3,c5_4,c5_5,Bool.true_and]
#print axioms c5

private theorem c6_0 : fastLane (·+·) 1147 64477 65624 = true := by decide +kernel
private theorem c6_1 : fastLane (·+·) 64477 1147 65624 = true := by decide +kernel
private theorem c6_2 : fastLane (fun u v => v-u) 1147 65624 64477 = true := by decide +kernel
private theorem c6_3 : fastLane (·-·) 65624 1147 64477 = true := by decide +kernel
private theorem c6_4 : fastLane (fun u v => v-u) 64477 65624 1147 = true := by decide +kernel
private theorem c6_5 : fastLane (·-·) 65624 64477 1147 = true := by decide +kernel
private theorem c6 : clearClass 1147 64477 65624 = true := by
  simp only [clearClass,lane_eq,c6_0,c6_1,c6_2,c6_3,c6_4,c6_5,Bool.true_and]
#print axioms c6

theorem clear_seven : ([(1,151,26),(7,1,8),(1,7,8),(31,151,182),(37,1,38),(4921,1,8),(1147,64477,65624)] : List (Nat × Nat × Nat)).all (fun (a,b,c) => clearClass a b c) = true := by
  simp [c0,c1,c2,c3,c4,c5,c6]

#print axioms clear_seven

end OMA.SemiMagicCubes.ThirdRowProduct
