import WitnessCornerTangentInteger
import WitnessTwistedCubic

/-! Complete rational-height certificate for the cubic-contact family. -/

namespace OMA.WitnessCornerTangent

open WitnessTwistedCubic (certified certified_spec)

/-- Bits set at the cube residues for the listed moduli. -/
def residueMasks : List (ℕ × ℕ) := [
  (7, 67), (13, 4387),
  (19, 268675), (31, 1753317655),
  (37, 71613566275), (43, 7185620863255),
  (61, 1455791217086302987), (67, 97723657792524436267),
  (73, 6041388139249378920331), (79, 305393202591304499254531),
  (97, 79886915695334382210901610755), (103, 6409438875050223577857859282699),
  (109, 529894126590076699003748065411351), (127, 144390480366845522447407333004847678775),
  (139, 362783626835797505495711405551784571192643), (151, 1800793591454480341970779146165214289059119883),
  (157, 150588593749234706698728043656433775603576029591), (163, 6441268292498365458082507014713939808288845734243),
  (181, 1712091608798303891525049635445134136024765850412646883), (193, 7928380016931740865137656718749585307208898980914647821067),
  (199, 430579175060547856747668499020517208358784364298970555881763)
]

private def checkMask (entry : ℕ × ℕ) : Bool :=
  decide (0 < entry.1) && (List.range entry.1).all fun x => entry.2.testBit (x ^ 3 % entry.1)

private theorem masksValid : residueMasks.all checkMask = true := by decide +kernel

def fastReject (F : ℤ) : Bool :=
  residueMasks.any fun entry => !entry.2.testBit (F % (entry.1 : ℤ)).toNat

theorem fast_reject_sound {F : ℤ} (h : fastReject F = true) : ¬ ∃ z : ℚ, (F : ℚ) = z ^ 3 := by
  obtain ⟨entry, hmem, hf⟩ := List.any_eq_true.mp h
  obtain ⟨p,mask⟩ := entry
  have hm := List.all_eq_true.mp masksValid (p,mask) hmem
  simp only [checkMask, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨hp, hres⟩ := hm
  have hp0 : NeZero p := ⟨hp.ne'⟩
  have hnon : 0 ≤ F % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have hlt : (F % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos F (by exact_mod_cast hp : (0 : ℤ) < p)
    omega
  apply WitnessTwistedCubic.not_rat_cube_of_zmod (p := p)
  intro x hx
  have key : ((x.val ^ 3 : ℕ) : ZMod p) = (((F % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : ((((F % (p : ℤ)).toNat : ℕ) : ℤ) : ZMod p) = ((F % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hnon]
    rw [Int.cast_natCast, ZMod.intCast_mod, ← hx] at e
    push_cast
    rw [e, ZMod.natCast_zmod_val]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt] at key
  have ok := List.all_eq_true.mp hres x.val (List.mem_range.mpr (ZMod.val_lt x))
  rw [key] at ok
  change (!(mask.testBit (F % (p : ℤ)).toNat)) = true at hf
  simp [ok] at hf

def checkRatio (e f : ℕ) : Bool :=
  if Nat.Coprime e f then
    (List.range 36).all fun i => (List.range 36).all fun j =>
      let u := i+1
      let v := j+1
      if Nat.Coprime u v ∧ 2 * e * u ≠ 3 * f * v then
        fastReject (homogeneous e f u v).corner
      else true
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkOne (i : Fin 5) : checkRatio 1 (i.val+1) = true := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkTwo (i : Fin 5) : checkRatio 2 (i.val+1) = true := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkThree (i : Fin 5) : checkRatio 3 (i.val+1) = true := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkFour (i : Fin 5) : checkRatio 4 (i.val+1) = true := by
  revert i
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checkFive (i : Fin 5) : checkRatio 5 (i.val+1) = true := by
  revert i
  decide +kernel

theorem checkRatios (e f : Fin 5) : checkRatio (e.val+1) (f.val+1) = true := by
  fin_cases e
  · exact checkOne f
  · exact checkTwo f
  · exact checkThree f
  · exact checkFour f
  · exact checkFive f

private theorem ratio_of_pos {r : ℚ} (hr : 0 < r) :
    0 < r.num.natAbs ∧ (r.num.natAbs : ℚ) / r.den = r := by
  have hn := Rat.num_pos.mpr hr
  have hN : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hn.le
  refine ⟨by omega, ?_⟩
  rw [← Int.cast_natCast, hN, Rat.num_div_den]

/-- The height box covers all reduced positive parameters other than the previously tested line
`p=1`. In the entire box, the normalized corner is not a rational cube. -/
theorem height_box (B q : ℚ) (hB : 0 < B) (hq : 0 < q)
    (hBn : B.num.natAbs ≤ 5) (hBd : B.den ≤ 5) (hqn : q.num.natAbs ≤ 36) (hqd : q.den ≤ 36)
    (hleave : B*q ≠ 3/2) : ¬ ∃ z : ℚ, numerator B q = z ^ 3 := by
  have hf := B.den_pos
  have hv := q.den_pos
  obtain ⟨he,hBcast⟩ := ratio_of_pos hB
  obtain ⟨hu,hqcast⟩ := ratio_of_pos hq
  let e := B.num.natAbs
  let f := B.den
  let u := q.num.natAbs
  let v := q.den
  change (e : ℚ) / f = B at hBcast
  change (u : ℚ) / v = q at hqcast
  have hR : checkRatio e f = true := by
    simpa only [Fin.val_mk, show e - 1 + 1 = e by omega, show f - 1 + 1 = f by omega] using
      checkRatios ⟨e-1, by omega⟩ ⟨f-1, by omega⟩
  rw [checkRatio, if_pos B.reduced] at hR
  have hU := List.all_eq_true.mp hR (u-1) (List.mem_range.mpr (by omega))
  have hV := List.all_eq_true.mp hU (v-1) (List.mem_range.mpr (by omega))
  have hfR : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hvR : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hfZ : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have hvZ : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have hs : 2 * e * u ≠ 3 * f * v := by
    intro hs
    have hs' : 2 * (e : ℚ) * (u : ℚ) = 3 * (f : ℚ) * (v : ℚ) := by exact_mod_cast hs
    apply hleave
    rw [← hBcast, ← hqcast]
    field_simp
    linear_combination hs'
  have hcase : Nat.Coprime u v ∧ 2 * e * u ≠ 3 * f * v := ⟨q.reduced, hs⟩
  simp only [show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega, if_pos hcase] at hV
  have hc := homogeneous_scaling e f u v hfZ hvZ
  push_cast at hc
  rw [hBcast, hqcast] at hc
  rintro ⟨z, hz⟩
  apply fast_reject_sound hV
  let S := ((homogeneous e f u v).cellDen : ℚ)^2 * ((homogeneous e f u v).mDen : ℚ)^3 * q
  refine ⟨S*z, ?_⟩
  rw [hc, hz]
  exact (mul_pow S z 3).symm

theorem control_one :
    (eight (3/5) (1/2)).map (fun r => (9765625 / 72 : ℚ) * r) =
      [1959630, 651636, 2691540, 2299614, 1699920, 2889864, 4211239, 4070335] ∧
    (9765625 / 72 : ℚ) ^ 3 * numerator (3/5) (1/2) = 86657647165723161919 := by
  decide +kernel

theorem control_two :
    (eight 1 (1/2)).map (fun r => (131072 : ℚ) * r) =
      [2623820, 697275, 3925400, 3269445, 2582500, 4261125, 4430469, 4106344] ∧
    (131072 : ℚ) ^ 3 * numerator 1 (1/2) = 129387980140741883709 := by
  decide +kernel

theorem controls_no_cube :
    (¬ ∃ z : ℚ, (86657647165723161919 : ℚ) = z ^ 3) ∧
    (¬ ∃ z : ℚ, (129387980140741883709 : ℚ) = z ^ 3) := by
  exact ⟨certified_spec (by decide +kernel), certified_spec (by decide +kernel)⟩

private def board (a c v d b v1 u u1 C : ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![v1 ^ 3, c ^ 3, u ^ 3], ![a ^ 3, C, b ^ 3], ![u1 ^ 3, d ^ 3, v ^ 3]]

private def equalSums (g : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ i, (∑ j, g i j) = (∑ j, g 0 j) ∧ (∑ j, g j i) = (∑ j, g 0 j)

theorem control_sums :
    equalSums (board 1959630 651636 2691540 2299614 1699920 2889864 4211239 4070335 86657647165723161919) ∧
    equalSums (board 2623820 697275 3925400 3269445 2582500 4261125 4430469 4106344 129387980140741883709) := by
  unfold equalSums
  decide +kernel

theorem cube_sum_edge :
    (1 / 2 : ℚ)^3 + (2 / 3)^3 + (5 / 6)^3 = 1 ∧
    (1 / 2 : ℚ)^3 + (4381019 / 9979560)^3 + (9226981 / 9979560)^3 = 1 := by
  norm_num

end OMA.WitnessCornerTangent

#print axioms OMA.WitnessCornerTangent.fast_reject_sound
#print axioms OMA.WitnessCornerTangent.checkRatios
#print axioms OMA.WitnessCornerTangent.height_box
#print axioms OMA.WitnessCornerTangent.control_one
#print axioms OMA.WitnessCornerTangent.control_two
#print axioms OMA.WitnessCornerTangent.controls_no_cube
#print axioms OMA.WitnessCornerTangent.control_sums
#print axioms OMA.WitnessCornerTangent.cube_sum_edge
