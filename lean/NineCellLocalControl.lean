import PairwiseScaleControl
import PrimitiveShapeBase
import ScaleFreeOffsets
import SixGapSharpness

/-! The scale-84 pairwise control has a minimal nine-cell obstruction over the
6379-adic integers. Each set of eight admits its own integral translation
whose eight entries are 6379-adic cubes. All nine together fail at every
translation and every multiplier that is a unit modulo 6379. -/

namespace OMA.SemiMagicCubes.NineCellLocalControl

open PairwiseScaleControl NoCubeTranslate ScaleFreeOffsets

local instance : Fact (Nat.Prime 6379) := ⟨by norm_num⟩

def row : Fin 3 → ℕ := ![0, 25, 52]
def col : Fin 3 → ℕ := ![0, 18, 33]

private def idx (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

private def shift : Fin 9 → ℤ := ![2719, 1066, 631, 1471, 6338, 409, 2467, 3391, 2731]

private def root : Fin 9 → Fin 9 → ℤ :=
  ![![0, 3261, 1170, 3223, 2020, 862, 816, 1051, 1269],
    ![548, 0, 2909, 3248, 1283, 3329, 2260, 1536, 3312],
    ![2455, 1759, 0, 28, 414, 3019, 2160, 6, 1363],
    ![2236, 3085, 414, 0, 427, 2559, 689, 846, 196],
    ![1973, 2236, 28, 1344, 0, 3350, 2949, 689, 3361],
    ![478, 3240, 2330, 2253, 1063, 0, 2635, 360, 644],
    ![2809, 2504, 2145, 2202, 1101, 1621, 0, 993, 1529],
    ![205, 1462, 2540, 1170, 841, 833, 1009, 0, 3501],
    ![28, 414, 3019, 3350, 2559, 261, 3361, 196, 0]]

private theorem seeds : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) →
    ¬ (6379 : ℤ) ∣ 3 * root (idx k l) (idx i j) ^ 2 ∧
    (6379 : ℤ) ∣ root (idx k l) (idx i j) ^ 3 - (shift (idx k l) + cell3 i j) := by
  decide +kernel

/-- After omitting any one cell a single positive integer shift works for all eight. -/
theorem eight_padic (k l : Fin 3) :
    ∃ t : ℤ, 0 < t ∧ ∀ i j : Fin 3, (i, j) ≠ (k, l) →
      ∃ z : ℤ_[6379], z ^ 3 = (t : ℤ_[6379]) + (cell3 i j : ℤ_[6379]) := by
  have pos : ∀ m : Fin 9, 0 < shift m := by decide
  refine ⟨shift (idx k l), pos _, fun i j h => ?_⟩
  obtain ⟨hu, hr⟩ := seeds i j k l h
  obtain ⟨z, hz⟩ := SixGapSharpness.cube_of_mod_p hu hr
  exact ⟨z, by simpa using hz⟩

private def classes : List (ℕ × ℕ) := [(1, 1), (2, 3190), (4, 1595)]

set_option maxRecDepth 100000 in
private theorem class_cover : covers 6379 classes = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem no_translates :
    classes.all (fun cd => noTranslate 6379 (sums row col cd.1 cd.1)) = true := by
  decide +kernel

/-- The normalized nine offsets have no cube translate in any nonzero scale over the field. -/
theorem no_unit_scale (t s : ZMod 6379) (hs : s ≠ 0)
    (h : ∀ i j, ∃ z : ZMod 6379, z ^ 3 = t + s * ((row i : ZMod 6379) + col j)) : False := by
  obtain ⟨cd, hcd, u, hu, hsu⟩ := covers_sound class_cover s hs
  obtain ⟨o, ho, hno⟩ := noTranslate_sound (List.all_eq_true.mp no_translates cd hcd) (t / u ^ 3)
  obtain ⟨i, j, rfl⟩ := of_mem_sums ho
  obtain ⟨z, hz⟩ := h i j
  apply hno (z / u)
  rw [div_pow, hz, hsu]
  push_cast
  field_simp

/-- There is no common 6379-adic cube translation of the scale-84 control, even after
multiplication by any 6379-adic unit. -/
theorem nine_padic (t s : ℤ_[6379]) (hs : PadicInt.toZMod s ≠ 0)
    (h : ∀ i j, ∃ z : ℤ_[6379], z ^ 3 = t + s * (cell3 i j : ℤ_[6379])) : False := by
  let f : ℤ_[6379] →+* ZMod 6379 := PadicInt.toZMod
  apply no_unit_scale (f t + f s * 84) (f s * 84) (mul_ne_zero hs (by decide))
  intro i j
  obtain ⟨z, hz⟩ := h i j
  refine ⟨f z, ?_⟩
  have he := congrArg f hz
  simp only [map_pow, map_add, map_mul, map_natCast] at he
  rw [he]
  change f t + f s * ((84 * (1 + row i + col j) : ℕ) : ZMod 6379) = _
  push_cast
  ring

/-- At the original scale, a set of cells has a common cube translation
in the 6379-adic integers exactly when it is a proper subset. -/
theorem translate_iff_proper (S : Set (Fin 3 × Fin 3)) :
    (∃ t : ℤ_[6379], ∀ a ∈ S, ∃ z : ℤ_[6379],
      z ^ 3 = t + (cell3 a.1 a.2 : ℤ_[6379])) ↔ S ≠ Set.univ := by
  constructor
  · rintro ⟨t, h⟩ rfl
    refine nine_padic t 1 (by simp) fun i j => ?_
    simpa using h (i, j) (Set.mem_univ _)
  · intro hs
    obtain ⟨⟨k, l⟩, hkl⟩ := (Set.ne_univ_iff_exists_notMem S).mp hs
    obtain ⟨t, _, ht⟩ := eight_padic k l
    refine ⟨t, ?_⟩
    rintro ⟨i, j⟩ hij
    exact ht i j (fun e => hkl (e ▸ hij))

/-- An integer multiplier admits a simultaneous 6379-adic translation exactly
when it is divisible by 6379. The base 1 works for every such multiplier. -/
theorem integer_multiplier_iff (s : ℤ) :
    (∃ t : ℤ_[6379], ∀ i j, ∃ z : ℤ_[6379],
      z ^ 3 = t + (s : ℤ_[6379]) * (cell3 i j : ℤ_[6379])) ↔ (6379 : ℤ) ∣ s := by
  constructor
  · rintro ⟨t, h⟩
    by_contra hn
    refine nine_padic t s ?_ h
    rw [map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num at *
    exact hn
  · intro hs
    refine ⟨1, fun i j => ?_⟩
    have hd : (6379 : ℤ) ∣ (1 : ℤ)^3 - (1 + s * (cell3 i j : ℤ)) := by
      simpa using dvd_neg.mpr (dvd_mul_of_dvd_left hs (cell3 i j : ℤ))
    obtain ⟨z, hz⟩ := SixGapSharpness.cube_of_mod_p (a := 1) (by decide) hd
    exact ⟨z, by simpa using hz⟩

/-- In a rational nine-cell realization at scale 84 the prime 6379 must occur
in the least common denominator of the roots. -/
theorem rational_denominator {x : Fin 3 → Fin 3 → ℚ}
    (h : BoundedGapDenominators.FixedGapGrid 1512 1260 2100 2268 x) :
    6379 ∣ RationalGapDenominator.lcd x := by
  refine rational_dvd_of_no_translate h fun t => ?_
  by_contra! hAll
  apply no_unit_scale t 84 (by decide)
  intro i j
  obtain ⟨z, hz⟩ := hAll i j
  refine ⟨z, hz.trans ?_⟩
  apply congrArg (t + ·)
  fin_cases i <;> fin_cases j <;> decide

/-- The unscaled offsets, measured from the first cell. -/
def offsets : List ℕ := sums row col 1 1

/-- At any realized rational scale the reduced normalized base A/B must have
6379 dividing B. -/
theorem scale_free_denominator {T : ℚ} (h : CommonBaseDenominator.AtBase offsets T) :
    6379 ∣ T.den := by
  by_contra hn
  apply no_unit_scale (T.num.natAbs : ZMod 6379) (T.den : ZMod 6379)
    (by rwa [ne_eq, ZMod.natCast_eq_zero_iff])
  intro i j
  have mem : ∀ i j, row i + col j ∈ offsets := by decide
  obtain ⟨k, hk⟩ := PrimitiveShapeBase.primitive_cells (D := offsets) (by decide)
    (by decide +kernel) h _ (mem i j)
  exact ⟨k, by simpa using congrArg (fun n : ℕ => (n : ZMod 6379)) hk.symm⟩

#print axioms eight_padic
#print axioms no_unit_scale
#print axioms nine_padic
#print axioms translate_iff_proper
#print axioms integer_multiplier_iff
#print axioms rational_denominator
#print axioms scale_free_denominator

end OMA.SemiMagicCubes.NineCellLocalControl
