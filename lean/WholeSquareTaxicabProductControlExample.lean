import WholeSquareTaxicabProductControl

/-! A marked product shape with four checked taxicab rectangles. -/

namespace OMA.SemiMagicCubes.WholeSquareTaxicabProductControl

open WholeSquareProductShape WholeSquareRectangleQuotients CubeProgressions

/-- The catalog join's identities, directly in the pinned cube-valued ratios. -/
theorem anchor_relations {k v w : ℚ} (ord : Ordered k v w) :
    let a := ratio k v w 0 1 0 1
    let b := ratio k v w 0 1 1 2
    let c := ratio k v w 1 2 0 1
    let ab := ratio k v w 0 1 0 2
    let ac := ratio k v w 0 2 0 1
    let t := ratio k v w 0 2 0 2
    a*b=ab ∧ a*c=ac ∧ (1-1/a)*(1-1/t)=(1-1/ab)*(1-1/ac) := by
  obtain ⟨_,hk,hv,hvw,hw⟩ := ord
  have kvlt : k*v < v := by
    simpa using mul_lt_mul_of_pos_right hk hv
  have kwlt : k*w < w := by
    simpa using mul_lt_mul_of_pos_right hk (hv.trans hvw)
  have kv : 1-k*v≠0 := sub_ne_zero.mpr (kvlt.trans (hvw.trans hw)).ne'
  have kw : 1-k*w≠0 := sub_ne_zero.mpr (kwlt.trans hw).ne'
  have vv : 1-v≠0 := sub_ne_zero.mpr (hvw.trans hw).ne'
  simp [ratio,coeff,Matrix.cons_val_two]
  exact ⟨by field_simp [kv,kw],by field_simp [kv,vv],by ring⟩

namespace Example

def k : ℚ := 152551/157464
def v : ℚ := 8911/13824
def w : ℚ := 1388224/1520875

theorem ordered : Ordered k v w := by norm_num [Ordered,k,v,w]

theorem interior : Interior k v w := by
  refine ⟨⟨17/24,?_⟩,⟨51/115,?_⟩,⟨935/1296,?_⟩,⟨1513/3105,?_⟩⟩ <;>
    norm_num [k,v,w]

theorem marked : CubeValue (1-k) := ⟨17/54,by norm_num [k]⟩

theorem admissible : InRange v w ((1+1/w)/2) := midpoint_admissible ordered

/-- The source strip, normalized so the second upper root is 1. -/
theorem from_pairs :
    k=1-((1122:ℚ)/3564)^3 ∧ v=1-((1122:ℚ)/1584)^3 ∧ w=1-((1122:ℚ)/2530)^3 ∧
    (3564:ℚ)^3-1122^3=3630^3-1584^3 ∧ (3630:ℚ)^3-1584^3=3916^3-2530^3 := by
  norm_num [k,v,w]

/-- The order is a, b, c, d, ab, cd, ac, bd, abcd. -/
def indices : Fin 9 → Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  ![(0,1,0,1),(0,1,1,2),(1,2,0,1),(1,2,1,2),(0,1,0,2),
    (1,2,0,2),(0,2,0,1),(0,2,1,2),(0,2,0,2)]

def labels : Fin 9 → ℚ :=
  ![1296/935,6325/4272,55/54,178/165,3105/1513,89/81,24/17,115/72,115/51]

theorem pinned_ratios (n : Fin 9) :
    let (i,j,s,l) := indices n
    ratio k v w i j s l = (labels n)^3 := by
  fin_cases n <;> decide +kernel

/-- Four explicit witnesses. The other five catalog lookups are finite evidence. -/
theorem witnesses :
    HasRectangle (labels 0) ∧ HasRectangle (labels 1) ∧
    HasRectangle (labels 4) ∧ HasRectangle (labels 6) := by
  refine ⟨⟨17,24,54,55,?_⟩,⟨72,115,165,178,?_⟩,
    ⟨51,115,162,178,?_⟩,⟨17,26,36,39,?_⟩⟩ <;> decide +kernel

theorem four_tests :
    Test (ratio k v w 0 1 0 1) ∧ Test (ratio k v w 0 1 1 2) ∧
    Test (ratio k v w 0 1 0 2) ∧ Test (ratio k v w 0 2 0 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [show ratio k v w 0 1 0 1=(labels 0)^3 from pinned_ratios 0]
    exact test_of_witness witnesses.1
  · rw [show ratio k v w 0 1 1 2=(labels 1)^3 from pinned_ratios 1]
    exact test_of_witness witnesses.2.1
  · rw [show ratio k v w 0 1 0 2=(labels 4)^3 from pinned_ratios 4]
    exact test_of_witness witnesses.2.2.1
  · rw [show ratio k v w 0 2 0 1=(labels 6)^3 from pinned_ratios 6]
    exact test_of_witness witnesses.2.2.2

/-- Both scale values inferred from the checked witness for a are outside the
open chart. Matching a ratio is weaker than matching the rectangle at a scale. -/
theorem witness_a_scales :
    ¬ InRange v w ((1-(17/24 : ℚ)^3)/v) ∧
    ¬ InRange v w ((1-(17/54 : ℚ)^3)/v) := by
  norm_num [InRange,lt_min_iff,v,w]

#print axioms anchor_relations
#print axioms ordered
#print axioms interior
#print axioms marked
#print axioms admissible
#print axioms from_pairs
#print axioms pinned_ratios
#print axioms witnesses
#print axioms four_tests
#print axioms witness_a_scales

end Example
end OMA.SemiMagicCubes.WholeSquareTaxicabProductControl
