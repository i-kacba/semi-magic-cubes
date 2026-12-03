import WholeSquarePellAdaptiveSpreadsGate

/-! An outside Bennett gate bounds the perpendicular width. Two such
gates put the grid in the range of the stronger weighted minor bound. -/
namespace OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads

open ResearchClaims PrimitiveRoots WholeSquareMixedMinor

theorem outer_gate_cross_width {g : Grid ℤ} (hg : SortedRootGrid g)
    (win : gate g 0 2) :
    1089*(normalizedSpread g 0 2)^14*(g 2 0-g 0 0) <
      g 2 2+WholeSquareMixedHeight.outer g := by
  let a := g 0 0
  let b := g 0 2
  let c := g 2 0
  let z := g 2 2
  let S := WholeSquareMixedHeight.outer g
  let s := normalizedSpread g 0 2
  let d := content g 0 2
  let q := reducedStep g 0 2 2
  have pair : (0 : Fin 3) < 2 := by decide
  have dp : 0 < d := content_pos hg pair
  have an : 0 < a := hg.2.1 0 0
  have ab : a < b := hg.2.2.1 0 pair
  have ac : a < c := hg.2.2.2.1 0 pair
  have cz : c < z := hg.2.2.1 2 pair
  have cube : a^3+z^3=b^3+c^3 := by
    dsimp [a,b,c,z]
    linarith only [AxialSearch.rectangle hg 0 2 0 2]
  have Spos : 0 < S := mixed_difference_pos a b c z an ab ac cube
  have shape : S = spread g 0 2 := by dsimp [S,WholeSquareMixedHeight.outer,spread,step]; ring
  have norm : S=d*s := shape.trans (normalize g 0 2)
  have f : z-c=d*q := (Int.mul_ediv_cancel' (content_dvd_step g 0 2 2)).symm
  have w : 1089*s^15 ≤ q := win
  have adj : z-c ≤ b-a := (WholeSquareParallelNoSpan.parallel_strict hg pair pair).le
  have h : (1089*s^14)*S ≤ b-a := calc
    _ = d*(1089*s^15) := by rw [norm, pow_succ s 14]; ring
    _ ≤ d*q := mul_le_mul_of_nonneg_left w dp.le
    _ = z-c := f.symm
    _ ≤ _ := adj
  have area := WholeSquareMixedHeight.area_upper an ab ac cz cube
  change (b-a)*(c-a) < S*(b+c-a) at area
  have v := (mul_le_mul_of_nonneg_right h (sub_pos.mpr ac).le).trans_lt area
  have eq : b+c-a=z+S := by unfold S WholeSquareMixedHeight.outer; dsimp [a,b,c,z]; ring
  rw [eq] at v
  apply (mul_lt_mul_iff_left₀ Spos).mp
  change 1089*s^14*(c-a)*S < (z+S)*S
  nlinarith only [v]

theorem both_outer_gates_shallow {g : Grid ℤ} (hg : SortedRootGrid g)
    (hw : gate g 0 2) (vw : gate (transpose g) 0 2) : 2*g 2 2 ≤ 3*g 0 0 := by
  let x := g 0 0
  let Z := g 2 2
  let S := WholeSquareMixedHeight.outer g
  let H := g 0 2-x
  let V := g 2 0-x
  have hp : 0 < H := sub_pos.mpr (hg.2.2.1 0 (by decide : (0:Fin 3)<2))
  have vp : 0 < V := sub_pos.mpr (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2))
  have zp : 0 < Z := hg.2.1 2 2
  have sp : 0 < S := (show (0:ℤ)<24 by decide).trans_le (SpreadHeight.outer_mixed_at_least_24 hg)
  have ht : SortedRootGrid (transpose g) := AxialSearch.transpose_grid hg
  have hs : 1 ≤ normalizedSpread g 0 2 := normalized_pos hg (by decide)
  have vs : 1 ≤ normalizedSpread (transpose g) 0 2 := normalized_pos ht (by decide)
  have sH : 1 ≤ (normalizedSpread g 0 2)^14 := one_le_pow₀ hs
  have sV : 1 ≤ (normalizedSpread (transpose g) 0 2)^14 := one_le_pow₀ vs
  have vv : 1089*V < Z+S := by
    have q := mul_le_mul_of_nonneg_left sH (show 0≤1089*V by positivity)
    have h := outer_gate_cross_width hg hw
    change 1089*(normalizedSpread g 0 2)^14*V < Z+S at h
    nlinarith only [q,h]
  have hh : 1089*H < Z+S := by
    have q := mul_le_mul_of_nonneg_left sV (show 0≤1089*H by positivity)
    have h := outer_gate_cross_width ht vw
    have eq : WholeSquareMixedHeight.outer (transpose g) = S := by
      unfold S WholeSquareMixedHeight.outer transpose; ring
    rw [eq] at h
    change 1089*(normalizedSpread (transpose g) 0 2)^14*H < Z+S at h
    nlinarith only [q,h]
  have eq : H+V+x=Z+S := by dsimp [H,V,Z,S,x,WholeSquareMixedHeight.outer]; ring
  change 2*Z ≤ 3*x
  linarith only [vv,hh,eq,zp,sp]

theorem shallow_normalized_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : Primitive g) (shallow : 2*g 2 2 ≤ 3*g 0 0) :
    g 2 2 < 11680*(adjacentProduct g)^3 := by
  obtain ⟨h,hp,_,Sh,dvd⟩ := joint_content hg prim
  let P := adjacentProduct g
  let Z := g 2 2
  let S := WholeSquareMixedHeight.outer g
  have sp : 0 < S := (show (0:ℤ)<24 by decide).trans_le (SpreadHeight.outer_mixed_at_least_24 hg)
  have zp : 0 < Z := hg.2.1 2 2
  have floor := Int.le_of_dvd (minor_pos_int hg) dvd
  have h' : (Z*h)*h^3 < (11680*P^3)*h^3 := calc
    _ = Z*h^4 := by ring
    _ ≤ Z*minor g := mul_le_mul_of_nonneg_left floor zp.le
    _ < 1460*S^3 := WholeSquareShallowMixed.height_strong hg shallow
    _ ≤ 1460*(2*P*h)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le Sh 3) (by decide)
    _ = _ := by ring
  exact (le_mul_of_one_le_right zp.le hp).trans_lt
    ((mul_lt_mul_iff_left₀ (pow_pos hp 3)).mp h')

theorem two_gate_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (hw : gate g 0 2) (vw : gate (transpose g) 0 2) :
    g 2 2 < 11680*(adjacentProduct g)^3 :=
  shallow_normalized_height hg prim (both_outer_gates_shallow hg hw vw)

#print axioms outer_gate_cross_width
#print axioms both_outer_gates_shallow
#print axioms shallow_normalized_height
#print axioms two_gate_height

end OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads
