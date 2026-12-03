import AxialGapSearch
import CubeRectangle

/-! Bounds from two perpendicular steps at the far ends of an additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareFarArmSteps

open ResearchClaims

private theorem cube_strict : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

theorem gap_identity (x y : ℤ) :
    4*(y^3-x^3) = (y-x)*(3*(y+x)^2+(y-x)^2) := by ring

theorem gap_bounds {x y : ℤ} (hx : 0 < x) (hxy : x < y) :
    (y-x)*y^2 < y^3-x^3 ∧ y^3-x^3 ≤ 3*(y-x)*y^2 := by
  have hy : 0 < y := hx.trans hxy
  have diff := sub_pos.mpr hxy
  have lo : y^2 < y^2 + x*y + x^2 := by nlinarith only [mul_pos hx hy, sq_nonneg x]
  have hi : y^2 + x*y + x^2 ≤ 3*y^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hxy.le hy.le
    have h₂ := pow_le_pow_left₀ hx.le hxy.le 2
    nlinarith only [h₁,h₂]
  constructor
  · calc
      _ < (y-x)*(y^2+x*y+x^2) := mul_lt_mul_of_pos_left lo diff
      _ = _ := by ring
  · calc
      _ = (y-x)*(y^2+x*y+x^2) := by ring
      _ ≤ (y-x)*(3*y^2) := mul_le_mul_of_nonneg_left hi diff.le
      _ = _ := by ring

/-- Two steps ending at the same corner of a positive cube rectangle control
that corner. No assumption on the other two root increments is needed. -/
theorem touching {x y z d : ℤ} (hx : 0 < x) (hxy : x < y) (hxz : x < z)
    (hyd : y < d) (hzd : z < d) (hc : x^3+d^3=y^3+z^3) :
    d ≤ 5*(d-y)*(d-z) := by
  let a := d-y
  let b := d-z
  let m := a*b
  let r := d-a-b
  have a1 : 1 ≤ a := by dsimp [a]; omega
  have b1 : 1 ≤ b := by dsimp [b]; omega
  have am : a ≤ m := by
    simpa [m] using mul_le_mul_of_nonneg_left b1 (show 0 ≤ a by omega)
  have bm : b ≤ m := by
    simpa [m] using mul_le_mul_of_nonneg_right a1 (show 0 ≤ b by omega)
  have m1 : 1 ≤ m := a1.trans am
  have id : r^3-x^3=3*m*(2*r+a+b) := by
    dsimp [r,m,a,b]
    linear_combination -hc
  have hr : r-1 ≥ x := by
    have hm := mixed_difference_pos x y z d hx hxy hxz hc
    dsimp [r,a,b]
    omega
  have low : 3*r^2-3*r+1 ≤ 3*m*(2*r+a+b) := by
    have h := cube_strict.monotone hr
    nlinarith only [h,id]
  have high : 3*m*(2*r+a+b) ≤ 6*m*r+6*m^2 := by
    have h : a+b ≤ 2*m := by omega
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 3*m by omega)]
  suffices d ≤ 5*m by simpa [m,a,b,mul_assoc] using this
  by_contra! h
  have e : 0 ≤ r-(3*m+1) := by dsimp [r] at *; omega
  have em : 0 ≤ m*(r-(3*m+1)) := mul_nonneg (by omega) e
  nlinarith only [low,high,e,em,sq_nonneg (r-(3*m+1)),sq_nonneg m,m1]

def corner (g : Grid ℤ) (k l : Fin 3) : ℤ := g k l
def height (g : Grid ℤ) : ℤ := g 2 2
def farH (g : Grid ℤ) (l : Fin 3) : ℤ := g 2 l
def farV (g : Grid ℤ) (k : Fin 3) : ℤ := g k 2
def stepH (g : Grid ℤ) (j l : Fin 3) : ℤ := farH g l-farH g j
def stepV (g : Grid ℤ) (i k : Fin 3) : ℤ := farV g k-farV g i
def gapH (g : Grid ℤ) (j l : Fin 3) : ℤ := (farH g l)^3-(farH g j)^3
def gapV (g : Grid ℤ) (i k : Fin 3) : ℤ := (farV g k)^3-(farV g i)^3

theorem ninth_cube {g : Grid ℤ} (hg : SortedRootGrid g) (k l : Fin 3) :
    (farH g l)^3+(farV g k)^3=(height g)^3+(corner g k l)^3 := by
  exact (AxialSearch.rectangle hg k 2 l 2).symm.trans (add_comm _ _)

private theorem far_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (k l : Fin 3) :
    0 < corner g k l ∧ corner g k l ≤ farH g l ∧ corner g k l ≤ farV g k ∧
      farH g l ≤ height g ∧ farV g k ≤ height g := by
  exact ⟨hg.2.1 k l, (hg.2.2.2.1 l).monotone (by omega), (hg.2.2.1 k).monotone (by omega),
    (hg.2.2.1 2).monotone (by omega), (hg.2.2.2.1 2).monotone (by omega)⟩

theorem far_arm_product {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    (corner g k l)^5 ≤ 45*stepH g j l*stepV g i k*(farH g l)^2*(farV g k)^2 := by
  let d := corner g k l
  let a := d-g k j
  let b := d-g i l
  have dp : 0 < d := hg.2.1 k l
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 k jl)
  have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 l ik)
  have h := gap_bounds (hg.2.1 2 j) (hg.2.2.1 2 jl)
  have v := gap_bounds (hg.2.1 i 2) (hg.2.2.2.1 2 ik)
  have h' := (gap_bounds (hg.2.1 k j) (hg.2.2.1 k jl)).1
  have v' := (gap_bounds (hg.2.1 i l) (hg.2.2.2.1 l ik)).1
  have ch : a*d^2 ≤ 3*stepH g j l*(farH g l)^2 := by
    dsimp [a,d,corner,stepH,farH]
    linarith only [h',h.2,AxialSearch.rectangle hg k 2 j l]
  have cv : b*d^2 ≤ 3*stepV g i k*(farV g k)^2 := by
    dsimp [b,d,corner,stepV,farV]
    linarith only [v',v.2,AxialSearch.rectangle hg i k l 2]
  have touch : d ≤ 5*a*b := by
    exact touching (hg.2.1 i j) (hg.2.2.2.1 j ik) (hg.2.2.1 i jl)
      (hg.2.2.1 k jl) (hg.2.2.2.1 l ik) (AxialSearch.rectangle hg i k j l)
  have p := mul_le_mul ch cv (by positivity : 0 ≤ b*d^2) ((by positivity : 0 ≤ a*d^2).trans ch)
  change d^5 ≤ _
  calc
    d^5 = d*d^4 := by ring
    _ ≤ (5*a*b)*d^4 := mul_le_mul_of_nonneg_right touch (by positivity)
    _ = 5*((a*d^2)*(b*d^2)) := by ring
    _ ≤ 5*((3*stepH g j l*(farH g l)^2)*(3*stepV g i k*(farV g k)^2)) :=
      mul_le_mul_of_nonneg_left p (by decide)
    _ = _ := by ring

theorem lower_corner {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    gapH g j l + gapV g i k < (corner g k l)^3 ∧
      (height g)^2 < gapH g j l + gapV g i k := by
  have loH := AxialSearch.square_lt_cube_gap (hg.2.1 2 j) (hg.2.2.1 2 jl)
  have loV := AxialSearch.square_lt_cube_gap (hg.2.1 i 2) (hg.2.2.2.1 2 ik)
  obtain ⟨dp,du,dv,uz,vz⟩ := far_bounds hg k l
  have up : 0 < farH g l := dp.trans_le du
  have vp : 0 < farV g k := dp.trans_le dv
  have zp : 0 < height g := dp.trans_le (du.trans uz)
  have square : (height g)^2 < (farH g l)^2+(farV g k)^2 := by
    apply lt_of_mul_lt_mul_left _ zp.le
    calc
      (height g)*(height g)^2 = (height g)^3 := by ring
      _ < (farH g l)^3+(farV g k)^3 := by
        rw [ninth_cube hg k l]
        linarith only [pow_pos dp 3]
      _ ≤ (height g)*((farH g l)^2+(farV g k)^2) := by
        nlinarith only [mul_le_mul_of_nonneg_right uz (sq_nonneg (farH g l)),
          mul_le_mul_of_nonneg_right vz (sq_nonneg (farV g k))]
  constructor
  · dsimp [gapH,gapV,corner,farH,farV]
    linarith only [AxialSearch.rectangle hg i k j l, AxialSearch.rectangle hg k 2 j l,
      AxialSearch.rectangle hg i k l 2,pow_pos (hg.2.1 i j) 3]
  · dsimp [gapH,gapV,farH,farV] at *
    linarith only [loH,loV,square]

theorem both_incident {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : Fin 3} (ik : i < 2) (jl : j < 2) :
    height g ≤ 5*stepH g j 2*stepV g i 2 := by
  exact touching (hg.2.1 i j) (hg.2.2.2.1 j ik) (hg.2.2.1 i jl)
    (hg.2.2.1 2 jl) (hg.2.2.2.1 2 ik) (AxialSearch.rectangle hg i 2 j 2)

theorem one_incident {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) (meet : k = 2 ∨ l = 2) :
    (corner g k l)^3 ≤ 45*stepH g j l*stepV g i k*(height g)^2 := by
  have prod := far_arm_product hg ik jl
  have pos : 0 < (corner g k l)^2 := pow_pos (hg.2.1 k l) _
  apply le_of_mul_le_mul_right ?_ pos
  rcases meet with rfl | rfl
  · calc
      _ = (corner g 2 l)^5 := by ring
      _ ≤ _ := prod
      _ = _ := by unfold farV farH height corner; ring
  · calc
      _ = (corner g k 2)^5 := by ring
      _ ≤ _ := prod
      _ = _ := by unfold farV farH height corner; ring

/-- Two quadratic gap bounds give an effective cutoff in each fixed region
where the selected rectangle reaches a positive fraction of the largest root. -/
theorem quadratic_gaps_height {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) {M L : ℤ} (hl : 0 < L)
    (hH : gapH g j l ≤ M*(height g)^2) (hV : gapV g i k ≤ M*(height g)^2)
    (region : height g ≤ L*corner g k l) :
    height g ≤ 45*M^2*L^5 := by
  have zp : 0 < height g := hg.2.1 2 2
  have h : stepH g j l*(farH g l)^2 < gapH g j l :=
    (gap_bounds (hg.2.1 2 j) (hg.2.2.1 2 jl)).1
  have v : stepV g i k*(farV g k)^2 < gapV g i k :=
    (gap_bounds (hg.2.1 i 2) (hg.2.2.2.1 2 ik)).1
  have ap : 0 < stepH g j l := sub_pos.mpr (hg.2.2.1 2 jl)
  have bp : 0 < stepV g i k := sub_pos.mpr (hg.2.2.2.1 2 ik)
  have both := mul_le_mul (h.le.trans hH) (v.le.trans hV)
    (mul_nonneg bp.le (sq_nonneg _)) ((mul_nonneg ap.le (sq_nonneg _)).trans (h.le.trans hH))
  have power : (corner g k l)^5 ≤ 45*M^2*(height g)^4 := calc
    _ ≤ 45*(stepH g j l*(farH g l)^2)*(stepV g i k*(farV g k)^2) := by
      convert far_arm_product hg ik jl using 1 <;> ring
    _ = 45*((stepH g j l*(farH g l)^2)*(stepV g i k*(farV g k)^2)) := by ring
    _ ≤ 45*(M*(height g)^2*(M*(height g)^2)) :=
      mul_le_mul_of_nonneg_left both (by decide)
    _ = _ := by ring
  have reg := pow_le_pow_left₀ zp.le region 5
  have scaled := mul_le_mul_of_nonneg_left power (by positivity : 0 ≤ L^5)
  apply le_of_mul_le_mul_right ?_ (pow_pos zp 4)
  calc
    height g*(height g)^4 = (height g)^5 := by ring
    _ ≤ (L*corner g k l)^5 := reg
    _ ≤ 45*M^2*(height g)^4*L^5 := by simpa only [mul_comm (L^5),mul_pow] using scaled
    _ = (45*M^2*L^5)*(height g)^4 := by ring


/-- With one incident arm, an additional middle-row increment and the last
vertical increment can be chosen from explicit finite intervals. -/
theorem one_incident_middle {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j l : Fin 3} (ik : i < 2) (jl : j < l) :
    let a := stepH g j l
    let C := 45*a*stepV g i 2
    let c := g 1 l-g 1 j
    let b := g 2 2-g 1 2
    height g ≤ 2*C ∨ (a < c ∧ c ≤ 12*a*C ∧ 0 < b ∧ b ≤ C) := by
  dsimp only
  let a := stepH g j l
  let C := 45*a*stepV g i 2
  let Z := height g
  let d := g 2 l
  let x := g 1 l
  let c := g 1 l-g 1 j
  let b := g 2 2-g 1 2
  change Z ≤ 2*C ∨ (a < c ∧ c ≤ 12*a*C ∧ 0 < b ∧ b ≤ C)
  by_cases large : Z ≤ 2*C
  · exact Or.inl large
  right
  have cap : d^3 ≤ C*Z^2 := one_incident hg ik jl (Or.inl rfl)
  have Zp : 0 < Z := hg.2.1 2 2
  have dp : 0 < d := hg.2.1 2 l
  have xp : 0 < x := hg.2.1 1 l
  have xd : x < d := hg.2.2.2.1 l (by decide)
  have top := gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3) < 2 by decide))
  have span : Z-g 0 2 < C := by
    apply lt_of_mul_lt_mul_right ?_ (sq_nonneg Z)
    change (g 2 2-g 0 2)*(g 2 2)^2 < C*Z^2
    linarith only [top.1,AxialSearch.rectangle hg 0 2 l 2,cap,
      pow_pos (hg.2.1 0 l) 3]
  change g 2 2-g 0 2 < C at span
  have middle := hg.2.2.2.1 2 (show (0:Fin 3) < 1 by decide)
  change g 0 2 < g 1 2 at middle
  have hmid : Z < 2*g 1 2 := by
    change ¬ g 2 2 ≤ 2*C at large
    change g 2 2 < 2*g 1 2
    omega
  have four : Z^2 < 4*x^3 := by
    have pr := AxialSearch.square_lt_cube_gap (hg.2.1 0 2) middle
    have sq := pow_lt_pow_left₀ hmid Zp.le (show 2 ≠ 0 by decide)
    linarith only [sq,show (2*g 1 2)^2=4*(g 1 2)^2 by ring,pr,
      AxialSearch.rectangle hg 0 1 l 2,pow_pos (hg.2.1 0 l) 3]
  have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 2 (show (1:Fin 3) < 2 by decide))
  have bc : b ≤ C := by dsimp [b]; omega
  have Cp : 0 < C := bp.trans_le bc
  have dsq : d^2 ≤ 4*C*x^2 := by
    by_contra! h
    have lo := mul_lt_mul_of_pos_right h dp
    have hi := mul_lt_mul_of_pos_left four Cp
    have la := mul_le_mul_of_nonneg_left xd.le (show 0 ≤ 4*C*x^2 by positivity)
    nlinarith only [cap,lo,hi,la]
  have small := (gap_bounds (hg.2.1 1 j) (hg.2.2.1 1 jl)).1
  have big := (gap_bounds (hg.2.1 2 j) (hg.2.2.1 2 jl)).2
  change c*x^2 < x^3-g 1 j^3 at small
  change d^3-g 2 j^3 ≤ 3*a*d^2 at big
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 jl)
  have ca : a < c := by
    have strict := mixed_difference_pos (g 1 j) (g 1 l) (g 2 j) (g 2 l)
      (hg.2.1 1 j) (hg.2.2.1 1 jl) (hg.2.2.2.1 j (by decide))
      ((AxialSearch.rectangle hg 1 2 j l).trans (add_comm _ _))
    dsimp [a,c,stepH,farH]
    omega
  refine ⟨ca, ?_, bp, bc⟩
  apply le_of_mul_le_mul_right ?_ (pow_pos xp 2)
  have both := mul_le_mul_of_nonneg_left dsq (show 0 ≤ 3*a by omega)
  nlinarith only [both,small,big,AxialSearch.rectangle hg 1 2 j l]


/-- The selected arms leave only one completely disjoint position in a
3 by 3 grid. The two unused adjacent gaps sum to the missing cube span. -/
theorem disjoint_position {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) (hk : k ≠ 2) (hl : l ≠ 2) :
    i = 0 ∧ k = 1 ∧ j = 0 ∧ l = 1 ∧
      gapH g 1 2 + gapV g 1 2 = (height g)^3-(corner g k l)^3 := by
  have shape : i = 0 ∧ k = 1 ∧ j = 0 ∧ l = 1 := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := shape
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have h := ninth_cube hg 1 1
  dsimp [gapH,gapV,farH,farV,height,corner] at h ⊢
  linarith only [h]

theorem corner_or_large_gap {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) {M L : ℤ} (hl : 0 < L)
    (large : 45*M^2*L^5 < height g) :
    M*(height g)^2 < gapH g j l ∨ M*(height g)^2 < gapV g i k ∨
      L*corner g k l < height g := by
  by_contra! h
  exact large.not_ge (quadratic_gaps_height hg ik jl hl h.1 h.2.1 h.2.2)

#print axioms gap_identity
#print axioms gap_bounds
#print axioms touching
#print axioms ninth_cube
#print axioms far_arm_product
#print axioms lower_corner
#print axioms both_incident
#print axioms one_incident
#print axioms quadratic_gaps_height
#print axioms one_incident_middle
#print axioms disjoint_position
#print axioms corner_or_large_gap
end OMA.SemiMagicCubes.WholeSquareFarArmSteps
