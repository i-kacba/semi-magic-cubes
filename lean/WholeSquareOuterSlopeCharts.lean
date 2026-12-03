import WholeSquareConnectedDenominators
import WholeSquareOuterSlopeDenominators

/-! Exact denominator clearing for all corner charts, including the original ninth cube. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeCharts

open ResearchClaims PrimitiveRoots WholeSquareConnectedDenominators
open WholeSquareOuterSlopeDenominators

abbrev Axis := Fin 3 ≃ Fin 3

def corners (r c : Fin 3) : Finset Cell :=
  Finset.univ.filter (fun a => a.1 ≠ r ∧ a.2 ≠ c)

def content (g : Grid ℤ) (r c : Fin 3) : ℕ :=
  (corners r c).gcd fun a => (g a.1 a.2).natAbs

theorem content_dvd (g : Grid ℤ) {r c i j : Fin 3} (ir : i≠r) (jc : j≠c) :
    (content g r c : ℤ)∣g i j := by
  apply Int.natCast_dvd.mpr
  exact Finset.gcd_dvd (s:=corners r c) (f:=fun a => (g a.1 a.2).natAbs)
    (show (i,j)∈corners r c by simp [corners,ir,jc])

private theorem integer_den {x m : ℤ} (mp : 0 < m) (h : m∣x) :
    ((x:ℚ)/m).den=1 := by
  obtain ⟨k,e⟩ := h
  have mn : (m:ℚ)≠0 := by exact_mod_cast mp.ne'
  rw [show (x:ℚ)/m=(k:ℚ) from (div_eq_iff mn).mpr (by exact_mod_cast (e.trans (mul_comm _ _)))]
  exact Rat.den_intCast _

private theorem scale_den {x m : ℤ} :
    ((x:ℚ)/m).den∣m.natAbs := by
  rw [← Rat.divInt_eq_div]
  exact Int.ofNat_dvd_left.mp (Rat.den_dvd _ _)

private def crossCells (e f : Axis) : Finset Cell :=
  {(e 0,f 0),(e 0,f 1),(e 0,f 2),(e 1,f 0),(e 2,f 0)}

private theorem crossCells_eq (e f : Axis) :
    crossCells e f = cross (e 0) (f 0) := by
  ext ⟨i,j⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  fin_cases i <;> fin_cases j <;> simp [crossCells,cross,e.injective.eq_iff,f.injective.eq_iff]

/-- Every pair of opposite side midpoints has the same denominator in the corner normalization. -/
private theorem opposite_den {g : Grid ℤ} (hg : SortedRootGrid g) {m : ℤ}
    (mp : 0 < m) {i k j l : Fin 3} (hi : m∣g i l) (hk : m∣g k l) :
    denAt g m (i,j)=denAt g m (k,j) := by
  obtain ⟨a,ea⟩ := hi
  obtain ⟨b,eb⟩ := hk
  have mn : (m:ℚ)≠0 := by exact_mod_cast mp.ne'
  apply translated_cube_den (k:=b^3-a^3)
  have r := AxialSearch.rectangle hg k i j l
  have rq : (g k j:ℚ)^3+(g i l:ℚ)^3=(g i j:ℚ)^3+(g k l:ℚ)^3 := by exact_mod_cast r
  have ea' : (g i l:ℚ)=(m:ℚ)*(a:ℚ) := by exact_mod_cast ea
  have eb' : (g k l:ℚ)=(m:ℚ)*(b:ℚ) := by exact_mod_cast eb
  change ((g k j:ℚ)/m)^3-((g i j:ℚ)/m)^3=((b^3-a^3:ℤ):ℚ)
  push_cast
  field_simp [mn]
  rw [ea',eb'] at rq
  linear_combination rq

def hSlope (g : Grid ℤ) (e f : Axis) (i : Fin 3) : ℚ :=
  slope (g (e i) (f 0)) (g (e i) (f 1)) (g (e i) (f 2))

def vSlope (g : Grid ℤ) (e f : Axis) (j : Fin 3) : ℚ :=
  slope (g (e 0) (f j)) (g (e 1) (f j)) (g (e 2) (f j))

/-- The two pairs of midpoint denominators, the omitted denominator and
the primitive scale, with no hypothesis about the signed ordering of the slopes. -/
theorem chart_denominators {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    (e f : Axis) :
    let m := content g (e 1) (f 1)
    let d := denAt g m (e 0,f 1)
    let t := denAt g m (e 1,f 0)
    d = denAt g m (e 2,f 1) ∧ t = denAt g m (e 1,f 2) ∧
    m = Nat.lcm d t ∧ denAt g m (e 1,f 1)∣Nat.lcm d t ∧
    d∣Nat.gcd (hSlope g e f 0).den (hSlope g e f 2).den ∧
    t∣Nat.gcd (vSlope g e f 0).den (vSlope g e f 2).den := by
  intro m d t
  have e01 : e 0≠e 1 := e.injective.ne (by decide)
  have e21 : e 2≠e 1 := e.injective.ne (by decide)
  have f01 : f 0≠f 1 := f.injective.ne (by decide)
  have f21 : f 2≠f 1 := f.injective.ne (by decide)
  have c00 : (m:ℤ)∣g (e 0) (f 0) := content_dvd _ e01 f01
  have c02 : (m:ℤ)∣g (e 0) (f 2) := content_dvd _ e01 f21
  have c20 : (m:ℤ)∣g (e 2) (f 0) := content_dvd _ e21 f01
  have c22 : (m:ℤ)∣g (e 2) (f 2) := content_dvd _ e21 f21
  have mp : 0 < m := Nat.pos_of_dvd_of_pos (Int.natCast_dvd.mp c00)
    (Int.natAbs_pos.mpr (hg.2.1 _ _).ne')
  have mi : (0:ℤ) < (m:ℤ) := by exact_mod_cast mp
  have eH : d=denAt g m (e 2,f 1) := opposite_den hg mi c00 c20
  have eV : t=denAt g m (e 1,f 2) := opposite_den (AxialSearch.transpose_grid hg) mi c00 c02
  have S : (((crossCells e f).lcm (denAt g m):ℕ):ℤ) = m :=
    connected_lcm_at hg hp mi (E:=crossCells e f)
    (by rw [crossCells_eq]; exact cross_connects _ _)
  have l : (crossCells e f).lcm (denAt g m)=Nat.lcm d t := by
    have d00 : denAt g m (e 0,f 0)=1 := integer_den mi c00
    have d02 : denAt g m (e 0,f 2)=1 := integer_den mi c02
    have d20 : denAt g m (e 2,f 0)=1 := integer_den mi c20
    simp [crossCells, Finset.lcm_insert, d00,d02,d20,d,t]
    rfl
  have mm : m=Nat.lcm d t := by
    rw [l] at S
    exact_mod_cast S.symm
  have lift {x z y : ℤ} (ne : z≠x) (hx : (m:ℤ)∣x) (hz : (m:ℤ)∣z) :
      ((y:ℚ)/m).den∣(slope x y z).den := by
    obtain ⟨A,ea⟩ := hx
    obtain ⟨B,eb⟩ := hz
    have mn : (m:ℚ)≠0 := by exact_mod_cast mi.ne'
    have ar : (x:ℚ)/m=(A:ℚ) := (div_eq_iff mn).mpr (by exact_mod_cast ea.trans (mul_comm _ _))
    have br : (z:ℚ)/m=(B:ℚ) := (div_eq_iff mn).mpr (by exact_mod_cast eb.trans (mul_comm _ _))
    have ab : B≠A := fun h => ne (by rw [eb,ea,h])
    have same : slope ((x:ℚ)/m) ((y:ℚ)/m) ((z:ℚ)/m)=slope x y z := by
      unfold WholeSquareOuterSlopeDenominators.slope
      rw [←sub_div,←sub_div,div_div_div_cancel_right₀ mn]
    rw [ar,br] at same
    simpa only [same] using (integer_endpoints ab ((y:ℚ)/m)).1
  have hne (i : Fin 3) : g (e i) (f 2)≠g (e i) (f 0) :=
    fun h => (f.injective.ne (by decide : (2:Fin 3)≠0)) (hg.1 h).2
  have vne (j : Fin 3) : g (e 2) (f j)≠g (e 0) (f j) :=
    fun h => (e.injective.ne (by decide : (2:Fin 3)≠0)) (hg.1 h).1
  refine ⟨eH,eV,mm,?_,?_,?_⟩
  · rw [←mm]
    simpa [denAt] using (scale_den (x:=g (e 1) (f 1)) (m:=(m:ℤ)))
  · apply Nat.dvd_gcd
    · exact lift (hne 0) c00 c02
    · rw [eH]
      exact lift (hne 2) c20 c22
  · apply Nat.dvd_gcd
    · exact lift (vne 0) c00 c20
    · rw [eV]
      exact lift (vne 2) c02 c22

private instance (s : Finset Cell) : Decidable (Connects s) := by
  unfold Connects
  infer_instance

private theorem opposite_charts_connect : ∀ r k c l : Fin 3,
    r≠k → c≠l → Connects (corners r c ∪ corners k l) := by
  decide +kernel

/-- Different omitted lines on both axes give coprime clearing scales. -/
theorem chart_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {r k c l : Fin 3} (rk : r≠k) (cl : c≠l) :
    (content g r c).Coprime (content g k l) := by
  change Nat.gcd _ _ = 1
  by_contra n
  obtain ⟨p,h,pd⟩ := Nat.exists_prime_and_dvd n
  have e := Nat.dvd_gcd_iff.mp pd
  apply connected_primitive hg hp (opposite_charts_connect r k c l rk cl) h
  intro a ha
  rcases Finset.mem_union.mp ha with ha|ha
  · have g1 := (Finset.mem_filter.mp ha).2
    exact (Int.natCast_dvd_natCast.mpr e.1).trans (content_dvd _ g1.1 g1.2)
  · have g1 := (Finset.mem_filter.mp ha).2
    exact (Int.natCast_dvd_natCast.mpr e.2).trans (content_dvd _ g1.1 g1.2)

theorem chart_pair_product {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {r k c l i j : Fin 3} (rk : r≠k) (cl : c≠l) (ir : i≠r) (ik : i≠k) (jc : j≠c) (jl : j≠l) :
    (content g r c*content g k l:ℕ)∣(g i j).natAbs := by
  have cp := chart_coprime hg hp rk cl
  exact cp.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp (content_dvd _ ir jc)) (Int.natCast_dvd.mp (content_dvd _ ik jl))

/-- Both charts keep the original centre as a corner. Their full clearing scales
have product dividing that actual ninth root. -/
theorem ninth_product {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    (content g 0 0*content g 2 2:ℕ)∣(g 1 1).natAbs :=
  chart_pair_product hg hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem ninth_scale_saving {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    min ((content g 0 0)^2) ((content g 2 2)^2) ≤ (g 1 1).natAbs := by
  have prod := Nat.le_of_dvd (Int.natAbs_pos.mpr (hg.2.1 1 1).ne') (ninth_product hg hp)
  rcases le_total (content g 0 0) (content g 2 2) with e|e
  · have h : (content g 0 0)^2 ≤ content g 0 0*content g 2 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_left (content g 0 0) e
    exact (min_le_left _ _).trans (h.trans prod)
  · have h : (content g 2 2)^2 ≤ content g 0 0*content g 2 2 := by
      simpa only [pow_two,mul_comm] using Nat.mul_le_mul_left (content g 2 2) e
    exact (min_le_right _ _).trans (h.trans prod)

def lineDiameter (p q : ℤ) : ℕ := max p.natAbs (max q.natAbs (p-q).natAbs)

/-- The two generators of the reorderings preserve the full primitive coefficient height. -/
theorem diameter_reordering (p q : ℤ) :
    lineDiameter q p = lineDiameter p q ∧
      lineDiameter (q-p) q = lineDiameter p q := by
  have e : q-p = -(p-q) := by ring
  have f : q-p-q = -p := by ring
  constructor
  · unfold lineDiameter
    rw [e,Int.natAbs_neg]
    ac_rfl
  · unfold lineDiameter
    rw [f,e,Int.natAbs_neg,Int.natAbs_neg]
    ac_rfl

theorem primitive_reordering {p q : ℤ} (h : IsCoprime p q) :
    IsCoprime q p ∧ IsCoprime (q-p) q := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨⟨b,a,by linear_combination e⟩,⟨-a,a+b,?_⟩⟩
  linear_combination e

/-- A prime surviving on just one side of the normalized cross
cannot cancel in the omitted root. -/
theorem omitted_unit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    {i k j l : Fin 3} (corner : (p:ℤ)∣g k l) (side : (p:ℤ)∣g i l)
    (unit : ¬(p:ℤ)∣g k j) : ¬(p:ℤ)∣g i j := by
  intro cj
  apply unit
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have e : g k j^3=g i j^3+g k l^3-g i l^3 := by
    linear_combination AxialSearch.rectangle hg k i j l
  rw [e]
  exact dvd_sub (dvd_add (dvd_pow cj (by decide)) (dvd_pow corner (by decide)))
    (dvd_pow side (by decide))

/-- Using both ninth-containing charts removes their clearing scales
from the product of any squared-height estimates. -/
theorem remove_scales {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {B D : ℕ} (h0 : (g 2 2).natAbs^2≤(content g 0 0)^2*B)
    (h2 : (g 2 2).natAbs^2≤(content g 2 2)^2*D) :
    (g 2 2).natAbs^2≤B*D := by
  let Z := (g 2 2).natAbs
  have zp : 0<Z := Int.natAbs_pos.mpr (hg.2.1 2 2).ne'
  have p := Nat.le_of_dvd (Int.natAbs_pos.mpr (hg.2.1 1 1).ne') (ninth_product hg hp)
  have le : (g 1 1).natAbs≤Z := by
    have a : g 1 1≤g 2 2 :=
      ((hg.2.2.1 1).monotone (by decide : (1:Fin 3)≤2)).trans
      ((hg.2.2.2.1 2).monotone (by decide : (1:Fin 3)≤2))
    have e : ((g 1 1).natAbs:ℤ)≤((g 2 2).natAbs:ℤ) := by
      rw [Int.natAbs_of_nonneg (hg.2.1 1 1).le,Int.natAbs_of_nonneg (hg.2.1 2 2).le]
      exact a
    exact_mod_cast e
  apply Nat.le_of_mul_le_mul_left _ (pow_pos zp 2)
  calc
    Z^2*Z^2 ≤ ((content g 0 0)^2*B)*((content g 2 2)^2*D) := Nat.mul_le_mul h0 h2
    _ = (content g 0 0*content g 2 2)^2*(B*D) := by ring
    _ ≤ Z^2*(B*D) := by gcongr; exact p.trans le

#print axioms chart_denominators
#print axioms chart_coprime
#print axioms chart_pair_product
#print axioms ninth_product
#print axioms ninth_scale_saving
#print axioms diameter_reordering
#print axioms primitive_reordering
#print axioms omitted_unit
#print axioms remove_scales

end OMA.SemiMagicCubes.WholeSquareOuterSlopeCharts
