import WholeSquareResidualMatching

/-! The private side overlap of each physical chart is the four-cell
content of the corresponding doubly normalized residual array. -/
namespace OMA.SemiMagicCubes.WholeSquareResidualCornerCharts

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquareResidualMatching
open WholeSquareNineCornerCharts (left right scale rowBand colBand overlap centerFactor)
open WholeSquareAdaptiveLineRadical (rowLine)

private theorem row_value {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j = (rowScale g i:ℤ)*(rowRoot g i j:ℤ) := (rowLine hg i).eq j

private theorem row_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    0<rowScale g i := by
  exact_mod_cast (show (0:ℤ)<(rowScale g i:ℤ) from (rowLine hg i).pos)

private theorem col_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) :
    0<colScale g j := row_pos (AxialSearch.transpose_grid hg) j

private theorem row_dvd (g : Grid ℤ) (i : I) (d : ℕ) :
    d∣rowScale g i ↔ ∀ j, d∣(g i j).natAbs := by
  change d∣Nat.gcd (g i 0).natAbs (Nat.gcd (g i 1).natAbs (g i 2).natAbs) ↔ _
  rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨a,b,c⟩ j
    fin_cases j <;> assumption
  · exact fun h => ⟨h 0,h 1,h 2⟩

private theorem complementary (i r : I) : r ≠ i ↔ r=left i ∨ r=right i := by
  fin_cases i <;> fin_cases r <;> decide

private theorem band_eq (g : Grid ℤ) (i : I) :
    rowBand g i = (rowScale g (left i)).gcd (rowScale g (right i)) := by
  have h := (WholeSquareNineCornerCharts.rowBand_iff g i _).mp dvd_rfl
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((row_dvd g _ _).mpr (fun j =>
      Int.ofNat_dvd_left.mp (h _ _ ((complementary i _).mpr (Or.inl rfl)))))
      ((row_dvd g _ _).mpr (fun j =>
        Int.ofNat_dvd_left.mp (h _ _ ((complementary i _).mpr (Or.inr rfl)))))
  · apply (WholeSquareNineCornerCharts.rowBand_iff g i _).mpr
    intro r j nr
    rcases (complementary i r).mp nr with hr|hr
    · subst r
      exact Int.ofNat_dvd_left.mpr ((row_dvd g _ _).mp (Nat.gcd_dvd_left ..) j)
    · subst r
      exact Int.ofNat_dvd_left.mpr ((row_dvd g _ _).mp (Nat.gcd_dvd_right ..) j)

private theorem col_band_eq (g : Grid ℤ) (i : I) :
    colBand g i = (colScale g (left i)).gcd (colScale g (right i)) :=
  band_eq (fun r c => g c r) i

private theorem gcd_depth {x y : ℕ} (xp : 0<x) (yp : 0<y) (p : ℕ) :
    (Nat.gcd x y).factorization p = min (x.factorization p) (y.factorization p) := by
  rw [Nat.factorization_gcd xp.ne' yp.ne',Finsupp.inf_apply]

private def cornerMin (a : Grid ℕ) (i j : I) : ℕ :=
  min (a (left i) (left j)) (min (a (left i) (right j))
    (min (a (right i) (left j)) (a (right i) (right j))))

private theorem chart_depth {a : Grid ℕ} (pos : ∀ i j, 0<a i j) (i j : I) (p : ℕ) :
    (chart a i j).factorization p = cornerMin (fun r c => (a r c).factorization p) i j := by
  unfold chart WholeSquareNineCornerCharts.scale cornerMin
  simp only [Int.natAbs_natCast]
  rw [gcd_depth (pos ..) (Nat.gcd_pos_of_pos_left _ (pos ..)),
    gcd_depth (pos ..) (Nat.gcd_pos_of_pos_left _ (pos ..)),gcd_depth (pos ..) (pos ..)]

private theorem raw_chart_depth {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) (p : ℕ) :
    (scale g i j).factorization p = cornerMin (fun r c => (g r c).natAbs.factorization p) i j := by
  have e : scale g i j = chart (fun r c => (g r c).natAbs) i j := by
    simp only [chart,scale,Int.natAbs_natCast]
  rw [e]
  exact chart_depth (fun r c => Int.natAbs_pos.mpr (hg.2.1 r c).ne') i j p

/-- At a prime the lower-content row is uniformly at its own depth
when another row has strictly higher content depth. -/
theorem smaller_row_units {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    {r s : I} (lt : (rowScale g r).factorization p < (rowScale g s).factorization p)
    (j : I) : ¬ p∣residual g r j := by
  intro d
  have dj : p∣rowRoot g r j := d.trans (Nat.gcd_dvd_left ..)
  obtain ⟨k,ku⟩ := unit_in_row hg hp r
  let e : ℤ := (rowRoot g r j:ℤ)^3-(rowRoot g r k:ℤ)^3
  have eu : ¬(p:ℤ)∣e := by
    intro h
    have d : (p:ℤ)∣(rowRoot g r j:ℤ)^3 := dvd_pow (by exact_mod_cast dj) (by decide)
    have t : (p:ℤ)∣(rowRoot g r k:ℤ)^3 := by
      rw [show (rowRoot g r k:ℤ)^3=(rowRoot g r j:ℤ)^3-e by dsimp [e]; ring]
      exact dvd_sub d h
    exact ku (by exact_mod_cast (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow t)
  have ep : e.natAbs≠0 := by
    intro h
    exact eu (Int.natAbs_eq_zero.mp h ▸ dvd_zero _)
  have eq : (rowScale g r:ℤ)^3*e =
      (rowScale g s:ℤ)^3*((rowRoot g s j:ℤ)^3-(rowRoot g s k:ℤ)^3) := by
    have h := AxialSearch.rectangle hg r s j k
    rw [row_value hg r j,row_value hg r k,row_value hg s j,row_value hg s k] at h
    dsimp [e]
    linear_combination h
  have div : (rowScale g s)^3 ∣ (rowScale g r)^3*e.natAbs := by
    have h : (rowScale g s:ℤ)^3 ∣ (rowScale g r:ℤ)^3*e := eq.symm ▸ dvd_mul_right _ _
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  have sp := (row_pos hg s).ne'
  have rp := (row_pos hg r).ne'
  have v := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ sp)
      (mul_ne_zero (pow_ne_zero _ rp) ep)).mpr div) p
  have nep : ¬p∣e.natAbs := fun h => eu (Int.ofNat_dvd_left.mpr h)
  simp only [Nat.factorization_mul (pow_ne_zero _ rp) ep,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd nep,add_zero] at v
  omega

private theorem raw_depth_row_axis {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p : ℕ} (hp : p.Prime) (zero : ∀ c, (colScale g c).factorization p=0) (i j : I) :
    (scale g i j).factorization p =
      (rowBand g i).factorization p+(colBand g j).factorization p+
        (chart (residual g) i j).factorization p := by
  let R (r : I) := (rowScale g r).factorization p
  let E (r c : I) := (residual g r c).factorization p
  have cells (r c : I) : (g r c).natAbs.factorization p = R r+E r c := by
    rw [cell_factors hg prim]
    change (rowScale g r*colScale g c*residual g r c).factorization p = R r+E r c
    rw [Nat.factorization_mul
      (mul_ne_zero (row_pos hg r).ne' (col_pos hg c).ne') (residual_pos hg prim r c).ne',
      Nat.factorization_mul (row_pos hg r).ne' (col_pos hg c).ne',Finsupp.add_apply,
      Finsupp.add_apply,zero c,add_zero]
  rw [raw_chart_depth hg,chart_depth (residual_pos hg prim),band_eq,col_band_eq,
    gcd_depth (row_pos hg _) (row_pos hg _),gcd_depth (col_pos hg _) (col_pos hg _),
    zero (left j),zero (right j)]
  simp only [cornerMin,cells]
  change min (R (left i)+E (left i) (left j)) (min (R (left i)+E (left i) (right j))
      (min (R (right i)+E (right i) (left j)) (R (right i)+E (right i) (right j)))) =
    min (R (left i)) (R (right i))+0+cornerMin E i j
  unfold cornerMin
  rcases lt_trichotomy (R (left i)) (R (right i)) with l|e|h
  · have u (c : I) : E (left i) c=0 :=
      Nat.factorization_eq_zero_of_not_dvd (smaller_row_units hg hp l c)
    rw [u (left j),u (right j)]
    omega
  · omega
  · have u (c : I) : E (right i) c=0 :=
      Nat.factorization_eq_zero_of_not_dvd (smaller_row_units hg hp h c)
    rw [u (left j),u (right j)]
    omega

private theorem scale_flip (g : Grid ℤ) (i j : I) :
    scale (fun r c => g c r) j i=scale g i j := by
  simp only [scale,Nat.gcd_left_comm]

private theorem residual_flip (g : Grid ℤ) (i j : I) :
    residual (fun r c => g c r) j i=residual g i j := Nat.gcd_comm ..

private theorem chart_flip (g : Grid ℤ) (i j : I) :
    chart (residual (fun r c => g c r)) j i = chart (residual g) i j := by
  unfold chart
  simp only [residual_flip]
  exact scale_flip _ i j

private theorem band_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    0<rowBand g i := by rw [band_eq]; exact Nat.gcd_pos_of_pos_left _ (row_pos hg _)

private theorem col_band_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    0<colBand g i := band_pos (AxialSearch.transpose_grid hg) i

/-- The arithmetic content of the four physical corners consists of
the two chart bands and the four-corner gcd of the residual roots. -/
theorem scale_eq_bands_chart {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) :
    scale g i j=rowBand g i*colBand g j*chart (residual g) i j := by
  have rp := (band_pos hg i).ne'
  have cp := (col_band_pos hg j).ne'
  have tp := (chart_pos (residual_pos hg prim) i j).ne'
  apply Nat.factorization_inj (WholeSquareNineCornerCharts.scale_pos hg i j).ne'
    (mul_ne_zero (mul_ne_zero rp cp) tp)
  ext p
  rw [Nat.factorization_mul (mul_ne_zero rp cp) tp, Nat.factorization_mul rp cp,
    Finsupp.add_apply,Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases rr : ∃ r, p∣rowScale g r
    · obtain ⟨r,hr⟩ := rr
      have z (c : I) : (colScale g c).factorization p=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro e
        have co := WholeSquareArrangementCross.cross_contents_coprime hg prim r c
        exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hr e)
      exact raw_depth_row_axis hg prim hp z i j
    · let g' : Grid ℤ := fun r c => g c r
      have ht : SortedRootGrid g' := AxialSearch.transpose_grid hg
      have pt : Primitive g' := fun p hp all => prim p hp (fun i j => all j i)
      have z (r : I) : (colScale g' r).factorization p=0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun d => rr ⟨r,d⟩)
      have eq := raw_depth_row_axis ht pt hp z j i
      have t1 : rowBand g' j=colBand g j := rfl
      have t2 : colBand g' i=rowBand g i := rfl
      rw [show scale g' j i=scale g i j from scale_flip g i j,t1,t2,
        show chart (residual g') j i=chart (residual g) i j from chart_flip g i j] at eq
      simpa only [add_comm ((colBand g j).factorization p) ((rowBand g i).factorization p)] using eq
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The residual chart factor is exactly the side-denominator overlap. -/
theorem chart_eq_overlap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    chart (residual g) i j=overlap g i j := by
  apply mul_left_cancel₀ (mul_ne_zero (band_pos hg i).ne' (col_band_pos hg j).ne')
  rw [←scale_eq_bands_chart hg prim,(WholeSquareNineCornerCharts.scale_overlap hg prim i j).2]

private theorem omitted_scale_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : Nat.Coprime (overlap g i j) (rowScale g i) := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  have whole (c : I) : (p:ℤ)∣g i c :=
    Int.ofNat_dvd_left.mpr ((row_dvd g i p).mp b c)
  have ds : p∣scale g i j := a.trans (by
    rw [←(WholeSquareNineCornerCharts.scale_overlap hg prim i j).2]
    exact dvd_mul_left _ _)
  have cs := (WholeSquareNineCornerCharts.scale_dvd_iff g i j p).mp ds
  have lc : left j≠j := (complementary ..).mpr (Or.inl rfl)
  apply prim p hp
  intro r c
  by_cases ri : r=i
  · simpa only [ri] using whole c
  · apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show g r c^3=g r (left j)^3+g i c^3-g i (left j)^3 by
      linarith only [AxialSearch.rectangle hg r i c (left j)]]
    exact dvd_sub (dvd_add (dvd_pow (cs r _ ri lc) (by decide)) (dvd_pow (whole c) (by decide)))
      (dvd_pow (whole (left j)) (by decide))

private theorem omitted_col_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : Nat.Coprime (overlap g i j) (colScale g j) := by
  let g' : Grid ℤ := fun r c => g c r
  have ht : SortedRootGrid g' := AxialSearch.transpose_grid hg
  have pt : Primitive g' := fun p hp all => prim p hp (fun i j => all j i)
  have h := omitted_scale_coprime ht pt j i
  rw [←chart_eq_overlap ht pt,show chart (residual g') j i=chart (residual g) i j from chart_flip g i j,
    chart_eq_overlap hg prim] at h
  exact h

private theorem gcd_strip {a b k : ℕ} (co : a.Coprime k) :
    a.gcd (k*b)=a.gcd b := by
  apply Nat.dvd_antisymm
  · have c := co.coprime_dvd_left (Nat.gcd_dvd_left a (k*b))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (c.dvd_of_dvd_mul_left (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right a b).trans (dvd_mul_left b k))

/-- The centre cancellation of the chart is exactly the gcd of its
residual corner factor and its residual centre. -/
theorem centreFactor_eq_residual {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) :
    centerFactor g i j=(chart (residual g) i j).gcd (residual g i j) := by
  have cb := ((WholeSquareNineCornerCharts.row_center_coprime hg prim i j).mul_left
    (WholeSquareNineCornerCharts.col_center_coprime hg prim i j)).symm
  have ca := (omitted_scale_coprime hg prim i j).mul_right (omitted_col_coprime hg prim i j)
  unfold centerFactor
  rw [←(WholeSquareNineCornerCharts.scale_overlap hg prim i j).2,
    Nat.gcd_comm (rowBand g i*colBand g j*overlap g i j) (g i j).natAbs,
    gcd_strip cb,Nat.gcd_comm (g i j).natAbs (overlap g i j),
    cell_factors hg prim i j,gcd_strip ca,←chart_eq_overlap hg prim]
  rfl

#print axioms smaller_row_units
#print axioms scale_eq_bands_chart
#print axioms chart_eq_overlap
#print axioms centreFactor_eq_residual

end OMA.SemiMagicCubes.WholeSquareResidualCornerCharts
