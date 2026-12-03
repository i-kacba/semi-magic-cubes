import WholeSquareOuterSlopeAdaptiveDepth
import WholeSquareNineCornerCharts

/-! The two directional denominator budgets and the actual ninth cube in one frame. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveJoin

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCharts
open WholeSquareOuterSlopeGrid WholeSquareOuterSlopeSignedGrid
open WholeSquareOuterSlopeAllCharts
open WholeSquareOuterSlopeAdaptiveDepth (H V N N_pos)
open WholeSquareConnectedDenominators (denAt)

abbrev I := Fin 3

def join (g : Grid ℤ) (i j : I) := (H g i j).gcd (V g i j)

theorem join_factor (g : Grid ℤ) (i j : I) :
    N g i j*join g i j=H g i j*V g i j := by
  exact (mul_comm _ _).trans (Nat.gcd_mul_lcm _ _)

private theorem canonical_left (i : I) :
    WholeSquareNineCornerCharts.left i=chartAxis i 0 := by fin_cases i <;> decide +kernel

theorem content_eq_scale (g : Grid ℤ) (i j : I) :
    content g i j=WholeSquareNineCornerCharts.scale g i j := by
  apply Nat.dvd_antisymm
  · exact (WholeSquareNineCornerCharts.scale_dvd_iff g i j _).mpr
      (fun r c hr hc => content_dvd g hr hc)
  · unfold content
    apply Finset.dvd_gcd
    rintro ⟨r,c⟩ hc
    have q := (Finset.mem_filter.mp hc).2
    exact Int.natCast_dvd.mp
      ((WholeSquareNineCornerCharts.scale_dvd_iff g i j _).mp dvd_rfl _ _ q.1 q.2)

private theorem side_pools {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : WholeSquareNineCornerCharts.Q g i j ∣ H g i j ∧
      WholeSquareNineCornerCharts.P g i j ∣ V g i j := by
  obtain ⟨_,_,_,_,h,v⟩ := chart_denominators hg prim (chartAxis i) (chartAxis j)
  constructor
  · have hc := (Nat.dvd_gcd_iff.mp h).1.trans
      (Nat.dvd_lcm_left _ (hSlope g (chartAxis i) (chartAxis j) 2).den)
    simpa only [H,hDen,chartAxis_omit,WholeSquareNineCornerCharts.Q,
      WholeSquareNineCornerCharts.normalized,canonical_left,denAt,content_eq_scale,Int.cast_natCast] using hc
  · have vc := (Nat.dvd_gcd_iff.mp v).1.trans
      (Nat.dvd_lcm_left _ (vSlope g (chartAxis i) (chartAxis j) 2).den)
    simpa only [V,vDen,chartAxis_omit,WholeSquareNineCornerCharts.P,
      WholeSquareNineCornerCharts.normalized,canonical_left,denAt,content_eq_scale,Int.cast_natCast] using vc

/-- The normalized horizontal and vertical midpoints impose their own
divisibilities. Their lcm is the primitive corner content. -/
theorem corner_scale_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : content g i j ∣ N g i j := by
  obtain ⟨h,v⟩ := side_pools hg prim i j
  rw [content_eq_scale,←(WholeSquareNineCornerCharts.scale_overlap hg prim i j).1]
  exact Nat.lcm_dvd (v.trans (Nat.dvd_lcm_right (H g i j) (V g i j)))
    (h.trans (Nat.dvd_lcm_left (H g i j) (V g i j)))

/-- The factor retained by the omitted root in the exact corner normalization
is already a divisor of both ordinary slope denominator pools. -/
theorem center_dvd_join {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : (content g i j).gcd (g i j).natAbs ∣ join g i j := by
  obtain ⟨h,v⟩ := side_pools hg prim i j
  rw [content_eq_scale]
  exact (WholeSquareNineCornerCharts.center_budget hg prim i j).1.trans
    (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans h) ((Nat.gcd_dvd_left _ _).trans v))

/-- The actual omitted root removes a specified divisor from the
product of the two directional lcms before bounding the common scale. -/
theorem center_reduced_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : N g i j ∣ H g i j*V g i j/((content g i j).gcd (g i j).natAbs) := by
  let w := (content g i j).gcd (g i j).natAbs
  have mp : 0<content g i j := by
    rw [content_eq_scale]
    exact WholeSquareNineCornerCharts.scale_pos hg i j
  have wp : 0<w := Nat.gcd_pos_of_pos_left _ mp
  obtain ⟨k,h⟩ := center_dvd_join hg prim i j
  have fact : H g i j*V g i j=w*(N g i j*k) := by
    rw [←join_factor,h]
    dsimp [w]
    ring
  change N g i j ∣ H g i j*V g i j/w
  rw [fact,Nat.mul_div_cancel_left _ wp]
  exact dvd_mul_right _ _

/-- Cost of the four extrapolations after using one common denominator. -/
def extension (g : Grid ℤ) (i j : I) : ℤ :=
  let e := chartAxis i
  let f := chartAxis j
  let n := N g i j
  (n:ℤ)+|numerator (hSlope g e f 0) n|+|numerator (hSlope g e f 2) n|+
    |numerator (vSlope g e f 0) n|+|numerator (vSlope g e f 2) n|

private theorem extend_side {n : ℕ} {a b y P : ℤ} (ab : a<b)
    (az : 0≤a) (bp : b≤P) (dv : (WholeSquareOuterSlopeDenominators.slope a y b).den∣n) :
    (n:ℤ)*y≤((n:ℤ)+|numerator (WholeSquareOuterSlopeDenominators.slope a y b) n|)*P := by
  let d := numerator (WholeSquareOuterSlopeDenominators.slope a y b) n
  have P0 : 0≤P := az.trans (ab.le.trans bp)
  have eq := scaled_midpoint (m:=1) (A:=a) (B:=b) ab (one_mul _) (one_mul _) dv
  rw [one_mul] at eq
  calc
    _ = (n:ℤ)*a+d*(b-a) := eq.symm
    _ ≤ (n:ℤ)*P+|d| * P := by
      exact add_le_add (mul_le_mul_of_nonneg_left (ab.le.trans bp) (Int.natCast_nonneg _))
        (mul_le_mul (le_abs_self d) (by linarith only [az,bp]) (sub_nonneg.mpr ab.le) (abs_nonneg _))
    _ = _ := by ring

/-- The exact cubic at the omitted site extends the four corner bounds
to the maximum of the whole nine-root grid. -/
theorem whole_extension {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    (N g i j:ℤ)*g 2 2 ≤ 2*extension g i j*peak g i j := by
  let e := chartAxis i
  let f := chartAxis j
  let n : ℕ := N g i j
  let P := peak g i j
  let T := extension g i j
  let x (r c : I) := g (e r) (f c)
  have Pp : 0<P := hg.2.1 _ _
  have top : x 2 2=P := by simp [x,e,f,P,peak,chartAxis_last]
  have on (k : I) : chartAxis k 0 < chartAxis k 2 := by fin_cases k <;> decide +kernel
  have alc {r c : I} (hr : r≠1) (hc : c≠1) : x r c ≤ P := by
    have ra : e r ≤ e 2 := by
      have ne : e r≠i := by rw [←chartAxis_omit i]; exact e.injective.ne hr
      simpa only [e,chartAxis_last] using le_lastIndex ne
    have cb : f c ≤ f 2 := by
      have ne : f c≠j := by rw [←chartAxis_omit j]; exact f.injective.ne hc
      simpa only [f,chartAxis_last] using le_lastIndex ne
    exact ((hg.2.2.1 (e r)).monotone cb).trans
      (((hg.2.2.2.1 (f 2)).monotone ra).trans top.le)
  have hn : (0:ℤ)≤n := Int.natCast_nonneg _
  have nT : (n:ℤ)≤T := by
    change (n:ℤ)≤(n:ℤ)+|numerator (hSlope g e f 0) n|+|numerator (hSlope g e f 2) n|+
      |numerator (vSlope g e f 0) n|+|numerator (vSlope g e f 2) n|
    linarith only [abs_nonneg (numerator (hSlope g e f 0) n),
      abs_nonneg (numerator (hSlope g e f 2) n),abs_nonneg (numerator (vSlope g e f 0) n),
      abs_nonneg (numerator (vSlope g e f 2) n)]
  have TP : 0≤T*P := mul_nonneg (hn.trans nT) Pp.le
  have boundH (r : I) (hr : r=0 ∨ r=2) : (n:ℤ)*x r 1 ≤ T*P := by
    have ne : r≠1 := by rcases hr with rfl|rfl <;> decide
    have fn : (hSlope g e f r).den∣n := by
      apply Dvd.dvd.trans _ (Nat.dvd_lcm_left (H g i j) (V g i j))
      rcases hr with rfl|rfl
      · exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_lcm_right _ _
    have h := extend_side ((hg.2.2.1 (e r)) (on j)) (hg.2.1 _ _).le (alc ne (by decide)) fn
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ Pp.le
    have a := abs_nonneg (numerator (hSlope g e f 0) n)
    have b := abs_nonneg (numerator (hSlope g e f 2) n)
    have c := abs_nonneg (numerator (vSlope g e f 0) n)
    have d := abs_nonneg (numerator (vSlope g e f 2) n)
    change (n:ℤ)+|numerator (hSlope g e f r) n|≤T
    change _ ≤ (n:ℤ)+_+_+_+_
    rcases hr with rfl|rfl <;> linarith only [a,b,c,d]
  have boundV (c : I) (hc : c=0 ∨ c=2) : (n:ℤ)*x 1 c ≤ T*P := by
    have ne : c≠1 := by rcases hc with rfl|rfl <;> decide
    have fn : (vSlope g e f c).den∣n := by
      apply Dvd.dvd.trans _ (Nat.dvd_lcm_right (H g i j) (V g i j))
      rcases hc with rfl|rfl
      · exact Nat.dvd_lcm_left _ _
      · exact Nat.dvd_lcm_right _ _
    have h := extend_side ((hg.2.2.2.1 (f c)) (on i)) (hg.2.1 _ _).le (alc (by decide) ne) fn
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ Pp.le
    have a := abs_nonneg (numerator (hSlope g e f 0) n)
    have b := abs_nonneg (numerator (hSlope g e f 2) n)
    have d := abs_nonneg (numerator (vSlope g e f 0) n)
    have z := abs_nonneg (numerator (vSlope g e f 2) n)
    change (n:ℤ)+|numerator (vSlope g e f c) n|≤T
    change _ ≤ (n:ℤ)+_+_+_+_
    rcases hc with rfl|rfl <;> linarith only [a,b,d,z]
  have boundC : (n:ℤ)*x 1 1≤2*(T*P) := by
    let f₃ := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have h := f₃.monotone (boundH 0 (Or.inl rfl))
    have v := f₃.monotone (boundV 0 (Or.inl rfl))
    have rect : ((n:ℤ)*x 1 1)^3+((n:ℤ)*x 0 0)^3=((n:ℤ)*x 0 1)^3+((n:ℤ)*x 1 0)^3 := by
      simpa only [mul_pow,←mul_add,x] using congrArg (fun z : ℤ => (n:ℤ)^3*z)
        (AxialSearch.rectangle hg (e 1) (e 0) (f 1) (f 0))
    have q : 0≤((n:ℤ)*x 0 0)^3 := pow_nonneg (mul_nonneg hn (hg.2.1 ..).le) 3
    apply f₃.le_iff_le.mp
    nlinarith only [h,v,rect,q,pow_nonneg TP 3]
  have C : ∀ r c : I, (n:ℤ)*x r c≤2*(T*P) := by
    intro r c
    by_cases hr : r=1 <;> by_cases hc : c=1
    · simpa only [hr,hc] using boundC
    · rw [hr]
      have h : c=0 ∨ c=2 := by fin_cases c <;> simp_all
      exact (boundV c h).trans (by linarith only [TP])
    · rw [hc]
      have h : r=0 ∨ r=2 := by fin_cases r <;> simp_all
      exact (boundH r h).trans (by linarith only [TP])
    · calc
        _ ≤ (n:ℤ)*P := mul_le_mul_of_nonneg_left (alc hr hc) hn
        _ ≤ T*P := mul_le_mul_of_nonneg_right nT Pp.le
        _ ≤ _ := by linarith only [TP]
  have eq : x (e.symm 2) (f.symm 2)=g 2 2 := by simp [x]
  simpa only [eq,n,T,P,mul_assoc] using C (e.symm 2) (f.symm 2)

theorem whole_frame_budget {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    (g 2 2)^2*(N g i j:ℤ)^2 ≤
      4*(extension g i j)^2*(content g i j:ℤ)^2*budget g i j := by
  have x := pow_le_pow_left₀
    (mul_nonneg (Int.natCast_nonneg (N g i j)) (hg.2.1 2 2).le) (whole_extension hg i j) 2
  have y := mul_le_mul_of_nonneg_left (peak_bound hg i j)
    (mul_nonneg (by decide : (0:ℤ)≤4) (sq_nonneg (extension g i j)))
  calc
    _ = ((N g i j:ℤ)*g 2 2)^2 := by ring
    _ ≤ (2*extension g i j*peak g i j)^2 := x
    _ = (4*extension g i j^2)*(peak g i j)^2 := by ring
    _ ≤ _ := le_of_eq_of_le (by ring) (le_of_le_of_eq y (by ring))

/-- A frame may vary with the grid, with its own extension and corner
content. This is a sufficient joint estimate using actual integer readings. -/
theorem adaptive_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {K : ℤ}
    (cap : ∃ i j : I, (extension g i j)^2*(content g i j:ℤ)^2*budget g i j ≤
      K*(N g i j:ℤ)^2*g 2 2) : g 2 2≤4*K := by
  obtain ⟨i,j,h⟩ := cap
  have zp := hg.2.1 2 2
  have np : 0<(N g i j:ℤ) := by exact_mod_cast N_pos g i j
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos np 2) zp)
  calc
    _ = (g 2 2)^2*(N g i j:ℤ)^2 := by ring
    _ ≤ _ := whole_frame_budget hg i j
    _ ≤ 4*(K*(N g i j:ℤ)^2*g 2 2) := by
      have q := mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤4)
      simpa only [mul_assoc] using q
    _ = _ := by ring

#print axioms join_factor
#print axioms content_eq_scale
#print axioms corner_scale_dvd
#print axioms center_dvd_join
#print axioms center_reduced_dvd
#print axioms whole_extension
#print axioms whole_frame_budget
#print axioms adaptive_cutoff

end OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveJoin
