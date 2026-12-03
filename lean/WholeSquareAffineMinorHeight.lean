import WholeSquareWeightedSpan
import SixGapBounds
import WholeSquareAffineMinorCredit

/-! A height estimate in common root-difference units from any supplied
sixth-power divisibility of the mixed minor. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorHeight

open ResearchClaims
open WholeSquareMixedMinor (minor minor_pos_int magnitude_int)
open WholeSquareMixedHeight (outer)
private theorem gap_product_near {g : Grid ℤ} (hg : SortedRootGrid g)
    (near : g 2 2 ≤ 2*g 0 0) :
    1024*SixGaps.gapProduct g ≤ (7*(g 0 0)^2*(g 2 2-g 0 0))^6 := by
  let m := g 0 0
  let Z := g 2 2
  have mp : 0 < m := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have mz : m < Z := (hg.2.2.1 0 (by decide : (0:Fin 3) < 2)).trans
    (hg.2.2.2.1 2 (by decide))
  have gap : 0 < Z^3-m^3 := sub_pos.mpr
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) mz)
  have quad : Z^2+Z*m+m^2 ≤ 7*m^2 := by
    change Z ≤ 2*m at near
    nlinarith only [pow_le_pow_left₀ zp.le near 2, mul_le_mul_of_nonneg_right near mp.le]
  have span : Z^3-m^3 ≤ 7*m^2*(Z-m) := by
    calc
      _ = (Z^2+Z*m+m^2)*(Z-m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right quad (sub_nonneg.mpr mz.le)
  exact ((SixGapBounds.gap_product_span hg).1.trans (SixGapBounds.gap_product_span hg).2.le).trans
    (pow_le_pow_left₀ gap.le span 6)

/-- An arithmetic bound on the mixed minor gives a uniform three-halves
power bound in the width measured in units of the common root step. -/
theorem quartic_of_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    {D C N : ℤ} (dp : 0 < D) (cp : 0 < C) (width : g 2 2-g 0 0 = D*N)
    (credit : D^6 ∣ C*minor g) : (g 2 2)^4 < 38*C*N^6 := by
  let m := g 0 0
  let Z := g 2 2
  have mp : 0 < m := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have ab : m < g 0 2 := hg.2.2.1 0 (by decide)
  have ac : m < g 2 0 := hg.2.2.2.1 0 (by decide)
  have bz : g 0 2 < Z := hg.2.2.2.1 2 (by decide)
  have cz : g 2 0 < Z := hg.2.2.1 2 (by decide)
  have kp := minor_pos_int hg
  have dlow := Int.le_of_dvd (mul_pos cp kp) credit
  have np : 0 < N := by
    have w : 0 < D*N := width ▸ sub_pos.mpr (ab.trans bz)
    exact pos_of_mul_pos_right w dp.le
  change Z^4 < 38*C*N^6
  by_cases near : Z ≤ 2*m
  · have vm : Z^4 ≤ 16*m^4 := by
      have e := pow_le_pow_left₀ zp.le near 4
      norm_num [mul_pow] at e
      exact e
    have delta := gap_product_near hg near
    rw [width] at delta
    have left : 243*m^16*D^6 < 5*C*SixGaps.gapProduct g := by
      calc
        _ ≤ (243*m^16)*(C*minor g) := mul_le_mul_of_nonneg_left dlow (by positivity)
        _ = C*(243*m^16*minor g) := by ring
        _ < C*(5*SixGaps.gapProduct g) := mul_lt_mul_of_pos_left (magnitude_int hg).1 cp
        _ = _ := by ring
    let F := (1024*243)*m^12*D^6
    have fp : 0 < F := by dsimp [F]; positivity
    apply lt_of_mul_lt_mul_left _ fp.le
    calc
      F*Z^4 ≤ F*(16*m^4) := mul_le_mul_of_nonneg_left vm fp.le
      _ = 16384*(243*m^16*D^6) := by dsimp [F]; ring
      _ < 16384*(5*C*SixGaps.gapProduct g) :=
        mul_lt_mul_of_pos_left left (by decide)
      _ = (16*5*C)*(1024*SixGaps.gapProduct g) := by ring
      _ ≤ (16*5*C)*(7*m^2*(D*N))^6 :=
        mul_le_mul_of_nonneg_left delta (by positivity)
      _ ≤ F*(38*C*N^6) := by
        dsimp [F]
        nlinarith only [mul_le_mul_of_nonneg_right
          (by decide : (16*5*7^6:ℤ) ≤ 1024*243*38)
          (by positivity : 0 ≤ C*m^12*D^6*N^6)]
  · have zw : Z < 2*(D*N) := by
      change Z-m = D*N at width
      linarith only [width,lt_of_not_ge near]
    have sp : 0 < outer g := mixed_difference_pos _ _ _ _ mp ab ac
      (by linarith only [AxialSearch.rectangle hg 0 2 0 2])
    have su : outer g ≤ D*N := by
      unfold outer
      change Z-m = D*N at width
      linarith only [bz,cz,width]
    have minor_cap : minor g ≤ (D*N)^2 := by
      nlinarith only [WholeSquareWeightedSpan.minor_le hg, kp,
        pow_le_pow_left₀ sp.le su 2]
    have scale : D^4 ≤ C*N^2 := by
      apply le_of_mul_le_mul_right _ (pow_pos dp 2)
      have e := dlow.trans (mul_le_mul_of_nonneg_left minor_cap cp.le)
      nlinarith only [e]
    calc
      _ < (2*(D*N))^4 := pow_lt_pow_left₀ zw zp.le (by decide)
      _ = 16*(D^4*N^4) := by ring
      _ ≤ 16*((C*N^2)*N^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right scale (pow_nonneg np.le 4)) (by decide)
      _ = 16*C*N^6 := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg cp.le (pow_nonneg np.le 6)]

/-- The caller can supply a square upper bound for the quartic constant
to obtain a sharper constant on the squared height. -/
theorem squared_of_credit {g : Grid ℤ} (hg : SortedRootGrid g) {D C N B : ℤ}
    (dp : 0 < D) (cp : 0 < C) (bp : 0 ≤ B)
    (width : g 2 2-g 0 0 = D*N) (credit : D^6 ∣ C*minor g)
    (constant : 38*C ≤ B^2) : (g 2 2)^2 < B*N^3 := by
  have np : 0 < N := by
    have wz : g 0 0 < g 2 2 := (hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
      (hg.2.2.2.1 2 (by decide))
    exact pos_of_mul_pos_right (width ▸ sub_pos.mpr wz) dp.le
  by_contra! h
  have four := quartic_of_credit hg dp cp width credit
  have h' := pow_le_pow_left₀ (mul_nonneg bp (pow_nonneg np.le 3)) h 2
  nlinarith only [four,h',mul_le_mul_of_nonneg_right constant (pow_nonneg np.le 6)]

/-- The normalized grid version with a simple positive integral constant. -/
theorem grid_of_credit {g h : Grid ℤ} (hg : SortedRootGrid g) {m D C N : ℤ}
    (dp : 0 < D) (cp : 0 < C) (m0 : m = g 0 0) (n0 : N = h 2 2)
    (norm : ∀ i j, g i j = m+D*h i j) (credit : D^6 ∣ C*minor g) :
    (g 2 2)^2 < 7*C*N^3 := by
  have width : g 2 2-g 0 0 = D*N := by rw [norm 2 2, ←m0, n0]; ring
  have c1 : 1 ≤ C := by omega
  have c2 := mul_le_mul_of_nonneg_right c1 cp.le
  have e := squared_of_credit hg dp cp (by positivity : 0 ≤ 7*C) width credit
    (by nlinarith only [c2,cp])
  simpa only [mul_assoc] using e

#print axioms gap_product_near
open WholeSquarePrimitiveFiniteness (candidates)

/-- A positive common divisor of the root differences gives an explicit
height bound on every primitive full grid. -/
theorem grid_height {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ} (dp : 0 < D)
    (common : ∀ i j, D ∣ g i j-g 0 0) :
    (g 2 2)^2 < 4494*((g 2 2-g 0 0)/D)^3 := by
  have width : g 2 2-g 0 0 = D*((g 2 2-g 0 0)/D) :=
    (Int.mul_ediv_cancel' (common 2 2)).symm
  have cr := WholeSquareAffineMinorCredit.grid_credit hg common
  exact squared_of_credit hg.1 dp (by decide : (0:ℤ) < 531441)
    (by decide : (0:ℤ) ≤ 4494) width cr (by decide)

#print axioms quartic_of_credit
#print axioms squared_of_credit
#print axioms grid_of_credit
#print axioms grid_height

end OMA.SemiMagicCubes.WholeSquareAffineMinorHeight
