import WholeSquareAffineMinorExact
import WholeSquareRootStepProduct
import WholeSquareWeightedSpan

/-! Effective primitive height from one axial cube gap and a common root step. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineAxialCutoff

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareRootStepProduct
open WholeSquareMixedMinor (minor minor_pos_int)
open WholeSquareMixedHeight (outer)

/-- The four adjacent mixed differences have positive determinant. Its
sixth-power divisor bounds the common step by the outer root width. -/
theorem step_cube {g : Grid ℤ} (hg : g∈candidates) {D : ℤ}
    (same : ∀ i j, D ∣ g i j-g 0 0) : 2*D^3 < g 2 2-g 0 0 := by
  let W := g 2 2-g 0 0
  have lt : (0:Fin 3)<2 := by decide
  have w : 0<W := sub_pos.mpr ((hg.1.2.2.1 0 lt).trans (hg.1.2.2.2.1 2 lt))
  have s : 0 < outer g := mixed_difference_pos _ _ _ _ (hg.1.2.1 0 0)
    (hg.1.2.2.1 0 lt) (hg.1.2.2.2.1 0 lt) (by linarith only [AxialSearch.rectangle hg.1 0 2 0 2])
  have sw : outer g < W := by
    dsimp [outer,W]
    linarith only [hg.1.2.2.1 2 lt,hg.1.2.2.2.1 2 lt]
  have low := Int.le_of_dvd (minor_pos_int hg.1) (WholeSquareAffineMinorExact.grid_credit hg same)
  have strict := (WholeSquareWeightedSpan.minor_le hg.1).trans_lt
    (pow_lt_pow_left₀ sw s.le (by decide : 2≠0))
  change 2*D^3 < W
  by_contra! h
  nlinarith only [strict,low,pow_le_pow_left₀ w.le h 2]

/-- Every axial cube gap exceeds the fifth-power step bound by a factor
depending on the largest root. All primes in the common step are allowed. -/
theorem axial_saving {g : Grid ℤ} (hg : g∈candidates) {D H : ℤ} (dp : 0<D)
    (same : ∀ i j, D ∣ g i j-g 0 0) (axis : Axial g H) :
    (2^23*g 2 2)*D^99 < H^18 := by
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  have dif (i j k l : Fin 3) : D ∣ g i j-g k l := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (same i j) (same k l)
  have row : RowSteps g D := fun i j l => dif i l i j
  have col : ColSteps g D := fun j i k => dif k j i j
  have gap : D^5*Z^4 < H^3 := by
    obtain ⟨i,j,h,eq|eq⟩ := axis
    · rw [eq]
      simpa only [← pow_add] using horizontal_height hg.1 dp dp row col i j h
    · rw [eq]
      simpa only [← pow_add] using horizontal_height (AxialSearch.transpose_grid hg.1)
        dp dp col row i j h
  have size : 2*D^3<Z := by
    have e := step_cube hg same
    dsimp [Z]
    linarith only [hg.1.2.1 0 0,e]
  have high := pow_lt_pow_left₀ size (by positivity : 0≤2*D^3) (by decide : 23≠0)
  calc
    (2^23*Z)*D^99 = (Z*D^30)*(2*D^3)^23 := by ring
    _ < (Z*D^30)*Z^23 := mul_lt_mul_of_pos_left high (by positivity)
    _ = (D^5*Z^4)^6 := by ring
    _ < (H^3)^6 := pow_lt_pow_left₀ gap (by positivity) (by decide)
    _ = H^18 := by ring

/-- A single gap and step satisfying this estimate give a searchable height. -/
theorem grid_cutoff {g : Grid ℤ} (hg : g∈candidates) {C D H : ℤ} (dp : 0<D)
    (same : ∀ i j, D ∣ g i j-g 0 0) (axis : Axial g H) (cap : H^2≤C*D^11) :
    2^23*g 2 2 < C^9 := by
  have h := (axial_saving hg dp same axis).trans_le
    (show H^18 ≤ C^9*D^99 from calc
      H^18 = (H^2)^9 := by ring
      _ ≤ (C*D^11)^9 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 9)).monotone cap
      _ = _ := by ring)
  exact (mul_lt_mul_iff_left₀ (pow_pos dp 99)).mp h

theorem inert_gap_cutoff {g : Grid ℤ} (hg : g∈candidates) {q H C : ℤ} (qp : 0<q)
    (support : WholeSquareInertSpacing.InertSupported q) (divides : ∀ E, Axial g E → q ∣ E)
    (axis : Axial g H) (cap : H^2≤C*q^11) : 2^23*g 2 2 < C^9 :=
  grid_cutoff hg qp (fun i j => WholeSquareInertSpacing.roots_congruent
    hg.1 hg.2 support divides i j 0 0) axis cap

#print axioms step_cube
#print axioms axial_saving
#print axioms grid_cutoff
#print axioms inert_gap_cutoff

end OMA.SemiMagicCubes.WholeSquareAffineAxialCutoff
