import SixGapBounds
import WholeSquareWeightedSpan

/-! The mixed-minor height estimate with coefficient one, with the
arithmetic divisibility left as an input. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorUnitHeight

open ResearchClaims
open WholeSquareMixedMinor (minor minor_pos_int magnitude_int)
open WholeSquareMixedHeight (outer)

/-- The outer rectangle estimate in ordinary root differences. -/
theorem rectangle_bound {a b c z : ℤ} (ap : 0 < a) (ab : a < b) (ac : a < c)
    (bz : b < z) (cube : a^3+z^3=b^3+c^3) :
    8*(b+c-a-z)*z < 5*(z-a)^2 := by
  let S := a+z
  let L := z-a
  let M := b+c-a-z
  let T := b-c
  have sp : 0 < S := add_pos ap (ap.trans (ab.trans bz))
  have mp : 0 < M := mixed_difference_pos a b c z ap ab ac cube
  have e : 3*S*L^2 = 3*S*(S*M+M^2)+M^3+3*(S+M)*T^2 := by
    dsimp [S,L,M,T]
    linear_combination 4*cube
  have lt : S*M+M^2 < L^2 := by
    apply (mul_lt_mul_iff_right₀ (mul_pos (by decide : (0:ℤ) < 3) sp)).mp
    have p := mul_pos (by decide : (0:ℤ) < 3) (add_pos sp mp)
    nlinarith only [e,pow_pos mp 3,mul_nonneg p.le (sq_nonneg T)]
  have h : 2*M*z = M*(S+L) := by dsimp [S,L]; ring
  change 8*M*z < 5*L^2
  nlinarith only [h,lt,sq_nonneg (L-2*M)]

/-- The factor 38 in the wider archimedean estimate can be replaced
by one for the same divisibility hypothesis. -/
theorem quartic_of_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    {D C N : ℤ} (dp : 0 < D) (cp : 0 < C) (width : g 2 2-g 0 0 = D*N)
    (credit : D^6 ∣ C*minor g) : (g 2 2)^4 < C*N^6 := by
  let m := g 0 0
  let Z := g 2 2
  let W := Z-m
  let K := minor g
  let S := outer g
  let Δ := SixGaps.gapProduct g
  have mp : 0 < m := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have ab : m < g 0 2 := hg.2.2.1 0 (by decide)
  have ac : m < g 2 0 := hg.2.2.2.1 0 (by decide)
  have bz : g 0 2 < Z := hg.2.2.2.1 2 (by decide)
  have wp : 0 < W := sub_pos.mpr (ab.trans bz)
  have hp : 0 < K := minor_pos_int hg
  have dlow : D^6 ≤ C*K := Int.le_of_dvd (mul_pos cp hp) credit
  have raw : Z^4*D^6 < C*W^6 := by
    by_cases far : 16*m ≤ 11*Z
    · have hW : 5*Z ≤ 16*W := by dsimp [W]; linarith only [far]
      have cube : m^3+Z^3=(g 0 2)^3+(g 2 0)^3 := by
        dsimp [m,Z]
        linarith only [AxialSearch.rectangle hg 0 2 0 2]
      have sp : 0 < S := mixed_difference_pos _ _ _ _ mp ab ac cube
      have rect : 8*Z*S < 5*W^2 := by
        have h := rectangle_bound mp ab ac bz cube
        change 8*S*Z < 5*W^2 at h
        rwa [mul_right_comm] at h
      have kcap : 4*K ≤ S^2 := WholeSquareWeightedSpan.minor_le hg
      have scaled : 256*Z^2*D^6 < 25*C*W^4 := by
        calc
          _ ≤ (256*Z^2)*(C*K) := mul_le_mul_of_nonneg_left dlow (by positivity)
          _ = (64*C*Z^2)*(4*K) := by ring
          _ ≤ (64*C*Z^2)*S^2 := mul_le_mul_of_nonneg_left kcap (by positivity)
          _ = C*(8*Z*S)^2 := by ring
          _ < C*(5*W^2)^2 := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ rect (by positivity) (by decide)) cp
          _ = _ := by ring
      have hW2 := pow_le_pow_left₀ (by positivity : 0 ≤ 5*Z) hW 2
      nlinarith only [mul_lt_mul_of_pos_right scaled (pow_pos wp 2),
        mul_le_mul_of_nonneg_right hW2 (by positivity : 0 ≤ Z^2*D^6)]
    · have near : 11*Z ≤ 16*m := (lt_of_not_ge far).le
      have quad : 121*(Z^2+Z*m+m^2) ≤ 553*m^2 := by
        nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 11*Z) near 2,
          mul_le_mul_of_nonneg_right near (by positivity : 0 ≤ 11*m)]
      let H := Z^3-m^3
      have Hp : 0 < H := sub_pos.mpr
        ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (ab.trans bz))
      have span : 121*H ≤ 553*m^2*W := by
        calc
          _ = 121*(Z^2+Z*m+m^2)*W := by dsimp [H,W]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right quad wp.le
      have gaps : 1024*Δ ≤ H^6 :=
        (SixGapBounds.gap_product_span hg).1.trans (SixGapBounds.gap_product_span hg).2.le
      have gap_scale : (1024*121^6)*Δ ≤ (553*m^2*W)^6 := by
        calc
          _ = 121^6*(1024*Δ) := by ring
          _ ≤ 121^6*H^6 := mul_le_mul_of_nonneg_left gaps (by decide)
          _ = (121*H)^6 := by ring
          _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by decide) Hp.le) span 6
      have left : 243*m^16*D^6 < 5*C*Δ := by
        calc
          _ ≤ (243*m^16)*(C*K) := mul_le_mul_of_nonneg_left dlow (by positivity)
          _ = C*(243*m^16*K) := by ring
          _ < C*(5*Δ) := mul_lt_mul_of_pos_left (magnitude_int hg).1 cp
          _ = _ := by ring
      let F := (1024*243*11^16)*m^12
      have Fp : 0 < F := by dsimp [F]; positivity
      apply lt_of_mul_lt_mul_left _ Fp.le
      calc
        F*(Z^4*D^6) = (1024*243*121^6*m^12*D^6)*(11*Z)^4 := by dsimp [F]; ring
        _ ≤ (1024*243*121^6*m^12*D^6)*(16*m)^4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) near 4) (by positivity)
        _ = (16^4*1024*121^6)*(243*m^16*D^6) := by ring
        _ < (16^4*1024*121^6)*(5*C*Δ) := mul_lt_mul_of_pos_left left (by decide)
        _ = (16^4*5*C)*((1024*121^6)*Δ) := by ring
        _ ≤ (16^4*5*C)*(553*m^2*W)^6 :=
          mul_le_mul_of_nonneg_left gap_scale (by positivity)
        _ ≤ F*(C*W^6) := by
          dsimp [F]
          nlinarith only [mul_le_mul_of_nonneg_right
            (by decide : (16^4*5*553^6:ℤ) ≤ 1024*243*11^16)
            (by positivity : 0 ≤ C*m^12*W^6)]
  have w : W = D*N := width
  rw [w,mul_pow] at raw
  apply lt_of_mul_lt_mul_right _ (pow_nonneg dp.le 6)
  nlinarith only [raw]

/-- With the full sixth-power credit, the squared height is strictly
below the cube of the normalized root width. -/
theorem squared_of_exact_credit {g : Grid ℤ} (hg : SortedRootGrid g) {D N : ℤ}
    (dp : 0 < D) (width : g 2 2-g 0 0 = D*N)
    (credit : D^6 ∣ minor g) : (g 2 2)^2 < N^3 := by
  have nz : 0 < N := by
    have h : g 0 0 < g 2 2 := (hg.2.2.1 0 (by decide : (0:Fin 3) < 2)).trans
      (hg.2.2.2.1 2 (by decide))
    exact pos_of_mul_pos_right (width ▸ sub_pos.mpr h) dp.le
  have h := quartic_of_credit (C := 1) hg dp (by decide) width (by simpa using credit)
  by_contra! contra
  nlinarith only [h, pow_le_pow_left₀ (pow_nonneg nz.le 3) contra 2]

#print axioms rectangle_bound
#print axioms quartic_of_credit
#print axioms squared_of_exact_credit

end OMA.SemiMagicCubes.WholeSquareAffineMinorUnitHeight
