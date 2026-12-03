import WholeSquarePredictionFrames

/-! Retain the four complementary axial gaps in each determinant estimate. -/
namespace OMA.SemiMagicCubes.WholeSquarePredictionWeights

open ResearchClaims WholeSquareMixedMinor WholeSquarePredictionFrames
open scoped BigOperators

def weight (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  (∏ k ∈ Finset.univ.erase i, SixGaps.gap g k) *
    ∏ k ∈ Finset.univ.erase j, SixGaps.gap (SixGaps.transpose g) k

theorem weight_factor (g : Grid ℤ) (i j : Fin 3) :
    (SixGaps.gap g i * SixGaps.gap (SixGaps.transpose g) j) * weight g i j = SixGaps.gapProduct g := by
  unfold weight SixGaps.gapProduct
  rw [show ∀ a b c d : ℤ, (a*b)*(c*d) = (a*c)*(b*d) by intros; ring]
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

private theorem cube_gap_le {a b Z : ℤ} (ap : 0 ≤ a) (ab : a ≤ b) (bZ : b ≤ Z) :
    b^3-a^3 ≤ 3*Z^2*(b-a) := by
  have az := ab.trans bZ
  have bp := ap.trans ab
  have zp := bp.trans bZ
  have h : b^2+b*a+a^2 ≤ 3*Z^2 := by
    nlinarith only [pow_le_pow_left₀ ap az 2, pow_le_pow_left₀ bp bZ 2,
      mul_le_mul bZ az ap zp]
  calc
    _ = (b^2+b*a+a^2)*(b-a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ab)

theorem cube_gap_ge {m a b : ℤ} (mp : 0 ≤ m) (ma : m ≤ a) (ab : a ≤ b) :
    3*m^2*(b-a) ≤ b^3-a^3 := by
  have ap := mp.trans ma
  have mb := ma.trans ab
  have fact : 3*m^2 ≤ b^2+b*a+a^2 := by
    nlinarith only [pow_le_pow_left₀ mp ma 2,pow_le_pow_left₀ mp mb 2,
      mul_le_mul mb ma mp (ap.trans ab)]
  calc
    _ ≤ (b^2+b*a+a^2)*(b-a) := mul_le_mul_of_nonneg_right fact (sub_nonneg.mpr ab)
    _ = _ := by ring

private theorem rectangle {m a b c d Z : ℤ} (mp : 0 < m) (ma : m ≤ a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (dz : d ≤ Z) (eq : a^3+d^3=b^3+c^3) :
    2*m*((b^3-a^3)*(c^3-a^3)) ≤ 21*Z^6*(b+c-a-d) ∧
      9*m^5*(b+c-a-d) < 2*((b^3-a^3)*(c^3-a^3)) := by
  let s := b+c-a
  let T := s-d
  let P := (b-a)*(c-a)
  have ap := mp.trans_le ma
  have bp := ap.trans ab
  have cp := ap.trans ac
  have dp := bp.trans bd
  have zp := dp.trans_le dz
  have tp : 0 < T := mixed_difference_pos a b c d ap ab ac eq
  have sp : 0 < s := by dsimp [s]; omega
  have sz : s ≤ 2*Z := by dsimp [s]; omega
  have pp : 0 < P := mul_pos (sub_pos.mpr ab) (sub_pos.mpr ac)
  have fact : T*(s^2+s*d+d^2)=3*P*(b+c) := by dsimp [T,s,P]; linear_combination -eq
  have cap : s^2+s*d+d^2 ≤ 7*Z^2 := by
    nlinarith only [pow_le_pow_left₀ sp.le sz 2, mul_le_mul sz dz dp.le (by positivity),
      pow_le_pow_left₀ dp.le dz 2]
  have bilinear : 6*m*P ≤ 7*Z^2*T := by
    have lo := mul_le_mul_of_nonneg_left (show 2*m ≤ b+c by omega) (show 0 ≤ 3*P by positivity)
    have hi := mul_le_mul_of_nonneg_left cap tp.le
    nlinarith only [lo,hi,fact]
  have cm := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have axis : (b^3-a^3)*(c^3-a^3) ≤ 9*Z^4*P := by
    have h := mul_le_mul (cube_gap_le ap.le ab.le (bd.le.trans dz))
      (cube_gap_le ap.le ac.le (cd.le.trans dz)) (sub_nonneg.mpr (cm ac).le)
      (show 0 ≤ 3*Z^2*(b-a) by positivity)
    dsimp [P]
    nlinarith only [h]
  have Lo := mul_le_mul_of_nonneg_left axis (show 0 ≤ 2*m by positivity)
  have Hi := mul_le_mul_of_nonneg_left bilinear (show 0 ≤ 3*Z^4 by positivity)
  change 2*m*((b^3-a^3)*(c^3-a^3)) ≤ 21*Z^6*T ∧
    9*m^5*T < 2*((b^3-a^3)*(c^3-a^3))
  refine ⟨by nlinarith only [Lo,Hi],?_⟩
  have prod := mul_le_mul (cube_gap_ge mp.le ma ab.le) (cube_gap_ge mp.le ma ac.le)
    (by positivity : 0 ≤ 3*m^2*(c-a)) (sub_nonneg.mpr (cm ab).le)
  have far := WholeSquareCoupledSecants.rectangle_mixed_upper ap ab ac bd eq
  have near : m*T < 2*P := (mul_le_mul_of_nonneg_right (ma.trans (ab.trans bd).le) tp.le).trans_lt far
  dsimp only [P] at near
  nlinarith only [prod,mul_lt_mul_of_pos_left near (show 0 < 9*m^4 by positivity)]

private theorem coeff_credit {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    let area := SixGaps.gap g i*SixGaps.gap (SixGaps.transpose g) j
    2*g 0 0*area ≤ 21*(g 2 2)^6*coeff g i j ∧ 9*(g 0 0)^5*coeff g i j < 2*area := by
  let r := (indexPair i).1
  let R := (indexPair i).2
  let c := (indexPair j).1
  let C := (indexPair j).2
  have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
  have hr : r < R := ord i
  have hc : c < C := ord j
  have rr : g 0 0 ≤ g r c := ((hg.2.2.2.1 0).monotone (Fin.zero_le r)).trans
    ((hg.2.2.1 r).monotone (Fin.zero_le c))
  have rz : g R C ≤ g 2 2 := ((hg.2.2.1 R).monotone (Fin.le_last C)).trans
    ((hg.2.2.2.1 2).monotone (Fin.le_last R))
  have e : g r c^3+g R C^3=g r C^3+g R c^3 := by
    linarith only [AxialSearch.rectangle hg r R c C]
  have a : SixGaps.gap g i=g R c^3-g r c^3 := by
    change g R 0^3-g r 0^3=_
    linarith only [AxialSearch.rectangle hg r R 0 c]
  have b : SixGaps.gap (SixGaps.transpose g) j=g r C^3-g r c^3 := by
    change g 0 C^3-g 0 c^3=_
    linarith only [AxialSearch.rectangle hg 0 r c C]
  dsimp only
  rw [a,b,mul_comm (g R c^3-g r c^3)]
  exact rectangle (hg.2.1 0 0) rr (hg.2.2.1 r hc) (hg.2.2.2.1 c hr)
    (hg.2.2.2.1 C hr) (hg.2.2.1 R hc) rz e

/-- The area and complementary weight cancel as a pair on every scale.
Only the gcd that reduces the mixed coefficient can distinguish the charts
beyond the two extreme root factors. -/
theorem weighted_coefficient {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    let m := g 0 0
    let Z := g 2 2
    let D := SixGaps.gapProduct g
    let TQ := coeff g i j*weight g i j
    2*m*D ≤ 21*Z^6*TQ ∧ 9*m^5*TQ < 2*D := by
  let Q := weight g i j
  have qp : 0 < Q := mul_pos (Finset.prod_pos fun k _ => (ResidualGapProduct.gap_pos hg k).1)
    (Finset.prod_pos fun k _ => (ResidualGapProduct.gap_pos hg k).2)
  obtain ⟨low,high⟩ := coeff_credit hg i j
  have a := mul_le_mul_of_nonneg_right low qp.le
  have b := mul_lt_mul_of_pos_right high qp
  dsimp only
  rw [←weight_factor g i j]
  constructor <;> nlinarith only [a,b]

/-- A full grid must pay the four omitted cube-gap factors in every
complementary determinant chart. -/
theorem weighted_floor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    162*(g 0 0)^17 < 35*(g 2 2)^6*(den g i j : ℤ)*weight g i j := by
  let m := g 0 0
  let Z := g 2 2
  let T := coeff g i j
  let G : ℤ := Int.gcd T (minor g)
  let B : ℤ := den g i j
  let Q := weight g i j
  have mp : 0 < m := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have tp : 0 < T := by
    have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
    exact lt_of_lt_of_le (by decide) (SpreadHeight.rectangle_mixed_at_least_six hg (ord i) (ord j))
  have gp : 0 < G := by dsimp [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) tp.ne'
  have qp : 0 < Q := mul_pos (Finset.prod_pos fun k _ => (ResidualGapProduct.gap_pos hg k).1)
    (Finset.prod_pos fun k _ => (ResidualGapProduct.gap_pos hg k).2)
  have ge : G ≤ minor g := Int.le_of_dvd (minor_pos_int hg) (Int.gcd_dvd_right T (minor g))
  have fac : B*G=T := by
    have h := Nat.div_mul_cancel (Nat.gcd_dvd_left T.natAbs (minor g).natAbs)
    change (den g i j)*Int.gcd T (minor g)=T.natAbs at h
    have e := congrArg (fun x : ℕ => (x:ℤ)) h
    simp only [Nat.cast_mul] at e
    change B*G=(T.natAbs:ℤ) at e
    rwa [Int.natAbs_of_nonneg tp.le] at e
  have step : 2*m*SixGaps.gapProduct g ≤ 21*Z^6*T*Q := by
    have h := (weighted_coefficient hg i j).1
    nlinarith only [h]
  have lower := mul_lt_mul_of_pos_left (magnitude_int hg).1 (show 0 < 2*m by positivity)
  have save : 486*m^17*G < 105*Z^6*T*Q := by
    have h := mul_le_mul_of_nonneg_left ge (show 0 ≤ 486*m^17 by positivity)
    nlinarith only [h,lower,step]
  rw [←fac] at save
  change 162*m^17 < 35*Z^6*B*Q
  apply lt_of_mul_lt_mul_right (a := 3*G) _ (by positivity)
  nlinarith only [save]

private theorem pair_prod_le (f : Fin 3 → ℤ) (i : Fin 3)
    (pos : ∀ k, 0 ≤ f k) (joint : f 1=f 0+f 2) :
    (∏ k ∈ Finset.univ.erase i, f k) ≤ (f 1)^2 := by
  have mono : ∀ k, f k ≤ f 1 := by
    intro k
    have a := pos 0
    have b := pos 2
    fin_cases k
    · change f 0 ≤ f 1
      linarith only [b,joint]
    · exact le_rfl
    · change f 2 ≤ f 1
      linarith only [a,joint]
  have h := Finset.prod_le_prod (s := Finset.univ.erase i) (fun k _ => pos k) (fun k _ => mono k)
  have sz : (Finset.univ.erase i).card=2 := by simp
  simpa only [Finset.prod_const,sz] using h

/-- Even perfect reduction of one denominator pays only the square of
the product of the two outer cube spans. -/
theorem weighted_outer_floor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    162*(g 0 0)^17 < 35*(g 2 2)^6*(den g i j : ℤ)*
      ((SixGaps.gap g 1)*(SixGaps.gap (SixGaps.transpose g) 1))^2 := by
  have jn (f : Grid ℤ) : SixGaps.gap f 1 = SixGaps.gap f 0+SixGaps.gap f 2 := by
    simp [SixGaps.gap,indexPair]
  have h := pair_prod_le (SixGaps.gap g) i (fun k => (ResidualGapProduct.gap_pos hg k).1.le) (jn g)
  have v := pair_prod_le (SixGaps.gap (SixGaps.transpose g)) j
    (fun k => (ResidualGapProduct.gap_pos hg k).2.le) (jn (SixGaps.transpose g))
  have f : weight g i j ≤ ((SixGaps.gap g 1)*(SixGaps.gap (SixGaps.transpose g) 1))^2 := by
    rw [mul_pow]
    exact mul_le_mul h v (Finset.prod_nonneg fun k _ => (ResidualGapProduct.gap_pos hg k).2.le) (sq_nonneg _)
  exact (weighted_floor hg i j).trans_le (mul_le_mul_of_nonneg_left f (by positivity))

#print axioms weight_factor
#print axioms weighted_coefficient
#print axioms weighted_floor
#print axioms weighted_outer_floor

end OMA.SemiMagicCubes.WholeSquarePredictionWeights
