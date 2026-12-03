import WholeSquareWideArithmetic

/-! A contrast of the two first gaps gives a signed integer remainder.
Bounded cancellation of the far chord terms gives an absolute height cap. -/
namespace OMA.SemiMagicCubes.WholeSquareWideArithmetic

open ResearchClaims WholeSquareFarArmSteps

private theorem cube_mono' : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem cube_contrast {b c : ℤ} (bp : 0 < b) (cp : 0 < c) (ne : b ≠ c) :
    |b-c| *(max b c)^2 < |b^3-c^3| := by
  rcases lt_or_gt_of_ne ne with bc | cb
  · rw [abs_of_neg (sub_neg.mpr bc),max_eq_right bc.le,abs_of_neg (sub_neg.mpr (cube_mono' bc))]
    simpa only [neg_sub] using (gap_bounds bp bc).1
  · rw [abs_of_pos (sub_pos.mpr cb),max_eq_left cb.le,abs_of_pos (sub_pos.mpr (cube_mono' cb))]
    exact (gap_bounds cp cb).1

def sumH (g : Grid ℤ) : ℤ := farH g 0+farH g 1
def sumV (g : Grid ℤ) : ℤ := farV g 0+farV g 1

def contrast (g : Grid ℤ) : ℤ :=
  3*(stepH g 0 1*(sumH g)^2-stepV g 0 1*(sumV g)^2)+(stepH g 0 1)^3-(stepV g 0 1)^3

theorem contrast_eq (g : Grid ℤ) :
    contrast g = 4*(gapH g 0 1-gapV g 0 1) := by
  unfold contrast sumH sumV gapH gapV stepH stepV
  ring

/-- Distinctness in the small corner and the ninth cube force a
superlinear absolute value of the two-arm contrast. -/
theorem contrast_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    16*(min (stepH g 0 1) (stepV g 0 1))^2*|g 0 1-g 1 0|^3*(height g)^4 <
      |contrast g|^3 := by
  let U := farH g 1
  let V := farV g 1
  let Z := height g
  let p := stepH g 0 1
  let q := stepV g 0 1
  let m := min p q
  let h := |g 0 1-g 1 0|
  let M := max (g 0 1) (g 1 0)
  have pp : 0 < p := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have qp : 0 < q := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have mp : 0 < m := lt_min pp qp
  have up : 0 ≤ U := (hg.2.1 2 1).le
  have vp : 0 ≤ V := (hg.2.1 1 2).le
  have zp : 0 ≤ Z := (hg.2.1 2 2).le
  have n : Z^3 ≤ U^3+V^3 := by
    rw [ninth_cube hg 1 1]
    exact le_add_of_nonneg_right (pow_nonneg (hg.2.1 1 1).le 3)
  have e : Z^2 ≤ U^2+V^2 := by
    rcases le_total V U with a | b
    · linarith only [squared_ninth vp a zp n,sq_nonneg V]
    · have n' : Z^3 ≤ V^3+U^3 := by rwa [add_comm]
      linarith only [squared_ninth up b zp n',sq_nonneg U]
  have weighted : m*Z^2 ≤ p*U^2+q*V^2 := calc
    _ ≤ m*(U^2+V^2) := mul_le_mul_of_nonneg_left e mp.le
    _ = m*U^2+m*V^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg _))
  have H : p*U^2 < gapH g 0 1 :=
    (gap_bounds (hg.2.1 2 0) (hg.2.2.1 2 (show (0:Fin 3)<1 by decide))).1
  have G : q*V^2 < gapV g 0 1 :=
    (gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide))).1
  have H' : gapH g 0 1 = g 0 1^3-g 0 0^3 := by
    unfold gapH farH
    linarith only [AxialSearch.rectangle hg 0 2 0 1]
  have G' : gapV g 0 1 = g 1 0^3-g 0 0^3 := by
    unfold gapV farV
    linarith only [AxialSearch.rectangle hg 0 1 0 2]
  have small : m*Z^2 < 2*M^3 := by
    have hb := cube_mono'.monotone (le_max_left (g 0 1) (g 1 0))
    have hc := cube_mono'.monotone (le_max_right (g 0 1) (g 1 0))
    change g 0 1^3 ≤ M^3 at hb
    change g 1 0^3 ≤ M^3 at hc
    linarith only [weighted,H,G,H',G',hb,hc,pow_pos (hg.2.1 0 0) 3]
  have ne : g 0 1 ≠ g 1 0 := by
    intro same
    have bad : (0 : Fin 3) = 1 := (hg.1 same).1
    exact (by decide : (0 : Fin 3) ≠ 1) bad
  have hi : h*M^2 < |gapH g 0 1-gapV g 0 1| := by
    rw [H',G',show g 0 1^3-g 0 0^3-(g 1 0^3-g 0 0^3) = g 0 1^3-g 1 0^3 by ring]
    exact cube_contrast (hg.2.1 0 1) (hg.2.1 1 0) ne
  have hn : 0 ≤ h := abs_nonneg _
  rw [contrast_eq,abs_mul,abs_of_nonneg (by decide : 0 ≤ (4:ℤ))]
  change 16*m^2*h^3*Z^4 < _
  calc
    _ = 16*h^3*(m*Z^2)^2 := by ring
    _ ≤ 16*h^3*(2*M^3)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small.le 2) (by positivity)
    _ = 64*(h*M^2)^3 := by ring
    _ < 64*|gapH g 0 1-gapV g 0 1|^3 := mul_lt_mul_of_pos_left (cube_mono' hi) (by decide)
    _ = _ := by ring

/-- The linear-size window for the contrast has a numerical height bound
with no geometric premise. -/
theorem height_of_linear_contrast {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (cap : |contrast g| ≤ C*height g) : 16*height g < C^3 := by
  let m := min (stepH g 0 1) (stepV g 0 1)
  let h := |g 0 1-g 1 0|
  let Z := height g
  have hp' : 0 < h := by
    apply abs_pos.mpr
    intro eq
    have bad : (0 : Fin 3) = 1 := (hg.1 (sub_eq_zero.mp eq)).1
    exact (by decide : (0 : Fin 3) ≠ 1) bad
  have mp : 1 ≤ m := le_min (sub_pos.mpr (hg.2.2.1 2 (by decide)))
    (sub_pos.mpr (hg.2.2.2.1 2 (by decide)))
  have a : 1 ≤ m^2 := one_le_pow₀ mp
  have b : 1 ≤ h^3 := one_le_pow₀ (show 1 ≤ h from hp')
  have low : 16*Z^4 ≤ 16*m^2*h^3*Z^4 := by
    have ab : 1 ≤ m^2*h^3 := one_le_mul_of_one_le_of_one_le a b
    nlinarith only [mul_le_mul_of_nonneg_right ab (show 0 ≤ 16*Z^4 by positivity)]
  have up := cube_mono'.monotone cap
  have e := low.trans_lt ((contrast_bound hg).trans_le up)
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (show 0 ≤ Z from (hg.2.1 2 2).le) 3)
  change 16*Z*Z^3 < C^3*Z^3
  calc
    _ = 16*Z^4 := by ring
    _ < (C*Z)^3 := e
    _ = _ := by ring

/-- For steps with a square ratio, a quarter-power window for the
integer difference of the two scaled center sums is bounded. -/
theorem height_of_square_resonance {g : Grid ℤ} (hg : SortedRootGrid g)
    {r s scale C : ℤ} (rp : 0 < r) (sp : 0 < s) (lp : 0 < scale)
    (pr : stepH g 0 1 = scale*r^2) (qs : stepV g 0 1 = scale*s^2)
    (near : (max 1 |r*sumH g-s*sumV g|)^4 ≤ C*height g) :
    16^4*height g < (6*scale*(r+s)+|(stepH g 0 1)^3-(stepV g 0 1)^3|)^12*C^3 := by
  let X := r*sumH g
  let Y := s*sumV g
  let L := max 1 |X-Y|
  let T := |(stepH g 0 1)^3-(stepV g 0 1)^3|
  let B := 6*scale*(r+s)+T
  let Z := height g
  have zp : 0 < Z := hg.2.1 2 2
  have L1 : 1 ≤ L := le_max_left _ _
  have Bp : 0 < B := by dsimp only [B,T]; positivity
  have hZ : sumH g ≤ 2*Z := by
    have h := (hg.2.2.1 2).monotone (show (0:Fin 3)≤2 by decide)
    have h' := (hg.2.2.1 2).monotone (show (1:Fin 3)≤2 by decide)
    dsimp [sumH,farH,Z,height]
    omega
  have vZ : sumV g ≤ 2*Z := by
    have h := (hg.2.2.2.1 2).monotone (show (0:Fin 3)≤2 by decide)
    have h' := (hg.2.2.2.1 2).monotone (show (1:Fin 3)≤2 by decide)
    dsimp [sumV,farV,Z,height]
    omega
  have plus : X+Y ≤ 2*(r+s)*Z := by
    dsimp only [X,Y]
    nlinarith only [mul_le_mul_of_nonneg_left hZ rp.le,mul_le_mul_of_nonneg_left vZ sp.le]
  have plus0 : 0 ≤ X+Y := by
    have h := add_pos (hg.2.1 2 0) (hg.2.1 2 1)
    have v := add_pos (hg.2.1 0 2) (hg.2.1 1 2)
    exact (add_pos (mul_pos rp h) (mul_pos sp v)).le
  have fact : contrast g = 3*scale*(X-Y)*(X+Y)+((stepH g 0 1)^3-(stepV g 0 1)^3) := by
    unfold contrast
    dsimp only [X,Y]
    rw [pr,qs]
    ring
  have cc : |contrast g| ≤ (B*L)*Z := calc
    _ ≤ |3*scale*(X-Y)*(X+Y)|+T := by rw [fact]; exact abs_add_le _ _
    _ = 3*scale*|X-Y| *(X+Y)+T := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg plus0,
        abs_of_nonneg lp.le,abs_of_nonneg (by decide : 0 ≤ (3:ℤ))]
    _ ≤ (3*scale*L)*(2*(r+s)*Z)+T*(L*Z) := by
      apply add_le_add
      · exact mul_le_mul
          (mul_le_mul_of_nonneg_left (le_max_right 1 |X-Y|) (by positivity))
          plus plus0 (by positivity)
      · have one : 1 ≤ L*Z := one_le_mul_of_one_le_of_one_le L1 zp
        exact le_mul_of_one_le_right (abs_nonneg _) one
    _ = _ := by dsimp only [B]; ring
  have hz := height_of_linear_contrast hg cc
  have large := pow_lt_pow_left₀ hz (by positivity : 0 ≤ 16*Z) (show (4:ℕ) ≠ 0 by decide)
  have near3 := cube_mono'.monotone near
  change (L^4)^3 ≤ (C*Z)^3 at near3
  change 16^4*Z < B^12*C^3
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 3)
  calc
    _ = (16*Z)^4 := by ring
    _ < ((B*L)^3)^4 := large
    _ = B^12*(L^4)^3 := by ring
    _ ≤ B^12*(C*Z)^3 := mul_le_mul_of_nonneg_left near3 (by positivity)
    _ = _ := by ring

#print axioms contrast_eq
#print axioms contrast_bound
#print axioms height_of_linear_contrast
#print axioms height_of_square_resonance

end OMA.SemiMagicCubes.WholeSquareWideArithmetic
