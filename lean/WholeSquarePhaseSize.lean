import WholeSquareRepeatedPhaseHeight

/-! Size estimates for the three common norm contents and the three
least common multiples of pairwise ordinary step contents. -/
namespace OMA.SemiMagicCubes.WholeSquarePhaseSize

open ResearchClaims WholeSquareSplitPhase WholeSquareMixedResidualHeight
open WholeSquareLineContentHeight (allRootSteps rootStepProduct)
open MixedGapObstruction (quad)
open scoped BigOperators

def normCertificate (g : Grid ℤ) : ℤ := ∏ r, normContent g r

def pairStepContent (a b c : ℤ) : ℤ := lcm (gcd a b) (lcm (gcd a c) (gcd b c))

def stepContent (g : Grid ℤ) (r : Fin 3) : ℤ :=
  pairStepContent (verticalStep g r 0) (verticalStep g r 1) (verticalStep g r 2)

def stepCertificate (g : Grid ℤ) : ℤ := ∏ r, stepContent g r

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

private theorem largest {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem step_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < verticalStep g r j := sub_pos.mpr (hg.2.2.2.1 j (pair_order r))

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = g (indexPair r).2 j^3-g (indexPair r).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]

private theorem norm_dvd (g : Grid ℤ) (r j : Fin 3) : normContent g r ∣ rowNorm g r j := by
  fin_cases j
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

private theorem norm_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < rowNorm g r j := by
  have x := hg.2.1 (indexPair r).1 j
  have y := hg.2.1 (indexPair r).2 j
  unfold rowNorm quad
  positivity

private theorem norm_nonneg (g : Grid ℤ) (r : Fin 3) : 0 ≤ normContent g r := by
  unfold normContent
  positivity

private theorem norm_le_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    normContent g r ≤ SixGaps.gap g r := by
  have l := Int.le_of_dvd (norm_pos hg r 0) (norm_dvd g r 0)
  have h : SixGaps.gap g r = verticalStep g r 0*rowNorm g r 0 := by
    rw [gap_at hg r 0]
    unfold verticalStep rowNorm quad
    ring
  rw [h]
  exact l.trans (by
    have a := mul_le_mul_of_nonneg_right (show 1≤verticalStep g r 0 from step_pos hg r 0)
      (norm_pos hg r 0).le
    simpa using a)

private theorem horizontal_width {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    g i 2-g i 0 ≤ g 0 2-g 0 0 := by
  rcases eq_or_lt_of_le (Fin.zero_le i) with e | lt
  · rw [← e]
  · have h := mixed_difference_pos (g 0 0) (g 0 2) (g i 0) (g i 2)
      (hg.2.1 0 0) (hg.2.2.1 0 (by decide)) (hg.2.2.2.1 0 lt)
      (by linarith only [AxialSearch.rectangle hg 0 i 0 2])
    linarith only [h]

private theorem vertical_square {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (g 0 2-g 0 0)^2 < SixGaps.gap g r := by
  have a : 0 ≤ g 0 2-g 0 0 := sub_nonneg.mpr (hg.2.2.1 0 (by decide : (0:Fin 3)<2)).le
  have b : g 0 2-g 0 0 ≤ g (indexPair r).2 2 := by
    linarith only [hg.2.1 0 0, (hg.2.2.2.1 2).monotone (Fin.zero_le (indexPair r).2)]
  rw [gap_at hg r 2]
  exact (pow_le_pow_left₀ a b 2).trans_lt
    (AxialSearch.square_lt_cube_gap (hg.2.1 _ _) (hg.2.2.2.1 2 (pair_order r)))

private theorem all_le_one_product {f : Fin 3 → ℤ} {r : Fin 3} {b : ℤ}
    (nonneg : ∀ i, 0≤f i) (bp : 0≤b) (bound : ∀ i ≠ r, f i≤b) :
    (∏ i, f i) ≤ f r*b^2 := by
  have l (i j : Fin 3) (hi : i≠r) (hj : j≠r) :
      f i*f j ≤ b^2 := (mul_le_mul (bound i hi) (bound j hj) (nonneg j) bp).trans_eq (by ring)
  fin_cases r
  · rw [Fin.prod_univ_three, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l 1 2 (by decide) (by decide)) (nonneg _)
  · rw [Fin.prod_univ_three, mul_comm (f 0) (f 1), mul_assoc]
    exact mul_le_mul_of_nonneg_left (l 0 2 (by decide) (by decide)) (nonneg _)
  · rw [Fin.prod_univ_three, mul_comm (f 0*f 1)]
    exact mul_le_mul_of_nonneg_left (l 0 1 (by decide) (by decide)) (nonneg _)

theorem norm_horizontal {g : Grid ℤ} (hg : SortedRootGrid g) (s : Fin 3) :
    normCertificate g < 27*(SixGaps.gap (SixGaps.transpose g) s)^3 := by
  let j := (indexPair s).1
  let l := (indexPair s).2
  let H := SixGaps.gap (SixGaps.transpose g) s
  have sq (i : Fin 3) : (g i l)^2 < H := by
    have h := AxialSearch.square_lt_cube_gap (hg.2.1 i j) (hg.2.2.1 i (pair_order s))
    change (g i l)^2 < g 0 l^3-g 0 j^3
    linarith only [h,AxialSearch.rectangle hg 0 i j l]
  have local_bound (r : Fin 3) : normContent g r < 3*H := by
    let a := g (indexPair r).1 l
    let b := g (indexPair r).2 l
    have dp := Int.le_of_dvd (norm_pos hg r l) (norm_dvd g r l)
    have h : rowNorm g r l ≤ 3*b^2 := by
      have ap : 0<a := hg.2.1 _ _
      have bp : 0<b := hg.2.1 _ _
      have ab : a≤b := (hg.2.2.2.1 l (pair_order r)).le
      change a^2+a*b+b^2 ≤ 3*b^2
      nlinarith only [pow_le_pow_left₀ ap.le ab 2,mul_le_mul_of_nonneg_right ab bp.le]
    exact (dp.trans h).trans_lt (by linarith only [sq (indexPair r).2])
  calc
    normCertificate g < ∏ _r : Fin 3, 3*H := by
      unfold normCertificate
      apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
      · intro r _
        unfold normContent
        exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (norm_pos hg r 0).ne'
      · exact fun r _ => local_bound r
    _ = _ := by rw [Fin.prod_univ_three]; ring

private theorem norm_difference_bound {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    normContent g r ≤ 6*g 2 2*(g 0 2-g 0 0) := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let x := g i 0
  let y := g k 0
  let X := g i 2
  let Y := g k 2
  let W := g 0 2-g 0 0
  let Z := g 2 2
  have a : X+x+Y≤3*Z := by linarith only [largest hg i 2,largest hg i 0,largest hg k 2]
  have b : Y+y+x≤3*Z := by linarith only [largest hg k 2,largest hg k 0,largest hg i 0]
  have A := mul_le_mul a (horizontal_width hg i)
    (sub_nonneg.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<2)).le)
    (by have z := hg.2.1 2 2; positivity : 0≤3*Z)
  have B := mul_le_mul b (horizontal_width hg k)
    (sub_nonneg.mpr (hg.2.2.1 k (by decide : (0:Fin 3)<2)).le)
    (by have z := hg.2.1 2 2; positivity : 0≤3*Z)
  have le := Int.le_of_dvd (sub_pos.mpr (norm_strictMono hg r (by decide : (0:Fin 3)<2)))
    (dvd_sub (norm_dvd g r 2) (norm_dvd g r 0))
  apply le.trans
  change quad X Y - quad x y ≤ 6*Z*W
  unfold quad
  change (X+x+Y)*(X-x) ≤ 3*Z*W at A
  change (Y+y+x)*(Y-y) ≤ 3*Z*W at B
  nlinarith only [A,B]

theorem norm_vertical {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    normCertificate g < 36*(g 2 2)^2*(SixGaps.gap g r)^2 := by
  let H := SixGaps.gap g r
  let Z := g 2 2
  let W := g 0 2-g 0 0
  have hp := (ResidualGapProduct.gap_pos hg r).1
  have zp : 0<Z := hg.2.1 2 2
  have wp : 0<W := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have bound := all_le_one_product (r := r) (norm_nonneg g)
    (show 0≤6*Z*W by positivity) (fun i _ => norm_difference_bound hg i)
  calc
    normCertificate g ≤ normContent g r*(6*Z*W)^2 := bound
    _ ≤ H*(6*Z*W)^2 := mul_le_mul_of_nonneg_right (norm_le_gap hg r) (sq_nonneg _)
    _ = (36*Z^2*H)*W^2 := by ring
    _ < (36*Z^2*H)*H := mul_lt_mul_of_pos_left (vertical_square hg r) (by positivity)
    _ = _ := by ring

/-- Two copies of the median step content fit in the product of the
three steps. One copy divides the lcm of the first two steps and the
other divides their gcd times the third step. -/
theorem pair_step_square_dvd {a b c : ℤ} (ha : 0<a) (hb : 0<b) :
    (pairStepContent a b c)^2 ∣ a*b*c := by
  have x : pairStepContent a b c ∣ lcm a b :=
    lcm_dvd ((gcd_dvd_left a b).trans (dvd_lcm_left a b))
      (lcm_dvd ((gcd_dvd_left a c).trans (dvd_lcm_left a b))
        ((gcd_dvd_left b c).trans (dvd_lcm_right a b)))
  have y : pairStepContent a b c ∣ gcd a b*c :=
    lcm_dvd (dvd_mul_right _ _)
      (lcm_dvd (dvd_mul_of_dvd_right (gcd_dvd_right a c) _)
        (dvd_mul_of_dvd_right (gcd_dvd_right b c) _))
  have z : gcd a b*lcm a b=a*b := by
    rw [← Int.coe_gcd,← Int.coe_lcm]
    have h := congrArg (fun m : ℕ => (m : ℤ)) (Int.gcd_mul_lcm a b)
    simpa only [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos ha,abs_of_pos hb] using h
  rw [sq,show a*b*c=lcm a b*(gcd a b*c) by rw [← z]; ring]
  exact mul_dvd_mul x y

private theorem local_step_square {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (stepContent g r)^2 ∣ ∏ j, verticalStep g r j := by
  rw [Fin.prod_univ_three]
  exact pair_step_square_dvd (step_pos hg r 0) (step_pos hg r 1)

theorem step_square_dvd (g : Grid ℤ) (hg : SortedRootGrid g) :
    (stepCertificate g)^2 ∣ allRootSteps g := by
  unfold stepCertificate
  rw [← Finset.prod_pow]
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ fun r _ => local_step_square hg r
  rw [show (∏ r : Fin 3, ∏ j : Fin 3, verticalStep g r j)=allRootSteps g by
    simp only [Fin.prod_univ_three,allRootSteps,rootStepProduct,verticalStep]
    rfl] at h
  exact h

theorem step_vertical {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (stepCertificate g)^2 < SixGaps.gap g r*(g 2 2)^6 := by
  let Z := g 2 2
  let H := SixGaps.gap g r
  have zp : 0<Z := hg.2.1 _ _
  have hle (s : Fin 3) : (stepContent g s)^2 ≤ ∏ j, verticalStep g s j :=
    Int.le_of_dvd (Finset.prod_pos fun j _ => step_pos hg s j) (local_step_square hg s)
  have small (s : Fin 3) : (stepContent g s)^2 ≤ Z^3 := by
    apply (hle s).trans
    calc
      (∏ j, verticalStep g s j) ≤ ∏ _j : Fin 3, Z := by
        apply Finset.prod_le_prod
        · exact fun j _ => (step_pos hg s j).le
        · intro j _
          unfold verticalStep
          linarith only [largest hg (indexPair s).2 j,hg.2.1 (indexPair s).1 j]
      _ = _ := by rw [Fin.prod_univ_three]; ring
  have main (j : Fin 3) : (verticalStep g r j)^3 < H := by
    have a := hg.2.1 (indexPair r).1 j
    have b := hg.2.1 (indexPair r).2 j
    have sp := step_pos hg r j
    change 0<g (indexPair r).2 j-g (indexPair r).1 j at sp
    rw [show H= _ from gap_at hg r j]
    unfold verticalStep
    nlinarith only [mul_pos (mul_pos a b) sp]
  have hsmall : (stepContent g r)^2 < H := by
    apply (hle r).trans_lt
    have hp := (ResidualGapProduct.gap_pos hg r).1
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [← Finset.prod_pow]
    calc
      (∏ j : Fin 3, (verticalStep g r j)^3) < ∏ _j : Fin 3, H := by
        apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
        · exact fun j _ => pow_pos (step_pos hg r j) 3
        · exact fun j _ => main j
      _ = _ := by rw [Fin.prod_univ_three]; ring
  have charge := all_le_one_product (f := fun s => (stepContent g s)^2) (r := r)
    (fun s => sq_nonneg _) (show 0≤Z^3 by positivity) (fun s _ => small s)
  calc
    (stepCertificate g)^2 ≤ (stepContent g r)^2*(Z^3)^2 := by
      rw [stepCertificate,← Finset.prod_pow]
      exact charge
    _ < H*(Z^3)^2 := mul_lt_mul_of_pos_right hsmall (by positivity)
    _ = _ := by ring

theorem all_steps_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    64*allRootSteps g ≤ (g 2 0-g 0 0)^9 := by
  let W := g 2 0-g 0 0
  have width (j : Fin 3) : g 2 j-g 0 j≤W :=
    horizontal_width (AxialSearch.transpose_grid hg) j
  have each (j : Fin 3) :
      4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) ≤ W^3 := by
    let a := g 1 j-g 0 j
    let b := g 2 j-g 1 j
    have ap : 0<a := sub_pos.mpr (hg.2.2.2.1 j (by decide))
    have bp : 0<b := sub_pos.mpr (hg.2.2.2.1 j (by decide))
    have s : g 2 j-g 0 j=a+b := by dsimp [a,b]; ring
    have bound : 4*(a*b)≤(a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
    rw [s]
    change 4*(a*(a+b)*b)≤W^3
    calc
      _ = (4*(a*b))*(a+b) := by ring
      _ ≤ (a+b)^2*(a+b) := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = (a+b)^3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by rw [← s]; exact width j) 3
  have p (j : Fin 3) : 0≤4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) := by
    have a := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<1))
    have b := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<2))
    have c := sub_pos.mpr (hg.2.2.2.1 j (by decide : (1:Fin 3)<2))
    positivity
  calc
    64*allRootSteps g = ∏ j : Fin 3, 4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) := by
      simp only [allRootSteps,rootStepProduct,Fin.prod_univ_three]
      ring
    _ ≤ ∏ _j : Fin 3, W^3 :=
      Finset.prod_le_prod (fun j _ => p j) (fun j _ => each j)
    _ = _ := by rw [Fin.prod_univ_three]; ring
theorem all_steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<allRootSteps g := by
  unfold allRootSteps rootStepProduct
  have h (i k : Fin 3) (ik : i<k) : 0<∏ j, (g k j-g i j) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j ik)
  exact mul_pos (mul_pos (h 0 1 (by decide)) (h 0 2 (by decide))) (h 1 2 (by decide))

theorem step_horizontal {g : Grid ℤ} (hg : SortedRootGrid g) (s : Fin 3) :
    4096*(stepCertificate g)^4 < (SixGaps.gap (SixGaps.transpose g) s)^9 := by
  let H := SixGaps.gap (SixGaps.transpose g) s
  let W := g 2 0-g 0 0
  have wp : 0<W := sub_pos.mpr (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2))
  have h64 : 64*(stepCertificate g)^2 ≤ W^9 :=
    (mul_le_mul_of_nonneg_left (Int.le_of_dvd (all_steps_pos hg) (step_square_dvd g hg))
      (by decide)).trans (all_steps_width hg)
  have sq : W^2 < H := vertical_square (AxialSearch.transpose_grid hg) s
  calc
    _ = (64*(stepCertificate g)^2)^2 := by ring
    _ ≤ (W^9)^2 := pow_le_pow_left₀ (by positivity) h64 2
    _ = (W^2)^9 := by ring
    _ < _ := pow_lt_pow_left₀ sq (sq_nonneg _) (by decide)

private theorem axial_pair {g : Grid ℤ} {H : ℤ} (axis : WholeSquarePrimitiveFiniteness.Axial g H) :
    (∃ r, H=SixGaps.gap g r) ∨ (∃ s, H=SixGaps.gap (SixGaps.transpose g) s) := by
  obtain ⟨j,k,jk,h | h⟩ := axis
  · obtain ⟨t,tj⟩ := (by decide : ∀ j k : Fin 3, j<k → ∃ t, indexPair t=(j,k)) j k jk
    exact Or.inr ⟨t,by rw [h,SixGaps.gap,tj]; rfl⟩
  · obtain ⟨t,tj⟩ := (by decide : ∀ j k : Fin 3, j<k → ∃ t, indexPair t=(j,k)) j k jk
    exact Or.inl ⟨t,by rw [h,SixGaps.gap,tj]⟩

theorem norm_axial {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) : (normCertificate g)^2 < 9*H^7 := by
  let Z := g 2 2
  have bound := (WholeSquareSharpAxialGap.axial_bound hg axis).2.trans
    (WholeSquareSharpAxialGap.axial_bound hg axis).1
  have hp : 0<H := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    (show (0:ℤ)^3<H^3 by have z := hg.2.1 2 2; nlinarith only [bound,pow_pos z 4])
  have np : 0≤normCertificate g := Finset.prod_nonneg fun r _ => norm_nonneg g r
  have large : 81≤H := by
    by_contra! h
    have h₁ := pow_le_pow_left₀ (by decide : (0:ℤ)≤9) (WholeSquareSharpAxialGap.nine_le_largest hg) 4
    have h₂ := pow_le_pow_left₀ hp.le h.le 3
    nlinarith only [h₁,h₂,bound]
  rcases axial_pair axis with ⟨r,e⟩ | ⟨s,e⟩
  · have h := norm_vertical hg r
    rw [← e] at h
    calc
      _ < (36*Z^2*H^2)^2 := pow_lt_pow_left₀ h np (by decide)
      _ = 1296*Z^4*H^4 := by ring
      _ ≤ (9*600*Z^4)*H^4 := by
        have p := mul_nonneg (show 0≤Z^4 by positivity) (show 0≤H^4 by positivity)
        nlinarith only [p]
      _ < _ := by
        have h := mul_lt_mul_of_pos_right bound (show 0<9*H^4 by positivity)
        nlinarith only [h]
  · have h := norm_horizontal hg s
    rw [← e] at h
    calc
      _ < (27*H^3)^2 := pow_lt_pow_left₀ h np (by decide)
      _ = (9*H^6)*81 := by ring
      _ ≤ (9*H^6)*H := mul_le_mul_of_nonneg_left large (by positivity)
      _ = _ := by ring

theorem step_axial {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) : 4096*(stepCertificate g)^4 < H^11 := by
  let Z := g 2 2
  have bound := (WholeSquareSharpAxialGap.axial_bound hg axis).2.trans
    (WholeSquareSharpAxialGap.axial_bound hg axis).1
  have zp : 0<Z := hg.2.1 2 2
  have hp : 0<H := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    (show (0:ℤ)^3<H^3 by nlinarith only [bound,pow_pos zp 4])
  rcases axial_pair axis with ⟨r,e⟩ | ⟨s,e⟩
  · have sv := step_vertical hg r
    rw [← e] at sv
    have h := pow_lt_pow_left₀ bound (show 0≤600*Z^4 by positivity) (by decide : 3≠0)
    calc
      _ = 4096*((stepCertificate g)^2)^2 := by ring
      _ < 4096*(H*Z^6)^2 := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ sv (sq_nonneg _) (by decide)) (by decide)
      _ ≤ H^2*(600*Z^4)^3 := by nlinarith only [mul_nonneg (sq_nonneg H) (pow_nonneg zp.le 12)]
      _ < H^2*(H^3)^3 := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by ring
  · have sh := step_horizontal hg s
    rw [← e] at sh
    exact sh.trans_le (pow_le_pow_right₀ (show 1≤H from hp) (by decide))

#print axioms norm_horizontal
#print axioms norm_vertical
#print axioms pair_step_square_dvd
#print axioms step_square_dvd
#print axioms all_steps_width
#print axioms step_horizontal
#print axioms step_vertical
#print axioms norm_axial
#print axioms step_axial

end OMA.SemiMagicCubes.WholeSquarePhaseSize
