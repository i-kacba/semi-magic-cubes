import WholeSquareRepeatedPhase

/-! The shared norm product and the size of the repeated-phase content. -/
namespace OMA.SemiMagicCubes.WholeSquareRepeatedPhase

open ResearchClaims WholeSquareSplitPhase WholeSquareMixedResidualHeight
open WholeSquareRectangleContent (blockPair)
open MixedGapObstruction (quad)
open scoped BigOperators

theorem cross_product_cube {g : Grid ℤ} (hg : SortedRootGrid g)
    {E : Finset (Fin 3 × Fin 3)} (hne : E.Nonempty) {P : ℤ}
    (hd : P ∣ ∏ t ∈ E, crossMinor g t.1 t.2) :
    P^3 < ∏ t ∈ E, SixGaps.gap g t.1 * SixGaps.gap (SixGaps.transpose g) t.2 := by
  have pos (t : Fin 3 × Fin 3) : 0 < crossMinor g t.1 t.2 := (cross_bounds hg t.1 t.2).1
  have le := Int.le_of_dvd (Finset.prod_pos fun t _ => pos t) hd
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  calc
    P^3 ≤ (∏ t ∈ E, crossMinor g t.1 t.2)^3 := cube.monotone le
    _ = ∏ t ∈ E, (crossMinor g t.1 t.2)^3 := by rw [Finset.prod_pow]
    _ < _ := Finset.prod_lt_prod_of_nonempty (fun t _ => pow_pos (pos t) 3)
      (fun t _ => (cross_bounds hg t.1 t.2).2.1) hne

theorem cross_unequal_bound {g : Grid ℤ} (hg : SortedRootGrid g) (r s : Fin 3) :
    let a := g (indexPair r).1 (indexPair s).1
    let G := SixGaps.gap g r
    let H := SixGaps.gap (SixGaps.transpose g) s
    27*a^6*(crossMinor g r s)^3 < (min G H)^3*max G H := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  let G := SixGaps.gap g r
  let H := SixGaps.gap (SixGaps.transpose g) s
  let M := crossMinor g r s
  have ap : 0 < a := hg.2.1 _ _
  have dp : 0 < d := hg.2.1 _ _
  have mp : 0 < M := (cross_bounds hg r s).1
  have gp : 0 < G := (ResidualGapProduct.gap_pos hg r).1
  have hp : 0 < H := (ResidualGapProduct.gap_pos hg s).2
  have vg : G = c^3-a^3 := by
    change g k 0^3-g i 0^3 = _
    linarith only [AxialSearch.rectangle hg i k 0 j]
  have hh : H = b^3-a^3 := by
    change g 0 l^3-g 0 j^3 = _
    linarith only [AxialSearch.rectangle hg 0 i j l]
  have corner : d^3 = a^3+G+H := by
    rw [vg,hh]
    linarith only [AxialSearch.rectangle hg i k j l]
  have basic : 3*(a*d)^2*M < G*H := (cross_bounds hg r s).2.2
  have cubed := pow_lt_pow_left₀ basic (by positivity) (by decide : 3 ≠ 0)
  have bound {u v : ℤ} (up : 0 < u) (ud : u ≤ d^3) (uv : u*v = G*H) :
      27*a^6*M^3 < v^3*u := by
    apply lt_of_mul_lt_mul_right (a := u^2) _ (sq_nonneg u)
    calc
      (27*a^6*M^3)*u^2 ≤ (27*a^6*M^3)*(d^3)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le ud 2) (by positivity)
      _ = (3*(a*d)^2*M)^3 := by ring
      _ < (G*H)^3 := cubed
      _ = (u*v)^3 := by rw [uv]
      _ = (v^3*u)*u^2 := by ring
  change 27*a^6*M^3 < (min G H)^3*max G H
  rcases le_total G H with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact bound hp (by linarith only [corner,gp,pow_pos ap 3]) (mul_comm H G)
  · rw [min_eq_right h,max_eq_left h]
    exact bound gp (by linarith only [corner,hp,pow_pos ap 3]) rfl

theorem cross_short_gap_bound {g : Grid ℤ} (hg : SortedRootGrid g) (r s : Fin 3) :
    let a := g (indexPair r).1 (indexPair s).1
    let G := SixGaps.gap g r
    let H := SixGaps.gap (SixGaps.transpose g) s
    3*a^2*crossMinor g r s < g 2 2 * min G H := by
  let a := g (indexPair r).1 (indexPair s).1
  let G := SixGaps.gap g r
  let H := SixGaps.gap (SixGaps.transpose g) s
  let Z := g 2 2
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have cap {f : Grid ℤ} (hf : SortedRootGrid f) (t : Fin 3) :
      SixGaps.gap f t ≤ (f 2 2)^3 := by
    have top := ((hf.2.2.1 (indexPair t).2).monotone (show (0 : Fin 3) ≤ 2 by decide)).trans
      ((hf.2.2.2.1 2).monotone (show (indexPair t).2 ≤ 2 by omega))
    unfold SixGaps.gap
    linarith only [cube.monotone top, pow_pos (hf.2.1 (indexPair t).1 0) 3]
  have high : max G H ≤ Z^3 := max_le (cap hg r) (cap (AxialSearch.transpose_grid hg) s)
  have low : 0 ≤ min G H := le_min (ResidualGapProduct.gap_pos hg r).1.le
    (ResidualGapProduct.gap_pos hg s).2.le
  apply cube.lt_iff_lt.mp
  calc
    (3*a^2*crossMinor g r s)^3 = 27*a^6*(crossMinor g r s)^3 := by ring
    _ < (min G H)^3*max G H := cross_unequal_bound hg r s
    _ ≤ (min G H)^3*Z^3 := mul_le_mul_of_nonneg_left high (pow_nonneg low 3)
    _ = _ := by ring

theorem repeated_content_bound {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3) :
    let s := blockPair c
    let a := g (indexPair r).1 (indexPair s).1
    let G := SixGaps.gap g r
    let H := SixGaps.gap (SixGaps.transpose g) s
    let B := repeatedContent g r c
    0 < B ∧ B^3 < G ∧ 27*a^6*B^3 < (min G H)^3*max G H := by
  let s := blockPair c
  let a := g (indexPair r).1 (indexPair s).1
  let G := SixGaps.gap g r
  let H := SixGaps.gap (SixGaps.transpose g) s
  let B := repeatedContent g r c
  have order : (indexPair r).1 < (indexPair r).2 := by fin_cases r <;> decide
  let x := g (indexPair r).1 c
  let y := g (indexPair r).2 c
  have step : 0 < y-x := sub_pos.mpr (hg.2.2.2.1 c order)
  have cross := (cross_bounds hg r s).1
  have bp : 0 < B := by
    unfold B repeatedContent
    exact_mod_cast Int.gcd_pos_of_ne_zero_right _ cross.ne'
  have d : B ∣ y-x := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have small : (y-x)^3 < G := by
    have x0 : 0 < x := hg.2.1 _ _
    have y0 : 0 < y := hg.2.1 _ _
    change _ < g (indexPair r).2 0^3-g (indexPair r).1 0^3
    nlinarith only [mul_pos (mul_pos x0 y0) step,
      AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 c]
  have m : B ≤ crossMinor g r s := Int.le_of_dvd cross (Int.gcd_dvd_right _ _)
  refine ⟨bp,(pow_le_pow_left₀ bp.le (Int.le_of_dvd step d) 3).trans_lt small,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le m 3) (by positivity)).trans_lt
    (cross_unequal_bound hg r s)

theorem joint_norm_height {g : Grid ℤ} (hg : SortedRootGrid g) {N : ℤ}
    (hN : N ∣ SixGaps.gapProduct g) (A B : Finset ℕ) (disj : Disjoint A B)
    (hp : ∀ p ∈ A ∪ B, p.Prime) (ha : ∀ p ∈ A, NoTrivial p g)
    (hb : ∀ p ∈ B, ∃ r c, OneTrivial p g r c) :
    let W := (selectedPart N A)^3*(selectedPart N B)^2
    W < 3^9*(g 2 2)^18 ∧ (600 : ℤ)^9*W^2 < 3^18*(minGap g)^27 := by
  let W := (selectedPart N A)^3*(selectedPart N B)^2
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 _ _
  have top (i j : Fin 3) : g i j ≤ Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have hpos (r j : Fin 3) : 0 < rowNorm g r j := by
    have x := hg.2.1 (indexPair r).1 j
    have y := hg.2.1 (indexPair r).2 j
    unfold rowNorm quad
    positivity
  have p := Finset.prod_pos (s := Finset.univ) fun r _ =>
    Finset.prod_pos (s := Finset.univ) fun j _ => hpos r j
  have hn (r j : Fin 3) : rowNorm g r j < 3*Z^2 := by
    let x := g (indexPair r).1 j
    let y := g (indexPair r).2 j
    have xp : 0 < x := hg.2.1 _ _
    have yp : 0 < y := hg.2.1 _ _
    have xy : x < y := hg.2.2.2.1 j (by
      show (indexPair r).1 < (indexPair r).2
      fin_cases r <;> decide)
    have yt : y ≤ Z := top _ _
    have xt : x < Z := xy.trans_le yt
    change x^2+x*y+y^2 < 3*Z^2
    nlinarith only [pow_lt_pow_left₀ xt xp.le (by decide : 2 ≠ 0),
      pow_le_pow_left₀ yp.le yt 2, mul_le_mul xt.le yt yp.le zp.le]
  have all : allNorms g < 3^9*Z^18 := by
    calc
      allNorms g < ∏ _r : Fin 3, ∏ _j : Fin 3, 3*Z^2 := by
        unfold allNorms
        apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
        · exact fun r _ => Finset.prod_pos fun j _ => hpos r j
        · exact fun r _ => Finset.prod_lt_prod_of_nonempty
            (fun j _ => hpos r j) (fun j _ => hn r j) Finset.univ_nonempty
      _ = _ := by simp only [Fin.prod_univ_three]; ring
  have small : W < 3^9*Z^18 :=
    (Int.le_of_dvd p (joint_norm_dvd hg hN A B disj hp ha hb)).trans_lt all
  have bp (S : Finset ℕ) : 0 ≤ selectedPart N S := Finset.prod_nonneg fun p _ => by positivity
  have wp : 0 ≤ W := mul_nonneg (pow_nonneg (bp A) 3) (pow_nonneg (bp B) 2)
  have square := pow_lt_pow_left₀ small wp (by decide : 2 ≠ 0)
  obtain ⟨h₁,h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have ninth := pow_lt_pow_left₀ (h₂.trans h₁) (by positivity) (by decide : 9 ≠ 0)
  refine ⟨small,?_⟩
  calc
    _ < (600 : ℤ)^9 * (3^9*Z^18)^2 := mul_lt_mul_of_pos_left square (by decide)
    _ = 3^18*(600*Z^4)^9 := by ring
    _ < 3^18*((minGap g)^3)^9 := mul_lt_mul_of_pos_left ninth (by decide)
    _ = _ := by ring

#print axioms cross_product_cube
#print axioms cross_unequal_bound
#print axioms cross_short_gap_bound
#print axioms repeated_content_bound
#print axioms joint_norm_height

end OMA.SemiMagicCubes.WholeSquareRepeatedPhase
