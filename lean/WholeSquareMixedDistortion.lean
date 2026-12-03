import WholeSquareMixedDistortionMeanValue

/-! The mixed minor of the four adjacent rectangles is bounded by the
outside root spans. The height implication assumes its strict sign. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedDistortion

open ResearchClaims
open RootDeterminantUpper (Φ cube_root_eq)

def mixed {R : Type} [CommRing R] (g : Grid R) (i j : Fin 2) : R :=
  g i.castSucc j.succ + g i.succ j.castSucc - g i.castSucc j.castSucc - g i.succ j.succ

def outside {R : Type} [CommRing R] (g : Grid R) : R := g 0 2 + g 2 0 - g 0 0 - g 2 2

def mixedDet {R : Type} [CommRing R] (g : Grid R) : R :=
  mixed g 0 0 * mixed g 1 1 - mixed g 0 1 * mixed g 1 0

theorem mixed_sum {R : Type} [CommRing R] (g : Grid R) :
    mixed g 0 0 + mixed g 0 1 + mixed g 1 0 + mixed g 1 1 = outside g := by
  change (g 0 1 + g 1 0 - g 0 0 - g 1 1) + (g 0 2 + g 1 1 - g 0 1 - g 1 2) +
    (g 1 1 + g 2 0 - g 1 0 - g 2 1) + (g 1 2 + g 2 1 - g 1 1 - g 2 2) = _
  unfold outside
  ring

@[simp] theorem mixed_transpose {R : Type} [CommRing R] (g : Grid R) (i j : Fin 2) :
    mixed (fun r s => g s r) i j = mixed g j i := by unfold mixed; ring

@[simp] theorem outside_transpose {R : Type} [CommRing R] (g : Grid R) :
    outside (fun r s => g s r) = outside g := by unfold outside; ring

@[simp] theorem mixedDet_transpose {R : Type} [CommRing R] (g : Grid R) :
    mixedDet (fun r s => g s r) = mixedDet g := by simp only [mixedDet,mixed_transpose]; ring

private theorem transpose_sorted {R : Type} [CommRing R] [LinearOrder R]
    {g : Grid R} (hg : SortedRootGrid g) : SortedRootGrid (fun r s => g s r) := by
  obtain ⟨inj,pos,row,col,add⟩ := hg
  refine ⟨fun _ _ _ _ eq => ⟨(inj eq).2,(inj eq).1⟩,fun i j => pos j i,col,row,?_⟩
  intro i j
  simpa only [add_comm (g 0 i^3) (g j 0^3)] using add j i

theorem mixed_pos {g : Grid ℝ} (hg : SortedRootGrid g) (i j : Fin 2) : 0 < mixed g i j := by
  let a := g i.castSucc j.castSucc
  let b := g i.castSucc j.succ
  let c := g i.succ j.castSucc
  let d := g i.succ j.succ
  have ha : 0 < a := hg.2.1 _ _
  have hab : a < b := hg.2.2.1 _ j.castSucc_lt_succ
  have hac : a < c := hg.2.2.2.1 _ i.castSucc_lt_succ
  have e : a^3+d^3=b^3+c^3 := by
    dsimp [a,b,c,d]
    have h := hg.2.2.2.2
    linear_combination h i.castSucc j.castSucc + h i.succ j.succ -
      h i.castSucc j.succ - h i.succ j.castSucc
  have eq : (b+c-a)^3-d^3 = 3*(b-a)*(c-a)*(b+c) := by linear_combination -e
  have pb : 0 < b+c := add_pos (ha.trans hab) (ha.trans hac)
  have product := mul_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ)<3) (sub_pos.mpr hab)) (sub_pos.mpr hac)) pb
  have lt : d^3 < (b+c-a)^3 := by
    apply sub_pos.mp
    rw [eq]
    exact product
  change 0 < b+c-a-d
  exact sub_pos.mpr ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp lt)

/-- The ratio of opposite products is bounded by the fifth power of the
largest-to-smallest root ratio in the first row. -/
theorem mixed_ratio_bound {g : Grid ℝ} (hg : SortedRootGrid g) :
    (mixed g 0 0 * mixed g 1 1)/(mixed g 0 1 * mixed g 1 0) ≤ (g 0 2/g 0 0)^5 := by
  let A (i : Fin 3) := g i 0^3-g 0 0^3
  let B (j : Fin 3) := g 0 j^3
  have cube := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have ha : 0 < g 0 0 := hg.2.1 _ _
  have hb : 0 < g 0 2 := hg.2.1 _ _
  have hab : g 0 0 ≤ g 0 2 := (hg.2.2.1 0).monotone (by decide)
  have aStrict : StrictMono A := by
    intro i k h
    exact sub_lt_sub_right (cube (hg.2.2.2.1 0 h)) _
  have aNonneg (i : Fin 3) : 0 ≤ A i := by
    simpa only [A,sub_self] using aStrict.monotone (show 0 ≤ i by omega)
  have bStrict : StrictMono B := fun i j h => cube (hg.2.2.1 0 h)
  have b01 : B 0 < B 1 := bStrict (by decide)
  have b12 : B 1 < B 2 := bStrict (by decide)
  have hp0 : 0 < B 1-B 0 := sub_pos.mpr b01
  have hp1 : 0 < B 2-B 1 := sub_pos.mpr b12
  have cell (i j : Fin 3) : g i j = Φ 0 (A i+B j) := by
    have e : A i+B j=g i j^3 := by dsimp [A,B]; linear_combination -hg.2.2.2.2 i j
    rw [e,cube_root_eq (hg.2.1 i j)]
  have coords (i j : Fin 2) :
      bandDiff (A i.castSucc) (A i.succ) (B j.castSucc) (B j.succ) = mixed g i j := by
    simp only [bandDiff,← cell,mixed]
    ring
  have rowBound (i : Fin 2) :
      mixed g i 1*(B 1-B 0) ≤ mixed g i 0*(B 2-B 1) ∧
      mixed g i 0*(B 2-B 1) ≤ (g 0 2/g 0 0)^5*(mixed g i 1*(B 1-B 0)) := by
    have e0 : bandDiff (A i.castSucc) (A i.succ) (B 0) (B 1)=mixed g i 0 := coords i 0
    have e1 : bandDiff (A i.castSucc) (A i.succ) (B 1) (B 2)=mixed g i 1 := coords i 1
    have r := row_compare (u := A i.castSucc) (v := A i.succ)
      (a := g 0 0) (b := g 0 2) (t := B 1) (aNonneg _) (aStrict i.castSucc_lt_succ)
      ha hab b01 b12 (by
        change 0 ≤ bandDiff (A i.castSucc) (A i.succ) (B 1) (B 2)
        rw [e1]
        exact (mixed_pos hg i 1).le)
    change bandDiff (A i.castSucc) (A i.succ) (B 1) (B 2)*(B 1-B 0) ≤
        bandDiff (A i.castSucc) (A i.succ) (B 0) (B 1)*(B 2-B 1) ∧
      bandDiff (A i.castSucc) (A i.succ) (B 0) (B 1)*(B 2-B 1) ≤
        (g 0 2/g 0 0)^5*(bandDiff (A i.castSucc) (A i.succ) (B 1) (B 2)*(B 1-B 0)) at r
    rw [e0,e1] at r
    exact r
  have p := mul_le_mul (rowBound 0).2 (rowBound 1).1
    (mul_nonneg (mixed_pos hg 1 1).le hp0.le)
    (mul_nonneg (pow_nonneg (div_nonneg hb.le ha.le) 5) (mul_nonneg (mixed_pos hg 0 1).le hp0.le))
  have cross : (mixed g 0 0*mixed g 1 1)*((B 1-B 0)*(B 2-B 1)) ≤
      ((g 0 2/g 0 0)^5*(mixed g 0 1*mixed g 1 0))*((B 1-B 0)*(B 2-B 1)) := by
    nlinarith only [p]
  exact (div_le_iff₀ (mul_pos (mixed_pos hg 0 1) (mixed_pos hg 1 0))).2
    (le_of_mul_le_mul_right cross (mul_pos hp0 hp1))

theorem mixed_ratio_bound_transpose {g : Grid ℝ} (hg : SortedRootGrid g) :
    (mixed g 0 0 * mixed g 1 1)/(mixed g 0 1 * mixed g 1 0) ≤ (g 2 0/g 0 0)^5 := by
  simpa [mul_comm] using mixed_ratio_bound (transpose_sorted hg)

private theorem fifth_le_linear {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (1+u)^5 ≤ 1+31*u := by
  have p (n : ℕ) (hn : 1 ≤ n) : u^n ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one u0 u1 hn
  nlinarith only [p 2 (by decide),p 3 (by decide),p 4 (by decide),p 5 (by decide)]

private theorem horizontal_real_of_det {g : Grid ℝ} (hg : SortedRootGrid g) (hd : 1 ≤ mixedDet g) :
    g 0 0 ≤ 31*(outside g)^2*(g 0 2-g 0 0) := by
  let a := g 0 0
  let h := g 0 2-a
  let M := outside g
  let u := h/a
  have ha : 0 < a := hg.2.1 _ _
  have hh : 0 < h := sub_pos.mpr (hg.2.2.1 0 (by decide : (0 : Fin 3)<2))
  have hu : 0 ≤ u := div_nonneg hh.le ha.le
  have p00 := mixed_pos hg 0 0
  have p01 := mixed_pos hg 0 1
  have p10 := mixed_pos hg 1 0
  have p11 := mixed_pos hg 1 1
  have sum : mixed g 0 0+mixed g 0 1+mixed g 1 0+mixed g 1 1=M := mixed_sum g
  have mpos : 0 ≤ M := by linarith only [p00,p01,p10,p11,sum]
  have pM : mixed g 0 1*mixed g 1 0 ≤ M^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith only [p00,p10,p11,sum]) (by linarith only [p00,p01,p11,sum]) p10.le mpos
  have ua : u*a=h := div_mul_cancel₀ _ ha.ne'
  change a ≤ 31*M^2*h
  by_cases small : u ≤ 1
  · have aratio : g 0 2/g 0 0=1+u := by
      change g 0 2/a=1+u
      apply (div_eq_iff ha.ne').2
      have e : g 0 2=a+h := by dsimp [a,h]; ring
      rw [e,add_mul,one_mul,ua]
    have b := mixed_ratio_bound hg
    rw [aratio] at b
    have le := (div_le_iff₀ (mul_pos p01 p10)).1 (b.trans (fifth_le_linear hu small))
    have d : mixedDet g ≤ (31*u)*(mixed g 0 1*mixed g 1 0) := by
      unfold mixedDet
      nlinarith only [le]
    have le := hd.trans (d.trans (mul_le_mul_of_nonneg_left pM (by positivity)))
    have e : (31*u*M^2)*a=31*M^2*h := by calc
      _ = 31*M^2*(u*a) := by ring
      _ = _ := by rw [ua]
    have hscaled := mul_le_mul_of_nonneg_right le ha.le
    rwa [one_mul,e] at hscaled
  · have big : a < h := by simpa only [one_mul] using (lt_div_iff₀ ha).1 (show 1 < h/a from lt_of_not_ge small)
    have dM : mixed g 0 0*mixed g 1 1 ≤ M^2 := by
      rw [pow_two]
      exact mul_le_mul (by linarith only [p01,p10,p11,sum]) (by linarith only [p00,p01,p10,sum]) p11.le mpos
    have p : 0 ≤ mixed g 0 1*mixed g 1 0 := mul_nonneg p01.le p10.le
    have M1 : 1 ≤ M^2 := by unfold mixedDet at hd; linarith only [hd,p,dM]
    exact big.le.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 31*M^2 by linarith only [M1]) hh.le)

private theorem cast_sorted {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  let f : Grid ℝ := fun i j => g i j
  change SortedRootGrid f
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j

@[simp] private theorem mixed_cast (g : Grid ℤ) (i j : Fin 2) :
    mixed (fun r s => (g r s : ℝ)) i j = ((mixed g i j : ℤ) : ℝ) := by
  simp only [mixed,Int.cast_add,Int.cast_sub]

@[simp] private theorem outside_cast (g : Grid ℤ) :
    outside (fun i j => (g i j : ℝ)) = ((outside g : ℤ) : ℝ) := by
  simp only [outside,Int.cast_add,Int.cast_sub]

@[simp] private theorem mixedDet_cast (g : Grid ℤ) :
    mixedDet (fun i j => (g i j : ℝ)) = ((mixedDet g : ℤ) : ℝ) := by
  simp only [mixedDet,mixed_cast,Int.cast_mul,Int.cast_sub]

/-- A positive integer mixed determinant forces the horizontal spread to
control the smallest root. -/
theorem horizontal_of_pos_det {g : Grid ℤ} (hg : SortedRootGrid g) (hd : 0 < mixedDet g) :
    g 0 0 ≤ 31*(outside g)^2*(g 0 2-g 0 0) := by
  have hi : 1 ≤ mixedDet g := by omega
  have hr : (1 : ℝ) ≤ mixedDet (fun i j => (g i j : ℝ)) := by
    rw [mixedDet_cast]
    exact_mod_cast hi
  have h := horizontal_real_of_det (cast_sorted hg) hr
  rw [outside_cast] at h
  change (g 0 0 : ℝ) ≤ 31*((outside g : ℤ) : ℝ)^2*((g 0 2 : ℝ)-g 0 0) at h
  exact_mod_cast h

theorem both_of_pos_det {g : Grid ℤ} (hg : SortedRootGrid g) (hd : 0 < mixedDet g) :
    g 0 0 ≤ 31*(outside g)^2*(g 0 2-g 0 0) ∧
    g 0 0 ≤ 31*(outside g)^2*(g 2 0-g 0 0) := by
  refine ⟨horizontal_of_pos_det hg hd,?_⟩
  simpa only [outside_transpose] using
    horizontal_of_pos_det (transpose_sorted hg) (by simpa only [mixedDet_transpose] using hd)

theorem min_of_pos_det {g : Grid ℤ} (hg : SortedRootGrid g) (hd : 0 < mixedDet g) :
    g 0 0 ≤ 31*(outside g)^2*min (g 0 2-g 0 0) (g 2 0-g 0 0) := by
  obtain ⟨hl,hr⟩ := both_of_pos_det hg hd
  rcases le_total (g 0 2-g 0 0) (g 2 0-g 0 0) with h | h
  · rw [min_eq_left h]
    exact hl
  · rw [min_eq_right h]
    exact hr

#print axioms mixed_pos
#print axioms mixed_ratio_bound
#print axioms mixed_ratio_bound_transpose
#print axioms both_of_pos_det
#print axioms min_of_pos_det

end OMA.SemiMagicCubes.WholeSquareMixedDistortion
