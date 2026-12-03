import WholeSquareRowProduct
import WholeSquareMixedResidualHeight

/-! Positivity and height bounds for the row-product secant determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareRowProduct

open ResearchClaims WholeSquareMixedResidualHeight

def realSecant (g : Grid ℝ) : ℝ :=
  let T (i : Fin 3) := g i 0 ^ 3
  let R (i : Fin 3) := ∏ j, g i j
  (T 2-T 0)*(R 1-R 0) - (T 1-T 0)*(R 2-R 0)

/-- Normalize both endpoint rows to have product one. Strict weighted
AM–GM at a coordinate where the normalized rows differ gives the secant sign. -/
theorem real_secant_pos {g : Grid ℝ} (hg : SortedRootGrid g) : 0 < realSecant g := by
  let T (i : Fin 3) := g i 0 ^ 3
  let R (i : Fin 3) := ∏ j, g i j
  change 0 < (T 2-T 0)*(R 1-R 0) - (T 1-T 0)*(R 2-R 0)
  let A := T 1 - T 0
  let B := T 2 - T 1
  let S := B * R 0 + A * R 2
  let a := B * R 0 / S
  let b := A * R 2 / S
  let u (j : Fin 3) := (g 0 j)^3 / R 0
  let v (j : Fin 3) := (g 2 j)^3 / R 2
  have rp (i : Fin 3) : 0 < R i := Finset.prod_pos fun j _ => hg.2.1 i j
  have mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have hA : 0 < A := sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1)))
  have hB : 0 < B := sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (1 : Fin 3) < 2)))
  have hS : 0 < S := add_pos (mul_pos hB (rp 0)) (mul_pos hA (rp 2))
  have ha : 0 < a := div_pos (mul_pos hB (rp 0)) hS
  have hb : 0 < b := div_pos (mul_pos hA (rp 2)) hS
  have weights : a+b = 1 := by
    change (B*R 0)/S + (A*R 2)/S = 1
    rw [← add_div, show B*R 0 + A*R 2 = S from rfl, div_self hS.ne']
  have up (j : Fin 3) : 0 < u j := div_pos (pow_pos (hg.2.1 0 j) 3) (rp 0)
  have vp (j : Fin 3) : 0 < v j := div_pos (pow_pos (hg.2.1 2 j) 3) (rp 2)
  have shift (i j : Fin 3) : (g i j)^3 = T i + (g 0 j)^3 - T 0 := by
    linarith only [hg.2.2.2.2 i j]
  have different : ∃ j, u j ≠ v j := by
    by_contra! eq
    have cross (j : Fin 3) : (g 0 j)^3 * R 2 = (g 2 j)^3 * R 0 :=
      (div_eq_div_iff (rp 0).ne' (rp 2).ne').mp (eq j)
    have offset : 0 < (g 0 1)^3 - (g 0 0)^3 :=
      sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0 : Fin 3) < 1)))
    have rr : R 2 = R 0 := by
      apply mul_left_cancel₀ offset.ne'
      have c₁ := cross 1
      rw [shift 2 1] at c₁
      have c₀ := cross 0
      change (g 0 0)^3 * R 2 = T 2 * R 0 at c₀
      linear_combination c₁ - c₀
    have same := cross 0
    rw [rr] at same
    have h := mul_right_cancel₀ (rp 0).ne' same
    exact (mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 2))).ne h
  have blend (j : Fin 3) : a*u j+b*v j = (A+B)*(g 1 j)^3/S := by
    calc
      _ = (B*(g 0 j)^3+A*(g 2 j)^3)/S := by
        dsimp only [a,b,u,v]
        field_simp [(rp 0).ne', (rp 2).ne', hS.ne']
      _ = _ := by
        congr 1
        rw [shift 2 j, shift 1 j]
        dsimp only [A,B]
        ring
  have normalized (i : Fin 3) : (∏ j : Fin 3, (g i j)^3 / R i) = 1 := by
    dsimp only [R]
    simp only [Fin.prod_univ_three]
    field_simp [(hg.2.1 i 0).ne', (hg.2.1 i 1).ne', (hg.2.1 i 2).ne']
  have product : 1 < (((A+B)*R 1)/S)^3 := by
    calc
      1 = ∏ j, (u j)^a * (v j)^b := by
        rw [Finset.prod_mul_distrib,
          Real.finsetProd_rpow _ _ (fun j _ => (up j).le),
          Real.finsetProd_rpow _ _ (fun j _ => (vp j).le)]
        change 1 = (∏ j : Fin 3, (g 0 j)^3 / R 0)^a * (∏ j : Fin 3, (g 2 j)^3 / R 2)^b
        simp only [normalized, Real.one_rpow, mul_one]
      _ < ∏ j, (a*u j+b*v j) := by
        apply Finset.prod_lt_prod
        · intro j _
          exact mul_pos (Real.rpow_pos_of_pos (up j) _) (Real.rpow_pos_of_pos (vp j) _)
        · intro j _
          exact Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (up j).le (vp j).le weights
        · obtain ⟨j,hj⟩ := different
          exact ⟨j, Finset.mem_univ _, (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
            ha hb (up j).le (vp j).le weights).mpr hj⟩
      _ = _ := by
        simp only [blend, R, Fin.prod_univ_three]
        ring
  have one_lt : (1 : ℝ) < ((A+B)*R 1)/S :=
    mono.lt_iff_lt.mp (by simpa only [one_pow] using product)
  have h := (lt_div_iff₀ hS).mp one_lt
  dsimp only [S,A,B] at h
  nlinarith only [h]

theorem real_secant_scale (g : Grid ℝ) (s : ℝ) :
    realSecant (fun i j => s*g i j) = s^6*realSecant g := by
  simp only [realSecant, Fin.prod_univ_three]
  ring

/-- Along every positive real grid shape the numerator eventually exceeds any
fixed cubic cap. A cubic cap for the integer quotient needs arithmetic input. -/
theorem real_cubic_cap_obstruction {g : Grid ℝ} (hg : SortedRootGrid g) {C : ℝ} (hc : 0 ≤ C) :
    ∃ s : ℝ, 0 < s ∧ SortedRootGrid (fun i j => s*g i j) ∧
      C*(s*g 2 2)^3 < realSecant (fun i j => s*g i j) := by
  let Z := g 2 2
  let q := realSecant g
  let s := 1 + C*Z^3/q
  have zp : 0 < Z := hg.2.1 2 2
  have qp : 0 < q := real_secant_pos hg
  have s1 : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have sp : 0 < s := zero_lt_one.trans_le s1
  refine ⟨s,sp,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l eq
      exact hg.1 (mul_left_cancel₀ sp.ne' eq)
    · intro i j
      exact mul_pos sp (hg.2.1 i j)
    · intro i j k jk
      exact mul_lt_mul_of_pos_left (hg.2.2.1 i jk) sp
    · intro j i k ik
      exact mul_lt_mul_of_pos_left (hg.2.2.2.1 j ik) sp
    · intro i j
      dsimp only
      linear_combination s^3 * hg.2.2.2.2 i j
  · have first : C*Z^3 < s*q := by
      dsimp only [s]
      rw [add_mul, one_mul, div_mul_cancel₀ _ qp.ne']
      exact lt_add_of_pos_left _ qp
    have grow : s ≤ s^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide : 1 ≤ 3)
    rw [real_secant_scale]
    calc
      _ = s^3*(C*Z^3) := by ring
      _ < s^3*(s^3*q) := mul_lt_mul_of_pos_left
        (first.trans_le (mul_le_mul_of_nonneg_right grow qp.le)) (pow_pos sp 3)
      _ = _ := by ring

theorem J_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < J g := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j
      dsimp only [f]
      exact_mod_cast hg.2.1 i j
    · intro i j k h
      dsimp only [f]
      exact_mod_cast hg.2.2.1 i h
    · intro j i k h
      dsimp only [f]
      exact_mod_cast hg.2.2.2.1 j h
    · intro i j
      dsimp only [f]
      exact_mod_cast hg.2.2.2.2 i j
  have h := real_secant_pos hf
  dsimp only [realSecant, f] at h
  simp only [Fin.prod_univ_three] at h
  unfold J t r
  exact_mod_cast h

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem r_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) : 0 < r g i :=
  mul_pos (mul_pos (hg.2.1 i 0) (hg.2.1 i 1)) (hg.2.1 i 2)

private theorem r_mono {g : Grid ℤ} (hg : SortedRootGrid g) : StrictMono (r g) := by
  intro i k ik
  have h (j : Fin 3) := hg.2.2.2.1 j ik
  have h01 := (mul_lt_mul_of_pos_right (h 0) (hg.2.1 i 1)).trans
    (mul_lt_mul_of_pos_left (h 1) (hg.2.1 k 0))
  exact (mul_lt_mul_of_pos_right h01 (hg.2.1 i 2)).trans
    (mul_lt_mul_of_pos_left (h 2) (mul_pos (hg.2.1 k 0) (hg.2.1 k 1)))

private theorem J_lt_main {g : Grid ℤ} (hg : SortedRootGrid g) :
    J g < (t g 2 - t g 0) * (r g 1 - r g 0) :=
  sub_lt_self _ (mul_pos
    (sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1))))
    (sub_pos.mpr (r_mono hg (by decide : (0 : Fin 3) < 2))))

private theorem J_lt_upper_secant {g : Grid ℤ} (hg : SortedRootGrid g) :
    J g < (t g 2 - t g 1) * (r g 1 - r g 0) := by
  calc
    _ = (t g 2 - t g 1) * (r g 1 - r g 0) - (t g 1 - t g 0) * (r g 2 - r g 1) := by
      unfold J
      ring
    _ < _ := sub_lt_self _ (mul_pos
      (sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1))))
      (sub_pos.mpr (r_mono hg (by decide : (1 : Fin 3) < 2))))

private theorem largest {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem span_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    t g 2 - t g 0 < (g 2 2)^3 :=
  (sub_lt_self _ (pow_pos (hg.2.1 0 0) 3)).trans_le (cube_mono.monotone (largest hg 2 0))

private theorem r_square_lt {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3} {U V W : ℤ}
    (h₀ : (g i 0)^2 < U) (h₁ : (g i 1)^2 < V) (h₂ : (g i 2)^2 ≤ W) :
    (r g i)^2 < U*V*W := by
  have pU : 0 < U := (sq_nonneg _).trans_lt h₀
  have p₂ := pow_pos (hg.2.1 i 2) 2
  have two : (g i 0)^2 * (g i 1)^2 < U*V :=
    (mul_lt_mul_of_pos_right h₀ (pow_pos (hg.2.1 i 1) 2)).trans
      (mul_lt_mul_of_pos_left h₁ pU)
  calc
    _ = (g i 0)^2 * (g i 1)^2 * (g i 2)^2 := by unfold r; ring
    _ < U*V*(g i 2)^2 := mul_lt_mul_of_pos_right two p₂
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ ((by positivity :
      0 ≤ (g i 0)^2 * (g i 1)^2).trans two.le)

/-- A horizontal gap caps the squares of the roots in the first two columns. -/
theorem horizontal_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} {j k : Fin 3}
    (jk : j < k) (gap : H = (g 0 k)^3 - (g 0 j)^3) :
    (J g)^2 < H^5 * (g 2 2)^2 := by
  have sq (i l : Fin 3) (lk : l ≤ k) : (g i l)^2 < H := by
    have same : (g i k)^3 - (g i j)^3 = H := by
      linarith only [AxialSearch.rectangle hg i 0 j k, gap]
    exact (pow_le_pow_left₀ (hg.2.1 i l).le ((hg.2.2.1 i).monotone lk) 2).trans_lt
      ((AxialSearch.square_lt_cube_gap (hg.2.1 i j) (hg.2.2.1 i jk)).trans_eq same)
  have hp : 0 < H := (sq_nonneg _).trans_lt (sq 2 0 (by omega))
  have span : 0 < t g 2 - t g 0 :=
    sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 2)))
  have spanSq : (t g 2 - t g 0)^2 < H^3 := by
    calc
      _ < (t g 2)^2 := pow_lt_pow_left₀
        (sub_lt_self _ (pow_pos (hg.2.1 0 0) 3)) span.le (by decide)
      _ = ((g 2 0)^2)^3 := by unfold t; ring
      _ < _ := pow_lt_pow_left₀ (sq 2 0 (by omega)) (sq_nonneg _) (by decide)
  have diff : 0 < r g 1 - r g 0 := sub_pos.mpr (r_mono hg (by decide : (0 : Fin 3) < 1))
  have diffSq : (r g 1 - r g 0)^2 < H*H*(g 2 2)^2 :=
    (pow_lt_pow_left₀ (sub_lt_self _ (r_pos hg 0)) diff.le (by decide : 2 ≠ 0)).trans
      (r_square_lt hg (sq 1 0 (by omega)) (sq 1 1 (by omega))
        (pow_le_pow_left₀ (hg.2.1 1 2).le (largest hg 1 2) 2))
  calc
    _ < ((t g 2 - t g 0) * (r g 1 - r g 0))^2 :=
      pow_lt_pow_left₀ (J_lt_main hg) (J_pos hg).le (by decide)
    _ = (t g 2 - t g 0)^2 * (r g 1 - r g 0)^2 := mul_pow _ _ _
    _ < H^3 * (H*H*(g 2 2)^2) :=
      (mul_lt_mul_of_pos_right spanSq (pow_pos diff 2)).trans
        (mul_lt_mul_of_pos_left diffSq (pow_pos hp 3))
    _ = _ := by ring

private theorem cube_step_lt_gap {x y : ℤ} (hx : 0 < x) (xy : x < y) :
    (y-x)^3 < y^3-x^3 := by
  nlinarith only [mul_pos (mul_pos hx (hx.trans xy)) (sub_pos.mpr xy)]

/-- The first vertical gap controls each of the three increments in the row product. -/
theorem lower_row_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (gap : H = t g 1 - t g 0) :
    (J g)^3 < 27 * H^4 * (g 2 2)^9 := by
  let Z := g 2 2
  let x (j : Fin 3) := g 1 j - g 0 j
  let d := max (x 0) (max (x 1) (x 2))
  have gt (j : Fin 3) := hg.2.2.2.1 j (by decide : (0 : Fin 3) < 1)
  have xp (j : Fin 3) : 0 < x j := sub_pos.mpr (gt j)
  have same (j : Fin 3) : (g 1 j)^3 - (g 0 j)^3 = H := by
    unfold t at gap
    linarith only [AxialSearch.rectangle hg 0 1 0 j, gap]
  have sq : (g 1 2)^2 < H :=
    (AxialSearch.square_lt_cube_gap (hg.2.1 0 2) (gt 2)).trans_eq (same 2)
  have hp : 0 < H := (sq_nonneg _).trans_lt sq
  have d0 : x 0 ≤ d := le_max_left _ _
  have d1 : x 1 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have d2 : x 2 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have dp := (xp 0).trans_le d0
  have step (j : Fin 3) : x j ^ 3 < H :=
    (cube_step_lt_gap (hg.2.1 0 j) (gt j)).trans_eq (same j)
  have dcube : d^3 < H := by
    dsimp only [d]
    rcases max_choice (x 0) (max (x 1) (x 2)) with left | right
    · rw [left]
      exact step 0
    · rw [right]
      rcases max_choice (x 1) (x 2) with left | right
      · rw [left]
        exact step 1
      · rw [right]
        exact step 2
  have row1 (j : Fin 3) : g 1 j ≤ g 1 2 := (hg.2.2.1 1).monotone (by omega)
  have row0 (j : Fin 3) : g 0 j ≤ g 1 2 := (gt j).le.trans (row1 j)
  have coeff {a b : ℤ} (bp : 0 ≤ b) (ha : a ≤ g 1 2) (hb : b ≤ g 1 2) : a*b ≤ H := by
    rw [pow_two] at sq
    exact (mul_le_mul ha hb bp (hg.2.1 1 2).le).trans sq.le
  have diff : r g 1 - r g 0 ≤ 3*H*d := by
    calc
      _ = x 0 * (g 1 1*g 1 2) + x 1 * (g 0 0*g 1 2) + x 2 * (g 0 0*g 0 1) := by
        unfold r
        dsimp only [x]
        ring
      _ ≤ d*H+d*H+d*H := by
        have b0 := mul_le_mul d0 (coeff (hg.2.1 1 2).le (row1 1) (row1 2))
          (mul_nonneg (hg.2.1 1 1).le (hg.2.1 1 2).le) dp.le
        have b1 := mul_le_mul d1 (coeff (hg.2.1 1 2).le (row0 0) (row1 2))
          (mul_nonneg (hg.2.1 0 0).le (hg.2.1 1 2).le) dp.le
        have b2 := mul_le_mul d2 (coeff (hg.2.1 0 1).le (row0 0) (row0 1))
          (mul_nonneg (hg.2.1 0 0).le (hg.2.1 0 1).le) dp.le
        exact add_le_add (add_le_add b0 b1) b2
      _ = _ := by ring
  have hpZ : 0 < Z := hg.2.1 2 2
  have bound : J g < Z^3*(3*H*d) := (J_lt_main hg).trans_le
    (mul_le_mul (span_lt hg).le diff
      (sub_nonneg.mpr (r_mono hg (by decide : (0 : Fin 3) < 1)).le) (by positivity))
  calc
    _ < (Z^3*(3*H*d))^3 := pow_lt_pow_left₀ bound (J_pos hg).le (by decide)
    _ = (27*H^3*Z^9)*d^3 := by ring
    _ < (27*H^3*Z^9)*H := mul_lt_mul_of_pos_left dcube (by positivity)
    _ = _ := by ring

/-- With the second vertical gap, the determinant uses the first row-product increment. -/
theorem upper_row_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (gap : H = t g 2 - t g 1) : (J g)^2 < H^5 := by
  have sq (j : Fin 3) : (g 1 j)^2 < H := by
    have up := hg.2.2.2.1 j (by decide : (1 : Fin 3) < 2)
    have same : (g 2 j)^3 - (g 1 j)^3 = H := by
      unfold t at gap
      linarith only [AxialSearch.rectangle hg 1 2 0 j, gap]
    exact (pow_le_pow_left₀ (hg.2.1 1 j).le up.le 2).trans_lt
      ((AxialSearch.square_lt_cube_gap (hg.2.1 1 j) up).trans_eq same)
  have hp : 0 < H := (sq_nonneg _).trans_lt (sq 0)
  have bound : J g < H*r g 1 := by
    have h := J_lt_upper_secant hg
    rw [← gap] at h
    exact h.trans (mul_lt_mul_of_pos_left (sub_lt_self _ (r_pos hg 0)) hp)
  calc
    _ < (H*r g 1)^2 := pow_lt_pow_left₀ bound (J_pos hg).le (by decide)
    _ = H^2*(r g 1)^2 := mul_pow _ _ _
    _ < H^2*(H*H*H) :=
      mul_lt_mul_of_pos_left (r_square_lt hg (sq 0) (sq 1) (sq 2).le) (pow_pos hp 2)
    _ = _ := by ring

private theorem gap_fourth {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (gap : WholeSquarePrimitiveFiniteness.Axial g H) : 600*(g 2 2)^4 < H^3 := by
  obtain ⟨axis, root⟩ := WholeSquareSharpAxialGap.axial_bound hg gap
  exact root.trans axis

/-- This is the horizontal bound with the factor 600 kept after clearing powers. -/
theorem horizontal_height_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} {j k : Fin 3}
    (jk : j < k) (gap : H = (g 0 k)^3 - (g 0 j)^3) :
    600^3 * (J g)^12 < H^39 := by
  let Z := g 2 2
  have hz : 0 < Z := hg.2.1 2 2
  have hp : 0 < H := by
    rw [gap]
    exact sub_pos.mpr (cube_mono (hg.2.2.1 0 jk))
  have sixth := pow_lt_pow_left₀ (horizontal_bound hg jk gap) (sq_nonneg _) (by decide : 6 ≠ 0)
  have cube : (600:ℤ)^3 * Z^12 < H^9 := by
    simpa only [mul_pow, ← pow_mul] using
      pow_lt_pow_left₀ (gap_fourth hg ⟨j,k,jk,Or.inl gap⟩)
        (by positivity : 0 ≤ 600*Z^4) (by decide : 3 ≠ 0)
  calc
    _ = 600^3 * ((J g)^2)^6 := by ring
    _ < 600^3 * (H^5*Z^2)^6 := mul_lt_mul_of_pos_left sixth (by decide)
    _ = H^30*(600^3*Z^12) := by ring
    _ < H^30*H^9 := mul_lt_mul_of_pos_left cube (pow_pos hp 30)
    _ = _ := by ring

/-- This is the first vertical bound with its exact coefficient. -/
theorem lower_row_height_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (gap : H = t g 1 - t g 0) : 600^9 * (J g)^12 < 27^4 * H^43 := by
  let Z := g 2 2
  have hz : 0 < Z := hg.2.1 2 2
  have hp : 0 < H := by
    rw [gap]
    exact sub_pos.mpr (cube_mono (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 1)))
  have fourth := pow_lt_pow_left₀ (lower_row_bound hg gap) (pow_nonneg (J_pos hg).le 3)
    (by decide : 4 ≠ 0)
  have floor := gap_fourth hg ⟨0,1,by decide,Or.inr gap⟩
  have ninth : (600:ℤ)^9 * Z^36 < H^27 := by
    simpa only [mul_pow, ← pow_mul] using
      pow_lt_pow_left₀ floor (by positivity : 0 ≤ 600*Z^4) (by decide : 9 ≠ 0)
  calc
    _ = 600^9 * ((J g)^3)^4 := by ring
    _ < 600^9 * (27*H^4*Z^9)^4 := mul_lt_mul_of_pos_left fourth (by decide)
    _ = (27^4*H^16)*(600^9*Z^36) := by ring
    _ < (27^4*H^16)*H^27 := mul_lt_mul_of_pos_left ninth (by positivity)
    _ = _ := by ring

/-- The least adjacent gap gives the uniform bound with all exponents integral. -/
theorem height_bound {g : Grid ℤ} (hg : SortedRootGrid g) : (J g)^12 < (minGap g)^43 := by
  let H := minGap g
  have hp : 0 < H := minGap_pos hg
  have horizontal {j k : Fin 3} (jk : j < k) (gap : H = (g 0 k)^3 - (g 0 j)^3) :
      (J g)^12 < H^43 := by
    calc
      _ ≤ 600^3*(J g)^12 := le_mul_of_one_le_left (pow_nonneg (J_pos hg).le 12) (by decide)
      _ < H^39 := horizontal_height_bound hg jk gap
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  have lower (gap : H = t g 1 - t g 0) : (J g)^12 < H^43 := by
    apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 600^9)).mp
    exact (lower_row_height_bound hg gap).trans_le
      (mul_le_mul_of_nonneg_right (by decide : (27:ℤ)^4 ≤ 600^9) (pow_nonneg hp.le 43))
  have upper (gap : H = t g 2 - t g 1) : (J g)^12 < H^43 := by
    have sixth := pow_lt_pow_left₀ (upper_row_bound hg gap) (sq_nonneg _) (by decide : 6 ≠ 0)
    calc
      _ = ((J g)^2)^6 := by ring
      _ < (H^5)^6 := sixth
      _ = H^30 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  have pick : H =
      min (min (SixGaps.gap g 0) (SixGaps.gap g 2))
        (min (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2)) := rfl
  rcases min_choice (min (SixGaps.gap g 0) (SixGaps.gap g 2))
      (min (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2)) with v | h
  · rcases min_choice (SixGaps.gap g 0) (SixGaps.gap g 2) with first | second
    · exact lower (pick.trans (v.trans first))
    · exact upper (pick.trans (v.trans second))
  · rcases min_choice (SixGaps.gap (SixGaps.transpose g) 0)
        (SixGaps.gap (SixGaps.transpose g) 2) with first | second
    · exact horizontal (by decide : (0 : Fin 3) < 1) (pick.trans (h.trans first))
    · exact horizontal (by decide : (1 : Fin 3) < 2) (pick.trans (h.trans second))

#print axioms real_secant_pos
#print axioms real_secant_scale
#print axioms real_cubic_cap_obstruction
#print axioms J_pos
#print axioms horizontal_bound
#print axioms lower_row_bound
#print axioms upper_row_bound
#print axioms horizontal_height_bound
#print axioms lower_row_height_bound
#print axioms height_bound

end OMA.SemiMagicCubes.WholeSquareRowProduct
