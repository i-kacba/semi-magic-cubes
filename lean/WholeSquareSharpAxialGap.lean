import WholeSquarePrimitiveFiniteness

/-! A uniform fourth-power lower bound for each of the six axial cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareSharpAxialGap

open ResearchClaims AxialSearch
open WholeSquarePrimitiveFiniteness (Axial)

private theorem cube_strict : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

theorem nine_le_largest {g : Grid ℤ} (hg : SortedRootGrid g) : 9 ≤ g 2 2 := by
  let encode : Fin 3 × Fin 3 → Fin (g 2 2).toNat := fun p =>
    ⟨(g p.1 p.2 - 1).toNat, by
      have h := ((hg.2.2.1 p.1).monotone (show p.2 ≤ 2 by omega)).trans
        ((hg.2.2.2.1 2).monotone (show p.1 ≤ 2 by omega))
      have hp := hg.2.1 p.1 p.2
      omega⟩
  have inj : Function.Injective encode := by
    intro a b h
    have e := congrArg Fin.val h
    change (g a.1 a.2 - 1).toNat = (g b.1 b.2 - 1).toNat at e
    have ha := hg.2.1 a.1 a.2
    have hb := hg.2.1 b.1 b.2
    obtain ⟨e₁,e₂⟩ := hg.1 (show g a.1 a.2 = g b.1 b.2 by omega)
    exact Prod.ext e₁ e₂
  have card := Fintype.card_le_of_injective encode inj
  simp at card
  omega

/-- The gap in any row can be measured in the last row, whose first root
has a lower bound from the two required increments down the last column. -/
theorem horizontal_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) :
    972 * (g 2 2 - 1)^4 < (g i k^3 - g i j^3)^3 := by
  let Z := g 2 2
  let A := g 2 0
  let B := g 0 2
  have row := hg.2.2.1
  have col := hg.2.2.2.1
  have hB : B ≤ Z-2 := by
    have h₁ := col 2 (show (0 : Fin 3) < 1 by decide)
    have h₂ := col 2 (show (1 : Fin 3) < 2 by decide)
    change g 0 2 < g 1 2 at h₁
    change g 1 2 < g 2 2 at h₂
    dsimp [B,Z]
    omega
  have hBcube := cube_strict.monotone hB
  have hcorner := hg.2.2.2.2 2 2
  have ha : 0 < A := hg.2.1 2 0
  have hpos := pow_pos (hg.2.1 0 0) 3
  have hA : 6*(Z-1)^2+2 < A^3 := by
    change Z^3 + g 0 0 ^ 3 = A^3 + B^3 at hcorner
    nlinarith only [hcorner,hBcube,hpos]
  have hlow : A ≤ g 2 j := (row 2).monotone (show 0 ≤ j by omega)
  have hnext : g 2 j + 1 ≤ g 2 k := by
    have := row 2 hjk
    omega
  have hcub := cube_strict.monotone hnext
  have hsquare : A^2 ≤ g 2 j ^ 2 := by gcongr
  have hgap : 3*A^2 < g i k^3 - g i j^3 := by
    have he := rectangle hg 2 i k j
    nlinarith only [hcub,hsquare,hlow,ha,he]
  have hs : 0 ≤ 6*(Z-1)^2 := by positivity
  have hp : (6*(Z-1)^2)^2 < (A^3)^2 :=
    pow_lt_pow_left₀ (by linarith only [hA]) hs (by decide)
  change 972*(Z-1)^4 < _
  calc
    _ = 27*(6*(Z-1)^2)^2 := by ring
    _ < 27*(A^3)^2 := mul_lt_mul_of_pos_left hp (by norm_num)
    _ = (3*A^2)^3 := by ring
    _ < _ := cube_strict hgap

theorem fourth_bound {Z : ℤ} (hZ : 9 ≤ Z) :
    600*Z^4 < 972*(Z-1)^4 := by
  have hz : 0 < Z := by omega
  have h : 8*Z ≤ 9*(Z-1) := by omega
  have hp : (8*Z)^4 ≤ (9*(Z-1))^4 :=
    pow_le_pow_left₀ (by positivity) h _
  nlinarith only [hp,pow_pos hz 4]

theorem axial_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H) :
    972*(g 2 2-1)^4 < H^3 ∧ 600*g 2 2^4 < 972*(g 2 2-1)^4 := by
  refine ⟨?_, fourth_bound (nine_le_largest hg)⟩
  obtain ⟨j,k,hjk,rfl|rfl⟩ := axis
  · exact horizontal_bound hg 0 j k hjk
  · exact horizontal_bound (transpose_grid hg) 0 j k hjk

theorem height_of_linear_gap {g : Grid ℤ} (hg : SortedRootGrid g) {C H : ℤ}
    (axis : Axial g H) (saving : H ≤ C*g 2 2) : 600*g 2 2 < C^3 := by
  obtain ⟨h₁,h₂⟩ := axial_bound hg axis
  have h := h₂.trans (h₁.trans_le (cube_strict.monotone saving))
  rw [mul_pow,pow_succ (g 2 2) 3] at h
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [h]

/-- Using the unrounded fourth-power estimate improves the cutoff for a
specific linear bound. -/
theorem shifted_height_of_linear_gap {g : Grid ℤ} (hg : SortedRootGrid g) {C H : ℤ}
    (axis : Axial g H) (saving : H ≤ C*g 2 2) : 972*(g 2 2-4) < C^3 := by
  let Z := g 2 2
  have hz : 0 < Z := hg.2.1 2 2
  have expand : (Z-4)*Z^3 < (Z-1)^4 := by
    nlinarith only [sq_nonneg (2*Z-1),sq_pos_of_pos hz]
  have h := (axial_bound hg axis).1.trans_le (cube_strict.monotone saving)
  change 972*(Z-1)^4 < (C*Z)^3 at h
  rw [mul_pow] at h
  have he := mul_lt_mul_of_pos_left expand (by norm_num : (0:ℤ)<972)
  have hfinal : (972*(Z-4))*Z^3 < C^3*Z^3 := by
    nlinarith only [he,h]
  exact lt_of_mul_lt_mul_right hfinal (pow_nonneg hz.le 3)

theorem cutoff_560 {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : Axial g H) (saving : H ≤ 560*g 2 2) : g 2 2 ≤ 180678 := by
  have h := shifted_height_of_linear_gap hg axis saving
  norm_num at h
  omega

/-- The exact shifted bound obtained from a quadratic bound on a gap. -/
theorem shifted_height_of_quadratic_gap {g : Grid ℤ} (hg : SortedRootGrid g) {K q H : ℤ}
    (axis : Axial g H) (saving : H ≤ K*q^2) (small : 4*q^2 ≤ g 2 2-1) :
    62208*(g 2 2-1) < K^3 := by
  let R := g 2 2-1
  have hp : 0 < R := by have := nine_le_largest hg; dsimp [R]; omega
  have hgap := (axial_bound hg axis).1
  have hH : 0 < H := by
    apply cube_strict.lt_iff_lt.mp
    have hl : 0 ≤ 972*R^4 := by positivity
    exact hl.trans_lt hgap
  have hK : 0 < K := by
    by_contra! hK
    have := mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg q)
    omega
  have hscale : 4*H ≤ K*R := calc
    _ ≤ 4*(K*q^2) := mul_le_mul_of_nonneg_left saving (by norm_num)
    _ = K*(4*q^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left small hK.le
  have hc := cube_strict.monotone hscale
  rw [mul_pow,mul_pow] at hc
  change 972*R^4 < H^3 at hgap
  have hfinal : (62208*R)*R^3 < K^3*R^3 := by
    nlinarith only [hc,mul_lt_mul_of_pos_left hgap (by norm_num : (0:ℤ)<64)]
  exact lt_of_mul_lt_mul_right hfinal (pow_nonneg hp.le 3)

theorem height_of_quadratic_gap {g : Grid ℤ} (hg : SortedRootGrid g) {K q H : ℤ}
    (axis : Axial g H) (saving : H ≤ K*q^2) (small : 4*q^2 ≤ g 2 2-1) :
    55296*g 2 2 < K^3 := by
  have h := shifted_height_of_quadratic_gap hg axis saving small
  have hZ := nine_le_largest hg
  omega

theorem height_of_quadratic_gap_38400 {g : Grid ℤ} (hg : SortedRootGrid g) {K q H : ℤ}
    (axis : Axial g H) (saving : H ≤ K*q^2) (small : 4*q^2 ≤ g 2 2-1) :
    38400*g 2 2 < K^3 := by
  have h := height_of_quadratic_gap hg axis saving small
  have hZ := nine_le_largest hg
  omega

#print axioms nine_le_largest
#print axioms horizontal_bound
#print axioms axial_bound
#print axioms height_of_linear_gap
#print axioms shifted_height_of_linear_gap
#print axioms cutoff_560
#print axioms shifted_height_of_quadratic_gap
#print axioms height_of_quadratic_gap
#print axioms height_of_quadratic_gap_38400

end OMA.SemiMagicCubes.WholeSquareSharpAxialGap
