import WholeSquareMixedVandermondeArithmetic
import NonunitGapDeterminant

/-! The mixed minor loses at most the cubic excess of one nonunit pair. -/

namespace OMA.SemiMagicCubes.WholeSquareNonunitPair

open ResearchClaims NonunitGapDeterminant WholeSquareMixedMinor WholeSquareMixedVandermonde

/-- In the chosen orders, the only nonsingleton zero block is at rows 0,1 of column 2.
Row 2 may contain one further zero in columns 0,1. -/
structure ColumnPair (p : ℕ) (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) : Prop where
  first : (p : ℤ) ∣ g (r 0) (c 2)
  second : (p : ℤ) ∣ g (r 1) (c 2)
  outside : ¬ (p : ℤ) ∣ g (r 2) (c 2)
  unitBox : ∀ i j : Fin 2, ¬ (p : ℤ) ∣ g (r i.castSucc) (c j.castSucc)
  unitTail : (¬ (p : ℤ) ∣ g (r 2) (c 0)) ∨ (¬ (p : ℤ) ∣ g (r 2) (c 1))

private def mixed (g : Grid ℤ) (i k j l : Fin 3) : ℤ :=
  g k l - g k j - g i l + g i j

private theorem minor_on_basis (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) :
    minor (fun i j => g (r i) (c j)) =
      mixed g (r 0) (r 1) (c 0) (c 1) * mixed g (r 0) (r 2) (c 0) (c 2) -
      mixed g (r 0) (r 1) (c 0) (c 2) * mixed g (r 0) (r 2) (c 0) (c 1) := by
  exact corner_minor _

private theorem minor_det (g : Grid ℤ) :
    minor g = (Matrix.of fun i j => g i j+1).det - (Matrix.of g).det := by
  simp only [minor, m, Matrix.det_fin_three, Matrix.of_apply,
    show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

private theorem minor_dvd_of_regrid {g : Grid ℤ} {r c : Equiv.Perm (Fin 3)} {d : ℤ}
    (hd : d ∣ minor (fun i j => g (r i) (c j))) : d ∣ minor g := by
  have det_regrid (G : Grid ℤ) : (regrid G r c).det =
      ((Equiv.Perm.sign c : ℤˣ) : ℤ) * ((Equiv.Perm.sign r : ℤˣ) : ℤ) * (Matrix.of G).det := by
    rw [show regrid G r c = (((Matrix.of G).submatrix r id).submatrix id c) from rfl,
      Matrix.det_permute', Matrix.det_permute, mul_assoc]
    simp
  rw [minor_det] at hd ⊢
  change d ∣ (regrid (fun i j => g i j + 1) r c).det - (regrid g r c).det at hd
  rw [det_regrid, det_regrid, ← mul_sub] at hd
  simpa only [mul_assoc, Units.dvd_mul_left] using hd

private theorem row_at {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    g k 0 ^ 3 - g i 0 ^ 3 = g k j ^ 3 - g i j ^ 3 := by
  linear_combination AxialSearch.rectangle hg i k j 0

private theorem col_at {g : Grid ℤ} (hg : SortedRootGrid g) (j l i : Fin 3) :
    g 0 l ^ 3 - g 0 j ^ 3 = g i l ^ 3 - g i j ^ 3 := by
  linear_combination AxialSearch.rectangle hg i 0 j l

private theorem gap_coordinates {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    SixGaps.gapProduct g = delta (fun a => g a j ^ 3) * delta (fun b => g i b ^ 3) := by
  have e : SixGaps.gapProduct g = delta (fun a => g a 0 ^ 3) * delta (fun b => g 0 b ^ 3) := by
    simp only [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose, Fin.prod_univ_three,
      indexPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, delta]
    ring
  rw [e]
  simp only [delta, row_at hg 0 1 j, row_at hg 1 2 j, row_at hg 0 2 j,
    col_at hg 0 1 i, col_at hg 1 2 i, col_at hg 0 2 i]

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem val_unit_mul (u : ℤˣ) (z : ℤ) :
    padicValInt p ((u : ℤ)*z) = padicValInt p z := by
  simp [padicValInt, Int.natAbs_mul]

private theorem delta_det (a : Fin 3 → ℤ) : delta a = (Matrix.vandermonde a).det := by
  simp [delta, Matrix.vandermonde, Matrix.det_fin_three]
  ring

private theorem val_delta_perm (a : Fin 3 → ℤ) (r : Equiv.Perm (Fin 3)) :
    padicValInt p (delta (a ∘ r)) = padicValInt p (delta a) := by
  rw [delta_det, delta_det, show Matrix.vandermonde (a ∘ r) =
    (Matrix.vandermonde a).submatrix r id from rfl, Matrix.det_permute]
  simpa only [Int.cast_id] using val_unit_mul (p := p) (Equiv.Perm.sign r) (Matrix.vandermonde a).det

private theorem delta_nonzero {a : Fin 3 → ℤ} (inj : Function.Injective a) : delta a ≠ 0 :=
  mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (inj.ne (by decide : (1 : Fin 3) ≠ 0)))
    (sub_ne_zero.mpr (inj.ne (by decide : (2 : Fin 3) ≠ 1))))
    (sub_ne_zero.mpr (inj.ne (by decide : (2 : Fin 3) ≠ 0)))

private theorem delta_valuation {a : Fin 3 → ℤ} (inj : Function.Injective a) :
    padicValInt p (delta a) =
      padicValInt p (a 1-a 0) + padicValInt p (a 2-a 1) + padicValInt p (a 2-a 0) := by
  have nz {i k : Fin 3} (h : i ≠ k) : a i-a k ≠ 0 := sub_ne_zero.mpr (inj.ne h)
  have h₁ := nz (by decide : (1 : Fin 3) ≠ 0)
  have h₂ := nz (by decide : (2 : Fin 3) ≠ 1)
  have h₃ := nz (by decide : (2 : Fin 3) ≠ 0)
  rw [delta, padicValInt.mul (mul_ne_zero h₁ h₂) h₃, padicValInt.mul h₁ h₂]

private theorem val_cube_step {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) :
    padicValInt p (y^3-x^3) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro d
  have e : (p : ℤ) ∣ y^3 := by
    simpa using dvd_add d (dvd_pow hx (by decide : (3 : ℕ) ≠ 0))
  exact hy ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow e)

omit hp in
private theorem val_swap_sub (x y : ℤ) : padicValInt p (x-y) = padicValInt p (y-x) := by
  rw [show x-y = -(y-x) by ring]
  simp only [padicValInt, Int.natAbs_neg]

private theorem hp_row_unit {g : Grid ℤ} (hi : p % 3 = 2) (hg : SortedRootGrid g)
    {i k j : Fin 3} (hik : i ≠ k) (u : ¬ (p : ℤ) ∣ g i j) :
    (p : ℤ)^rowGapVal p g i k ∣ g k j-g i j := by
  simpa [rowDiffVal, rootVal, padicValInt.eq_zero_of_not_dvd u] using
    row_diff_dvd hi hg hik j

private theorem hp_col_unit {g : Grid ℤ} (hi : p % 3 = 2) (hg : SortedRootGrid g)
    {i j l : Fin 3} (hjl : j ≠ l)
    (u : (¬ (p : ℤ) ∣ g i j) ∨ (¬ (p : ℤ) ∣ g i l)) :
    (p : ℤ)^colGapVal p g j l ∣ g i l-g i j := by
  rcases u with h | h <;>
    simpa [colDiffVal, rootVal, padicValInt.eq_zero_of_not_dvd h] using
      col_diff_dvd hi hg hjl i

/-- The gap product sees the row pair and also the two other columns, which can collide. -/
theorem gap_valuation {g : Grid ℤ} (hg : SortedRootGrid g)
    {r c : Equiv.Perm (Fin 3)} (h : ColumnPair p g r c) :
    padicValInt p (SixGaps.gapProduct g) =
      rowGapVal p g (r 0) (r 1) + colGapVal p g (c 0) (c 1) := by
  let a := fun i => g i (c 2)^3
  let b := fun j => g (r 0) j^3
  have cub : Function.Injective (fun x : ℤ => x^3) :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective
  have ha : Function.Injective a := fun _ _ he => (hg.1 (cub he)).1
  have hb : Function.Injective b := fun _ _ he => (hg.1 (cub he)).2
  rw [gap_coordinates hg (r 0) (c 2)]
  change padicValInt p (delta a*delta b) = _
  rw [padicValInt.mul (delta_nonzero ha) (delta_nonzero hb),
    ← val_delta_perm (p := p) a r, ← val_delta_perm (p := p) b c,
    delta_valuation (ha.comp r.injective), delta_valuation (hb.comp c.injective)]
  simp only [Function.comp_apply, a, b]
  rw [val_cube_step h.second h.outside, val_cube_step h.first h.outside,
    val_swap_sub (g (r 0) (c 2)^3) (g (r 0) (c 1)^3),
    val_swap_sub (g (r 0) (c 2)^3) (g (r 0) (c 0)^3)]
  have hu0 : ¬ (p : ℤ) ∣ g (r 0) (c 0) := h.unitBox 0 0
  have hu1 : ¬ (p : ℤ) ∣ g (r 0) (c 1) := h.unitBox 0 1
  rw [val_cube_step h.first hu1, val_cube_step h.first hu0]
  simp only [rowGapVal, colGapVal, row_at hg (r 0) (r 1) (c 2),
    col_at hg (c 0) (c 1) (r 0), add_zero]

/-- The root-step exponent of the singular pair and the full gap exponent of the
other two columns are credited together to the mixed minor. -/
theorem pair_credit {g : Grid ℤ} (hi : p % 3 = 2) (hg : SortedRootGrid g)
    {r c : Equiv.Perm (Fin 3)} (h : ColumnPair p g r c) :
    (p : ℤ)^(rowDiffVal p g (r 0) (r 1) (c 2) + colGapVal p g (c 0) (c 1)) ∣ minor g := by
  let d := rowDiffVal p g (r 0) (r 1) (c 2)
  let e := rowGapVal p g (r 0) (r 1)
  let f := colGapVal p g (c 0) (c 1)
  have r01 : r 0 ≠ r 1 := r.injective.ne (by decide)
  have c01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  have u00 : ¬ (p : ℤ) ∣ g (r 0) (c 0) := h.unitBox 0 0
  have u10 : ¬ (p : ℤ) ∣ g (r 1) (c 0) := h.unitBox 1 0
  have u01 : ¬ (p : ℤ) ∣ g (r 0) (c 1) := h.unitBox 0 1
  have u11 : ¬ (p : ℤ) ∣ g (r 1) (c 1) := h.unitBox 1 1
  have de : d ≤ e := Nat.sub_le _ _
  have full : (p : ℤ)^(e+f) ∣ mixed g (r 0) (r 1) (c 0) (c 1) := by
    simpa [mixedVal, u00, u10, u01, u11, mixed, e, f] using mixed_dvd hi hg r01 c01
  have across_pair : (p : ℤ)^d ∣ mixed g (r 0) (r 1) (c 0) (c 2) := by
    have h₁ : (p : ℤ)^d ∣ g (r 1) (c 2)-g (r 0) (c 2) := row_diff_dvd hi hg r01 (c 2)
    have h₂ : (p : ℤ)^d ∣ g (r 1) (c 0)-g (r 0) (c 0) :=
      (pow_dvd_pow _ de).trans (hp_row_unit hi hg r01 u00)
    rw [show mixed g (r 0) (r 1) (c 0) (c 2) =
      (g (r 1) (c 2)-g (r 0) (c 2)) - (g (r 1) (c 0)-g (r 0) (c 0)) by unfold mixed; ring]
    exact dvd_sub h₁ h₂
  have across_units : (p : ℤ)^f ∣ mixed g (r 0) (r 2) (c 0) (c 1) := by
    have h₁ : (p : ℤ)^f ∣ g (r 2) (c 1)-g (r 2) (c 0) := hp_col_unit hi hg c01 h.unitTail
    have h₂ : (p : ℤ)^f ∣ g (r 0) (c 1)-g (r 0) (c 0) := hp_col_unit hi hg c01 (Or.inl u00)
    rw [show mixed g (r 0) (r 2) (c 0) (c 1) =
      (g (r 2) (c 1)-g (r 2) (c 0)) - (g (r 0) (c 1)-g (r 0) (c 0)) by unfold mixed; ring]
    exact dvd_sub h₁ h₂
  apply minor_dvd_of_regrid (r := r) (c := c)
  rw [minor_on_basis]
  change (p : ℤ)^(d+f) ∣ _
  apply dvd_sub
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.add_le_add_right de f)).trans full) _
  · rw [pow_add]
    exact mul_dvd_mul across_pair across_units

theorem residual_valuation_bound {g : Grid ℤ} (hi : p % 3 = 2) (hg : SortedRootGrid g)
    {r c : Equiv.Perm (Fin 3)} (h : ColumnPair p g r c) :
    padicValInt p (residual g) ≤
      2 * min (padicValInt p (g (r 0) (c 2))) (padicValInt p (g (r 1) (c 2))) := by
  let e := rowGapVal p g (r 0) (r 1)
  let f := colGapVal p g (c 0) (c 1)
  let d := rowDiffVal p g (r 0) (r 1) (c 2)
  have de : d ≤ e := Nat.sub_le _ _
  have hΔ : padicValInt p (SixGaps.gapProduct g) = e+f := gap_valuation hg h
  have dvdΔ : (p : ℤ)^(d+f) ∣ SixGaps.gapProduct g :=
    (pow_dvd_pow _ (Nat.add_le_add_right de f)).trans (by rw [← hΔ]; exact padicValInt_dvd _)
  have dvdC : (p : ℤ)^(d+f) ∣ captured g := Int.dvd_coe_gcd dvdΔ (pair_credit hi hg h)
  have cp : 0 < captured g := by
    unfold captured
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) (ResidualGapProduct.gapProduct_pos hg).ne'
  have credit : d+f ≤ padicValInt p (captured g) :=
    ((padicValInt_dvd_iff _ _).mp dvdC).resolve_left cp.ne'
  have fac := congrArg (padicValInt p) (residual_factor g)
  rw [padicValInt.mul cp.ne' (residual_pos hg).ne', hΔ] at fac
  have eq := row_diff_eq hi hg (r.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (c 2)
  change padicValInt p (g (r 1) (c 2)-g (r 0) (c 2)) +
    2 * min (padicValInt p (g (r 0) (c 2))) (padicValInt p (g (r 1) (c 2))) = e at eq
  dsimp only [d, rowDiffVal, rootVal] at credit
  change e - 2*min (padicValInt p (g (r 0) (c 2))) (padicValInt p (g (r 1) (c 2))) +
    f ≤ padicValInt p (captured g) at credit
  omega

/-- The same estimate applies to a row pair by transposing the root grid. -/
theorem residual_valuation_bound_transpose {g : Grid ℤ} (hi : p % 3 = 2)
    (hg : SortedRootGrid g) {r c : Equiv.Perm (Fin 3)}
    (h : ColumnPair p (SixGaps.transpose g) r c) :
    padicValInt p (residual g) ≤
      2 * min (padicValInt p (g (c 2) (r 0))) (padicValInt p (g (c 2) (r 1))) := by
  have d : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := by
    unfold SixGaps.gapProduct
    exact mul_comm _ _
  have k : minor (SixGaps.transpose g) = minor g := by
    simp only [minor, m, SixGaps.transpose]
    ring
  have hR : residual (SixGaps.transpose g) = residual g := by
    simp only [WholeSquareMixedVandermonde.residual, captured, d, k]
  rw [← hR]
  exact residual_valuation_bound hi (AxialSearch.transpose_grid hg) h

#print ColumnPair
#check @residual_valuation_bound
#check @residual_valuation_bound_transpose

#print axioms gap_valuation
#print axioms pair_credit
#print axioms residual_valuation_bound
#print axioms residual_valuation_bound_transpose

end OMA.SemiMagicCubes.WholeSquareNonunitPair
