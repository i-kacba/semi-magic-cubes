import WholeSquareSixShiftKummer
import WholeSquareSixShiftDual
import WholeSquareSixShiftWeakThree

/-! Explicit composition of the two rational 3-isogenies on the abscissae. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftIsogeny
open WeierstrassCurve WholeSquareSixShiftArithmetic
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₃ curve_a₄)
open ExclusiveDiagonalReduction (negY_c addX_c addY_c)
open WholeSquareSixShiftWeakThree (AtMostNine)

def Fx3 (x : ℚ) : ℚ := x ^ 9 - 96 * 9 * x ^ 6 + 48 * 9 ^ 2 * x ^ 3 +
  64 * 9 ^ 3
def Gx3 (x : ℚ) : ℚ := 9 * x ^ 2 * (x ^ 3 + 36) ^ 2

/-- The closed form of `3R` for a point with `x ≠ 0`. -/
theorem triple_some3 {x y : ℚ} (h : E.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : E.Nonsingular x₃ y₃), (3 : ℕ) • (Affine.Point.some x y h) =
      Affine.Point.some x₃ y₃ h₃ ∧ x₃ = Fx3 x / Gx3 x := by
  have e := WholeSquareSixShiftKummer.eqn h
  have y0 : y≠0 := fun hy => no_cube x (by rw [hy] at e; linarith)
  have d0 : x^3+9≠0 := by rw [←e]; exact pow_ne_zero 2 y0
  have d4 : x^3+36≠0 := by nlinarith [sq_nonneg y]
  have hne : ¬ (x = x ∧ y = E.negY x y) := by
    rintro ⟨-, h'⟩; rw [negY_c] at h'; apply y0; linear_combination h' / 2
  set L := E.slope x x y y with hLdef
  have hL : L = 3 * x ^ 2 / (2 * y) := by
    rw [hLdef, Affine.slope_of_Y_ne rfl (fun h' => hne ⟨rfl, h'⟩)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    ring
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 9)) := by
    rw [hL, div_pow, mul_pow, ← e]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  set x₂ := E.addX x x L with hx2def
  set y₂ := E.addY x x y L with hy2def
  have hx2 : x₂ = 9 * x ^ 4 / (4 * (x ^ 3 + 9)) - 2 * x := by
    rw [hx2def, addX_c, hL2]; ring
  have hy2 : y₂ = -(L * (x₂ - x) + y) := by
    simp only [hy2def, hx2def, addY_c, addX_c]
  have hδ : x₂ - x = -3 * x * (x ^ 3 + 36) / (4 * (x ^ 3 + 9)) := by
    rw [hx2]; field_simp; ring
  have δ0 : x₂ - x ≠ 0 := by
    rw [hδ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) d4)
      (mul_ne_zero (by norm_num) d0)
  have h2 : (2 : ℕ) • (Affine.Point.some x y h : E.Point) =
      Affine.Point.some x₂ y₂ (Affine.nonsingular_add h h hne) := by
    rw [two_nsmul, Affine.Point.add_some hne]
  have hne2 : ¬ (x₂ = x ∧ y₂ = E.negY x y) := fun e' => δ0 (sub_eq_zero.mpr e'.1)
  set L' := E.slope x₂ x y₂ y with hL'def
  have hL' : L' = -L - 2 * y / (x₂ - x) := by
    rw [hL'def, Affine.slope_of_X_ne (fun e' => δ0 (sub_eq_zero.mpr e')), hy2]
    field_simp
    ring
  have hL'2 : L' ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + 9)) + 4 * (3 * x ^ 2 / 2) / (x₂ - x) +
      4 * (x ^ 3 + 9) / (x₂ - x) ^ 2 := by
    rw [hL', ← hL2, ← hLy, ← e]
    field_simp
    ring
  refine ⟨E.addX x₂ x L', E.addY x₂ x y₂ L',
    Affine.nonsingular_add (Affine.nonsingular_add h h hne) h hne2, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2, Affine.Point.add_some hne2]
  · rw [addX_c, hL'2, hδ, hx2, Fx3, Gx3]
    field_simp [hx0,d4,d0]
    ring


theorem dual_chart {u v : ℚ} (e : v^3-u^3=6) :
    let x := 18/(v-u)
    let y := 27*(v+u)/(v-u)
    x≠0 ∧ y^2=x^3-243 ∧ (x^3-972)/(9*x^2)=u*v := by
  have dn : v-u≠0 := fun h => by rw [sub_eq_zero.mp h] at e; linarith
  dsimp only
  refine ⟨div_ne_zero (by norm_num) dn,?_,?_⟩
  · field_simp [dn]; linear_combination 972*e
  · field_simp [dn]; linear_combination -972*e

theorem kernel_triple {P : E.Point} (nz : P≠0) {u v : ℚ}
    (e : v^3-u^3=6) (hx : X P=u*v) : ∃ R : E.Point, P=(3:ℤ) • R := by
  obtain ⟨x,y,eq,rfl⟩ := affine_of_nonzero nz
  change x=u*v at hx
  obtain ⟨wn,we,dual⟩ := dual_chart e
  obtain ⟨s,t,sn,st,forward⟩ := WholeSquareSixShiftDual.dual_preimage we
  obtain ⟨a,b,h,tr,xa⟩ := triple_some3 (nonsingular st) sn
  have d4 : s^3+36≠0 := by nlinarith [sq_nonneg t]
  have composed : Fx3 s/Gx3 s = (((s^3+36)/s^2)^3-972)/(9*((s^3+36)/s^2)^2) := by
    dsimp [Fx3,Gx3]; field_simp [sn,d4]; ring
  rw [composed,←forward,dual,←hx] at xa
  subst a
  rcases WholeSquareSixShiftSaturation.same_X eq (WholeSquareSixShiftKummer.eqn h) with hp|hp
  · exact ⟨_,hp.trans tr.symm⟩
  · refine ⟨-point s t st,?_⟩
    rw [zsmul_neg,hp]; exact congrArg Neg.neg tr.symm

theorem at_most_nine : AtMostNine := by
  intro f
  obtain ⟨i,j,ne,eq⟩ := WholeSquareSixShiftKummer.ten_points f
  refine ⟨i,j,ne,?_⟩
  rcases WholeSquareSixShiftKummer.kernel_cover eq with z|⟨u,v,e,x,nz⟩
  · exact ⟨0,z.trans (zsmul_zero (3:ℤ)).symm⟩
  · exact kernel_triple nz e x


open WholeSquareSixShiftWeakThree (coset distinct_coset)

/-- The nine representatives give the cardinality of the actual tripling quotient. -/
theorem quotient_card : Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 3).range)=9 := by
  let H := (nsmulAddMonoidHom (α:=E.Point) 3).range
  let rep : Fin 9 → E.Point ⧸ H := fun i => (coset i : E.Point ⧸ H)
  have inj : Function.Injective rep := by
    intro i j eq
    obtain ⟨R,r⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
    exact distinct_coset (R:=R) r.symm
  have sur : Function.Surjective rep := by
    intro q
    obtain ⟨P,rfl⟩ := Quotient.exists_rep q
    obtain ⟨i,j,ne,R,eq⟩ := at_most_nine (Fin.cases P coset)
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rename_i j
      refine ⟨j,Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ⟨R,eq.symm⟩)⟩
    · rename_i i
      exact ⟨i,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨R,eq.symm⟩⟩
    · exact (ne (congrArg Fin.succ (distinct_coset eq))).elim
  simpa using (Nat.card_congr (Equiv.ofBijective rep ⟨inj,sur⟩)).symm

#print axioms quotient_card

#print axioms triple_some3
#print axioms dual_chart
#print axioms kernel_triple
#print axioms at_most_nine
end OMA.SemiMagicCubes.WholeSquareSixShiftIsogeny
