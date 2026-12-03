import ExclusiveDiagonalReduction

/-! The eighteen marked pairs on the nine sections of the common-sum cubic
surface. Their tripling coordinates expose factors private to an endpoint. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalReduction

private def phi (D x : ℚ) := x^9-96*D*x^6+48*D^2*x^3+64*D^3
private def psiSq (D x : ℚ) := 9*x^2*(x^3+4*D)^2

/-- Chord and tangent on the short Mordell model, with the three required
nonvanishing conditions supplied by the two distinct positive endpoints. -/
private theorem short_triple {D x y : ℚ} (h : (curve D).toAffine.Nonsingular x y)
    (hx0 : x≠0) (y0 : y≠0) (d4 : x^3+4*D≠0) :
    ∃ (x₃ y₃ : ℚ) (h₃ : (curve D).toAffine.Nonsingular x₃ y₃),
      (3 : ℕ) • (Affine.Point.some x y h) = Affine.Point.some x₃ y₃ h₃ ∧
      x₃=phi D x/psiSq D x := by
  have e := eqn_c h.left
  have d0 : x^3+D≠0 := e ▸ pow_ne_zero 2 y0
  have hne : ¬ (x = x ∧ y = (curve D).toAffine.negY x y) := by
    rintro ⟨-, h'⟩; rw [negY_c] at h'; apply y0; linear_combination h' / 2
  set L := (curve D).toAffine.slope x x y y with hLdef
  have hL : L = 3 * x ^ 2 / (2 * y) := by
    rw [hLdef, Affine.slope_of_Y_ne rfl (fun h' => hne ⟨rfl, h'⟩)]
    simp only [negY_c, curve_a₁, curve_a₂, curve_a₄]
    ring
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + D)) := by
    rw [hL, div_pow, mul_pow, ← e]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  set x₂ := (curve D).toAffine.addX x x L with hx2def
  set y₂ := (curve D).toAffine.addY x x y L with hy2def
  have hx2 : x₂ = 9 * x ^ 4 / (4 * (x ^ 3 + D)) - 2 * x := by
    rw [hx2def, addX_c, hL2]; ring
  have hy2 : y₂ = -(L * (x₂ - x) + y) := by
    simp only [hy2def, hx2def, addY_c, addX_c]
  have hδ : x₂ - x = -3 * x * (x ^ 3 + 4 * D) / (4 * (x ^ 3 + D)) := by
    rw [hx2]; field_simp; ring
  have δ0 : x₂ - x ≠ 0 := by
    rw [hδ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) d4)
      (mul_ne_zero (by norm_num) d0)
  have h2 : (2 : ℕ) • (Affine.Point.some x y h : (curve D).toAffine.Point) =
      Affine.Point.some x₂ y₂ (Affine.nonsingular_add h h hne) := by
    rw [two_nsmul, Affine.Point.add_some hne]
  have hne2 : ¬ (x₂ = x ∧ y₂ = (curve D).toAffine.negY x y) := fun e' => δ0 (sub_eq_zero.mpr e'.1)
  set L' := (curve D).toAffine.slope x₂ x y₂ y with hL'def
  have hL' : L' = -L - 2 * y / (x₂ - x) := by
    rw [hL'def, Affine.slope_of_X_ne (fun e' => δ0 (sub_eq_zero.mpr e')), hy2]
    field_simp
    ring
  have hL'2 : L' ^ 2 = 9 * x ^ 4 / (4 * (x ^ 3 + D)) + 4 * (3 * x ^ 2 / 2) / (x₂ - x) +
      4 * (x ^ 3 + D) / (x₂ - x) ^ 2 := by
    rw [hL', ← hL2, ← hLy, ← e]
    field_simp
    ring
  refine ⟨(curve D).toAffine.addX x₂ x L', (curve D).toAffine.addY x₂ x y₂ L',
    Affine.nonsingular_add (Affine.nonsingular_add h h hne) h hne2, ?_, ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, h2, Affine.Point.add_some hne2]
  · rw [addX_c, hL'2, hδ, hx2, phi, psiSq]
    field_simp
    ring

def q {K : Type*} [CommRing K] (a b : K) := a^2-a*b+b^2
def twist {K : Type*} [CommRing K] (a b : K) := -432*(a^3+b^3)^2
def wx {K : Type*} [CommRing K] (a b : K) := 12*q a b
def wy {K : Type*} [CommRing K] (a b : K) := 36*(a-b)*q a b

def kernelValue {K : Type*} [Field K] (A B : K) := 4*((A+B)^2/(A*B)-1)
def tripX {K : Type*} [Field K] (a b : K) := a*b*kernelValue (a^3) (b^3)

theorem marked_equation (a b : ℚ) : wy a b^2=wx a b^3+twist a b := by
  unfold wy wx twist q; ring

theorem triple_coord {a b : ℚ} (ha : 0<a) (hb : 0<b) (ne : a≠b) :
    ∃ h y h', (3 : ℕ) • (Affine.Point.some (wx a b) (wy a b) h :
      (curve (twist a b)).toAffine.Point)=Affine.Point.some (tripX a b) y h' := by
  have qab : 0<q a b := by unfold q; nlinarith only [sq_nonneg (a-b),mul_pos ha hb]
  have x0 : wx a b≠0 := by unfold wx; positivity
  have y0 : wy a b≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ne)) qab.ne'
  have h : (curve (twist a b)).toAffine.Nonsingular (wx a b) (wy a b) := by
    rw [Affine.nonsingular_iff']
    refine ⟨?_,Or.inr ?_⟩
    · exact equation_c (marked_equation a b)
    · simp only [curve_a₁,curve_a₃,zero_mul,add_zero]; exact mul_ne_zero (by norm_num) y0
  have fac : wx a b^3+4*twist a b= -5184*a*b*q a b^2 := by unfold wx twist q; ring
  have d4 : wx a b^3+4*twist a b≠0 := by rw [fac]; positivity
  obtain ⟨x,y,h',hp,hx⟩ := short_triple h x0 y0 d4
  have e : x=tripX a b := by
    rw [hx,phi,psiSq,fac,wx,twist,tripX,kernelValue]
    field_simp [qab.ne',ha.ne',hb.ne']
    unfold q
    ring
  clear hx
  subst x
  exact ⟨h,y,h',hp⟩

theorem numerator {K : Type*} [Field K] {a b : K} (ha : a≠0) (hb : b≠0) :
    tripX a b*(a*b)^2=4*((a^3+b^3)^2-(a*b)^3) := by
  unfold tripX kernelValue; field_simp

theorem weighted {K : Type*} [Field K] {a b : K} (ha : a≠0) (hb : b≠0) :
    tripX a b/(a*b)=kernelValue (a^3) (b^3) := by
  unfold tripX; field_simp

#print axioms marked_equation
#print axioms triple_coord
#print axioms numerator
#print axioms weighted

end OMA.SemiMagicCubes.WholeSquareTransversalSum
