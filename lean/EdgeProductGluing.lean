import Mathlib

/-! # Gluing rational rectangles of cubes along an edge -/

namespace OMA.SemiMagicCubes.EdgeGluing

def m (a b c d : ℚ) := b+c-a-d
def n (a b c d : ℚ) := b^2+c^2-a^2-d^2
def edge (a b c d : ℚ) := (b-a)*(c-a)*(d-b)*(d-c)
def slope (a b c d : ℚ) := n a b c d / (m a b c d)^2

structure PositiveRect (a b c d : ℚ) : Prop where
  ha : 0 < a
  hab : a < b
  hac : a < c
  hbd : b < d
  hcd : c < d
  cubes : a^3+d^3=b^3+c^3

structure PositiveStrip (a b c d e f : ℚ) : Prop where
  left : PositiveRect a b d e
  right : PositiveRect b c e f

theorem enclosing {a b c d e f : ℚ} (h : PositiveStrip a b c d e f) :
    PositiveRect a c d f := by
  exact ⟨h.left.ha, h.left.hab.trans h.right.hab, h.left.hac, h.right.hbd,
    h.left.hcd.trans h.right.hcd, by linear_combination h.left.cubes + h.right.cubes⟩

theorem rectangle_positive {a b c d : ℚ} (h : PositiveRect a b c d) :
    0 < m a b c d ∧ 0 < n a b c d := by
  obtain ⟨ha, hab, hac, hbd, hcd, he⟩ := h
  have hb := ha.trans hab
  have hc := ha.trans hac
  constructor
  · by_contra! hn
    have le : b+c-a ≤ d := by unfold m at hn; linarith
    have cub : (b+c-a)^3 ≤ d^3 := by gcongr; linarith
    have hu : 0 < 3*(b-a)*(c-a)*(b+c) := by positivity
    have eq : (b+c-a)^3-d^3=3*(b-a)*(c-a)*(b+c) := by linear_combination -he
    linarith
  · have pos : 0 < (a+b)*(d^2+d*c+c^2) - (c+d)*(b^2+b*a+a^2) := by
      obtain ⟨u, hu, rfl⟩ : ∃ u : ℚ, 0 < u ∧ c=a+u := ⟨c-a, by linarith, by ring⟩
      obtain ⟨v, hv, rfl⟩ : ∃ v : ℚ, 0 < v ∧ d=b+v := ⟨d-b, by linarith, by ring⟩
      ring_nf
      positivity
    have eq : n a b c d * (d^2+d*c+c^2) =
        (b-a)*((a+b)*(d^2+d*c+c^2) - (c+d)*(b^2+b*a+a^2)) := by
      unfold n
      linear_combination -(c+d)*he
    have hp := mul_pos (sub_pos.mpr hab) pos
    rw [← eq] at hp
    exact pos_of_mul_pos_left hp (by have hd := hc.trans hcd; positivity)

theorem edge_identity (a b c d : ℚ) :
    (m a b c d)^4 + 3*(n a b c d)^2 - 12*edge a b c d =
      -4*m a b c d*(a^3+d^3-b^3-c^3) := by unfold m n edge; ring

theorem strip_mixed_sums (a b c d e f : ℚ) :
    m a c d f = m a b d e + m b c e f ∧
    n a c d f = n a b d e + n b c e f := by unfold m n; constructor <;> ring

theorem strip_slopes {a b c d e f : ℚ} (h : PositiveStrip a b c d e f) :
    let u := m a b d e
    let v := m b c e f
    let z₁ := slope a b d e
    let z₂ := slope b c e f
    let z₃ := slope a c d f
    z₃ = (z₁*u^2 + z₂*v^2)/(u+v)^2 ∧
    z₃*(z₁+z₂)-z₁*z₂ = ((z₁*u-z₂*v)/(u+v))^2 ∧
    z₃ < max z₁ z₂ := by
  dsimp only
  obtain ⟨hu, hn₁⟩ := rectangle_positive h.left
  obtain ⟨hv, hn₂⟩ := rectangle_positive h.right
  obtain ⟨hm, hn⟩ := strip_mixed_sums a b c d e f
  generalize hz₁ : slope a b d e = z₁
  generalize hz₂ : slope b c e f = z₂
  have hx₁ : z₁*(m a b d e)^2 = n a b d e := ((div_eq_iff (by positivity)).mp hz₁).symm
  have hx₂ : z₂*(m b c e f)^2 = n b c e f := ((div_eq_iff (by positivity)).mp hz₂).symm
  have h₁ : 0 < z₁ := by rw [← hz₁]; unfold slope; positivity
  have hpos : 0 < m a b d e + m b c e f := add_pos hu hv
  have hz₃ : slope a c d f =
      (z₁*(m a b d e)^2+z₂*(m b c e f)^2)/(m a b d e + m b c e f)^2 := by
    unfold slope
    rw [hm, hn, hx₁, hx₂]
  refine ⟨hz₃, ?_, ?_⟩
  · rw [hz₃]
    field_simp
    ring
  · rw [hz₃, div_lt_iff₀ (sq_pos_of_pos hpos)]
    have hi := mul_le_mul_of_nonneg_right (le_max_left z₁ z₂) (sq_nonneg (m a b d e))
    have hj := mul_le_mul_of_nonneg_right (le_max_right z₁ z₂) (sq_nonneg (m b c e f))
    have hk : 0 < max z₁ z₂ * m a b d e * m b c e f := by
      exact mul_pos (mul_pos (h₁.trans_le (le_max_left ..)) hu) hv
    nlinarith only [hi, hj, hk]

theorem smooth9_example :
    PositiveRect 8289411 21578755 27755286 31366390 ∧
    edge 8289411 21578755 27755286 31366390 = 9*5645640^4 ∧
    slope 8289411 21578755 27755286 31366390 = 47/24 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num [edge, slope, m, n]

theorem smooth27_example :
    PositiveRect 1 9 10 12 ∧ edge 1 9 10 12 = 27*2^4 ∧ slope 1 9 10 12 = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num [edge, slope, m, n]

def marked (a b c d t : ℚ) : ℚ × ℚ :=
  (-3*(m a b c d)^2/t^2, 9*m a b c d*n a b c d/t^3)

theorem repeated_strip_example :
    PositiveStrip 119 168 668 378 385 705 ∧
    edge 119 168 378 385 = 8029*7^4 ∧ edge 168 668 385 705 = 8029*20^4 ∧
    marked 119 168 378 385 7 = (-108, 9612) ∧ marked 168 668 385 705 20 = (-243, 14013) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [edge, marked, m, n, Prod.ext_iff]

theorem marked_curve {a b c d D t : ℚ} (h : PositiveRect a b c d) (ht : t ≠ 0)
    (he : edge a b c d = D*t^4) :
    (marked a b c d t).2^2 = (marked a b c d t).1^3 -108*D*(marked a b c d t).1 := by
  have hid := edge_identity a b c d
  have hc : a^3+d^3-b^3-c^3=0 := by linarith [h.cubes]
  rw [hc, mul_zero, he] at hid
  dsimp [marked]
  field_simp
  linear_combination 27*(m a b c d)^2*hid

#print axioms enclosing
#print axioms rectangle_positive
#print axioms edge_identity
#print axioms strip_mixed_sums
#print axioms strip_slopes
#print axioms smooth9_example
#print axioms smooth27_example
#print axioms repeated_strip_example
#print axioms marked_curve

/-- The repeated twist, over the rationals or a good residue field. -/
def W (F : Type*) [Field F] : WeierstrassCurve.Affine F := ⟨0, 0, 0, -108*8029, 0⟩

def pt {F : Type*} [Field F] (x y : F) (he : y^2=x^3-108*8029*x) (hy : 2*y≠0) :
    (W F).Point :=
  .some x y (by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    simpa [W, sub_eq_add_neg] using And.intro he
      (Or.inr hy : ((0:F) * y - (3*x^2+2*0*x+(-108*8029)) ≠ 0) ∨ 2*y ≠ 0))

def Q : (W ℚ).Point := pt (-108) 9612 (by norm_num) (by norm_num)
def R : (W ℚ).Point := pt (-243) 14013 (by norm_num) (by norm_num)

instance : Fact (Nat.Prime 11) := ⟨by decide⟩
instance : Fact (Nat.Prime 47) := ⟨by decide⟩

def Q11 : (W (ZMod 11)).Point := pt (-108) 9612 (by decide) (by decide)
def R11 : (W (ZMod 11)).Point := pt (-243) 14013 (by decide) (by decide)
def A11 : (W (ZMod 11)).Point := pt 4 1 (by decide) (by decide)
def Q47 : (W (ZMod 47)).Point := pt (-108) 9612 (by decide) (by decide)
def R47 : (W (ZMod 47)).Point := pt (-243) 14013 (by decide) (by decide)
def A47 : (W (ZMod 47)).Point := pt 28 32 (by decide) (by decide)

/-- Identify a double using a tangent with a supplied slope, without computing inverses. -/
theorem double_pt {F : Type*} [Field F] [DecidableEq F] {x y u v l : F}
    {e₁ : y^2=x^3-108*8029*x} {h₁ : 2*y≠0}
    {e₂ : v^2=u^3-108*8029*u} {h₂ : 2*v≠0}
    (ht : l*(2*y)=3*x^2-108*8029) (hu : u=l^2-2*x) (hv : v=l*(x-u)-y) :
    (2:ℕ) • pt x y e₁ h₁ = pt u v e₂ h₂ := by
  have hn : y ≠ (W F).negY x y := by
    dsimp [W, WeierstrassCurve.Affine.negY]
    intro h
    apply h₁
    linear_combination h
  have hs : (W F).slope x x y y = l := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn]
    dsimp [W, WeierstrassCurve.Affine.negY]
    simp only [zero_mul, sub_zero]
    rw [show y - -y = 2*y by ring]
    apply (div_eq_iff h₁).mpr
    linear_combination -ht
  unfold pt
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn,
      WeierstrassCurve.Affine.Point.some.injEq]
  dsimp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX]
  rw [hs, hv, hu]
  dsimp [W]
  constructor <;> ring

private def p11_5_4 : (W (ZMod 11)).Point := pt 5 4 (by decide) (by decide)
private def p11_4_10 : (W (ZMod 11)).Point := pt 4 10 (by decide) (by decide)
private theorem twice_Q11 : (2:ℕ) • Q11 = p11_5_4 :=
  double_pt (l := (3:ZMod 11)) (by decide) (by decide) (by decide)
private theorem twice_p11_5_4 : (2:ℕ) • p11_5_4 = A11 :=
  double_pt (l := (5:ZMod 11)) (by decide) (by decide) (by decide)
private theorem twice_R11 : (2:ℕ) • R11 = p11_5_4 :=
  double_pt (l := (5:ZMod 11)) (by decide) (by decide) (by decide)
private theorem twice_A11 : (2:ℕ) • A11 = p11_4_10 :=
  double_pt (l := (1:ZMod 11)) (by decide) (by decide) (by decide)
private theorem neg_A11 : -A11 = p11_4_10 := by
  unfold A11 p11_4_10 pt
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  decide
theorem reduction11 : (4:ℕ) • Q11 = A11 ∧ (4:ℕ) • R11 = A11 ∧
    (3:ℕ) • A11 = 0 ∧ A11 ≠ 0 := by
  refine ⟨?_, ?_, ?_, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  · rw [show (4:ℕ)=2*2 by decide, mul_smul, twice_Q11, twice_p11_5_4]
  · rw [show (4:ℕ)=2*2 by decide, mul_smul, twice_R11, twice_p11_5_4]
  · rw [show (3:ℕ)=2+1 by decide, add_smul, one_smul, twice_A11, ← neg_A11, neg_add_cancel]

private def p47_6_29 : (W (ZMod 47)).Point := pt 6 29 (by decide) (by decide)
private def p47_12_39 : (W (ZMod 47)).Point := pt 12 39 (by decide) (by decide)
private def p47_4_18 : (W (ZMod 47)).Point := pt 4 18 (by decide) (by decide)
private def p47_6_18 : (W (ZMod 47)).Point := pt 6 18 (by decide) (by decide)
private def p47_12_8 : (W (ZMod 47)).Point := pt 12 8 (by decide) (by decide)
private def p47_4_29 : (W (ZMod 47)).Point := pt 4 29 (by decide) (by decide)
private def p47_28_15 : (W (ZMod 47)).Point := pt 28 15 (by decide) (by decide)
private theorem twice_Q47 : (2:ℕ) • Q47 = p47_6_29 :=
  double_pt (l := (42:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_6_29 : (2:ℕ) • p47_6_29 = p47_12_39 :=
  double_pt (l := (20:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_12_39 : (2:ℕ) • p47_12_39 = p47_4_18 :=
  double_pt (l := (13:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_4_18 : (2:ℕ) • p47_4_18 = A47 :=
  double_pt (l := (41:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_R47 : (2:ℕ) • R47 = p47_6_18 :=
  double_pt (l := (15:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_6_18 : (2:ℕ) • p47_6_18 = p47_12_8 :=
  double_pt (l := (27:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_12_8 : (2:ℕ) • p47_12_8 = p47_4_29 :=
  double_pt (l := (34:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_p47_4_29 : (2:ℕ) • p47_4_29 = p47_28_15 :=
  double_pt (l := (6:ZMod 47)) (by decide) (by decide) (by decide)
private theorem twice_A47 : (2:ℕ) • A47 = p47_28_15 :=
  double_pt (l := (15:ZMod 47)) (by decide) (by decide) (by decide)
private theorem neg_A47 : -A47 = p47_28_15 := by
  unfold A47 p47_28_15 pt
  rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
  decide
theorem reduction47 : (16:ℕ) • Q47 = A47 ∧ (16:ℕ) • R47 = -A47 ∧
    (3:ℕ) • A47 = 0 ∧ A47 ≠ 0 := by
  refine ⟨?_, ?_, ?_, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
  · rw [show (16:ℕ)=2*(2*(2*2)) by decide, mul_smul, mul_smul, mul_smul, twice_Q47, twice_p47_6_29, twice_p47_12_39, twice_p47_4_18]
  · rw [show (16:ℕ)=2*(2*(2*2)) by decide, mul_smul, mul_smul, mul_smul, twice_R47, twice_p47_6_18, twice_p47_12_8, twice_p47_4_29, neg_A47]
  · rw [show (3:ℕ)=2+1 by decide, add_smul, one_smul, twice_A47, ← neg_A47, neg_add_cancel]

#print axioms reduction11
#print axioms reduction47

theorem strip_quartic {a b c d e f D t : ℚ} (h : PositiveStrip a b c d e f)
    (he : edge a c d f = D*t^4) :
    let u := m a b d e
    let v := m b c e f
    (u+v)^4 + 3*(slope a b d e*u^2 + slope b c e f*v^2)^2 = 12*D*t^4 := by
  dsimp only
  have H := edge_identity a c d f
  have C : a^3+f^3-c^3-d^3=0 := by linarith [(enclosing h).cubes]
  rw [C, mul_zero, he] at H
  obtain ⟨hm, hn⟩ := strip_mixed_sums a b c d e f
  have hu := (rectangle_positive h.left).1
  have hv := (rectangle_positive h.right).1
  have Z (a b c d : ℚ) (hh : 0 < m a b c d) :
      slope a b c d * (m a b c d)^2 = n a b c d := div_mul_cancel₀ _ (by positivity)
  rw [Z _ _ _ _ hu, Z _ _ _ _ hv, ← hm, ← hn]
  linarith only [H]

/-- Concrete arithmetic consequence of rank zero, kept separate from its descent proof. -/
def NoNonzeroOrdinate (A : ℚ) : Prop := ∀ x y : ℚ, y^2=x^3+A*x → y=0

theorem equal_slopes_auxiliary {u v z D t : ℚ} (hz : 0<z) (hD : 0<D)
    (ht : t≠0) (huv : u≠v)
    (he : (u+v)^4 + 3*(z*u^2+z*v^2)^2=12*D*t^4) :
    ¬NoNonzeroOrdinate (-576*D*z^2*(4+3*z^2)) := by
  let U := u+v
  let V := u-v
  let H := 48*D*(4+3*z^2)
  let L := (4+3*z^2)*U^2+3*z^2*V^2
  have hV : V ≠ 0 := sub_ne_zero.mpr huv
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have eq : L^2+12*z^2*V^4=H*t^4 := by
    dsimp [L, H, U, V]
    linear_combination 4*(4+3*z^2)*he
  have coef : -576*D*z^2*(4+3*z^2) = -12*z^2*H := by dsimp [H]; ring
  intro rank0
  rw [coef] at rank0
  let x := H*t^2/V^2
  let y := H*t*L/V^3
  have y0 := rank0 x y (by
    dsimp [x, y]
    field_simp
    linear_combination eq)
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero hH.ne' ht) hL.ne') (pow_ne_zero _ hV)) y0

theorem equal_slopes_exclusion {a b c d e f z D t k : ℚ} (h : PositiveStrip a b c d e f)
    (hz₁ : slope a b d e=z) (hz₂ : slope b c e f=z) (hD : 0<D) (ht : 0<t)
    (hk : k≠0) (hs : ¬IsSquare ((1+3*(z/2)^2)/(12*D)))
    (rank0 : NoNonzeroOrdinate ((-576*D*z^2*(4+3*z^2))*k^4)) :
    edge a c d f ≠ D*t^4 := by
  intro he
  have eq := strip_quartic h he
  dsimp only at eq
  rw [hz₁, hz₂] at eq
  have hm := (rectangle_positive h.left).1
  have hn := (rectangle_positive h.left).2
  have hz : 0 < z := by rw [← hz₁]; unfold slope; positivity
  by_cases hm' : m a b d e = m b c e f
  · rw [← hm'] at eq
    apply hs
    refine ⟨(t/(2*m a b d e))^2, ?_⟩
    field_simp
    linear_combination eq
  · apply equal_slopes_auxiliary hz hD ht.ne' hm' eq
    intro x y E
    have h0 := rank0 (x*k^2) (y*k^3) (by linear_combination k^6*E)
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hk)

theorem enclosing_class9_exclusion (rank0 : NoNonzeroOrdinate (-28))
    {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f) (ht : 0<t)
    (hz₁ : slope a b d e=1) (hz₂ : slope b c e f=1) : edge a c d f ≠ 9*t^4 := by
  apply equal_slopes_exclusion h hz₁ hz₂ (by norm_num) ht (k := 1/6) (by norm_num)
  · norm_num
  · convert rank0 using 1; norm_num

theorem enclosing_class27_exclusion (rank0 : NoNonzeroOrdinate (-236742948))
    {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f) (ht : 0<t)
    (hz₁ : slope a b d e=47/24) (hz₂ : slope b c e f=47/24) : edge a c d f ≠ 27*t^4 := by
  apply equal_slopes_exclusion h hz₁ hz₂ (by norm_num) ht (k := 4) (by norm_num)
  · norm_num
  · convert rank0 using 1; norm_num

theorem normalized_rectangle {a r s z : ℚ} (ha : 0<a) (hr : 0<r) (hs : 0<s)
    (hc : 2*a=z-1+2*r*s) (he : 12*r*(r+1)*s*(s+1)=1+3*z^2) :
    PositiveRect a (a+r+1) (a+s+1) (a+r+s+1) ∧
    m a (a+r+1) (a+s+1) (a+r+s+1)=1 ∧ slope a (a+r+1) (a+s+1) (a+r+s+1)=z := by
  have hm : m a (a+r+1) (a+s+1) (a+r+s+1)=1 := by unfold m; ring
  have hn : n a (a+r+1) (a+s+1) (a+r+s+1)=z := by unfold n; linear_combination hc
  have hp : edge a (a+r+1) (a+s+1) (a+r+s+1)=r*(r+1)*s*(s+1) := by unfold edge; ring
  have h := edge_identity a (a+r+1) (a+s+1) (a+r+s+1)
  rw [hm, hn, hp] at h
  refine ⟨⟨ha, by linarith, by linarith, by linarith, by linarith, ?_⟩, hm, ?_⟩
  · linear_combination (h+he)/4
  · simp [slope, hn, hm]

theorem rational_auxiliary_lift {z U V : ℚ} (hu : 1<U) (hv : 1<V) (huv : U≠V)
    (ha : 0<z-1+(U-1)*(V-1)/2) (hK : (U^2-1)*(V^2-1)=4*z^2+4/3) :
    ∃ a b c d : ℚ, PositiveRect a b c d ∧ b≠c ∧
      m a b c d=1 ∧ slope a b c d=z ∧ 2*(d-c)+1=U := by
  let r := (U-1)/2
  let s := (V-1)/2
  let a := (z-1+2*r*s)/2
  have H := normalized_rectangle (a:=a) (r:=r) (s:=s) (z:=z)
    (by dsimp [a,r,s]; linarith) (by dsimp [r]; linarith)
    (by dsimp [s]; linarith) (by dsimp [a]; ring)
    (by dsimp [r,s]; linear_combination 3/4*hK)
  exact ⟨a,a+r+1,a+s+1,a+r+s+1,H.1,by dsimp [r,s]; intro h; apply huv; linarith,
    H.2.1,H.2.2,by dsimp [r]; ring⟩

#print axioms strip_quartic
#print axioms equal_slopes_auxiliary
#print axioms equal_slopes_exclusion
#print axioms enclosing_class9_exclusion
#print axioms enclosing_class27_exclusion
#print axioms normalized_rectangle
#print axioms rational_auxiliary_lift

/-- Missing arithmetic-geometric input: specialization at 11 and 47 is a group
homomorphism with these images. The finite-field computations above are unconditional. -/
structure GoodReductions where
  at11 : (W ℚ).Point →+ (W (ZMod 11)).Point
  at47 : (W ℚ).Point →+ (W (ZMod 47)).Point
  q11 : at11 Q=Q11
  r11 : at11 R=R11
  q47 : at47 Q=Q47
  r47 : at47 R=R47

def TorsionExponentFour : Prop :=
  ∀ P : (W ℚ).Point, IsOfFinAddOrder P → (4:ℕ) • P = 0

theorem independent_mod_torsion (red : GoodReductions) (tors : TorsionExponentFour)
    {i j : ℤ} (coprime : IsCoprime i j) : ¬IsOfFinAddOrder (i • Q + j • R) := by
  intro fin
  have h4 := tors _ fin
  have h16 : (16:ℕ) • (i • Q+j • R)=0 := by
    rw [show (16:ℕ)=4*4 by decide, mul_smul, h4, nsmul_zero]
  have h := congrArg red.at11 h4
  have k := congrArg red.at47 h16
  simp only [map_nsmul, map_add, map_zsmul, red.q11, red.r11, red.q47, red.r47,
    map_zero, nsmul_add] at h k
  rw [smul_comm (4:ℕ) i, smul_comm (4:ℕ) j, reduction11.1, reduction11.2.1,
    ← add_zsmul] at h
  rw [smul_comm (16:ℕ) i, smul_comm (16:ℕ) j, reduction47.1, reduction47.2.1,
    zsmul_neg, ← sub_zsmul] at k
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have o11 : addOrderOf A11 = 3 := addOrderOf_eq_prime reduction11.2.2.1 reduction11.2.2.2
  have o47 : addOrderOf A47 = 3 := addOrderOf_eq_prime reduction47.2.2.1 reduction47.2.2.2
  have u := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  have v := addOrderOf_dvd_iff_zsmul_eq_zero.mpr k
  rw [o11] at u
  rw [o47] at v
  have hi : (3:ℤ) ∣ i := by omega
  have hj : (3:ℤ) ∣ j := by omega
  obtain ⟨p,q,hpq⟩ := coprime
  have hw := dvd_add (dvd_mul_of_dvd_right hi p) (dvd_mul_of_dvd_right hj q)
  rw [hpq] at hw
  norm_num at hw

/-- The sharp real endpoint is equivalently (1 + cbrt 2)/3.
The polynomial version avoids rounding and applies over the rationals. -/
theorem normalized_threshold {a r s z : ℚ} (ha : 0<a) (hr : 0<r) (hs : 0<s)
    (hc : 2*a=z-1+2*r*s) (he : 12*r*(r+1)*s*(s+1)=1+3*z^2) :
    2 < (3*z-1)^3 := by
  by_cases hz : 1 ≤ z
  · have h : (2:ℚ) ≤ 3*z-1 := by linarith
    calc (2:ℚ) < 2^3 := by norm_num
         _ ≤ (3*z-1)^3 := by gcongr
  · let w := (1-z)/2
    have hw : 0 < w := by dsimp [w]; linarith
    have hw' : w < r*s := by dsimp [w]; linarith
    have hh := mul_pos (sub_pos.mpr hw') (show 0<r*s+w+1+(r+s) by positivity)
    have eqz : z=1-2*w := by dsimp [w]; ring
    rw [eqz] at he
    have hlin : 3*w*(r+s) < 1-6*w := by nlinarith only [hh, he]
    have hsq := mul_pos (sub_pos.mpr hlin)
      (show 0 < 1-6*w+3*w*(r+s) by
        have pos : 0<3*w*(r+s) := by positivity
        linarith)
    have hg : 4*w < (r+s)^2 := by nlinarith only [hw',sq_nonneg (r-s)]
    have hprod := mul_pos (show 0<9*w^2 by positivity) (sub_pos.mpr hg)
    rw [eqz]
    nlinarith only [hsq, hprod]

theorem rectangle_threshold {a b c d : ℚ} (h : PositiveRect a b c d) :
    2 < (3*slope a b c d-1)^3 := by
  let M := m a b c d
  have hM : 0 < M := (rectangle_positive h).1
  have hc : a^3+d^3-b^3-c^3=0 := by linarith [h.cubes]
  have E := edge_identity a b c d
  rw [hc, mul_zero] at E
  apply normalized_threshold (a:=a/M) (r:=(d-c)/M) (s:=(d-b)/M)
    (div_pos h.ha hM) (div_pos (sub_pos.mpr h.hcd) hM) (div_pos (sub_pos.mpr h.hbd) hM)
  · change 2*(a/M)=n a b c d/M^2-1+2*((d-c)/M)*((d-b)/M)
    field_simp
    dsimp [M,m,n]
    ring
  · change 12*((d-c)/M)*((d-c)/M+1)*((d-b)/M)*((d-b)/M+1)=1+3*(n a b c d/M^2)^2
    field_simp
    dsimp [M,m,n,edge] at E ⊢
    linear_combination -E

#print axioms independent_mod_torsion
#print axioms normalized_threshold
#print axioms rectangle_threshold

def ExcludedClass (D : ℚ) : Prop := D ∈ ([1,2,3,4,6,12,18,36,108,216] : List ℚ)
def SmoothDescentBounds : Prop := ∀ D : ℚ, ExcludedClass D → NoNonzeroOrdinate (-108*D)

/-- Finite arithmetic classification, conditional on the ten descent bounds and
the even exponent supplied by the inert prime at 2. -/
theorem smooth_classification (bounds : SmoothDescentBounds) {a b c d t : ℚ}
    (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4) (even₂ : i=0 ∨ i=2)
    (he : edge a b c d = ((2:ℚ)^i.val*3^j.val)*t^4) :
    (2:ℚ)^i.val*3^j.val=9 ∨ (2:ℚ)^i.val*3^j.val=27 := by
  have eq := marked_curve h ht.ne' he
  have hm := (rectangle_positive h).1
  have hn := (rectangle_positive h).2
  have nzero : (marked a b c d t).2 ≠ 0 := by dsimp [marked]; positivity
  have hx : ¬ExcludedClass ((2:ℚ)^i.val*3^j.val) := by
    intro e
    apply nzero
    exact bounds _ e (marked a b c d t).1 (marked a b c d t).2 (by linear_combination eq)
  rcases even₂ with rfl | rfl <;> fin_cases j <;> norm_num [ExcludedClass] at *

theorem product_parity {h k : ℕ} {t v : ℚ} (ht : t ≠ 0)
    (e : (9:ℚ)^h * 27^k * t^4 = v^2) : Even k := by
  by_contra n
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp n
  have h9 : (9:ℚ)^h= ((3:ℚ)^h)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx : (27:ℚ)^k = 27*((27:ℚ)^j)^2 := by rw [hj,pow_add,pow_mul']; ring
  rw [h9, hx] at e
  have hs : IsSquare (3:ℚ) := by
    refine ⟨v/(3^h * 27^j * 3 * t^2), ?_⟩
    field_simp
    linear_combination e
  norm_num at hs

theorem transpose_rect {a b c d : ℚ} (h : PositiveRect a b c d) : PositiveRect a c b d :=
  ⟨h.ha, h.hac, h.hab, h.hcd, h.hbd, by linarith [h.cubes]⟩

theorem transpose_slope (a b c d : ℚ) : slope a c b d = slope a b c d := by
  unfold slope m n
  rw [add_comm (c^2), add_comm c b]

def gridSlope (g : Fin 3 → Fin 3 → ℚ) (i k j l : Fin 3) :=
  slope (g i j) (g i l) (g k j) (g k l)

theorem grid_three_slopes (g : Fin 3 → Fin 3 → ℚ)
    (hg : ∀ (i k j l : Fin 3), i<k → j<l → PositiveRect (g i j) (g i l) (g k j) (g k l)) :
    ∃ i k j l : Fin 3, i<k ∧ j<l ∧ gridSlope g 0 2 0 2 < gridSlope g 0 2 j l ∧
      gridSlope g 0 2 j l < gridSlope g i k j l := by
  have h : PositiveStrip (g 0 0) (g 0 1) (g 0 2) (g 2 0) (g 2 1) (g 2 2) :=
    ⟨hg _ _ _ _ (by decide) (by decide), hg _ _ _ _ (by decide) (by decide)⟩
  obtain ⟨j,l,hjl,H⟩ : ∃ j l : Fin 3, j<l ∧ gridSlope g 0 2 0 2 < gridSlope g 0 2 j l := by
    rcases lt_max_iff.mp (strip_slopes h).2.2 with h | h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩
  have v : PositiveStrip (g 0 j) (g 1 j) (g 2 j) (g 0 l) (g 1 l) (g 2 l) :=
    ⟨transpose_rect (hg _ _ _ _ (by decide) hjl), transpose_rect (hg _ _ _ _ (by decide) hjl)⟩
  rcases lt_max_iff.mp (strip_slopes v).2.2 with e | e
  · exact ⟨0,1,j,l,by decide,hjl,H,by
      simpa only [gridSlope, transpose_slope (g 0 j) (g 0 l) (g 2 j) (g 2 l),
        transpose_slope (g 0 j) (g 0 l) (g 1 j) (g 1 l)] using e⟩
  · exact ⟨1,2,j,l,by decide,hjl,H,by
      simpa only [gridSlope, transpose_slope (g 0 j) (g 0 l) (g 2 j) (g 2 l),
        transpose_slope (g 1 j) (g 1 l) (g 2 j) (g 2 l)] using e⟩

#print axioms smooth_classification
#print axioms product_parity
#print axioms grid_three_slopes

/-- The real step needed to use dense rational double coordinates. -/
noncomputable def realLiftA (z x : ℝ) : ℝ :=
  z-1+(Real.sqrt (1+x)-1)*(Real.sqrt (1+(4*z^2+4/3)/x)-1)/2

theorem symmetric_lift_positive {z : ℝ} (hz : 2 < (3*z-1)^3) :
    let K := 4*z^2+4/3
    0 < realLiftA z (Real.sqrt K) := by
  dsimp only
  let K := 4*z^2+4/3
  let L := Real.sqrt K
  let r := (Real.sqrt (1+L)-1)/2
  have hK : 0<K := by dsimp [K]; positivity
  have hL : 0<L := Real.sqrt_pos.mpr hK
  have hL2 : L^2=K := Real.sq_sqrt hK.le
  have hr2 := Real.sq_sqrt (show 0≤1+L by positivity)
  have hr : 0<r := by dsimp [r]; nlinarith only [hr2, hL, Real.sqrt_nonneg (1+L)]
  have hKr : 16*r^2*(r+1)^2=K := by
    have eq : 4*r*(r+1)=L := by dsimp [r]; nlinarith only [hr2]
    calc 16*r^2*(r+1)^2 = (4*r*(r+1))^2 := by ring
         _ = K := by rw [eq,hL2]
  have hkdiv : K/L=L := (div_eq_iff hL.ne').mpr (by nlinarith only [hL2])
  change 0 < z-1+(Real.sqrt (1+L)-1)*(Real.sqrt (1+K/L)-1)/2
  rw [hkdiv]
  suffices pos : 0<z-1+2*r^2 by dsimp [r] at pos; linarith
  by_contra! bad
  let w := (1-z)/2
  have hrw : r^2 ≤ w := by dsimp [w]; linarith
  have hw : 0 < w := (sq_pos_of_pos hr).trans_le hrw
  let t := Real.sqrt w
  have ht : 0<t := Real.sqrt_pos.mpr hw
  have ht2 : t^2=w := Real.sq_sqrt hw.le
  have hrt : r ≤ t := by nlinarith only [hrw, ht2, hr, ht]
  have hcub : ((5:ℝ)/4)^3 < (3*z-1)^3 := by linarith only [hz, show ((5:ℝ)/4)^3 < 2 by norm_num]
  have hzz := (Odd.pow_lt_pow (by decide : Odd 3)).mp hcub
  have hpos : 0<1-6*w := by dsimp [w]; linarith
  have hprod : r*(r+1) ≤ t*(t+1) :=
    mul_le_mul hrt (by linarith) (by positivity) ht.le
  have hsquare : (r*(r+1))^2 ≤ (t*(t+1))^2 := by gcongr
  have he : 12*r^2*(r+1)^2=1+3*z^2 := by dsimp [K] at hKr; linarith
  have zform : z=1-2*t^2 := by dsimp [w] at ht2; linarith
  rw [zform] at he hz
  have hlin : 1-6*t^2 ≤ 6*t^3 := by nlinarith only [hsquare,he]
  have hl : (1-6*t^2)^2 ≤ (6*t^3)^2 := by
    have : 0 ≤ 1-6*t^2 := by linarith
    gcongr
  nlinarith only [hl,hz]

theorem lift_window {z : ℚ} (hz : 2 < (3*z-1)^3) :
    ∃ l u : ℝ, 0<l ∧ l<u ∧ ∀ x : ℝ, l<x → x<u →
      (Real.sqrt (4*(z:ℝ)^2+4/3)<x ∧ 0<realLiftA z x) := by
  let L : ℝ := Real.sqrt (4*(z:ℝ)^2+4/3)
  have hL : 0<L := by dsimp [L]; positivity
  have pos : 0<realLiftA z L := symmetric_lift_positive (by exact_mod_cast hz)
  have cont : ContinuousAt (realLiftA z) L := by unfold realLiftA; fun_prop (disch := positivity)
  have cont0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) L := continuousAt_const
  obtain ⟨a,b,⟨ha,hb⟩,H⟩ := (cont0.eventually_lt cont pos).exists_Ioo_subset
  exact ⟨L,b,hL,hb,fun x hl hu => ⟨hl,H ⟨ha.trans hl,hu⟩⟩⟩

/-- This external elliptic input concerns rational square coordinates on F_z.
It follows from the infinite order of the section, density of its doubles on the real
identity component, and the three translated duplication formulas. -/
def AuxiliaryDensity (z : ℚ) : Prop := ∀ l u : ℝ, 0<l → l<u →
  ∃ x : ℚ, l<(x:ℝ) ∧ (x:ℝ)<u ∧
    IsSquare x ∧ IsSquare (x+1) ∧ IsSquare (x+(4*z^2+4/3))

def RealizedSlopes (z : ℚ) : Set ℚ := {x | ∃ a b c d : ℚ,
  PositiveRect a b c d ∧ b≠c ∧ m a b c d=1 ∧ slope a b c d=z ∧
    (2*(d-c)+1)^2-1=x}

#print axioms symmetric_lift_positive
#print axioms lift_window

theorem realizes_square_coordinate {x z : ℚ} (hx : 0<x)
    (hsx : IsSquare x) (hs1 : IsSquare (x+1)) (hsK : IsSquare (x+(4*z^2+4/3)))
    (hxK : Real.sqrt (4*(z:ℝ)^2+4/3)<(x:ℝ)) (ha : 0<realLiftA z x) :
    x ∈ RealizedSlopes z := by
  let K : ℚ := 4*z^2+4/3
  have hKcast : (K:ℝ)=4*(z:ℝ)^2+4/3 := by norm_num [K]
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨q, hq⟩ := hsx
  obtain ⟨u, hu⟩ := hs1
  obtain ⟨v, hv⟩ := hsK
  let U := |u|
  let V := |v/q|
  have hU : U^2=1+x := by dsimp [U]; rw [sq_abs]; nlinarith only [hu]
  have hV : V^2=1+K/x := by
    dsimp [V]
    rw [sq_abs, div_pow, pow_two, pow_two, ← hq, ← hv]
    change (x+K)/x=1+K/x
    field_simp
  have hU0 : (0:ℚ)≤U := abs_nonneg _
  have hV0 : (0:ℚ)≤V := abs_nonneg _
  have hU1 : 1<U := by nlinarith only [hU,hU0,hx]
  have hV1 : 1<V := by nlinarith only [hV,hV0,div_pos hK hx]
  have hUV : U≠V := by
    intro eq
    have hxx : x=K/x := by rw [eq] at hU; linarith only [hU,hV]
    have hx2 : x*x=K := (eq_div_iff hx.ne').mp hxx
    have hk' : (0:ℝ)≤4*(z:ℝ)^2+4/3 := by positivity
    have neq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hxK
    rw [← pow_two,Real.sq_sqrt hk'] at neq
    have hxx' : (x:ℝ)*(x:ℝ)=4*(z:ℝ)^2+4/3 := by rw [← hKcast]; exact_mod_cast hx2
    linarith
  have U' : Real.sqrt (1+(x:ℝ))=(U:ℝ) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by exact_mod_cast hU0)).mpr
    exact_mod_cast hU.symm
  have V' : Real.sqrt (1+(4*(z:ℝ)^2+4/3)/(x:ℝ))=(V:ℝ) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by exact_mod_cast hV0)).mpr
    rw [← hKcast]
    exact_mod_cast hV.symm
  unfold realLiftA at ha
  rw [U',V'] at ha
  obtain ⟨a,b,c,d,h,b_ne,hm,hz,hr⟩ := rational_auxiliary_lift (z:=z) hU1 hV1 hUV
    (by exact_mod_cast ha) (by rw [hU,hV]; dsimp [K]; field_simp; ring)
  exact ⟨a,b,c,d,h,b_ne,hm,hz,by rw [hr,hU]; ring⟩

theorem infinitely_many_rectangles_of_density {z : ℚ} (hz : 2<(3*z-1)^3)
    (dense : AuxiliaryDensity z) : (RealizedSlopes z).Infinite := by
  obtain ⟨l,u,hl,hu,H⟩ := lift_window hz
  let S : Set ℚ := {x | x ∈ RealizedSlopes z ∧ l<(x:ℝ) ∧ (x:ℝ)<u}
  have acquire (v : ℝ) (hlv : l<v) (hvu : v≤u) : ∃ x ∈ S, (x:ℝ)<v := by
    obtain ⟨x,h₁,h₂,sx,su,sv⟩ := dense l v hl hlv
    obtain ⟨root,pos⟩ := H x h₁ (h₂.trans_le hvu)
    have hx : 0<x := by exact_mod_cast (hl.trans h₁)
    exact ⟨x,⟨realizes_square_coordinate hx sx su sv root pos,h₁,h₂.trans_le hvu⟩,h₂⟩
  intro finite
  have hS : S.Finite := finite.subset (by intro x h; exact h.1)
  obtain ⟨a,ha,_⟩ := acquire u hu le_rfl
  obtain ⟨b,hb,hmin⟩ := Set.exists_min_image S (fun x : ℚ => (x:ℝ)) hS ⟨a,ha⟩
  obtain ⟨x,hx,hxb⟩ := acquire b hb.2.1 hb.2.2.le
  exact (hmin x hx).not_gt hxb

/-- Exact endpoint conditional only on the elliptic density assertion for this slope. -/
theorem slope_criterion (z : ℚ) (dense : 2<(3*z-1)^3 → AuxiliaryDensity z) :
    (RealizedSlopes z).Infinite ↔ 2<(3*z-1)^3 := by
  constructor
  · intro h
    obtain ⟨x,a,b,c,d,rect,_,_,hs,_⟩ := h.nonempty
    simpa only [hs] using rectangle_threshold rect
  · intro h
    exact infinitely_many_rectangles_of_density h (dense h)

#print axioms realizes_square_coordinate
#print axioms infinitely_many_rectangles_of_density
#print axioms slope_criterion

/-- Integral model for the normalized section at slope A/B. -/
def auxCurve (A B : ℚ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 21*B^2+36*A^2, 0, (9*B^2)*(36*A^2+12*B^2), 0⟩

def sectionPoint (A B : ℚ) (ha : 0<A) (hb : 0<B) : (auxCurve A B).Point :=
  .some (-12*B^2) (36*A*B^2) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
    dsimp [auxCurve]
    exact ⟨by ring, Or.inr (by simp only [zero_mul, add_zero]; positivity)⟩)

def affineX {E : WeierstrassCurve.Affine ℚ} : E.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

theorem section_double_x (A B : ℚ) (ha : 0<A) (hb : 0<B) :
    affineX ((2:ℕ) • sectionPoint A B ha hb) = (9*A^2-B^2)^2 / (4*A^2) := by
  let x := -12*B^2
  let y := 36*A*B^2
  have hn : y ≠ (auxCurve A B).negY x y := by
    dsimp [x,y,auxCurve,WeierstrassCurve.Affine.negY]
    intro h
    have : 0 < A*B^2 := by positivity
    linarith
  unfold sectionPoint
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hn]
  change (auxCurve A B).addX x x ((auxCurve A B).slope x x y y)=_
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn]
  dsimp [x,y,auxCurve,WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.negY]
  field_simp
  ring_nf
  field_simp [ha.ne', hb.ne']
  ring

theorem section_double_nonintegral {A B : ℤ} (ha : 1<A) (cop : IsCoprime A B) :
    ¬∃ k : ℤ, (k:ℚ) = (9*(A:ℚ)^2-(B:ℚ)^2)^2 / (4*(A:ℚ)^2) := by
  rintro ⟨k,e⟩
  have hA : 0<(A:ℚ) := by exact_mod_cast (show 0<A by omega)
  have hh := (eq_div_iff (by positivity)).mp e
  have hi : k*(4*A^2)=(9*A^2-B^2)^2 := by exact_mod_cast hh
  have dvd : A ∣ (9*A^2-B^2)^2 := ⟨4*k*A,by linear_combination -hi⟩
  have cop₁ : IsCoprime A (9*A^2-B^2) := by
    rw [show 9*A^2-B^2=A*(9*A)-B^2 by ring, IsCoprime.mul_sub_left_right_iff]
    exact cop.pow_right
  have hu := (cop₁.pow_right).isUnit_of_dvd dvd
  rw [Int.isUnit_iff_abs_eq,abs_of_pos (by omega)] at hu
  omega

/-- The particular consequence of Nagell–Lutz needed here, for the integral model
whose x-squared coefficient is divisible by three. -/
def IntegralAuxiliaryTorsion (A B : ℤ) : Prop :=
  ∀ P : (auxCurve A B).Point, IsOfFinAddOrder P → ∃ k : ℤ, (k:ℚ)=affineX P

theorem section_infinite_order {A B : ℤ} (ha : 1<A) (hb : 0<B) (cop : IsCoprime A B)
    (integral : IntegralAuxiliaryTorsion A B) :
    ¬IsOfFinAddOrder (sectionPoint A B (by exact_mod_cast (show 0<A by omega)) (by exact_mod_cast hb)) := by
  intro finite
  have fin₂ : IsOfFinAddOrder ((2:ℕ) • sectionPoint A B
      (by exact_mod_cast (show 0<A by omega)) (by exact_mod_cast hb)) := finite.nsmul
  obtain ⟨k,hk⟩ := integral _ fin₂
  rw [section_double_x] at hk
  exact section_double_nonintegral ha cop ⟨k,hk⟩

#print axioms section_double_x
#print axioms section_double_nonintegral
#print axioms section_infinite_order

private def sectionOneDouble : (auxCurve 1 1).Point :=
  .some 16 160 (by rw [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff]
                   norm_num [auxCurve])

theorem section_one_four_x :
    affineX ((4:ℕ) • sectionPoint 1 1 (by norm_num) (by norm_num))=121/400 := by
  have h2 : (2:ℕ) • sectionPoint 1 1 (by norm_num) (by norm_num) = sectionOneDouble := by
    unfold sectionPoint sectionOneDouble
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by
      norm_num [auxCurve,WeierstrassCurve.Affine.negY]), WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [auxCurve,WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY]
  rw [show (4:ℕ)=2*2 by decide,mul_smul,h2]
  unfold sectionOneDouble
  rw [two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by
    norm_num [auxCurve,WeierstrassCurve.Affine.negY])]
  norm_num [affineX,auxCurve,WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX]

theorem section_one_infinite_order (integral : IntegralAuxiliaryTorsion 1 1) :
    ¬IsOfFinAddOrder (sectionPoint 1 1 (by norm_num) (by norm_num)) := by
  intro fin
  obtain ⟨k,hk⟩ := integral ((4:ℕ) • sectionPoint 1 1 (by norm_num) (by norm_num)) fin.nsmul
  rw [section_one_four_x] at hk
  have h := (eq_div_iff (by norm_num : (400:ℚ)≠0)).mp hk
  have e : k*400=121 := by exact_mod_cast h
  omega

theorem double_coordinate_squares {x y K : ℚ} (hy : y≠0) (h : y^2=x*(x+1)*(x+K)) :
    let X := (x^2-K)^2/(4*y^2)
    IsSquare X ∧ IsSquare (X+1) ∧ IsSquare (X+K) := by
  dsimp only
  refine ⟨⟨(x^2-K)/(2*y),?_⟩,⟨(x^2+2*x+K)/(2*y),?_⟩,⟨(x^2+2*K*x+K)/(2*y),?_⟩⟩
  · field_simp; ring
  · field_simp; linear_combination 16*h
  · field_simp; linear_combination 16*K*h

/-- Density of rational tangent doubles, expressed solely in the affine model. -/
def DenseTangentDoubles (z : ℚ) : Prop := ∀ l u : ℝ, 0<l → l<u →
  ∃ x y : ℚ, y≠0 ∧ y^2=x*(x+1)*(x+(4*z^2+4/3)) ∧
    let X : ℚ := (x^2-(4*z^2+4/3))^2/(4*y^2)
    l<(X:ℝ) ∧ (X:ℝ)<u

theorem auxiliary_density_of_doubles {z : ℚ} (h : DenseTangentDoubles z) : AuxiliaryDensity z := by
  intro l u hl hu
  obtain ⟨x,y,hy,he,h₁,h₂⟩ := h l u hl hu
  exact ⟨_,h₁,h₂,double_coordinate_squares hy he⟩

/-- Projective Jacobian criterion for the gluing quartic, written with its partial
derivatives divided by their nonzero integer constants. -/
def SmoothQuartic (z w D : ℚ) : Prop := ∀ x y t : ℂ,
    (x+y)^4+3*((z:ℂ)*x^2+(w:ℂ)*y^2)^2=12*(D:ℂ)*t^4 →
    (x+y)^3+3*(z:ℂ)*x*((z:ℂ)*x^2+(w:ℂ)*y^2)=0 →
    (x+y)^3+3*(w:ℂ)*y*((z:ℂ)*x^2+(w:ℂ)*y^2)=0 →
    (D:ℂ)*t^3=0 → x=0 ∧ y=0 ∧ t=0

theorem smooth_quartic {z w D : ℚ} (hz : 0<z) (hw : 0<w) (hD : 0<D) :
    SmoothQuartic z w D := by
  intro x y t e dx dy dt
  have D0 : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  have t0 : t=0 := by simpa [D0] using dt
  rw [t0] at e
  have eq : ((z:ℂ)*x-(w:ℂ)*y)*((z:ℂ)*x^2+(w:ℂ)*y^2)=0 := by linear_combination (dx-dy)/3
  rcases mul_eq_zero.mp eq with eq | eq
  · let r : ℚ := z/w
    have ha : ((w:ℂ)) ≠ 0 := by exact_mod_cast hw.ne'
    have hy : y=(r:ℂ)*x := by dsimp [r]; push_cast; field_simp; linear_combination -eq
    rw [hy] at e
    have pp : 0 < (1+r)^4+3*(z+w*r^2)^2 := by have : 0<r := div_pos hz hw; positivity
    have cb : ((1+(r:ℂ))^4+3*((z:ℂ)+(w:ℂ)*(r:ℂ)^2)^2)≠0 := by exact_mod_cast pp.ne'
    have E : ((1+(r:ℂ))^4+3*((z:ℂ)+(w:ℂ)*(r:ℂ)^2)^2)*x^4=0 := by linear_combination e
    have x0 : x=0 := by simpa [cb] using E
    exact ⟨x0,by simp [hy,x0],t0⟩
  · rw [eq] at dx
    have hx : x+y=0 := by simpa using dx
    have hy : y= -x := by linear_combination hx
    rw [hy] at eq
    have cb : (z:ℂ)+(w:ℂ)≠0 := by exact_mod_cast (add_pos hz hw).ne'
    have E : ((z:ℂ)+(w:ℂ))*x^2=0 := by linear_combination eq
    have x0 : x=0 := by simpa [cb] using E
    exact ⟨x0,by simp [hy,x0],t0⟩

def relativeScales (z w D : ℚ) : Set ℚ := {r | ∃ t : ℚ, (r+1)^4+3*(z*r^2+w)^2=12*D*t^4}

/-- External consequence of the genus formula and Faltings for smooth plane quartics.
The smoothness check for the quartics in this file is a separate theorem. -/
def PlaneQuarticFiniteness : Prop := ∀ z w D : ℚ,
  SmoothQuartic z w D → (relativeScales z w D).Finite

theorem relative_scales_finite (fin : PlaneQuarticFiniteness) {z w D : ℚ}
    (hz : 0<z) (hw : 0<w) (hD : 0<D) : (relativeScales z w D).Finite :=
  fin z w D (smooth_quartic hz hw hD)

theorem strip_relative_scale {a b c d e f D t : ℚ} (h : PositiveStrip a b c d e f)
    (he : edge a c d f=D*t^4) :
    m a b d e / m b c e f ∈ relativeScales (slope a b d e) (slope b c e f) D := by
  refine ⟨t/m b c e f,?_⟩
  have hm := (rectangle_positive h.right).1
  have E := strip_quartic h he
  dsimp only at E
  field_simp
  linear_combination E

#print axioms section_one_four_x
#print axioms section_one_infinite_order
#print axioms double_coordinate_squares
#print axioms auxiliary_density_of_doubles
#print axioms smooth_quartic
#print axioms relative_scales_finite
#print axioms strip_relative_scale

def smoothCurve (D : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-4*D/3,0⟩

def smooth9Witness : (smoothCurve 9).Point := .some (-2) 4 (by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  norm_num [smoothCurve])

def smooth27Witness : (smoothCurve 27).Point := .some (-3) 9 (by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  norm_num [smoothCurve])

def smooth9T : (smoothCurve 9).Point := .some 0 0 (by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  norm_num [smoothCurve])

def ShortTwistTorsion (D : ℚ) : Prop := ∀ x y : ℚ, ∀ e : (smoothCurve D).Nonsingular x y,
  y≠0 → ¬IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y e)

theorem rank_one_with_witness {D : ℚ} {P : (smoothCurve D).Point} (hp : ¬IsOfFinAddOrder P)
    (upper : Module.rank ℤ (smoothCurve D).Point ≤ 1) : Module.rank ℤ (smoothCurve D).Point = 1 := by
  let f : ℤ →ₗ[ℤ] (smoothCurve D).Point := LinearMap.id.smulRight P
  have hi : Function.Injective f := injective_zsmul_iff_not_isOfFinAddOrder.mpr hp
  have hr := LinearMap.rank_le_of_injective f hi
  rw [Module.rank_self] at hr
  exact le_antisymm upper hr

theorem smooth_ranks_one (tors9 : ShortTwistTorsion 9) (tors27 : ShortTwistTorsion 27)
    (rank9 : Module.rank ℤ (smoothCurve 9).Point ≤ 1)
    (rank27 : Module.rank ℤ (smoothCurve 27).Point ≤ 1) :
    Module.rank ℤ (smoothCurve 9).Point=1 ∧ Module.rank ℤ (smoothCurve 27).Point=1 := by
  exact ⟨rank_one_with_witness (P:=smooth9Witness) (tors9 (-2) 4 _ (by norm_num)) rank9,
    rank_one_with_witness (P:=smooth27Witness) (tors27 (-3) 9 _ (by norm_num)) rank27⟩

/-- Representatives for the usual x-coordinate descent class including zero and infinity. -/
def representative (D : ℚ) : (smoothCurve D).Point → ℚ
  | .zero => 1
  | .some x _ _ => if x=0 then -4*D/3 else x

/-- The Kummer law and the equality of its kernel with twice the group.
The latter uses the image-size computation for these particular rank-one curves. -/
structure KummerInput (D : ℚ) : Prop where
  sub_square (P R : (smoothCurve D).Point) :
    IsSquare (representative D P / representative D R) ↔ IsSquare (representative D (P-R))
  kernel (P : (smoothCurve D).Point) :
    IsSquare (representative D P) ↔ ∃ S : (smoothCurve D).Point, P=2 • S

theorem marked_coset {D : ℚ} (kum : KummerInput D) (P R : (smoothCurve D).Point) :
    IsSquare (representative D P / representative D R) ↔ ∃ S, P=R+2 • S := by
  rw [kum.sub_square,kum.kernel]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S,by rw [← hS]; abel⟩
  · rintro ⟨S,hS⟩
    exact ⟨S,by rw [hS]; abel⟩

theorem marked_smooth_cosets (k9 : KummerInput 9) (k27 : KummerInput 27)
    (P : (smoothCurve 9).Point) (R : (smoothCurve 27).Point) :
    (IsSquare (representative 9 P / (-3)) ↔ ∃ S, P=smooth9T+2 • S) ∧
    (IsSquare (representative 27 R / (-3)) ↔ ∃ S, R=smooth27Witness+2 • S) := by
  have h9 := marked_coset k9 P smooth9T
  have h27 := marked_coset k27 R smooth27Witness
  have nine (x : ℚ) : IsSquare (x/(-3)) ↔ IsSquare (x/(-12)) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a/2,by linarith⟩
    · rintro ⟨a,ha⟩
      exact ⟨2*a,by linarith⟩
  refine ⟨(nine _).trans ?_,?_⟩
  · convert h9 using 3; norm_num [representative,smooth9T]
  · convert h27 using 3; norm_num [representative,smooth27Witness]

theorem prescribed_mark_lift {D X Y v a b c d : ℚ} (hv : 0<v) (hx : v^2= -3*X)
    (E : Y^2=X^3-4*D/3*X) (h : PositiveRect a b c d)
    (hm : m a b c d=1) (hs : slope a b c d=3*Y/v^3) :
    edge a b c d=D*(1/v)^4 ∧ (marked a b c d (1/v)).1/9=X ∧
      (marked a b c d (1/v)).2/27=Y := by
  have hX : X= -v^2/3 := by linarith
  rw [hX] at E ⊢
  have hn : n a b c d=3*Y/v^3 := by simpa [slope,hm] using hs
  have he := edge_identity a b c d
  have hc : a^3+d^3-b^3-c^3=0 := by linarith [h.cubes]
  rw [hc,hm,hn] at he
  constructor
  · field_simp at he ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 hv.ne')
    linear_combination -he/12 + 9*E/4
  · dsimp [marked]
    rw [hm,hn]
    constructor <;> field_simp <;> ring

#print axioms smooth_ranks_one
#print axioms marked_smooth_cosets
#print axioms prescribed_mark_lift

private theorem parity_table :
    ∀ A B : ZMod 8, let red := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
    red A ≠ 0 ∨ red B ≠ 0 → red (A^2+3*B^2) ≠ 0 ∨ A^2+3*B^2=4 := by decide

theorem primitive_norm_valuation {A B : ℤ} (cop : IsCoprime A B) :
    padicValRat 2 ((A^2+3*B^2:ℤ):ℚ)=0 ∨ padicValRat 2 ((A^2+3*B^2:ℤ):ℚ)=2 := by
  have hp : ¬(2:ℤ)∣A ∨ ¬(2:ℤ)∣B := by
    by_contra! e
    have hu := cop.isUnit_of_dvd' e.1 e.2
    norm_num [Int.isUnit_iff_abs_eq] at hu
  have hh := parity_table (A:ZMod 8) (B:ZMod 8)
  simp only [map_intCast] at hh
  have hn : (A:ZMod 2)≠0 ∨ (B:ZMod 2)≠0 := by
    rcases hp with h | h
    · exact Or.inl (fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp e))
    · exact Or.inr (fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mp e))
  specialize hh hn
  set S : ℤ := A^2+3*B^2
  rcases hh with h | h
  · left
    simp only [map_add, map_pow, map_mul, map_ofNat, map_intCast] at h
    have v : (S:ZMod 2)≠0 := by simpa only [S, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using h
    have nd : ¬(2:ℤ)∣S := fun e => v ((ZMod.intCast_zmod_eq_zero_iff_dvd S 2).mpr e)
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd nd, Nat.cast_zero]
  · right
    have v : ((S-4:ℤ):ZMod 8)=0 := by push_cast [S]; linear_combination h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v
    change S-4=8*k at hk
    have hS : (S:ℚ)=(2:ℚ)^2*((1+2*k:ℤ):ℚ) := by
      exact_mod_cast (show S=(2:ℤ)^2*(1+2*k) by linear_combination hk)
    have hodd : ¬(2:ℤ)∣1+2*k := by omega
    have odd0 : padicValRat 2 ((1+2*k:ℤ):ℚ)=0 := by
      rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hodd, Nat.cast_zero]
    rw [hS,padicValRat.mul (by norm_num) (by exact_mod_cast (show 1+2*k≠0 by omega)),
      padicValRat.pow,odd0]
    have v2 : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
    rw [v2]; norm_num

theorem norm_valuation_even (q : ℚ) : Even (padicValRat 2 (q^2+3)) := by
  let A := q.num
  let B : ℤ := q.den
  have hB : 0<B := by dsimp [B]; exact_mod_cast q.den_pos
  have hp : IsCoprime A B := Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using q.reduced)
  have rat : (A:ℚ)/(B:ℚ)=q := by simpa [A,B] using q.num_div_den
  have hcast : (0:ℚ)<(B:ℚ) := by exact_mod_cast hB
  have eq : q^2+3=((A^2+3*B^2:ℤ):ℚ)/(B:ℚ)^2 := by
    rw [← rat]
    push_cast
    field_simp
  have hS : (0:ℤ)<A^2+3*B^2 := by positivity
  rw [eq, padicValRat.div (by exact_mod_cast hS.ne') (by positivity),padicValRat.pow]
  rcases primitive_norm_valuation hp with H | H <;> rw [H]
  · exact ⟨-padicValRat 2 (B:ℚ),by ring⟩
  · exact ⟨1-padicValRat 2 (B:ℚ),by ring⟩

theorem even_edge_valuation {a b c d : ℚ} (h : PositiveRect a b c d) :
    Even (padicValRat 2 (edge a b c d)) := by
  let M := m a b c d
  let N := n a b c d
  have hN : 0<N := (rectangle_positive h).2
  have hc : a^3+d^3-b^3-c^3=0 := by linarith [h.cubes]
  have he := edge_identity a b c d
  rw [hc,mul_zero] at he
  let q := M^2/N
  have hh : edge a b c d = 3*(N/6)^2*(q^2+3) := by
    dsimp [q]
    field_simp
    dsimp [M,N]
    linear_combination -3*he
  rw [hh,padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by norm_num) (by positivity),padicValRat.pow]
  obtain ⟨k,hk⟩ := norm_valuation_even q
  have v3 : padicValRat 2 (3:ℚ)=0 := by
    rw [show (3:ℚ)=((3:ℤ):ℚ) by norm_num,padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬(2:ℤ)∣3),Nat.cast_zero]
  rw [v3,hk]
  exact ⟨padicValRat 2 (N/6)+k,by ring⟩

theorem smooth_classes (bounds : SmoothDescentBounds) {a b c d t : ℚ}
    (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4)
    (he : edge a b c d=((2:ℚ)^i.val*3^j.val)*t^4) :
    (2:ℚ)^i.val*3^j.val=9 ∨ (2:ℚ)^i.val*3^j.val=27 := by
  apply smooth_classification bounds h ht i j _ he
  obtain ⟨k,hk⟩ := even_edge_valuation h
  rw [he,padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity)] at hk
  have h2 : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
  have h3 : padicValRat 2 (3:ℚ)=0 := by
    rw [show (3:ℚ)=((3:ℤ):ℚ) by norm_num,padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬(2:ℤ)∣3),Nat.cast_zero]
  simp only [padicValRat.pow,h2,h3,mul_one,mul_zero,add_zero,Nat.cast_ofNat] at hk
  fin_cases i <;> simp_all <;> omega

#print axioms primitive_norm_valuation
#print axioms norm_valuation_even
#print axioms even_edge_valuation
#print axioms smooth_classes

def admissibleMarks (D : ℚ) : Set ℚ := {z | 2<(3*z-1)^3 ∧ ∃ X Y v : ℚ,
  0<v ∧ v^2= -3*X ∧ Y^2=X^3-4*D/3*X ∧ z=3*Y/v^3}

/-- The marks on distinct rectangles can be prescribed independently if there are
no shared-grid constraints. Each of the nine products then has square class one. -/
theorem nine_separate_rectangles (s : Fin 9 → ℚ) (inj : Function.Injective s)
    (marks : ∀ i, s i ∈ admissibleMarks 9) (density : ∀ i, AuxiliaryDensity (s i)) :
    ∃ a b c d t : Fin 9 → ℚ,
      (∀ i, PositiveRect (a i) (b i) (c i) (d i) ∧ b i≠c i ∧
        slope (a i) (b i) (c i) (d i)=s i ∧ 0<t i ∧
        edge (a i) (b i) (c i) (d i)=9*(t i)^4) ∧
      Function.Injective (fun i => slope (a i) (b i) (c i) (d i)) ∧
      IsSquare (∏ i, edge (a i) (b i) (c i) (d i)) := by
  have each (i : Fin 9) : ∃ a b c d t : ℚ, PositiveRect a b c d ∧ b≠c ∧
      slope a b c d=s i ∧ 0<t ∧ edge a b c d=9*t^4 := by
    obtain ⟨hz,X,Y,v,hv,hx,E,hs⟩ := marks i
    obtain ⟨_,a,b,c,d,h,hbc,hm,hslope,_⟩ :=
      (infinitely_many_rectangles_of_density hz (density i)).nonempty
    have e := prescribed_mark_lift hv hx E h hm (hslope.trans hs)
    exact ⟨a,b,c,d,1/v,h,hbc,hslope,by positivity,e.1⟩
  choose a b c d t H using each
  refine ⟨a,b,c,d,t,H,?_,?_⟩
  · intro i j e
    exact inj ((H i).2.2.1.symm.trans (e.trans (H j).2.2.1))
  · refine ⟨∏ i, (3*(t i)^2),?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by rw [(H i).2.2.2.2]; ring)

/-- Real-component density of the two smooth marked cosets implies this remaining
supply of slopes. It is independent of density on the auxiliary lifting curve. -/
def UnboundedMarkedSlopes (D : ℚ) : Prop :=
  ∀ B : ℚ, ∃ z ∈ admissibleMarks D, B<z

theorem nine_different_marks (supply : UnboundedMarkedSlopes 9) :
    ∃ s : Fin 9 → ℚ, Function.Injective s ∧ ∀ i, s i ∈ admissibleMarks 9 := by
  classical
  choose f mem gt using supply
  let g : ℕ → ℚ := fun n => f^[n] (f 0)
  have gs (n : ℕ) : g (n+1)=f (g n) := by simp [g,Function.iterate_succ_apply']
  have mono : StrictMono g := strictMono_nat_of_lt_succ (fun n => by rw [gs]; exact gt _)
  refine ⟨fun i => g i,mono.injective.comp Fin.val_injective,?_⟩
  intro i
  change g i.val ∈ admissibleMarks 9
  generalize i.val = n
  cases n with
  | zero => simpa [g] using mem 0
  | succ k => rw [gs]; exact mem _

#print axioms nine_separate_rectangles
#print axioms nine_different_marks

theorem inert_quadratic_residue {p : ℕ} [hp : Fact p.Prime] (hinert : p%3=2)
    {x y : ZMod p} (h : x^2+x*y+y^2=0) : x=0 ∧ y=0 := by
  by_cases y0 : y=0
  · rw [y0] at h
    exact ⟨by simpa using h, y0⟩
  let r := x/y
  have hr : r^2+r+1=0 := by dsimp [r]; field_simp; linear_combination h
  have hr0 : r≠0 := by rintro e; rw [e] at hr; simp at hr
  have hr3 : r^3=1 := by linear_combination (r-1)*hr
  have hh := ZMod.pow_card_sub_one_eq_one hr0
  have hp' : p-1=3*(p/3)+1 := by omega
  rw [hp',pow_add,pow_mul,hr3,one_pow,pow_one,one_mul] at hh
  rw [hh] at hr
  have h3 : ((3:ℕ):ZMod p)=0 := by norm_num at hr ⊢; linear_combination hr
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h3
  have peq : p=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd |>.resolve_left hp.out.ne_one
  omega

/-- Inert primes have even valuation on the Eisenstein norm of a rational pair. -/
theorem inert_norm {p : ℕ} [hp : Fact p.Prime] (hinert : p%3=2) (x : ℚ) :
    Even (padicValRat p (x^2+x+1)) := by
  let A := x.num
  let B : ℤ := x.den
  have hB : 0<B := by dsimp [B]; exact_mod_cast x.den_pos
  have cop : IsCoprime A B := Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using x.reduced)
  have rat : (A:ℚ)/(B:ℚ)=x := by simpa [A,B] using x.num_div_den
  have hcast : (0:ℚ)<(B:ℚ) := by exact_mod_cast hB
  let S := A^2+A*B+B^2
  have nd : ¬(p:ℤ)∣S := by
    intro bad
    have van := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr bad
    push_cast [S] at van
    obtain ⟨h₁,h₂⟩ := inert_quadratic_residue hinert van
    have hu := cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h₁)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h₂)
    rw [Int.isUnit_iff_abs_eq,abs_of_nonneg (Nat.cast_nonneg p)] at hu
    exact hp.out.ne_one (by exact_mod_cast hu)
  have eq : x^2+x+1=(S:ℚ)/(B:ℚ)^2 := by
    rw [← rat]
    push_cast [S]
    field_simp
  have hS : S≠0 := fun e => nd (e ▸ dvd_zero _)
  rw [eq,padicValRat.div (by exact_mod_cast hS) (by positivity),padicValRat.pow,
    padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero]
  exact ⟨-padicValRat p (B:ℚ),by ring⟩

theorem inert_pair {p : ℕ} [Fact p.Prime] (hinert : p%3=2)
    (x y : ℚ) (hy : 0<y) : Even (padicValRat p (x^2+x*y+y^2)) := by
  have eq : x^2+x*y+y^2=y^2*((x/y)^2+x/y+1) := by field_simp
  have hp : 0<(x/y)^2+x/y+1 := by nlinarith only [sq_nonneg (x/y+1/2)]
  rw [eq,padicValRat.mul (by positivity) hp.ne',padicValRat.pow]
  obtain ⟨k,hk⟩ := inert_norm hinert (x/y)
  exact ⟨padicValRat p y+k,by rw [hk]; ring⟩

theorem inert_edge_valuation {p : ℕ} [Fact p.Prime] (hinert : p%3=2)
    {a b c d : ℚ} (h : PositiveRect a b c d) : Even (padicValRat p (edge a b c d)) := by
  have gapParity {x y u v : ℚ} (hx : 0<x) (hxy : x<y) (hu : 0<u) (huv : u<v)
      (H : y^3-x^3=v^3-u^3) : Even (padicValRat p (y-x)+padicValRat p (v-u)) := by
    have eq : (y-x)*(y^2+y*x+x^2)=(v-u)*(v^2+v*u+u^2) := by linear_combination H
    have e := congrArg (padicValRat p) eq
    have hy := hx.trans hxy
    have hv := hu.trans huv
    rw [padicValRat.mul (sub_ne_zero.mpr hxy.ne') (by positivity),
      padicValRat.mul (sub_ne_zero.mpr huv.ne') (by positivity)] at e
    obtain ⟨j,hj⟩ := inert_pair hinert y x hx
    obtain ⟨k,hk⟩ := inert_pair hinert v u hu
    exact ⟨padicValRat p (y-x)+j-k,by omega⟩
  obtain ⟨u,hu⟩ := gapParity h.ha h.hab (h.ha.trans h.hac) h.hcd (by linarith [h.cubes])
  obtain ⟨v,hv⟩ := gapParity h.ha h.hac (h.ha.trans h.hab) h.hbd (by linarith [h.cubes])
  have ha := sub_pos.mpr h.hab
  have hb := sub_pos.mpr h.hac
  have hc := sub_pos.mpr h.hbd
  have hd := sub_pos.mpr h.hcd
  unfold edge
  rw [padicValRat.mul (by positivity) hd.ne',padicValRat.mul (by positivity) hc.ne',
    padicValRat.mul ha.ne' hb.ne']
  exact ⟨u+v,by omega⟩

#print axioms inert_quadratic_residue
#print axioms inert_norm
#print axioms inert_pair
#print axioms inert_edge_valuation

theorem real_endpoint {s z : ℝ} (hs : s^3=2) :
    (2-s^2)/(2-s)^2=(1+s)/3 ∧ (2<(3*z-1)^3 ↔ (1+s)/3<z) := by
  have hn : 2-s ≠ 0 := by
    intro e
    have h : s=2 := by linarith
    rw [h] at hs
    norm_num at hs
  constructor
  · field_simp
    linear_combination -hs
  · rw [← hs, Odd.pow_lt_pow (by decide : Odd 3)]
    constructor <;> intro h <;> linarith

/-- Topological input for the actual integral curve and section. It asserts density
of tangent-double abscissas after rescaling, for each infinite-order section. -/
def NontorsionDoubleDensity : Prop := ∀ (A B : ℤ) (ha : (0:ℚ)<A) (hb : (0:ℚ)<B),
  ¬IsOfFinAddOrder (sectionPoint A B ha hb) → DenseTangentDoubles ((A:ℚ)/B)

/-- Lift all slopes using the two outstanding geometric inputs: integral torsion
coordinates and real-component density for this family of elliptic curves. -/
theorem slope_criterion_from_geometry (integral : ∀ A B : ℤ, IntegralAuxiliaryTorsion A B)
    (density : NontorsionDoubleDensity) (z : ℚ) :
    (RealizedSlopes z).Infinite ↔ 2<(3*z-1)^3 := by
  apply slope_criterion
  intro hz
  have small : ((5:ℚ)/4)^3<(3*z-1)^3 := by linarith only [hz,show ((5:ℚ)/4)^3<2 by norm_num]
  have hzz := (Odd.pow_lt_pow (by decide : Odd 3)).mp small
  have hzpos : 3/4<z := by linarith
  let A := z.num
  let B : ℤ := z.den
  have hb : 0<B := by dsimp [B]; exact_mod_cast z.den_pos
  have hb' : (0:ℚ)<B := by exact_mod_cast hb
  have hrat : (A:ℚ)/(B:ℚ)=z := by simpa [A,B] using z.num_div_den
  have ea := (div_eq_iff hb'.ne').mp hrat
  have hA : 0<A := by
    have : (0:ℚ)<(A:ℚ) := by rw [ea]; exact mul_pos (by linarith) hb'
    exact_mod_cast this
  have hp : IsCoprime A B := Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using z.reduced)
  rw [← hrat]
  apply auxiliary_density_of_doubles
  apply density A B (by exact_mod_cast hA) hb'
  by_cases ha : A=1
  · have hb1 : B=1 := by
      by_contra e
      have two : (2:ℚ)≤B := by exact_mod_cast (show 2≤B by omega)
      rw [ha] at ea
      norm_num at ea
      nlinarith only [two,ea,mul_pos (sub_pos.mpr hzpos) hb']
    have oneCase (a b : ℤ) (pa : (0:ℚ)<a) (pb : (0:ℚ)<b) (ea : a=1) (eb : b=1) :
        ¬IsOfFinAddOrder (sectionPoint a b pa pb) := by
      subst a b
      exact section_one_infinite_order (integral 1 1)
    exact oneCase A B _ _ ha hb1
  · exact section_infinite_order (by omega) hb hp (integral A B)

theorem smooth_example_marks :
    (marked 8289411 21578755 27755286 31366390 5645640).1/9 = -48/49 ∧
    (marked 8289411 21578755 27755286 31366390 5645640).2/27 = 1128/343 ∧
    (marked 1 9 10 12 2).1/9 = -3 ∧ (marked 1 9 10 12 2).2/27=9 := by
  norm_num [marked,m,n]

theorem slope_third_excluded {a b c d : ℚ} (h : PositiveRect a b c d) :
    slope a b c d≠1/3 := by intro e; have k:=rectangle_threshold h; rw [e] at k; norm_num at k

#print axioms real_endpoint
#print axioms slope_criterion_from_geometry
#print axioms smooth_example_marks
#print axioms slope_third_excluded

private theorem primitive_strip_form {a b c d e f D t z w : ℚ} (h : PositiveStrip a b c d e f)
    (s₁ : slope a b d e=z) (s₂ : slope b c e f=w) (prod : edge a c d f=D*t^4) :
    ∃ (A B : ℤ) (k : ℚ), IsCoprime A B ∧ 0<k ∧
      (A:ℚ)=k*m a b d e ∧ (B:ℚ)=k*m b c e f ∧
      ((A:ℚ)+B)^4 + 3*(z*(A:ℚ)^2+w*(B:ℚ)^2)^2=12*D*(k*t)^4 := by
  let u := m a b d e
  let v := m b c e f
  let q := u/v
  let A := q.num
  let B : ℤ := q.den
  have hv : 0<v := (rectangle_positive h.right).1
  have hB : 0<B := by dsimp [B]; exact_mod_cast q.den_pos
  have hB' : (0:ℚ)<B := by exact_mod_cast hB
  have rat : (A:ℚ)/(B:ℚ)=u/v := by simpa [A,B,q] using q.num_div_den
  let k := (B:ℚ)/v
  have hA : (A:ℚ)=k*u := by dsimp [k]; field_simp at rat ⊢; linear_combination rat
  have hB₂ : (B:ℚ)=k*v := (div_mul_cancel₀ _ hv.ne').symm
  have E : (u+v)^4+3*(z*u^2+w*v^2)^2=12*D*t^4 := by
    simpa only [u,v,s₁,s₂] using strip_quartic h prod
  refine ⟨A,B,k,Int.isCoprime_iff_nat_coprime.mpr (by simpa [A,B] using q.reduced),
    div_pos hB' hv,hA,hB₂,?_⟩
  calc ((A:ℚ)+B)^4+3*(z*(A:ℚ)^2+w*(B:ℚ)^2)^2 =
      (k*u+k*v)^4+3*(z*(k*u)^2+w*(k*v)^2)^2 := by rw [← hA,← hB₂]
       _ = 12*D*(k*t)^4 := by linear_combination k^4*E

private theorem primitive_three {A B : ℤ} (cop : IsCoprime A B) :
    (A:ZMod 3)≠0 ∨ (B:ZMod 3)≠0 := by
  by_contra! h
  have hu := cop.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp h.2)
  norm_num [Int.isUnit_iff_abs_eq] at hu

private theorem v3_unit (S : ℤ) (h : (S:ZMod 3)≠0) : padicValRat 3 (S:ℚ)=0 := by
  have nd : ¬(3:ℤ)∣S := fun d => h ((ZMod.intCast_zmod_eq_zero_iff_dvd S 3).mpr d)
  rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd nd,Nat.cast_zero]

private theorem v3_three (S : ℤ) (h : (S:ZMod 9)=3) : padicValRat 3 (S:ℚ)=1 := by
  have v : ((S-3:ℤ):ZMod 9)=0 := by push_cast; rw [h]; decide
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v
  change S-3=9*k at hk
  have eq : (S:ℚ)=3*((1+3*k:ℤ):ℚ) := by
    exact_mod_cast (show S=3*(1+3*k) by linear_combination hk)
  have unit : ((1+3*k:ℤ):ZMod 3)≠0 := by
    intro E
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp E
    change (3:ℤ) ∣ 1+3*k at d
    omega
  have v3 : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide)
  rw [eq,padicValRat.mul (by norm_num) (by exact_mod_cast (show 1+3*k≠0 by omega)),v3,v3_unit _ unit]
  norm_num

private theorem v3_scale (i j : ℕ) (t : ℚ) (ht : 0<t) :
    padicValRat 3 (((2:ℚ)^i*3^j)*t^4)=j+4*padicValRat 3 t := by
  have v2 : padicValRat 3 (2:ℚ)=0 := v3_unit 2 (by decide)
  have v3 : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide)
  rw [padicValRat.mul (by positivity) (by positivity),padicValRat.mul (by positivity) (by positivity)]
  simp only [padicValRat.pow,v2,v3,mul_zero,mul_one,zero_add,Nat.cast_ofNat]
def clearingForm (P Q C A B : ℤ) : ℤ := C^2*(A+B)^4+3*(P*A^2+Q*B^2)^2

theorem primitive_clearing_form {a b c d e f D t : ℚ} (h : PositiveStrip a b c d e f)
    {P Q C : ℤ} (hC : C≠0)
    (s₁ : slope a b d e=(P:ℚ)/C) (s₂ : slope b c e f=(Q:ℚ)/C)
    (prod : edge a c d f=D*t^4) :
    ∃ (A B : ℤ) (k : ℚ), IsCoprime A B ∧ 0<k ∧
      (A:ℚ)=k*m a b d e ∧ (B:ℚ)=k*m b c e f ∧
      (clearingForm P Q C A B : ℚ)=12*D*(C:ℚ)^2*(k*t)^4 := by
  obtain ⟨A,B,k,cop,hk,hA,hB,E⟩ := primitive_strip_form h s₁ s₂ prod
  refine ⟨A,B,k,cop,hk,hA,hB,?_⟩
  have hc : (C:ℚ)≠0 := by exact_mod_cast hC
  push_cast [clearingForm]
  field_simp at E
  linear_combination E

private theorem norm_mod_nine (x y : ℤ) (hx : (x:ZMod 3)=0) (hy : (y:ZMod 3)≠0) :
    ((x^2+3*y^2:ℤ):ZMod 9)=3 := by
  have table : ∀ u v : ZMod 9, let red := ZMod.castHom (by decide : 3∣9) (ZMod 3)
      red u=0 → red v≠0 → u^2+3*v^2=3 := by decide
  have H := table (x:ZMod 9) (y:ZMod 9)
  simp only [map_intCast] at H
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using H hx hy

theorem clearing_unit_congruences {P Q C A B : ℤ} (cop : IsCoprime A B)
    (hC : (C:ZMod 3)≠0) (hPQ : (P:ZMod 3)+Q≠0) :
    ((A:ZMod 3)+B=0 → (A:ZMod 3)≠0 ∧ (B:ZMod 3)≠0 ∧ (clearingForm P Q C A B:ZMod 9)=3) ∧
    ((A:ZMod 3)+B≠0 → (clearingForm P Q C A B:ZMod 3)≠0) := by
  constructor <;> intro hsum
  · have units := primitive_three cop
    have ab : ∀ u v : ZMod 3, (u≠0 ∨ v≠0) → u+v=0 → u≠0 ∧ v≠0 := by decide
    refine ⟨(ab _ _ units hsum).1,(ab _ _ units hsum).2,?_⟩
    have table : ∀ p q u v : ZMod 3, p+q≠0 → (u≠0 ∨ v≠0) → u+v=0 →
        p*u^2+q*v^2≠0 := by decide
    have hy : ((P*A^2+Q*B^2:ℤ):ZMod 3)≠0 := by
      push_cast
      exact table _ _ _ _ hPQ (primitive_three cop) hsum
    have hx : ((C*(A+B)^2:ℤ):ZMod 3)=0 := by push_cast; rw [hsum]; ring
    rw [show clearingForm P Q C A B=(C*(A+B)^2)^2+3*(P*A^2+Q*B^2)^2 by unfold clearingForm; ring]
    exact norm_mod_nine _ _ hx hy
  · have z : (3:ZMod 3)=0 := by decide
    push_cast [clearingForm]
    simp [z,hC,hsum]

/-- Both cases of the class-9 residue test, including their exact valuations. -/
theorem clearing_unit_denominator {P Q C A B : ℤ} (cop : IsCoprime A B)
    (hC : (C:ZMod 3)≠0) (hPQ : (P:ZMod 3)+Q≠0) :
    padicValRat 3 (clearingForm P Q C A B : ℚ) =
      if (A:ZMod 3)+B=0 then 1 else 0 := by
  have c := clearing_unit_congruences cop hC hPQ
  split <;> rename_i h
  · exact v3_three _ (c.1 h).2.2
  · exact v3_unit _ (c.2 h)

theorem clearing_ramified_congruences {P Q C A B : ℤ} (cop : IsCoprime A B)
    (hC : (C:ZMod 3)=0) (hP : (P:ZMod 3)≠0) (hPQ : (P:ZMod 3)=Q) :
    ((P*A^2+Q*B^2:ℤ):ZMod 3)≠0 ∧ (clearingForm P Q C A B:ZMod 9)=3 := by
  have table : ∀ p u v : ZMod 3, p≠0 → (u≠0 ∨ v≠0) → p*u^2+p*v^2≠0 := by decide
  have hy : ((P*A^2+Q*B^2:ℤ):ZMod 3)≠0 := by
    push_cast
    rw [← hPQ]
    exact table _ _ _ hP (primitive_three cop)
  have hx : ((C*(A+B)^2:ℤ):ZMod 3)=0 := by push_cast; rw [hC]; ring
  refine ⟨hy,?_⟩
  rw [show clearingForm P Q C A B=(C*(A+B)^2)^2+3*(P*A^2+Q*B^2)^2 by unfold clearingForm; ring]
  exact norm_mod_nine _ _ hx hy

/-- For a denominator divisible by three, equal nonzero leading numerator
residues make the cleared form have valuation exactly one at every primitive pair. -/
theorem clearing_ramified_denominator {P Q C A B : ℤ} (cop : IsCoprime A B)
    (hC : (C:ZMod 3)=0) (hP : (P:ZMod 3)≠0) (hPQ : (P:ZMod 3)=Q) :
    padicValRat 3 (clearingForm P Q C A B : ℚ)=1 :=
  v3_three _ (clearing_ramified_congruences cop hC hP hPQ).2

theorem enclosing_class9_residues {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f)
    (ht : 0<t) {P Q C : ℤ} (hC : (C:ZMod 3)≠0) (hPQ : (P:ZMod 3)+Q≠0)
    (s₁ : slope a b d e=(P:ℚ)/C) (s₂ : slope b c e f=(Q:ℚ)/C) :
    edge a c d f≠9*t^4 := by
  intro prod
  have hc : C≠0 := by rintro rfl; simp at hC
  obtain ⟨A,B,k,cop,hk,_,_,E⟩ := primitive_clearing_form h hc s₁ s₂ prod
  let T := k*t
  have hT : 0<T := mul_pos hk ht
  have loc := clearing_unit_denominator cop hC hPQ
  have eq : (clearingForm P Q C A B:ℚ) = ((2:ℚ)^2*3^3)*T^4*(C:ℚ)^2 := by dsimp [T]; linear_combination E
  have hc' : (C:ℚ)≠0 := by exact_mod_cast hc
  rw [eq,padicValRat.mul (by positivity) (pow_ne_zero _ hc'),v3_scale _ _ _ hT,
    padicValRat.pow,v3_unit C hC] at loc
  split at loc <;> norm_num at loc <;> omega

theorem enclosing_class27_residues {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f)
    {P Q C : ℤ} (hc : C≠0) (hC : (C:ZMod 3)=0)
    (hP : (P:ZMod 3)≠0) (hPQ : (P:ZMod 3)=Q)
    (s₁ : slope a b d e=(P:ℚ)/C) (s₂ : slope b c e f=(Q:ℚ)/C) :
    edge a c d f≠27*t^4 := by
  intro prod
  obtain ⟨A,B,k,cop,_,_,_,E⟩ := primitive_clearing_form h hc s₁ s₂ prod
  have loc := clearing_ramified_denominator cop hC hP hPQ
  have eq : (clearingForm P Q C A B:ℚ) = (18*(C:ℚ)*(k*t)^2)^2 := by linear_combination E
  rw [eq,padicValRat.pow] at loc
  norm_num at loc
  omega

theorem enclosing_class9_impossible {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f)
    (ht : 0<t) (s₁ : slope a b d e=1) (s₂ : slope b c e f=1) :
    edge a c d f≠9*t^4 := by
  apply enclosing_class9_residues h ht (P:=1) (Q:=1) (C:=1) (by decide) (by decide)
  · simpa using s₁
  · simpa using s₂

theorem enclosing_class27_impossible {a b c d e f t : ℚ} (h : PositiveStrip a b c d e f)
    (_ht : 0<t) (s₁ : slope a b d e=47/24) (s₂ : slope b c e f=47/24) :
    edge a c d f≠27*t^4 := by
  apply enclosing_class27_residues h (P:=47) (Q:=47) (C:=24)
    (by decide) (by decide) (by decide) (by decide)
  · exact s₁
  · exact s₂

#print axioms primitive_clearing_form
#print axioms clearing_unit_congruences
#print axioms clearing_ramified_congruences
#print axioms clearing_unit_denominator
#print axioms clearing_ramified_denominator
#print axioms enclosing_class9_residues
#print axioms enclosing_class27_residues

#print axioms enclosing_class9_impossible
#print axioms enclosing_class27_impossible

private def nonsingularPairs (F : Type*) [Field F] := {p : F × F //
  p.2^2=p.1^3-108*8029*p.1 ∧ (3*p.1^2-108*8029≠0 ∨ 2*p.2≠0)}

private def pointPairs (F : Type*) [Field F] : (W F).Point ≃ Option (nonsingularPairs F) :=
  (WeierstrassCurve.Affine.nonsingularPointEquiv (W F)).trans
    (Equiv.subtypeEquivRight (fun xy => by
      rw [WeierstrassCurve.Affine.nonsingular_iff',WeierstrassCurve.Affine.equation_iff]
      dsimp [W]
      simp [sub_eq_add_neg]
      intro _
      rw [show (108:F)*8029 + -(3*xy.1^2) = -(3*xy.1^2 + -(108*8029)) by ring,neg_eq_zero])).optionCongr

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem good_group_orders :
    Nat.card (W (ZMod 11)).Point=12 ∧ Nat.card (W (ZMod 47)).Point=48 := by
  constructor
  all_goals
    rw [Nat.card_congr (pointPairs _)]
    unfold nonsingularPairs
    rw [Nat.card_eq_fintype_card,Fintype.card_option]
    decide

#print axioms good_group_orders

/-- At 3 the two summands of 1+3z² always have distinct valuations.
Thus the edge product has odd valuation exactly at integral slopes. -/
theorem slope_edge_three {a b c d : ℚ} (h : PositiveRect a b c d) :
    let μ := padicValRat 3 (m a b c d)
    let ν := padicValRat 3 (slope a b c d)
    padicValRat 3 (edge a b c d) = if ν<0 then 4*μ + 2*ν else 4*μ-1 := by
  let M := m a b c d
  let N := n a b c d
  let z := slope a b c d
  obtain ⟨hm,hn⟩ := rectangle_positive h
  have hM : 0<M := hm
  have hz : 0<z := by dsimp [z,slope]; positivity
  have hc : a^3+d^3-b^3-c^3=0 := by linarith [h.cubes]
  have E := edge_identity a b c d
  rw [hc,mul_zero] at E
  have he : (edge a b c d)*12=M^4*(1+3*z^2) := by
    dsimp [z,slope,M]
    field_simp
    linear_combination -E
  have hepos : 0 < edge a b c d := by
    unfold edge
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h.hab) (sub_pos.mpr h.hac)) (sub_pos.mpr h.hbd))
      (sub_pos.mpr h.hcd)
  have val := congrArg (padicValRat 3) he
  have v12 : padicValRat 3 (12:ℚ)=1 := by
    have g := v3_scale 2 1 1 (by norm_num)
    norm_num at g
    exact g
  rw [padicValRat.mul hepos.ne' (by norm_num),v12,padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow] at val
  have v3 : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide)
  have term : padicValRat 3 (3*z^2)=1+2*padicValRat 3 z := by
    rw [padicValRat.mul (by norm_num) (by positivity),v3,padicValRat.pow]; norm_num
  change padicValRat 3 (edge a b c d) = if padicValRat 3 z<0 then _ else _
  split <;> rename_i H
  · have vlt : padicValRat 3 (3*z^2)<padicValRat 3 1 := by rw [term,padicValRat.one]; omega
    have eq := padicValRat.add_eq_of_lt (by positivity : 3*z^2+1≠0) (by positivity) (by norm_num) vlt
    rw [add_comm (1:ℚ),eq,term] at val
    change _ = 4*padicValRat 3 M + 2*padicValRat 3 z
    omega
  · have vlt : padicValRat 3 1<padicValRat 3 (3*z^2) := by rw [term,padicValRat.one]; omega
    have eq := padicValRat.add_eq_of_lt (by positivity : 1+3*z^2≠0) (by norm_num) (by positivity) vlt
    rw [eq,padicValRat.one] at val
    change _ = 4*padicValRat 3 M - 1
    omega

/-- Slots 0 and 2 are the two adjacent intervals, slot 1 their union. -/
def ends : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
private theorem ends_lt (i : Fin 3) : (ends i).1 < (ends i).2 := by fin_cases i <;> decide

abbrev GridIndex := Fin 3 × Fin 3
abbrev OrderedCubeGrid (g : Fin 3 → Fin 3 → ℚ) :=
  ∀ i k j l, i<k → j<l → PositiveRect (g i j) (g i l) (g k j) (g k l)

def atRectangle (f : ℚ → ℚ → ℚ → ℚ → ℚ) (g : Fin 3 → Fin 3 → ℚ) (ij : GridIndex) :=
  f (g (ends ij.1).1 (ends ij.2).1) (g (ends ij.1).1 (ends ij.2).2)
    (g (ends ij.1).2 (ends ij.2).1) (g (ends ij.1).2 (ends ij.2).2)

theorem grid_edge_product_square (g : Fin 3 → Fin 3 → ℚ) :
    IsSquare (∏ i : GridIndex, atRectangle edge g i) := by
  let hr (i j : Fin 3) := g i (ends j).2 - g i (ends j).1
  let vr (i j : Fin 3) := g (ends i).2 j - g (ends i).1 j
  refine ⟨(∏ i, ∏ j, hr i j)*(∏ i, ∏ j, vr i j),?_⟩
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three]
  dsimp [hr,vr,atRectangle,ends,edge]
  generalize g 0 0 = a, g 0 1 = b, g 0 2 = c, g 1 0 = d, g 1 1 = e,
    g 1 2 = f, g 2 0 = h, g 2 1 = k, g 2 2 = l
  ac_rfl

private theorem valuation_finprod {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (f : ι → ℚ) (hf : ∀ i, 0<f i) : padicValRat p (∏ i, f i)=∑ i, padicValRat p (f i) := by
  classical
  generalize (Finset.univ : Finset ι)=s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (hf i).ne'
      (Finset.prod_pos (fun x _ => hf x)).ne', ih]

noncomputable def poleCount (g : Fin 3 → Fin 3 → ℚ) : ℕ :=
  (Finset.univ.filter (fun i : GridIndex => padicValRat 3 (atRectangle slope g i)<0)).card

/-- Every complete grid has an odd number of slopes with a denominator divisible by 3
in lowest terms. This needs no restriction on the fourth-power classes of the products. -/
theorem odd_number_of_poles {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) : Odd (poleCount g) := by
  classical
  let E := atRectangle edge g
  let V (i : GridIndex) := padicValRat 3 (atRectangle slope g i)
  let M (i : GridIndex) := padicValRat 3 (atRectangle m g i)
  let K (i : GridIndex) := if V i<0 then 2*M i+V i else 2*M i-1
  have hi (i : GridIndex) := hg _ _ _ _ (ends_lt i.1) (ends_lt i.2)
  have val (i : GridIndex) :
      padicValRat 3 (E i)=2*K i+1-(if V i<0 then 1 else 0) := by
    have h := slope_edge_three (hi i)
    change padicValRat 3 (E i) = (if V i<0 then 4*M i+2*V i else 4*M i-1) at h
    rw [h]; unfold K; split <;> ring
  have pos (i : GridIndex) : 0<E i := by
    have h:=hi i
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h.hab) (sub_pos.mpr h.hac)) (sub_pos.mpr h.hbd))
      (sub_pos.mpr h.hcd)
  obtain ⟨q,hq⟩ := grid_edge_product_square g
  have he : ∑ i, padicValRat 3 (E i)=2*padicValRat 3 q := by
    rw [← valuation_finprod 3 E pos]
    change padicValRat 3 (∏ i, atRectangle edge g i)=_
    rw [hq,← pow_two,padicValRat.pow]; norm_num
  have hc : (poleCount g:ℤ) = ∑ i, (if V i<0 then (1:ℤ) else 0) := by
    unfold poleCount
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [val] at he
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← hc] at he
  have sz : (∑ _i : GridIndex, (1:ℤ))=9 := by simp [GridIndex]
  rw [sz] at he
  exact Nat.odd_iff.mpr (by omega)

#print axioms slope_edge_three
#print axioms grid_edge_product_square
#print axioms odd_number_of_poles

/-- The slot varied along a strip goes in the second coordinate for a horizontal
strip and the first coordinate for a vertical one. -/
def along (vertical : Bool) (i j : Fin 3) : GridIndex :=
  if vertical then (j,i) else (i,j)

abbrev mVal (g : Fin 3 → Fin 3 → ℚ) (i : GridIndex) := padicValRat 3 (atRectangle m g i)
abbrev zVal (g : Fin 3 → Fin 3 → ℚ) (i : GridIndex) := padicValRat 3 (atRectangle slope g i)

private theorem grid_pos {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (i : GridIndex) :
    0<atRectangle m g i ∧ 0<atRectangle n g i :=
  rectangle_positive (hg _ _ _ _ (ends_lt i.1) (ends_lt i.2))

private theorem val_slope_eq {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (i : GridIndex) :
    zVal g i = padicValRat 3 (atRectangle n g i) - 2*mVal g i := by
  obtain ⟨hm,hn⟩ := grid_pos hg i
  change padicValRat 3 (atRectangle n g i / (atRectangle m g i)^2)=_
  rw [padicValRat.div hn.ne' (by positivity),padicValRat.pow]; norm_num

private theorem grid_sums (g : Fin 3 → Fin 3 → ℚ) (v : Bool) (i : Fin 3) :
    atRectangle m g (along v i 1)=atRectangle m g (along v i 0)+atRectangle m g (along v i 2) ∧
    atRectangle n g (along v i 1)=atRectangle n g (along v i 0)+atRectangle n g (along v i 2) := by
  cases v <;> constructor <;> dsimp [atRectangle, along, ends, m, n] <;> ring

/-- Unequal child mixed valuations prevent denominator cancellation in their sum. -/
theorem integral_join {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (v : Bool) (i : Fin 3)
    (h₀ : 0≤zVal g (along v i 0)) (h₂ : 0≤zVal g (along v i 2))
    (different : mVal g (along v i 0)≠mVal g (along v i 2)) :
    0≤zVal g (along v i 1) ∧
    mVal g (along v i 1)=min (mVal g (along v i 0)) (mVal g (along v i 2)) := by
  obtain ⟨hm,hn⟩ := grid_sums g v i
  obtain ⟨ma,na⟩ := grid_pos hg (along v i 0)
  obtain ⟨mb,nb⟩ := grid_pos hg (along v i 2)
  have H : mVal g (along v i 1)=min (mVal g (along v i 0)) (mVal g (along v i 2)) := by
    unfold mVal
    rw [hm,padicValRat.add_eq_min (add_pos ma mb).ne' ma.ne' mb.ne' different]
  refine ⟨?_,H⟩
  rw [val_slope_eq hg] at h₀ h₂ ⊢
  rw [H,hn]
  have N := padicValRat.min_le_padicValRat_add (p:=3) (add_pos na nb).ne'
  omega

theorem exists_pole {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) :
    ∃ i, zVal g i<0 := by
  by_contra! h
  have hz : poleCount g=0 := by
    unfold poleCount
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun i _ => not_lt.mpr (h i)
  have ho := odd_number_of_poles hg
  rw [hz] at ho
  simp at ho

def Elementary (i : GridIndex) : Prop := i.1≠1 ∧ i.2≠1

private theorem all_proper_of_elements_and_sides {F : GridIndex → Prop}
    (elementary : ∀ i, Elementary i → F i)
    (side : ∀ v i, i≠1 → F (along v i 1)) (ij : GridIndex) (hij : ij≠(1,1)) : F ij := by
  obtain ⟨i,j⟩ := ij
  by_cases hi : i=1
  · subst i
    exact side true j (by rintro rfl; exact hij rfl)
  by_cases hj : j=1
  · subst j
    exact side false i hi
  exact elementary _ ⟨hi,hj⟩

/-- Positive strips in the two residue families with unequal adjacent slopes. -/
theorem unequal_unit_example :
    PositiveStrip 45 162 412 213 240 430 ∧ slope 45 162 213 240=74/50 ∧
    slope 162 412 240 430=225/50 ∧ slope 45 412 213 430=783/625 ∧
    (50:ZMod 3)≠0 ∧ (74+225:ZMod 3)≠0 := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩,?_,?_,?_,by decide,by decide⟩ <;>
    norm_num [slope,m,n]

theorem unequal_ramified_example :
    PositiveStrip 40 236 1361 514 530 1385 ∧ slope 40 236 514 530=779/675 ∧
    slope 236 1361 530 1385=1475/675 ∧ slope 40 1361 514 1385=16391/16875 ∧
    (675:ZMod 3)=0 ∧ (779:ZMod 3)≠0 ∧ (779:ZMod 3)=1475 := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩,?_,?_,?_,by decide,by decide,by decide⟩ <;>
    norm_num [slope,m,n]

#print axioms integral_join
#print axioms unequal_unit_example
#print axioms unequal_ramified_example

def ClassAt (g : Fin 3 → Fin 3 → ℚ) (i : GridIndex) (D : ℚ) : Prop :=
  ∃ t : ℚ, 0<t ∧ atRectangle edge g i=D*t^4

/-- On either of the two specified classes the valuation of the slope
distinguishes the classes, and a class-9 pole has odd order. -/
theorem slopes_of_classes {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (i : GridIndex) :
    (ClassAt g i 9 → zVal g i<0 ∧ Odd (zVal g i)) ∧ (ClassAt g i 27 → 0≤zVal g i) := by
  have eq := slope_edge_three (hg _ _ _ _ (ends_lt i.1) (ends_lt i.2))
  change padicValRat 3 (atRectangle edge g i)=
    (if zVal g i<0 then 4*mVal g i+2*zVal g i else 4*mVal g i-1) at eq
  constructor
  · rintro ⟨t,ht,E⟩
    have val := v3_scale 0 2 t ht
    norm_num at val
    rw [E] at eq
    change padicValRat 3 (9*t^4)=_ at val
    rw [val] at eq
    split at eq
    · rename_i h
      exact ⟨h,⟨padicValRat 3 t-mVal g i,by omega⟩⟩
    · omega
  · rintro ⟨t,ht,E⟩
    have val := v3_scale 0 3 t ht
    norm_num at val
    rw [E] at eq
    change padicValRat 3 (27*t^4)=_ at val
    rw [val] at eq
    split at eq <;> omega

private def axisGrid (g : Fin 3 → Fin 3 → ℚ) (v : Bool) (i j : Fin 3) :=
  if v then g j i else g i j

private theorem axis_ordered {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (v : Bool) :
    OrderedCubeGrid (axisGrid g v) := by
  intro i k j l hik hjl
  cases v
  · exact hg _ _ _ _ hik hjl
  · exact transpose_rect (hg _ _ _ _ hjl hik)

private theorem axis_slope (g : Fin 3 → Fin 3 → ℚ) (v : Bool) (i j : Fin 3) :
    atRectangle slope (axisGrid g v) (i,j) = atRectangle slope g (along v i j) := by
  cases v
  · rfl
  · exact transpose_slope _ _ _ _

private theorem axis_edge (g : Fin 3 → Fin 3 → ℚ) (v : Bool) (i j : Fin 3) :
    atRectangle edge (axisGrid g v) (i,j) = atRectangle edge g (along v i j) := by
  cases v
  · rfl
  · dsimp [atRectangle,axisGrid,along,edge]
    ac_rfl

theorem strip_class9_grid {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (v : Bool) (i : Fin 3)
    {P Q C : ℤ} (hC : (C:ZMod 3)≠0) (hPQ : (P:ZMod 3)+Q≠0)
    (s₀ : atRectangle slope g (along v i 0)=(P:ℚ)/C)
    (s₂ : atRectangle slope g (along v i 2)=(Q:ℚ)/C) : ¬ClassAt g (along v i 1) 9 := by
  let a := axisGrid g v (ends i).1
  let b := axisGrid g v (ends i).2
  have H := axis_ordered hg v
  have strip : PositiveStrip (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) :=
    ⟨H _ _ _ _ (ends_lt i) (by decide), H _ _ _ _ (ends_lt i) (by decide)⟩
  rw [← axis_slope g v] at s₀ s₂
  rintro ⟨t,ht,E⟩
  rw [← axis_edge g v] at E
  exact enclosing_class9_residues strip ht hC hPQ s₀ s₂ E

private theorem quotient_integral (P C : ℤ) (hC : (C:ZMod 3)≠0) :
    0≤padicValRat 3 ((P:ℚ)/C) := by
  by_cases hP : P=0
  · simp [hP]
  have hc : C≠0 := by rintro rfl; simp at hC
  rw [padicValRat.div (by exact_mod_cast hP) (by exact_mod_cast hc),v3_unit C hC,
    sub_zero,padicValRat.of_int]
  positivity

/-- Four pairwise seam tests force all eight proper rectangles to have class
27 and the outside to have class 9, whenever every product has one of them. -/
theorem four_seams_force_outer9 {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (classes : ∀ i, ClassAt g i 9 ∨ ClassAt g i 27) {C : ℤ} (hC : (C:ZMod 3)≠0)
    (P : GridIndex → ℤ) (slopes : ∀ i, Elementary i → atRectangle slope g i=(P i:ℚ)/C)
    (seams : ∀ v i, i≠1 →
      (P (along v i 0):ZMod 3) + P (along v i 2) ≠ 0) :
    (∀ i, i≠(1,1) → ClassAt g i 27) ∧ ClassAt g (1,1) 9 := by
  have elementary (i : GridIndex) (hi : Elementary i) : ClassAt g i 27 := by
    rcases classes i with h | h
    · have neg := ((slopes_of_classes hg i).1 h).1
      unfold zVal at neg
      rw [slopes i hi] at neg
      exact False.elim ((not_lt.mpr (quotient_integral _ _ hC)) neg)
    · exact h
  have side (v : Bool) (i : Fin 3) (hi : i≠1) : ClassAt g (along v i 1) 27 := by
    apply (classes _).resolve_left
    apply strip_class9_grid hg v i hC (seams v i hi)
    all_goals apply slopes; cases v <;> simp [along,Elementary,hi]
  have proper := all_proper_of_elements_and_sides elementary side
  refine ⟨proper, (classes _).resolve_right ?_⟩
  intro out
  obtain ⟨ij,pole⟩ := exists_pole hg
  by_cases h : ij=(1,1)
  · subst ij
    exact (not_lt.mpr ((slopes_of_classes hg _).2 out)) pole
  · exact (not_lt.mpr ((slopes_of_classes hg _).2 (proper ij h))) pole

#print axioms slopes_of_classes
#print axioms strip_class9_grid
#print axioms four_seams_force_outer9

theorem pole_iff_three_dvd_den (q : ℚ) : padicValRat 3 q<0 ↔ 3∣q.den := by
  rw [padicValRat_def,padicValInt]
  by_cases h : 3∣q.den
  · have hn : ¬3∣q.num.natAbs := fun d => by
      have e:=Nat.eq_one_of_dvd_coprimes q.reduced d h
      omega
    have pos:=one_le_padicValNat_of_dvd q.den_ne_zero h
    rw [padicValNat.eq_zero_of_not_dvd hn]
    simp only [Nat.cast_zero,zero_sub,neg_lt_zero,Nat.cast_pos]
    exact ⟨fun _ => h,fun _ => by omega⟩
  · rw [padicValNat.eq_zero_of_not_dvd h]
    simp [h]

theorem strip_class27_grid {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g) (v : Bool) (i : Fin 3)
    {P Q C : ℤ} (hc : C≠0) (hC : (C:ZMod 3)=0) (hP : (P:ZMod 3)≠0) (hPQ : (P:ZMod 3)=Q)
    (s₀ : atRectangle slope g (along v i 0)=(P:ℚ)/C)
    (s₂ : atRectangle slope g (along v i 2)=(Q:ℚ)/C) : ¬ClassAt g (along v i 1) 27 := by
  let a := axisGrid g v (ends i).1
  let b := axisGrid g v (ends i).2
  have H := axis_ordered hg v
  have strip : PositiveStrip (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) :=
    ⟨H _ _ _ _ (ends_lt i) (by decide), H _ _ _ _ (ends_lt i) (by decide)⟩
  rw [← axis_slope g v] at s₀ s₂
  rintro ⟨t,ht,E⟩
  rw [← axis_edge g v] at E
  exact enclosing_class27_residues strip hc hC hP hPQ s₀ s₂ E

private theorem quotient_pole {P C : ℤ} (hc : C≠0) (hC : (C:ZMod 3)=0) (hP : (P:ZMod 3)≠0) :
    padicValRat 3 ((P:ℚ)/C)<0 := by
  have hp : P≠0 := by rintro rfl; simp at hP
  rw [padicValRat.div (by exact_mod_cast hp) (by exact_mod_cast hc),v3_unit P hP,padicValRat.of_int,
    zero_sub,neg_lt_zero,Nat.cast_pos,padicValInt]
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hC
  have dn : 3∣C.natAbs := by exact_mod_cast (Int.natAbs_dvd_natAbs.mpr d)
  exact one_le_padicValNat_of_dvd (by simpa using hc) dn

/-- Suppose all four elementary slopes have the same nonzero leading residue
with respect to a common denominator divisible by three. If every rectangle
has one of the two classes, all nine are forced into class nine. -/
theorem four_ramified_seams_force_all9 {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (classes : ∀ i, ClassAt g i 9 ∨ ClassAt g i 27) {C : ℤ} (hc : C≠0) (hC : (C:ZMod 3)=0)
    (P : GridIndex → ℤ) (r : ZMod 3) (hr : r≠0)
    (slopes : ∀ i, Elementary i → atRectangle slope g i=(P i:ℚ)/C)
    (residues : ∀ i, Elementary i → (P i:ZMod 3)=r) :
    ∀ i, ClassAt g i 9 := by
  have elementary (i : GridIndex) (hi : Elementary i) : ClassAt g i 9 := by
    apply (classes _).resolve_right
    intro h
    have intg := (slopes_of_classes hg i).2 h
    unfold zVal at intg
    rw [slopes i hi] at intg
    exact (not_lt.mpr intg) (quotient_pole hc hC ((residues i hi) ▸ hr))
  have side (v : Bool) (i : Fin 3) (hi : i≠1) : ClassAt g (along v i 1) 9 := by
    have e₀ : Elementary (along v i 0) := by cases v <;> simp [along,Elementary,hi]
    have e₂ : Elementary (along v i 2) := by cases v <;> simp [along,Elementary,hi]
    apply (classes _).resolve_right
    exact strip_class27_grid hg v i hc hC ((residues _ e₀) ▸ hr)
      ((residues _ e₀).trans (residues _ e₂).symm) (slopes _ e₀) (slopes _ e₂)
  have proper := all_proper_of_elements_and_sides elementary side
  intro i
  by_cases hi : i=(1,1)
  · subst i
    apply (classes _).resolve_right
    intro outer
    have intg := (slopes_of_classes hg _).2 outer
    have indices : Finset.univ.filter (fun j : GridIndex => zVal g j<0) = Finset.univ.erase (1,1) := by
      ext j
      by_cases h : j=(1,1)
      · subst j; simp [not_lt.mpr intg]
      · simp [h,((slopes_of_classes hg j).1 (proper j h)).1]
    have odd:=odd_number_of_poles hg
    unfold poleCount at odd
    rw [indices,Finset.card_erase_of_mem (Finset.mem_univ _)] at odd
    norm_num [GridIndex] at odd
  · exact proper i hi

#print axioms pole_iff_three_dvd_den
#print axioms strip_class27_grid
#print axioms four_ramified_seams_force_all9

/-- With integral elementary slopes and no equal mixed valuations across a
seam, the outside is the unique pole. The minimum elementary mixed valuation
occurs at the two ends of one diagonal. -/
theorem diagonal_minimum_and_unique_pole {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (hz : ∀ i, Elementary i → 0≤zVal g i)
    (distinct : ∀ v i, i≠1 → mVal g (along v i 0)≠mVal g (along v i 2)) :
    (∀ i, zVal g i<0 ↔ i=(1,1)) ∧
    ((mVal g (0,0)=mVal g (2,2) ∧ mVal g (0,0) < min (mVal g (0,2)) (mVal g (2,0))) ∨
     (mVal g (0,2)=mVal g (2,0) ∧ mVal g (0,2) < min (mVal g (0,0)) (mVal g (2,2)))) := by
  have side (v : Bool) (i : Fin 3) (hi : i≠1) := integral_join hg v i
    (hz _ (by cases v <;> simp [Elementary,along,hi]))
    (hz _ (by cases v <;> simp [Elementary,along,hi])) (distinct v i hi)
  have t := side false 0 (by decide)
  have b := side false 2 (by decide)
  have proper := all_proper_of_elements_and_sides hz (fun v i hi => (side v i hi).1)
  obtain ⟨ij,pole⟩:=exists_pole hg
  have atOuter : ij=(1,1) := Classical.byContradiction fun h => (not_lt.mpr (proper ij h)) pole
  subst ij
  refine ⟨fun i => ⟨fun h => Classical.byContradiction fun hi => (not_lt.mpr (proper i hi)) h,
    fun hi => hi ▸ pole⟩,?_⟩
  have minEq : mVal g (0,1)=mVal g (2,1) := by
    by_contra h
    exact (not_lt.mpr (integral_join hg true 1 t.1 b.1 h).1) pole
  rw [show mVal g (0,1)=min (mVal g (0,0)) (mVal g (0,2)) from t.2,
      show mVal g (2,1)=min (mVal g (2,0)) (mVal g (2,2)) from b.2] at minEq
  have d₀ : mVal g (0,0)≠mVal g (0,2) := distinct false 0 (by decide)
  have d₂ : mVal g (2,0)≠mVal g (2,2) := distinct false 2 (by decide)
  have e₀ : mVal g (0,0)≠mVal g (2,0) := distinct true 0 (by decide)
  have e₂ : mVal g (0,2)≠mVal g (2,2) := distinct true 2 (by decide)
  omega

/-- If all four elementary slopes are integral at three, some two elementary
mixed differences have equal valuations. No assumption on product classes. -/
theorem elementary_mixed_tie {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (hz : ∀ i, Elementary i → 0≤zVal g i) :
    ∃ i j, Elementary i ∧ Elementary j ∧ i≠j ∧ mVal g i=mVal g j := by
  by_contra! distinct
  have sides (v : Bool) (i : Fin 3) (hi : i≠1) :
      mVal g (along v i 0)≠mVal g (along v i 2) :=
    distinct _ _ (by cases v <;> simp [Elementary,along,hi])
      (by cases v <;> simp [Elementary,along,hi]) (by cases v <;> decide +revert)
  rcases (diagonal_minimum_and_unique_pole hg hz sides).2 with h | h
  · exact distinct (0,0) (2,2) (by unfold Elementary; decide) (by unfold Elementary; decide) (by decide) h.1
  · exact distinct (0,2) (2,0) (by unfold Elementary; decide) (by unfold Elementary; decide) (by decide) h.1

theorem unequal_strip_pole_controls :
    (∀ z ∈ [slope 45 162 213 240, slope 162 412 240 430, slope 45 412 213 430],
      0≤padicValRat 3 z) ∧
    (∀ z ∈ [slope 40 236 514 530, slope 236 1361 530 1385, slope 40 1361 514 1385],
      padicValRat 3 z<0) := by
  obtain ⟨_,a,b,c,_⟩ := unequal_unit_example
  obtain ⟨_,d,e,f,_⟩ := unequal_ramified_example
  rw [a,b,c,d,e,f]
  constructor <;> intro z hz <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  · rcases hz with rfl|rfl|rfl
    · exact quotient_integral 74 50 (by decide)
    · exact quotient_integral 225 50 (by decide)
    · exact quotient_integral 783 625 (by decide)
  · rcases hz with rfl|rfl|rfl
    · exact quotient_pole (P:=779) (C:=675) (by decide) (by decide) (by decide)
    · exact quotient_pole (P:=1475) (C:=675) (by decide) (by decide) (by decide)
    · exact quotient_pole (P:=16391) (C:=16875) (by decide) (by decide) (by decide)

#print axioms diagonal_minimum_and_unique_pole
#print axioms elementary_mixed_tie
#print axioms unequal_strip_pole_controls

end OMA.SemiMagicCubes.EdgeGluing

