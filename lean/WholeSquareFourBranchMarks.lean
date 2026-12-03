import WholeSquareComplementSexticMarks
import Mathlib.Data.Fintype.Fin

/-! The two quotient 3-division conditions at the ordinary corner fibres. -/
namespace OMA.SemiMagicCubes.WholeSquareFourBranchMarks

open WholeSquareSpectralModuli (quotientCurve)

theorem three_order_elimination {R : Type*} [CommRing R] (q t : R) :
    3*(8*q^2-8*q+27) =
      12*(2*q-1-5*t)*((1+t)^3+q)+
      (25-2*(2*q-1-5*t)*(t+3))*(((1+t)^3+q)+((1-t)^3+(1-q))) := by
  ring

section Field

variable {F : Type*} [Field F]

def threeNonflex (d z : F) : F := z^3 + 12*z^2 - 12*d*z + 4*d^2

def threeCondition (q x : F) : Prop :=
  x = -1 ∨ (x^2+x+1)^3+q*x^3=0

theorem three_division (s z : F) :
    3*z^4+(quotientCurve s).b₂*z^3+3*(quotientCurve s).b₄*z^2+
      3*(quotientCurve s).b₆*z+(quotientCurve s).b₈ =
        3*z*threeNonflex (s-2) z := by
  unfold threeNonflex quotientCurve WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

theorem three_pullback {q x : F} (h : x+1≠0) :
    (x+1)^6*threeNonflex (4*(q-1)) (4*(q-1)*x/(x+1)^2) =
      4*(4*(q-1))^2*((x^2+x+1)^3+q*x^3) := by
  unfold threeNonflex
  field_simp [h]
  ring

/-- Simultaneous triple-to-identity for a unit ratio requires one of
three exceptional equations in the corner parameter. -/
theorem common_affine_three {q x : F} (hx : x≠0) (h2 : (2:F)≠0)
    (h3 : (3:F)≠0) (hp : threeCondition q x)
    (hm : threeCondition (1-q) (-x)) :
    q+27=0 ∨ q-28=0 ∨ 8*q^2-8*q+27=0 := by
  rcases hp with xp | ep
  · subst x
    rcases hm with hm | hm
    · exfalso
      apply h2
      linear_combination hm
    · right
      left
      linear_combination -hm
  rcases hm with xm | em
  · have x1 : x=1 := by linear_combination -xm
    subst x
    left
    linear_combination ep
  right
  right
  let t := x+x⁻¹
  have f : x^2+x+1=x*(1+t) := by
    dsimp [t]
    field_simp [hx]
    ring
  have g : (-x)^2+(-x)+1=(-x)*(1-t) := by
    dsimp [t]
    field_simp [hx]
    ring
  have e1 : (1+t)^3+q=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hx)
    rw [f] at ep
    linear_combination ep
  have e2 : (1-t)^3+(1-q)=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 (neg_ne_zero.mpr hx))
    rw [g] at em
    linear_combination em
  have e := three_order_elimination q t
  rw [e1,e2,add_zero,mul_zero,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left h3

theorem four_fibre_three_separation {q x : F} (hx : x≠0) (h2 : (2:F)≠0)
    (h3 : (3:F)≠0) (h11 : (11:F)≠0) (h13 : (13:F)≠0) (h17 : (17:F)≠0)
    (h23 : (23:F)≠0) (h29 : (29:F)≠0) (h43 : (43:F)≠0)
    (hq : q = -1 ∨ q=2 ∨ q = -4 ∨ q=5) :
    ¬ (threeCondition q x ∧ threeCondition (1-q) (-x)) := by
  intro h
  have e : (q+27)*(q-28)*(8*q^2-8*q+27)=0 := by
    rcases common_affine_three hx h2 h3 h.1 h.2 with z | z | z
    · rw [z,zero_mul,zero_mul]
    · rw [z,mul_zero,zero_mul]
    · rw [z,mul_zero]
  have sm : (2:F)*13*29*43≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h13) h29) h43
  have lg : (2:F)^5*23*11*17≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h2) h23) h11) h17
  rcases hq with rfl | rfl | rfl | rfl
  · exact sm (by linear_combination -e)
  · exact sm (by linear_combination -e)
  · exact lg (by linear_combination -e)
  · exact lg (by linear_combination -e)

def cubedPairCondition {R : Type*} [CommRing R] (q u v : R) : Prop :=
  u≠0 ∧ v≠0 ∧ (1-u^3)*(1-v^3)=q ∧
    (u+v=0 ∨ (u^2+u*v+v^2)^3+q*(u*v)^3=0) ∧
    (u-v=0 ∨ (u^2-u*v+v^2)^3-(1-q)*(u*v)^3=0)

private theorem homogeneous_three {q u v : F} (hv : v≠0)
    (h : threeCondition q (u/v)) :
    u+v=0 ∨ (u^2+u*v+v^2)^3+q*(u*v)^3=0 := by
  rcases h with e | e
  · left
    have hv' := (div_eq_iff hv).mp e
    linear_combination hv'
  · right
    have eq : (u^2+u*v+v^2)^3+q*(u*v)^3 =
        v^6*(((u/v)^2+(u/v)+1)^3+q*(u/v)^3) := by
      field_simp [hv]
    rw [eq,e,mul_zero]

theorem cubed_pair_condition {q u v : F} (hu : u≠0) (hv : v≠0)
    (prod : (1-u^3)*(1-v^3)=q)
    (hp : threeCondition q (u/v)) (hm : threeCondition (1-q) (-(u/v))) :
    cubedPairCondition q u v := by
  refine ⟨hu,hv,prod,homogeneous_three hv hp,?_⟩
  rw [←neg_div] at hm
  rcases homogeneous_three hv hm with e | e
  · left
    linear_combination -e
  · right
    linear_combination e

/-- Matching reciprocal points on both decompositions is a signed
collision of the two ratios of axial complements. -/
theorem reciprocal_axes {a b : F} (h : a*b=1) (e : a=b) :
    (a=1 ∧ b=1) ∨ (a = -1 ∧ b = -1) := by
  subst b
  have hp : (a-1)*(a+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hp with z | z
  · exact Or.inl ⟨sub_eq_zero.mp z,sub_eq_zero.mp z⟩
  · have hz : a = -1 := by linear_combination z
    exact Or.inr ⟨hz,hz⟩

/-- Matching the two plus poles identifies the unordered pairs of
axial products. -/
theorem plus_axes {a b c d : F} (h : a*d=b*c) (hs : a+d=b+c) :
    (a=b ∧ d=c) ∨ (a=c ∧ d=b) := by
  have hp : (a-b)*(a-c)=0 := by linear_combination -h+a*hs
  rcases mul_eq_zero.mp hp with z | z
  · have hz := sub_eq_zero.mp z
    exact Or.inl ⟨hz,by linear_combination hs-z⟩
  · have hz := sub_eq_zero.mp z
    exact Or.inr ⟨hz,by linear_combination hs-z⟩

end Field

private def noUnitPair {p : ℕ} (q : ZMod p) : Prop :=
  ∀ u v : Fin p, ¬cubedPairCondition q (u.val : ZMod p) (v.val : ZMod p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The remaining residue tests use the cubed factorization itself. -/
theorem cubed_fibre_exceptions :
    noUnitPair (-4 : ZMod 11) ∧ noUnitPair (5 : ZMod 11) ∧
    noUnitPair (-1 : ZMod 13) ∧
    noUnitPair (-4 : ZMod 17) ∧ noUnitPair (5 : ZMod 17) ∧
    noUnitPair (-4 : ZMod 23) ∧ noUnitPair (5 : ZMod 23) ∧
    noUnitPair (-1 : ZMod 29) ∧ noUnitPair (2 : ZMod 29) ∧
    noUnitPair (-1 : ZMod 43) := by
  unfold noUnitPair cubedPairCondition
  repeat' constructor
  all_goals decide +kernel

/-- At a unit-product prime the four axial complement valuations and
the four interior complement valuations are all zero modulo three. -/
theorem neutral_axes {a b c d : ℤ} (h : a+b+c+d=0)
    (ha : a≤0 → a%3=0) (hb : b≤0 → b%3=0) (hc : c≤0 → c%3=0)
    (hd : d≤0 → d%3=0)
    (hac : a+c≤0 → (a+c)%3=0) (had : a+d≤0 → (a+d)%3=0)
    (hbc : b+c≤0 → (b+c)%3=0) (hbd : b+d≤0 → (b+d)%3=0) :
    a%3=0 ∧ b%3=0 ∧ c%3=0 ∧ d%3=0 ∧
      (a+c)%3=0 ∧ (a+d)%3=0 ∧ (b+c)%3=0 ∧ (b+d)%3=0 := by
  have ac : (a+c)%3=0 := by
    by_cases z : a+c≤0
    · exact hac z
    · have e := hbd (by omega)
      omega
  have ad : (a+d)%3=0 := by
    by_cases z : a+d≤0
    · exact had z
    · have e := hbc (by omega)
      omega
  have low : a≤0 ∨ b≤0 ∨ c≤0 ∨ d≤0 := by omega
  rcases low with z | z | z | z
  · have e := ha z
    omega
  · have e := hb z
    omega
  · have e := hc z
    omega
  · have e := hd z
    omega

theorem negative_complement_order {p : ℕ} [Fact p.Prime] {x t : ℚ}
    (hn : x≠0) (he : x=1-t^3) (hv : padicValRat p x≤0) :
    padicValRat p x%3=0 := by
  rcases eq_or_lt_of_le hv with hz | hz
  · simp [hz]
  have hn' : 1-x≠0 := by
    intro hc
    have e : x=1 := by linarith
    simp [e] at hz
  have high : padicValRat p x < padicValRat p 1 := by simpa using hz
  have high' : padicValRat p (-x) < padicValRat p 1 := by simpa using high
  have val := padicValRat.add_eq_min (p:=p) (by simpa only [sub_eq_add_neg] using hn')
    one_ne_zero (neg_ne_zero.mpr hn) high'.ne'
  have et : 1-x=t^3 := by linear_combination -he
  rw [←sub_eq_add_neg,et,padicValRat.pow,padicValRat.neg,min_eq_right high.le] at val
  omega

theorem unit_product_neutral {p : ℕ} [Fact p.Prime] {a b c d : ℚ}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hv : padicValRat p (a*b*c*d)=0)
    (cube : ∀ x ∈ ({a,b,c,d,a*c,a*d,b*c,b*d} : Finset ℚ), ∃ t, x=1-t^3) :
    ∀ x ∈ ({a,b,c,d,a*c,a*d,b*c,b*d} : Finset ℚ), padicValRat p x%3=0 := by
  have localOrder {x : ℚ} (hm : x∈({a,b,c,d,a*c,a*d,b*c,b*d} : Finset ℚ)) (hn : x≠0) :
      padicValRat p x≤0 → padicValRat p x%3=0 := by
    obtain ⟨t,ht⟩ := cube x hm
    exact negative_complement_order hn ht
  rw [padicValRat.mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd,
    padicValRat.mul (mul_ne_zero ha hb) hc,padicValRat.mul ha hb] at hv
  have ac := localOrder (x:=a*c) (by simp) (mul_ne_zero ha hc)
  have ad := localOrder (x:=a*d) (by simp) (mul_ne_zero ha hd)
  have bc := localOrder (x:=b*c) (by simp) (mul_ne_zero hb hc)
  have bd := localOrder (x:=b*d) (by simp) (mul_ne_zero hb hd)
  rw [padicValRat.mul ha hc] at ac
  rw [padicValRat.mul ha hd] at ad
  rw [padicValRat.mul hb hc] at bc
  rw [padicValRat.mul hb hd] at bd
  have ⟨A,B,C,D,AC,AD,BC,BD⟩ :=
    neutral_axes hv (localOrder (by simp) ha) (localOrder (by simp) hb)
      (localOrder (by simp) hc) (localOrder (by simp) hd) ac ad bc bd
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A
  · exact B
  · exact C
  · exact D
  · simpa only [padicValRat.mul ha hc] using AC
  · simpa only [padicValRat.mul ha hd] using AD
  · simpa only [padicValRat.mul hb hc] using BC
  · simpa only [padicValRat.mul hb hd] using BD

theorem mark_abscissa_order {p : ℕ} [Fact p.Prime] {d x : ℚ}
    (hd : d≠0) (hx : x≠0) (h : x+1≠0) (unit : padicValRat p d=0) :
    padicValRat p (d*x/(x+1)^2) = padicValRat p x - 2*padicValRat p (x+1) := by
  rw [padicValRat.div (mul_ne_zero hd hx) (pow_ne_zero 2 h),padicValRat.mul hd hx,
    padicValRat.pow,unit,zero_add]
  norm_num

/-- Removing the axial contribution to the two quotient ratios
leaves one cell in each complementary pair with the claimed order. -/
theorem large_ratios_force_cells {e s a b c d i j : ℤ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hi : (-s) ≤ i ∧ i ≤ s) (hj : (-s) ≤ j ∧ j ≤ s)
    (h₁ : e ≤ |a-d+i|) (h₂ : e ≤ |b-c+j|) :
    (e-s≤a ∨ e-s≤d) ∧ (e-s≤b ∨ e-s≤c) := by
  have pair {u v t : ℤ} (hu : 0≤u) (hv : 0≤v)
      (ht : (-s) ≤ t ∧ t ≤ s) (h : e ≤ |u-v+t|) : e-s≤u ∨ e-s≤v := by
    by_cases nonneg : 0≤u-v+t
    · rw [abs_of_nonneg nonneg] at h
      exact Or.inl (by omega)
    · rw [abs_of_neg (lt_of_not_ge nonneg)] at h
      exact Or.inr (by omega)
  exact ⟨pair ha hd hi h₁,pair hb hc hj h₂⟩

private theorem cube_sub_multiple {m x y : ℤ} (hx : m∣x) (hy : m∣y) :
    m^3∣x^3-y^3 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u^3-v^3,by ring⟩

theorem two_pairs_gap_credit {m a b c d : ℤ} (h : a^3+d^3=b^3+c^3)
    (hd : m∣a ∨ m∣d) (hc : m∣b ∨ m∣c) :
    m^3∣(c^3-a^3)*(b^3-a^3) := by
  have row : c^3-a^3=d^3-b^3 := by linear_combination -h
  have col : b^3-a^3=d^3-c^3 := by linear_combination -h
  rcases hd with a0 | d0 <;> rcases hc with b0 | c0
  · exact dvd_mul_of_dvd_right (cube_sub_multiple b0 a0) _
  · exact dvd_mul_of_dvd_left (cube_sub_multiple c0 a0) _
  · rw [row]
    exact dvd_mul_of_dvd_left (cube_sub_multiple d0 b0) _
  · rw [col]
    exact dvd_mul_of_dvd_right (cube_sub_multiple d0 c0) _

#print axioms three_order_elimination
#print axioms three_division
#print axioms three_pullback
#print axioms common_affine_three
#print axioms four_fibre_three_separation
#print axioms cubed_pair_condition
#print axioms cubed_fibre_exceptions
#print axioms reciprocal_axes
#print axioms plus_axes
#print axioms neutral_axes
#print axioms negative_complement_order
#print axioms unit_product_neutral
#print axioms mark_abscissa_order
#print axioms large_ratios_force_cells
#print axioms two_pairs_gap_credit

end OMA.SemiMagicCubes.WholeSquareFourBranchMarks
