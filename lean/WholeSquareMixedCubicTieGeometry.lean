import WholeSquareMixedCubicStars
import WholeSquareScoreDoubleBranch

/-! Reconstruction and the moving fibre of the four-arm exact tie. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicTieGeometry

open WholeSquareMixedCubicStars (coordinate ratio_parameters middle_cube)

def slope (R S : ℚ) : ℚ := R * (1-S) / (1-R)

def product (R S : ℚ) : ℚ := (1-R)^2 / (R*(R-S))

def middle (R S : ℚ) : ℚ := (1-2*R+R*S) / (S-R)

/-- The two given directed cube ratios determine the shape of the normalized
interior. The proof takes the aligned ratios as data. -/
theorem recover {T L R S : ℚ} (hD : 1-L ≠ 0) (hR : R ≠ 0) (hR1 : R ≠ 1)
    (hr : 1-T*L = (1-L)*R) (hs : 1-T^2*L = (1-T*L)*S) :
    S ≠ R ∧ T = slope R S ∧ L = product R S ∧ 1-T*L = middle R S := by
  have geo : (1-(1-L))*(1-(1-T^2*L)) = (1-(1-T*L))^2 := by ring
  obtain ⟨hne,he⟩ := middle_cube hD hR1 hr hs geo
  obtain ⟨ht,hl⟩ := ratio_parameters hD hr hs
  have nR1 : 1-R ≠ 0 := sub_ne_zero.mpr (Ne.symm hR1)
  have ht' : T = slope R S := (eq_div_iff nR1).mpr ht.symm
  have hh : T-R = R*(R-S)/(1-R) := by
    rw [ht']
    unfold slope
    field_simp [nR1]
    ring
  refine ⟨hne,ht',?_,he⟩
  apply (eq_div_iff (mul_ne_zero hR (sub_ne_zero.mpr hne.symm))).mpr
  rw [hh] at hl
  have h := (eq_div_iff nR1).mp (show 1-R = L*(R*(R-S))/(1-R) by
    simpa only [mul_div_assoc] using hl)
  linear_combination -h

/-- The inverse gives both ratios and the middle value. On the marked cubic
surface the other interior roots are the middle root divided by r and
multiplied by s. -/
theorem interior_lift {r s b : ℚ} (hr : r ≠ 0) (hr1 : r^3 ≠ 1)
    (hrs : s^3 ≠ r^3) (hb : b^3 = middle (r^3) (s^3)) :
    let T := slope (r^3) (s^3)
    let L := product (r^3) (s^3)
    (b/r)^3 = 1-L ∧ b^3 = 1-T*L ∧ (b*s)^3 = 1-T^2*L := by
  dsimp only
  rw [div_pow,mul_pow,hb]
  unfold middle slope product
  have r0 : r^3 ≠ 0 := pow_ne_zero _ hr
  have n1 : 1-r^3 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have ns : s^3-r^3 ≠ 0 := sub_ne_zero.mpr hrs
  constructor
  · field_simp [r0,ns,neg_ne_zero.mpr ns]
    ring
  constructor <;> field_simp [r0,n1,ns,neg_ne_zero.mpr ns] <;> ring

/-- When the middle value is a cube, the difference of the two ratio cubes
has the class of the third relative axis difference times the first defect. -/
theorem ratio_difference {R S b : ℚ} (hR : R ≠ 1) (hRS : S ≠ R)
    (hb : b^3 = middle R S) :
    (1-slope R S)*(1-R) = b^3*(S-R) := by
  rw [hb]
  unfold middle slope
  field_simp [sub_ne_zero.mpr hR.symm,sub_ne_zero.mpr hRS]
  ring

def axisGap (X : ℚ) : ℚ := X/(1-X)

theorem gap_coordinates {X Y : ℚ} (hx : 1-X ≠ 0) (hy : 1-Y ≠ 0) :
    1+axisGap X = 1/(1-X) ∧ coordinate (axisGap X) = X ∧
      axisGap Y-axisGap X = (Y-X)/((1-X)*(1-Y)) := by
  have h : 1+axisGap X = 1/(1-X) := by unfold axisGap; field_simp [hx]; ring
  refine ⟨h,?_,?_⟩
  · unfold coordinate
    rw [h]
    unfold axisGap
    field_simp [hx]
  · unfold axisGap
    field_simp [hx,hy]
    ring

theorem axis_gap_ratio {T X : ℚ} (hx : X ≠ 0) (hX : 1-X ≠ 0)
    (hTX : 1-T*X ≠ 0) :
    axisGap (T*X) / axisGap X = T*(1-X)/(1-T*X) := by
  unfold axisGap
  field_simp [hx,hX,hTX]

theorem axis_gap_ratio_injective {T X Y : ℚ} (hT : T ≠ 0) (hT1 : T ≠ 1)
    (hx : 1-T*X ≠ 0) (hy : 1-T*Y ≠ 0)
    (h : T*(1-X)/(1-T*X) = T*(1-Y)/(1-T*Y)) : X = Y := by
  have h' := (div_eq_div_iff hx hy).mp h
  have z : T*(T-1)*(X-Y) = 0 := by linear_combination h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (mul_ne_zero hT (sub_ne_zero.mpr hT1)))

/-- The axial roots are reciprocals of the fibre coordinates. Dividing the
normalized interior root by their product reconstructs the additive entry. -/
theorem reconstruct_entry {X Z a b d : ℚ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a^3 = 1-X) (hb : b^3 = 1-Z) :
    (d/(a*b))^3 = (1/a)^3+(1/b)^3-1 ↔ d^3 = 1-X*Z := by
  simp only [div_pow,one_pow,mul_pow]
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))]
  have e : (1/a^3+1/b^3-1)*(a^3*b^3) = 1-X*Z := by
    rw [show X = 1-a^3 by linarith only [ha],show Z = 1-b^3 by linarith only [hb]]
    field_simp [ha0,hb0]
    ring
  rw [e]

/-- Four private zeros and the zero and infinity shared by each pair are the
six distinct branch places of the axial fibre. This checks the finite places;
infinity is separate. -/
theorem fibre_finite_places {T L : ℚ} (hT : T ≠ 0) (hT1 : T ≠ 1)
    (hL : L ≠ 0) (hD : 1-L ≠ 0) (hE : 1-T*L ≠ 0) (hF : 1-T^2*L ≠ 0) :
    [0,1,1/T,L,T*L].Nodup := by
  have hTL : T*L ≠ 0 := mul_ne_zero hT hL
  have hLT : 1/T ≠ L := by
    intro h
    have e := (div_eq_iff hT).mp h
    apply hE
    linear_combination e
  have hFT : 1/T ≠ T*L := by
    intro h
    have e := (div_eq_iff hT).mp h
    apply hF
    linear_combination e
  have hLL : L ≠ T*L := by
    intro h
    apply hT1
    exact (mul_left_inj' hL).mp (by simpa only [one_mul] using h.symm)
  have hLT' : T⁻¹ ≠ L := by simpa only [one_div] using hLT
  have hFT' : T⁻¹ ≠ T*L := by simpa only [one_div] using hFT
  simp [hT.symm,hT1,hL.symm,hTL.symm,sub_ne_zero.mp hD,sub_ne_zero.mp hE,hLT',hFT',hLL]

/-- At fixed R,S the four axial cubics are exactly these four conditions
over the X-line. The sign of K is unrestricted. -/
theorem axial_fibre {X Z T L K a b c d : ℚ} (hx : X ≠ 0) :
    (X*Z = L ∧ Z = K*X ∧ a^3 = 1-X ∧ b^3 = 1-T*X ∧
      c^3 = 1-Z ∧ d^3 = 1-T*Z) ↔
    (Z = L/X ∧ K = L/X^2 ∧ a^3 = 1-X ∧ b^3 = 1-T*X ∧
      c^3 = 1-L/X ∧ d^3 = 1-T*(L/X)) := by
  have xz : X*Z = L ↔ Z = L/X := by rw [eq_div_iff hx,mul_comm Z]
  rw [xz]
  constructor
  · rintro ⟨rfl,hK,ha,hb,hc,hd⟩
    refine ⟨rfl,(eq_div_iff (pow_ne_zero _ hx)).mpr ?_,ha,hb,hc,hd⟩
    have h := (div_eq_iff hx).mp hK
    linear_combination -h
  · rintro ⟨rfl,rfl,ha,hb,hc,hd⟩
    refine ⟨rfl,?_,ha,hb,hc,hd⟩
    field_simp [hx]

/-- Cube form of the six opposite-parity ratios, taking the even score first.
The two equal scores provide the same three ratios. -/
theorem opposite_ratios {D E F R S : ℚ} (hD : D ≠ 0) (hE : E ≠ 0)
    (hF : F ≠ 0) (hr : E = D*R) (hs : F = E*S) :
    (D*F)/D = E*S ∧ (D*F)/F = D ∧ (D*F)/E^2 = S/R ∧
      E/D = R ∧ E/F = 1/S ∧ E/E^2 = 1/E := by
  have hR : R ≠ 0 := (mul_ne_zero_iff.mp (hr ▸ hE)).2
  have hS : S ≠ 0 := (mul_ne_zero_iff.mp (hs ▸ hF)).2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (div_eq_iff hD).mpr
    rw [hs]; ring
  · exact (div_eq_iff hF).mpr rfl
  · rw [div_eq_div_iff (pow_ne_zero _ hE) hR,hs]
    linear_combination -E*S*hr
  · exact (div_eq_iff hD).mpr (hr.trans (mul_comm D R))
  · rw [div_eq_div_iff hF hS,hs,one_mul]
  · field_simp [hE]

/-- The two branch graphs have one double intersection in the ratio square. -/
theorem branch_diagonal (R : ℚ) :
    1-2*R+R*R = (1-R)^2 := by ring

/-- The two branch equations at R=S=1, and their transforms under y=x*w. -/
theorem branch_contact (x y w : ℚ) :
    (1-x^3)-(1-y^3) = y^3-x^3 ∧
    1-2*(1-x^3)+(1-x^3)*(1-y^3) = x^3-y^3+x^3*y^3 ∧
    x^3-(x*w)^3+x^3*(x*w)^3 = x^3*(1-w^3+x^3*w^3) := by
  exact ⟨by ring,by ring,by ring⟩

/-- On the zero graph, these equations separate the three components after
adjoining the cube roots of the fixed coefficients. -/
theorem zero_graph {r s u v d e : ℚ} (hu : r^3+d*u^3 = 1)
    (hv : s^3+e*v^3 = 1) (hz : 1-2*r^3+r^3*s^3 = 0) :
    (r*s)^3 = 2*r^3-1 ∧ e*r^3*v^3 = d*u^3 := by
  constructor
  · rw [mul_pow]; linear_combination hz
  · linear_combination r^3*hv-hu-hz

private theorem cube_ne_two (a : ℚ) : a^3 ≠ 2 := by
  intro ha
  have h : a^3+(0:ℚ)^3 = 2*(1:ℚ)^3 := by norm_num [ha]
  rcases CubeProgressions.rational_cube_progression.mp h with ⟨_,h0⟩ | ⟨h0,_⟩ <;> norm_num at h0

theorem fixed_R_places {r : ℚ} (hr : r^3 ≠ 0) (hr1 : r^3 ≠ 1) :
    2-1/r^3 ≠ 0 ∧ 2-1/r^3 ≠ 1 ∧ 2-1/r^3 ≠ r^3 := by
  constructor
  · intro h
    have e : (1/r)^3 = 2 := by rw [div_pow,one_pow]; linarith
    exact cube_ne_two (1/r) e
  constructor
  · intro h
    have e := (div_eq_iff hr).mp (show 1/r^3 = 1 by linarith)
    apply hr1
    linarith
  · intro h
    have e := (div_eq_iff hr).mp (show 1/r^3 = 2-r^3 by linarith)
    have z : (1-r^3)^2 = 0 := by linear_combination e
    exact (sub_ne_zero.mpr hr1.symm) ((mul_eq_zero.mp (by simpa only [pow_two] using z)).elim id id)

theorem fixed_S_places {s : ℚ} (hs1 : s^3 ≠ 1) :
    2-s^3 ≠ 0 ∧ 1/(2-s^3) ≠ 0 ∧ 1/(2-s^3) ≠ 1 ∧ 1/(2-s^3) ≠ s^3 := by
  have h : 2-s^3 ≠ 0 := sub_ne_zero.mpr (cube_ne_two s).symm
  refine ⟨h,one_div_ne_zero h,?_,?_⟩
  · intro e
    have e' := (div_eq_iff h).mp e
    apply hs1
    linarith
  · intro e
    have e' := (div_eq_iff h).mp e
    have z : (1-s^3)^2 = 0 := by linear_combination e'
    exact (sub_ne_zero.mpr hs1.symm) ((mul_eq_zero.mp (by simpa only [pow_two] using z)).elim id id)

def normForm (a b : ℝ) : ℝ := a^2-a*b+b^2

/-- The sum of the three degrees against the CM graphs is three times the
sum of the two projection degrees, after multiplication by the area ratio. -/
theorem three_norms (a b c d : ℝ) :
    normForm (c-a) (d-b) + normForm (c+b) (d-a+b) +
      normForm (c+a-b) (d+a) = 3*(normForm a b+normForm c d) := by
  unfold normForm
  ring

theorem no_norm_two (a b : ℤ) : a^2-a*b+b^2 ≠ 2 := by
  intro h
  have hh := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at hh
  have n : ∀ a b : ZMod 3, a^2-a*b+b^2 ≠ 2 := by decide
  exact n _ _ hh

/-- Intersection cap after quotienting both Fermat cubics by their
order-three translation groups. A zero graph degree denotes parallelism. -/
theorem mixed_degree_cap {d₁ d₂ n₀ n₁ n₂ : ℕ} (p₁ : 0 < d₁) (p₂ : 0 < d₂)
    (h₀ : n₀ ≤ 3) (h₁ : n₁ ≤ 3) (h₂ : n₂ ≤ 3)
    (sum : n₀+n₁+n₂ = 3*(d₁+d₂)) :
    (d₁ = 1 ∧ d₂ ≤ 2) ∨ (d₂ = 1 ∧ d₁ ≤ 2) := by omega

theorem canonical_intersection :
    (4/3 : ℚ)^2*(2*9*9) - 27 - 9*3^2 - 81*(1/3)^2 = 171 := by norm_num

#print axioms WholeSquareMixedCubicStars.ratio_parameters
#print axioms WholeSquareMixedCubicStars.middle_cube
#print axioms WholeSquareScoreDoubleBranch.finite_marked_diagonal
#print axioms WholeSquareScoreDoubleBranch.fourth_diagonal
#print axioms recover
#print axioms interior_lift
#print axioms ratio_difference
#print axioms gap_coordinates
#print axioms reconstruct_entry
#print axioms axis_gap_ratio
#print axioms axis_gap_ratio_injective
#print axioms fibre_finite_places
#print axioms axial_fibre
#print axioms opposite_ratios
#print axioms branch_diagonal
#print axioms branch_contact
#print axioms zero_graph
#print axioms fixed_R_places
#print axioms fixed_S_places
#print axioms three_norms
#print axioms no_norm_two
#print axioms mixed_degree_cap
#print axioms canonical_intersection

end OMA.SemiMagicCubes.WholeSquareMixedCubicTieGeometry
