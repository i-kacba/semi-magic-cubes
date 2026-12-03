import WholeSquareMixedCubicStarsMarks
import WholeSquareCyclicGrowth
import CubeProgressions

/-! Exact cancellation on the four arms of two disjoint two-edge stars. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicStars

open ResearchClaims WholeSquareMixedCubicMarks
open WholeSquareCyclicGrowth (a b c x y z comparisons)
open WholeSquareCanonicalPrimitive (transProd)

abbrev Perm := Equiv.Perm I

def directed (g : Grid ℚ) (i k j l : I) : ℚ := g i j * g k l / (g i l * g k j)

def cancelled (g : Grid ℤ) (ρ κ : Perm) : Prop :=
  let q : Grid ℚ := fun i j => g (ρ i) (κ j)
  directed q 1 2 0 1 = directed q 0 1 1 2 ∧
  directed q 1 2 0 2 = directed q 0 2 1 2

/-- After aligning the paired ends, both directed matching equations
are the same equality of complete, disjoint transversal products. -/
theorem directed_match {q : Grid ℚ} (nz : ∀ i j, q i j ≠ 0) :
    (directed q 1 2 0 1 = directed q 0 1 1 2 ∧
     directed q 1 2 0 2 = directed q 0 2 1 2) ↔
       q 0 2 * q 1 0 * q 2 1 = q 0 1 * q 1 2 * q 2 0 := by
  have h₁ : directed q 1 2 0 1 = directed q 0 1 1 2 ↔
      q 0 2 * q 1 0 * q 2 1 = q 0 1 * q 1 2 * q 2 0 := by
    unfold directed
    rw [div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))]
    constructor
    · intro h
      apply mul_right_cancel₀ (nz 1 1)
      linear_combination h
    · intro h
      linear_combination q 1 1 * h
  have h₂ : directed q 1 2 0 2 = directed q 0 2 1 2 ↔
      q 0 2 * q 1 0 * q 2 1 = q 0 1 * q 1 2 * q 2 0 := by
    unfold directed
    rw [div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))]
    constructor
    · intro h
      apply mul_right_cancel₀ (nz 2 2)
      linear_combination h
    · intro h
      linear_combination q 2 2 * h
  exact ⟨fun h => h₁.mp h.1,fun h => ⟨h₁.mpr h,h₂.mpr h⟩⟩

private def cycle₁ : Perm := Equiv.addRight 1
private def cycle₂ : Perm := Equiv.addRight 2
private def swap₁ : Perm := Equiv.swap 0 1
private def swap₂ : Perm := Equiv.swap 1 2
def reversal : Perm := Equiv.swap 0 2

private def layer (σ : Perm) : ℕ :=
  if σ = 1 then 0 else if σ = swap₁ ∨ σ = swap₂ then 1 else if σ = reversal then 3 else 2

private theorem permutations : ∀ σ : Perm,
    σ = 1 ∨ σ = swap₁ ∨ σ = swap₂ ∨ σ = cycle₁ ∨ σ = cycle₂ ∨ σ = reversal := by decide

private theorem prod_identity (g : Grid ℤ) : transProd g 1 = a g := rfl
private theorem prod_swap₁ (g : Grid ℤ) : transProd g swap₁ = x g := rfl
private theorem prod_swap₂ (g : Grid ℤ) : transProd g swap₂ = y g := rfl
private theorem prod_cycle₁ (g : Grid ℤ) : transProd g cycle₁ = c g := by
  change g 0 1 * g 1 2 * g 2 0 = g 2 0 * g 0 1 * g 1 2
  ring
private theorem prod_cycle₂ (g : Grid ℤ) : transProd g cycle₂ = b g := rfl
private theorem prod_reversal (g : Grid ℤ) : transProd g reversal = z g := rfl

private theorem layer_eq {g : Grid ℤ} (hg : SortedRootGrid g) {s t : Perm}
    (h : transProd g s = transProd g t) : layer s = layer t := by
  obtain ⟨_,ax,ay,xb,yb,xc,yc,bz,cz⟩ := comparisons hg
  rcases permutations s with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases permutations t with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | decide
    | exfalso
      simp only [prod_identity,prod_swap₁,prod_swap₂,prod_cycle₁,prod_cycle₂,prod_reversal] at h
      omega

private def pair (p q s t : Perm) := (p = s ∧ q = t) ∨ (p = t ∧ q = s)

private theorem pair_layer : ∀ ρ κ : Perm,
    let p := κ * cycle₂ * ρ.symm
    let q := κ * cycle₁ * ρ.symm
    layer p = layer q ↔
      (κ = ρ ∧ pair p q cycle₂ cycle₁) ∨
      (κ = reversal * ρ ∧ pair p q swap₁ swap₂) := by
  unfold pair
  decide +kernel

private theorem pair_identity : ∀ ρ κ : Perm, κ = ρ →
    pair (κ * cycle₂ * ρ.symm) (κ * cycle₁ * ρ.symm) cycle₂ cycle₁ := by
  unfold pair
  decide +kernel

private theorem pair_reversal : ∀ ρ κ : Perm, κ = reversal * ρ →
    pair (κ * cycle₂ * ρ.symm) (κ * cycle₁ * ρ.symm) swap₁ swap₂ := by
  unfold pair
  decide +kernel

open scoped BigOperators in
private theorem prod_reorder (g : Grid ℤ) (ρ κ τ : Perm) :
    transProd (fun i j => g (ρ i) (κ j)) τ = transProd g (κ * τ * ρ.symm) := by
  have eq := Fintype.prod_equiv ρ (fun i => g (ρ i) (κ (τ i)))
    (fun i => g i ((κ * τ * ρ.symm) i)) (by intro i; simp [Equiv.Perm.mul_apply])
  simpa only [Fin.prod_univ_three,transProd] using eq

private theorem cancelled_products {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    cancelled g ρ κ ↔ transProd g (κ * cycle₂ * ρ.symm) = transProd g (κ * cycle₁ * ρ.symm) := by
  let q : Grid ℚ := fun i j => g (ρ i) (κ j)
  have nz (i j : I) : q i j ≠ 0 := by
    dsimp [q]
    exact_mod_cast (hg.2.1 (ρ i) (κ j)).ne'
  unfold cancelled
  rw [directed_match nz,←prod_reorder,←prod_reorder]
  have h₂ : transProd (fun i j => g (ρ i) (κ j)) cycle₂ =
      g (ρ 0) (κ 2) * g (ρ 1) (κ 0) * g (ρ 2) (κ 1) := rfl
  have h₁ : transProd (fun i j => g (ρ i) (κ j)) cycle₁ =
      g (ρ 0) (κ 1) * g (ρ 1) (κ 2) * g (ρ 2) (κ 0) := rfl
  rw [h₂,h₁]
  dsimp [q]
  norm_cast

/-- The matching identifies the rows with the columns by the identity when the
two cycles agree, and by reversal when the two adjacent swaps agree. -/
theorem cancellation_iff {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm) :
    cancelled g ρ κ ↔ (κ = ρ ∧ b g = c g) ∨ (κ = reversal * ρ ∧ x g = y g) := by
  let p := κ * cycle₂ * ρ.symm
  let q := κ * cycle₁ * ρ.symm
  have layerData : layer p = layer q ↔
      (κ = ρ ∧ pair p q cycle₂ cycle₁) ∨
      (κ = reversal * ρ ∧ pair p q swap₁ swap₂) := pair_layer ρ κ
  rw [cancelled_products hg]
  change transProd g p = transProd g q ↔ _
  constructor
  · intro h
    rcases layerData.mp (layer_eq hg h) with ⟨e,⟨hp,hq⟩|⟨hp,hq⟩⟩ | ⟨e,⟨hp,hq⟩|⟨hp,hq⟩⟩
    · exact Or.inl ⟨e,by simpa only [hp,hq,prod_cycle₁,prod_cycle₂] using h⟩
    · exact Or.inl ⟨e,by simpa only [hp,hq,prod_cycle₁,prod_cycle₂] using h.symm⟩
    · exact Or.inr ⟨e,by simpa only [hp,hq,prod_swap₁,prod_swap₂] using h⟩
    · exact Or.inr ⟨e,by simpa only [hp,hq,prod_swap₁,prod_swap₂] using h.symm⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · have hpq : pair p q cycle₂ cycle₁ := pair_identity ρ κ e
      rcases hpq with ⟨hp,hq⟩|⟨hp,hq⟩
      · simpa only [hp,hq,prod_cycle₁,prod_cycle₂] using h
      · simpa only [hp,hq,prod_cycle₁,prod_cycle₂] using h.symm
    · have hpq : pair p q swap₁ swap₂ := pair_reversal ρ κ e
      rcases hpq with ⟨hp,hq⟩|⟨hp,hq⟩
      · simpa only [hp,hq,prod_swap₁,prod_swap₂] using h
      · simpa only [hp,hq,prod_swap₁,prod_swap₂] using h.symm

def coordinate (x : ℚ) : ℚ := x/(1+x)

theorem axes_equation {x y z w : ℚ} (hx : 1+x ≠ 0) (hy : 1+y ≠ 0)
    (hz : 1+z ≠ 0) (hw : 1+w ≠ 0) :
    (1+x)*(1+y+z)*(1+w) = (1+y)*(1+z)*(1+x+w) ↔
      coordinate x * coordinate w = coordinate y * coordinate z := by
  unfold coordinate
  rw [div_mul_div_comm,div_mul_div_comm,div_eq_div_iff (mul_ne_zero hx hw) (mul_ne_zero hy hz)]
  constructor <;> intro h <;> linear_combination h

theorem normalized_entry {x z : ℚ} (hx : 1+x ≠ 0) (hz : 1+z ≠ 0) :
    (1+x+z)/((1+x)*(1+z)) = 1-coordinate x*coordinate z := by
  unfold coordinate
  field_simp [hx,hz]
  ring

theorem proportional_axes {X Y Z W : ℚ} (hx : X ≠ 0) (hz : Z ≠ 0) (h : X*W = Y*Z) :
    ∃ s : ℚ, s ≠ 0 ∧ Z = s*X ∧ W = s*Y := by
  refine ⟨Z/X,div_ne_zero hz hx,?_,?_⟩
  · field_simp [hx]
  · field_simp [hx]
    linear_combination h

/-- In a full cube grid the paired arms identify the two off-diagonal entries
after division by pivot-axis roots. The axis coordinates are proportional. -/
theorem full_grid_axis_model {g : Grid ℤ} (hg : SortedRootGrid g) (ρ κ : Perm)
    (h : cancelled g ρ κ) :
    let q : Grid ℚ := fun i j => g (ρ i) (κ j)
    let V (i : I) := 1-(q 0 0/q i 0)^3
    let H (j : I) := 1-(q 0 0/q 0 j)^3
    V 1*H 2 = V 2*H 1 ∧
      ∀ i j : I, (q i j*q 0 0/(q i 0*q 0 j))^3 = 1-V i*H j := by
  let q : Grid ℚ := fun i j => g (ρ i) (κ j)
  let V (i : I) := 1-(q 0 0/q i 0)^3
  let H (j : I) := 1-(q 0 0/q 0 j)^3
  change V 1*H 2 = V 2*H 1 ∧
      ∀ i j : I, (q i j*q 0 0/(q i 0*q 0 j))^3 = 1-V i*H j
  have nz (i j : I) : q i j ≠ 0 := by
    dsimp [q]
    exact_mod_cast (hg.2.1 (ρ i) (κ j)).ne'
  have add (i j : I) : q i j^3+q 0 0^3 = q i 0^3+q 0 j^3 := by
    dsimp [q]
    exact_mod_cast (AxialSearch.rectangle hg (ρ i) (ρ 0) (κ j) (κ 0)).trans (add_comm _ _)
  have norm (i j : I) : (q i j*q 0 0/(q i 0*q 0 j))^3 = 1-V i*H j := by
    simp only [V,H,div_pow,mul_pow]
    rw [show q i j^3 = q i 0^3+q 0 j^3-q 0 0^3 by linarith only [add i j]]
    field_simp [nz]
    ring
  have same := (directed_match nz).mp h
  have sym : q 1 2*q 0 0/(q 1 0*q 0 2) = q 2 1*q 0 0/(q 2 0*q 0 1) := by
    rw [div_eq_div_iff (mul_ne_zero (nz _ _) (nz _ _)) (mul_ne_zero (nz _ _) (nz _ _))]
    linear_combination -(q 0 0)*same
  have cube := congrArg (fun x : ℚ => x^3) sym
  change (q 1 2*q 0 0/(q 1 0*q 0 2))^3 = (q 2 1*q 0 0/(q 2 0*q 0 1))^3 at cube
  rw [norm 1 2,norm 2 1] at cube
  exact ⟨by linarith only [cube],norm⟩

/-- Two different roots at distance one in normalized cube coordinates
cannot have opposite signed coordinates. -/
theorem no_opposite_cube_coordinates {u v t : ℚ} (nt : t ≠ 0)
    (hu : u^3 = 1-t) (hv : v^3 = 1+t) : False := by
  have prog : u^3+v^3 = 2*(1:ℚ)^3 := by linarith only [hu,hv]
  rcases CubeProgressions.rational_cube_progression.mp prog with ⟨e,_⟩|⟨e,_⟩
  · exact nt (by rw [e] at hu; linarith only [hu])
  · exact one_ne_zero e

/-- The middle normalized cube is determined by the two directed mark ratios
when the three corner deficits are in geometric progression. -/
theorem middle_cube {D E F R S : ℚ} (hd : D ≠ 0) (hR : R ≠ 1)
    (hr : E = D*R) (hs : F = E*S) (h : (1-D)*(1-F) = (1-E)^2) :
    S ≠ R ∧ E = (1-2*R+R*S)/(S-R) := by
  have e : D*(E*(S-R)-(1-2*R+R*S)) = 0 := by
    rw [hs,hr] at h
    rw [hr]
    linear_combination h
  have ee := (mul_eq_zero.mp e).resolve_left hd
  have sn : S ≠ R := by
    intro eq
    rw [eq] at ee
    have sq : (R-1)^2=0 := by linear_combination -ee
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hR)) sq
  refine ⟨sn, (eq_div_iff (sub_ne_zero.mpr sn)).mpr ?_⟩
  linarith only [ee]

theorem ratio_parameters {L T R S : ℚ} (hD : 1-L ≠ 0)
    (hr : 1-T*L = (1-L)*R) (hs : 1-T^2*L = (1-T*L)*S) :
    R*(1-S) = T*(1-R) ∧ 1-R = L*(T-R) := by
  have h : (1-L)*(R*(1-S)-T*(1-R)) = 0 := by
    rw [hr] at hs
    linear_combination hs - (T+1)*hr
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD),
    by linear_combination hr⟩

theorem nonreciprocal {L T R S : ℚ} (hL : L ≠ 0) (hT : T^2 ≠ 1)
    (hr : 1-T*L = (1-L)*R) (hs : 1-T^2*L = (1-T*L)*S) :
    R*S ≠ 1 := by
  intro eq
  rw [hr,mul_assoc,eq,mul_one] at hs
  have zero : (T^2-1)*L = 0 := by linear_combination -hs
  exact hT (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right hL))

theorem genus_two_point {L T u v w : ℚ}
    (hu : u^3 = 1-L) (hv : v^3 = 1-T*L) (hw : w^3 = 1-T^2*L) :
    (u*v*w^2)^3 = (1-L)*(1-T*L)*(1-T^2*L)^2 := by
  rw [mul_pow,mul_pow,show (w^2)^3 = (w^3)^2 by ring,hu,hv,hw]

theorem real_control :
    let q : Grid ℚ := ![![7,3,12],![5,1,10],![8,4,13]]
    Function.Injective2 q ∧
    (directed q 1 2 0 1 = directed q 0 1 1 2 ∧
     directed q 1 2 0 2 = directed q 0 2 1 2) := by
  constructor
  · unfold Function.Injective2
    decide +kernel
  · change (5:ℚ)*4/(1*8) = 3*10/(12*1) ∧ (5:ℚ)*13/(10*8) = 3*13/(12*4)
    norm_num

#print axioms directed_match
#print axioms cancellation_iff
#print axioms axes_equation
#print axioms normalized_entry
#print axioms proportional_axes
#print axioms full_grid_axis_model
#print axioms no_opposite_cube_coordinates
#print axioms middle_cube
#print axioms ratio_parameters
#print axioms nonreciprocal
#print axioms genus_two_point
#print axioms real_control

end OMA.SemiMagicCubes.WholeSquareMixedCubicStars
