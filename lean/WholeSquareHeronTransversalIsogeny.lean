import WholeSquareUnitaryMordellLedger

/-! The physical packets and the signed dual image of the Heron transversal marks. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTransversalIsogeny

open scoped BigOperators

abbrev I := Fin 3

def cross {F : Type*} (m : I → I → F) (i j : I) := m (j-i) (j+i)

theorem even_opposites {F : Type*} [CommMonoid F] (m : I → I → F) (t i j : I) :
    cross m i (j+t) * cross m j (i+t) =
      m (t+(j-i)) (t+(i+j)) * m (t+(i-j)) (t+(i+j)) := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

theorem odd_opposites {F : Type*} [CommMonoid F] (m : I → I → F) (t i j : I) :
    cross m i (t-j) * cross m j (t-i) =
      m (t-i-j) (t+i-j) * m (t-i-j) (t+j-i) := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

section Coordinates

variable {F : Type*} [CommRing F]

def s₁ (a b c : F) := a+b+c
def s₂ (a b c : F) := a*b+b*c+c*a
def s₃ (a b c : F) := a*b*c

def H (a b c : F) := (s₁ a b c)^2-s₂ a b c
def N (a b c : F) := s₁ a b c*H a b c-s₃ a b c

def D (a b c : F) :=
  (a^3+b^3-c^3)^2-4*(a*b)^3

theorem symmetric_discriminant (a b c : F) :
    D a b c=4*(H a b c)^3-3*(N a b c)^2 := by
  unfold D N H s₁ s₂ s₃
  ring

theorem target_curve (a b c : F) :
    (-36*N a b c)^2=(12*H a b c)^3-432*D a b c := by
  rw [symmetric_discriminant]
  ring

def parabolaNum (a b c x : F) :=
  -(s₃ a b c)*N a b c+
    2*(-(H a b c)*x^2+(H a b c*s₂ a b c-s₁ a b c*s₃ a b c)*x)

/-- The parabola passes through the three positively oriented trace points. -/
theorem parabola_marks (a b c : F) :
    parabolaNum a b c (a*b)=s₃ a b c*(a^3+b^3-c^3) ∧
    parabolaNum a b c (a*c)=s₃ a b c*(a^3+c^3-b^3) ∧
    parabolaNum a b c (b*c)=s₃ a b c*(b^3+c^3-a^3) := by
  unfold parabolaNum N H s₁ s₂ s₃
  constructor
  · ring
  constructor <;> ring

/-- Cleared intersection polynomial, including the multiplicity at a repeated root. -/
theorem parabola_factor (a b c x : F) :
    (parabolaNum a b c x)^2-(s₃ a b c)^2*(4*x^3+D a b c) =
      4*(x-a*b)*(x-a*c)*(x-b*c)*((H a b c)^2*x+(H a b c)^3-(N a b c)^2) := by
  unfold parabolaNum D N H s₁ s₂ s₃
  ring

end Coordinates

def slopeParameter (a b c : ℚ) := N a b c/H a b c
def fourthX (a b c : ℚ) := (slopeParameter a b c)^2-H a b c
def fourthY (a b c : ℚ) := slopeParameter a b c*(2*(slopeParameter a b c)^2-3*H a b c)

theorem parabola_fourth (a b c : ℚ) (nz : H a b c≠0) :
    parabolaNum a b c (fourthX a b c)=s₃ a b c*fourthY a b c := by
  let k := slopeParameter a b c
  have n : N a b c=k*H a b c := (div_mul_cancel₀ _ nz).symm
  have w : s₃ a b c=(s₁ a b c-k)*H a b c := by
    unfold N at n
    linear_combination -n
  have two : s₂ a b c=(s₁ a b c)^2-H a b c := by unfold H; ring
  change parabolaNum a b c (k^2-H a b c)=s₃ a b c*(k*(2*k^2-3*H a b c))
  unfold parabolaNum
  rw [n,w,two]
  ring

/-- Vélu from E' followed by the positive rescaling whose composite with
the forward Vélu map is multiplication by three. -/
def dualX (d x : ℚ) := (x^3-1728*d)/(9*x^2)
def dualY (d x y : ℚ) := y*(x^3+3456*d)/(27*x^3)

theorem signed_dual_coordinates (a b c : ℚ) (nz : H a b c≠0) :
    dualX (D a b c) (12*H a b c)=4*fourthX a b c ∧
    dualY (D a b c) (12*H a b c) (-36*N a b c)=4*fourthY a b c := by
  unfold dualX dualY fourthX fourthY slopeParameter
  rw [symmetric_discriminant]
  constructor <;> field_simp [nz] <;> ring

theorem H_positive (a b c : ℚ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0<H a b c := by
  have e : H a b c=a^2+b^2+c^2+a*b+b*c+c*a := by unfold H s₁ s₂; ring
  rw [e]
  positivity

theorem N_positive (a b c : ℚ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0<N a b c := by
  have e : N a b c=(a+b+c)*(a^2+b^2+c^2+a*b+b*c)+c*a*(a+c) := by
    unfold N H s₁ s₂ s₃
    ring
  rw [e]
  positivity

/-- The two inequalities exclude the nonzero rational torsion abscissae. -/
theorem torsion_window (a b c : ℚ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (H a b c)^3<(N a b c)^2 ∧ 2*(N a b c)^2<3*(H a b c)^3 := by
  have hp := H_positive a b c ha hb hc
  have np := N_positive a b c ha hb hc
  have sp : 0<s₁ a b c := by unfold s₁; positivity
  have wp : 0<s₃ a b c := by unfold s₃; positivity
  have slack : 0<H a b c*s₂ a b c-2*s₁ a b c*s₃ a b c := by
    rw [show H a b c*s₂ a b c-2*s₁ a b c*s₃ a b c =
      (a^2+b^2+c^2)*(a*b+b*c+c*a)+(a*b)^2+(a*c)^2+(b*c)^2 by
        unfold H s₁ s₂ s₃
        ring]
    positivity
  constructor
  · have identity : (N a b c)^2-(H a b c)^3 =
        H a b c*(H a b c*s₂ a b c-2*s₁ a b c*s₃ a b c)+(s₃ a b c)^2 := by
      unfold N H s₁ s₂ s₃
      ring
    have pos : 0<H a b c*(H a b c*s₂ a b c-2*s₁ a b c*s₃ a b c)+(s₃ a b c)^2 :=
      add_pos_of_pos_of_nonneg (mul_pos hp slack) (sq_nonneg _)
    linarith only [identity,pos]
  · have nt : N a b c<s₁ a b c*H a b c := by unfold N; linarith only [wp]
    have square_lt : (N a b c)^2<(s₁ a b c*H a b c)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr nt) (add_pos (mul_pos sp hp) np)]
    have cap : 2*(s₁ a b c)^2≤3*H a b c := by
      unfold H s₁ s₂
      nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    calc
      _ < 2*(s₁ a b c*H a b c)^2 := mul_lt_mul_of_pos_left square_lt (by norm_num)
      _ = (2*(s₁ a b c)^2)*(H a b c)^2 := by ring
      _ ≤ (3*H a b c)*(H a b c)^2 := mul_le_mul_of_nonneg_right cap (sq_nonneg _)
      _ = _ := by ring

/-- The projective rescaling of the six marks under a common root dilation. -/
theorem root_dilation (r a b c : ℚ) :
    H (r^2*a) (r^2*b) (r^2*c)=r^4*H a b c ∧
    N (r^2*a) (r^2*b) (r^2*c)=r^6*N a b c ∧
    D (r^2*a) (r^2*b) (r^2*c)=r^12*D a b c := by
  unfold N H D s₁ s₂ s₃
  constructor
  · ring
  constructor <;> ring

theorem root_height_from_mark (z w b c : ℚ) (hz : 0≤z) (hw : 1≤w)
    (hb : 0≤b) (hc : 0≤c) : z^2≤H (z*w) b c := by
  have hz' : z≤z*w := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hw)]
  have l : z^2≤(z*w)^2 := by gcongr
  have e : H (z*w) b c=(z*w)^2+b^2+c^2+(z*w)*b+b*c+c*(z*w) := by
    unfold H s₁ s₂
    ring
  rw [e]
  have zw : 0≤z*w := mul_nonneg hz (by linarith)
  have excess : 0≤b^2+c^2+(z*w)*b+b*c+c*(z*w) := by positivity
  linarith only [l,excess]

theorem parity_images {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : A →+ B) (Z : I → I → B) (R C : I → A)
    (rows : ∀ i, ψ (R i)=-(∑ j, Z i j)) (cols : ∀ j, ψ (C j)=-(∑ i, Z i j)) :
    ψ (∑ i, R i)=ψ (∑ j, C j) := by
  simp only [map_sum,rows,cols,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem parity_from_injectivity {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : A →+ B) (inj : Function.Injective ψ) (Z : I → I → B) (R C : I → A)
    (rows : ∀ i, ψ (R i)=-(∑ j, Z i j)) (cols : ∀ j, ψ (C j)=-(∑ i, Z i j)) :
    (∑ i, R i)=(∑ j, C j) :=
  inj (parity_images ψ Z R C rows cols)

/-- Coefficients of an identity among the six line sums of independent marks. -/
theorem coefficient_kernel {A : Type*} [AddGroup A] (u v : I → A)
    (zero : ∀ i j, u i+v j=0) :
    ∃ k, (∀ i, u i=k) ∧ (∀ j, v j= -k) := by
  have col (i j : I) : v j= -u i := eq_neg_of_add_eq_zero_right (zero i j)
  exact ⟨u 0,fun i => neg_injective ((col i 0).symm.trans (col 0 0)),col 0⟩

#print axioms even_opposites
#print axioms odd_opposites
#print axioms symmetric_discriminant
#print axioms target_curve
#print axioms parabola_marks
#print axioms parabola_factor
#print axioms parabola_fourth
#print axioms signed_dual_coordinates
#print axioms H_positive
#print axioms N_positive
#print axioms torsion_window
#print axioms root_dilation
#print axioms root_height_from_mark
#print axioms parity_images
#print axioms parity_from_injectivity
#print axioms coefficient_kernel

end OMA.SemiMagicCubes.WholeSquareHeronTransversalIsogeny
