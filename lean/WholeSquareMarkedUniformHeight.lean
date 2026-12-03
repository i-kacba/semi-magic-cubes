import ResearchClaims

/-! Explicit constants in the three projective height comparisons; cubic deck distances. -/
namespace OMA.SemiMagicCubes.WholeSquareMarkedUniformHeight
open scoped BigOperators
abbrev I := Fin 3

/-- Under a common rescaling of cube values use k=1, h=a³,
t=T and U³=T(T+h)/(T+1). The three displayed absolute error estimates are
the two degree-two height comparisons and the degree-four duplication estimate. -/
theorem individual {M T U x H : ℝ} (m : 0≤M)
    (curve : |3*U-2*T|≤3*M+4) (quotient : |x-2*U|≤3*(M+1)+4)
    (dup : |H-x/2|≤(7*(2*M+3)+11)/6) :
    |H-(2/3)*T|≤5*M+11 := by
  rw [abs_le] at *
  constructor <;> linarith [curve.1,curve.2,quotient.1,quotient.2,dup.1,dup.2]

theorem grid_projection {Z M : ℝ} (T H : I → ℝ) (m : 0≤M)
    (projective : 3*Z≤1+M+∑ i,T i)
    (axis : ∀ i, |H i-(2/3)*T i|≤5*M+11) :
    2*Z≤(∑ i,H i)+16*M+34 := by
  have b (i : I) := (abs_le.mp (axis i)).1
  simp only [Fin.sum_univ_three] at *
  linarith [b 0,b 1,b 2]

theorem missing_scale {D M T T' H H' : ℝ} (difference : D≤T+T'+1)
    (one : |H-(2/3)*T|≤5*M+11) (two : |H'-(2/3)*T'|≤5*M+11) :
    (2/3)*D-10*M-23≤H+H' := by
  linarith [(abs_le.mp one).1,(abs_le.mp two).1]

/-- On the three cyclically conjugate elliptic quotient maps, the
symmetrized cross term gives -1, with diagonal 2. -/
theorem elliptic_matrix {A : Type*} [AddCommGroup A] (T : A →+ A)
    (unique : ∀ x y : A, (2:ℕ) • x=2 • y → x=y)
    (norm : ∀ x,(2:ℕ) • x+T x+T x=0) (x : A) : T x= -x := by
  apply unique
  have e := norm x
  rw [two_nsmul] at *
  abel_nf at e ⊢
  linear_combination (norm := abel) e

/-- Hyperelliptic quotient j=-27h(h+8k)^3/((k-h)^3 k) follows from
the integral Weierstrass c4 and discriminant. -/
theorem elliptic_j {F : Type*} [Field F] [CharZero F] (a k : F)
    (kn : k≠0) (d : k-a^3≠0) :
    (9*a*(a^3+8*k))^3/(-27*(k-a^3)^3*k) =
      -27*(a^3/k)*(a^3/k+8)^3/(1-a^3/k)^3 := by
  have n : 1-a^3/k≠0 := by
    intro e
    apply d
    field_simp [kn] at e
    linear_combination e
  field_simp [kn,d,n]
  ring

/-- The common scale on both axes makes the seven functions into
fixed linear combinations of the actual nine cube values. -/
theorem cube_chart {F : Type*} [Field F] (t b u v : F) :
    let T : I → F := ![t,t+u,t+v]
    let B : I → F := ![0,b,1]
    let G := fun i j => T i+B j
    (G 0 2-G 0 0,G 0 0,G 0 1-G 0 0,G 1 0-G 0 0,G 2 0-G 0 0)=(1,t,b,u,v) := by
  dsimp; simp

/-- A cubic rotation preserving a quadratic height moves its nonfixed
point by squared norm exactly three times the point height. -/
theorem phase_distance {A : Type*} [AddCommGroup A] (s : A →+ A)
    (H : A → ℝ) (even : ∀ x,H (-x)=H x) (isom : ∀ x,H (s x)=H x)
    (quad : ∀ x y,H (x+y)+H (x-y)=2*H x+2*H y)
    (traceZero : ∀ x,x+s x+s (s x)=0) (x : A) : H (x-s x)=3*H x := by
  have sum : x+s x= -s (s x) := eq_neg_of_add_eq_zero_left (traceZero x)
  have e := quad x (s x)
  simp only [sum,even,isom] at e
  linarith

def weight (a : I → ZMod 3) := a 0+a 1-a 2
def row (m : I → I → ZMod 3) (i : I) := weight (m i)
def col (m : I → I → ZMod 3) (j : I) := weight (fun i => m i j)

theorem phase_image (a b : I → ZMod 3) :
    (∃ m, row m=a ∧ col m=b) ↔ weight a=weight b := by
  constructor
  · rintro ⟨m,rfl,rfl⟩
    unfold row col weight
    ring
  · intro h
    let m : I → I → ZMod 3 := ![![0,0,-a 0],![0,0,-a 1],![-b 0,-b 1,-b 0-b 1-a 2]]
    refine ⟨m,?_,?_⟩ <;> funext i <;> fin_cases i <;> simp [m,row,col,weight] at * <;> solve | ring | linear_combination h | linear_combination -h

/-- Five free ternary digits give exactly 243 distinct sextic tuples. -/
def phaseCode : {z : (I → ZMod 3) × (I → ZMod 3) // weight z.1=weight z.2}
    ≃ ((I → ZMod 3) × (ZMod 3 × ZMod 3)) where
  toFun z := (z.val.1,z.val.2 0,z.val.2 1)
  invFun x := ⟨(x.1,![x.2.1,x.2.2,x.2.1+x.2.2-weight x.1]),by simp [weight]⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val.1,(![z.val.2 0,z.val.2 1,z.val.2 0+z.val.2 1-weight z.val.1] : I → ZMod 3))=z.val
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    fin_cases j <;> first | rfl | change z.val.2 0+z.val.2 1-weight z.val.1=z.val.2 2
                                  rw [z.property]; unfold weight; ring
  right_inv _ := rfl

theorem phase_count :
    Nat.card {z : (I → ZMod 3) × (I → ZMod 3) // weight z.1=weight z.2}=243 := by
  rw [Nat.card_congr phaseCode,Nat.card_eq_fintype_card]
  simp [Fintype.card_pi, I]

theorem isolated_digit {F : Type*} [Field F] (w x : Fin 6 → F)
    (unit : ∀ i,w i≠0) (eq : ∑ i,w i*x i=0) (i : Fin 6)
    (off : ∀ j,j≠i → x j=0) : x i=0 := by
  rw [Finset.sum_eq_single i] at eq
  · exact (mul_eq_zero.mp eq).resolve_left (unit i)
  · intro j _ ji
    rw [off j ji,mul_zero]
  · simp

#print axioms individual
#print axioms grid_projection
#print axioms missing_scale
#print axioms elliptic_matrix
#print axioms elliptic_j
#print axioms cube_chart
#print axioms phase_distance
#print axioms phase_image
#print axioms phase_count
#print axioms isolated_digit
end OMA.SemiMagicCubes.WholeSquareMarkedUniformHeight
