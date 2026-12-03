import WholeSquareTwistCouplingProducts

/-! Transversal products recover the quotient of the two ordinary axis
products in every cyclic rectangle, including at the private primes. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescent
open ResearchClaims WholeSquareProjectiveUniform WholeSquareTwistCouplingProducts
open WholeSquareTwistCouplingBounds (gap)

abbrev I := Fin 3
def evenP {K : Type} [CommRing K] (g : Grid K) (r : I) := g 0 r*g 1 (r+1)*g 2 (r+2)
def oddP {K : Type} [CommRing K] (g : Grid K) (c : I) := g 0 c*g 1 (c-1)*g 2 (c-2)
def edge (g : Grid ℚ) (r c : I) := oddP g c^3-evenP g r^3
def H (g : Grid ℚ) (j : I) := gap (j+1) (j+2) g
def V (g : Grid ℚ) (i : I) := H (tr g) i
def commonRow (r c : I) := r-c
def commonCol (r c : I) := r+commonRow r c

theorem shared {K : Type} [CommRing K] {g : Grid K} (r c : I) :
    let i := commonRow r c
    let j := commonCol r c
    evenP g r=g i j*(g (i+1) (j+1)*g (i+2) (j+2)) ∧
    oddP g c=g i j*(g (i+1) (j+2)*g (i+2) (j+1)) := by
  fin_cases r <;> fin_cases c <;> constructor <;> dsimp [commonRow,commonCol,evenP,oddP] <;> ring

theorem signed_edge {g : Grid ℚ} (hg : g ∈ normalized) (r c : I) :
    let i := commonRow r c
    let j := commonCol r c
    edge g r c=g i j^3*H g j*V g i := by
  dsimp only
  let i := commonRow r c
  let j := commonCol r c
  have eq (u v : I) := hg.1.2.2.2.2 u v
  have rect : g (i+1) (j+1)^3+g (i+2) (j+2)^3 =
      g (i+1) (j+2)^3+g (i+2) (j+1)^3 := by
    linarith only [eq (i+1) (j+1),eq (i+2) (j+2),eq (i+1) (j+2),eq (i+2) (j+1)]
  have he : g (i+1) (j+2)^3-g (i+1) (j+1)^3=H g j := by
    dsimp [H,gap]; linarith only [eq (i+1) (j+2),eq (i+1) (j+1)]
  have ve : g (i+2) (j+1)^3-g (i+1) (j+1)^3=V g i := by
    dsimp [V,H,tr,gap]; linarith only [eq (i+2) (j+1),eq (i+1) (j+1)]
  have id := WholeSquareTwistCoupling.mixed_gap rect
  rw [he,ve] at id
  obtain ⟨ep,op⟩ := shared (g:=g) r c
  unfold edge; rw [ep,op]; change (g i j*_)^3-(g i j*_)^3=g i j^3*H g j*V g i
  linear_combination (g i j)^3*id

theorem gap_nonzero {g : Grid ℚ} (hg : g ∈ normalized) (j : I) : H g j≠0 := by
  apply sub_ne_zero.mpr
  intro e
  have h := (hg.1.2.2.1 0).injective ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective e)
  fin_cases j <;> contradiction

theorem edge_nonzero {g : Grid ℚ} (hg : g ∈ normalized) (r c : I) : edge g r c≠0 := by
  rw [signed_edge hg]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hg.1.2.1 _ _).ne') (gap_nonzero hg _))
    (gap_nonzero (tr_normalized hg) _)

theorem cyclic_product (g : Grid ℚ) (j : I) : H g (j-1)*H g j*H g (j+1) = -prodGap g := by
  fin_cases j <;> dsimp [H,prodGap,gap] <;> ring

def cr (N : Grid ℚ) (r c : I) := N r c*N (r+1) (c+1)/(N r (c+1)*N (r+1) c)
def relative (g : Grid ℚ) := prodGap g/prodGap (tr g)
def factor (g : Grid ℚ) (r c : I) :=
  let i := commonRow r c
  let j := commonCol r c
  (V g i*g i j*g i (j+1))/(H g (j-1)*g (i-1) (j-1)*g (i+1) (j-1))

private theorem scalar {x y z w l m n a b c : ℚ} (lz : l≠0) (az : a≠0) (bz : b≠0)
    (cz : c≠0) (zz : z≠0) (wz : w≠0) :
    ((x^3*m*b)*(y^3*n*b))/((z^3*l*a)*(w^3*l*c)) =
    (l*m*n/(a*b*c))*((b*x*y)/(l*z*w))^3 := by field_simp

theorem cross_formula {g : Grid ℚ} (hg : g ∈ normalized) (r c : I) :
    cr (edge g) r c=relative g*(factor g r c)^3 := by
  let i := commonRow r c
  let j := commonCol r c
  have idx : commonRow (r+1) (c+1)=i ∧ commonCol (r+1) (c+1)=j+1 ∧
      commonRow r (c+1)=i-1 ∧ commonCol r (c+1)=j-1 ∧
      commonRow (r+1) c=i+1 ∧ commonCol (r+1) c=j-1 := by
    fin_cases r <;> fin_cases c <;> decide
  obtain ⟨i1,j1,i2,j2,i3,j3⟩ := idx
  have first : edge g r c=g i j^3*H g j*V g i := signed_edge hg r c
  have second := signed_edge hg (r+1) (c+1)
  have third := signed_edge hg r (c+1)
  have fourth := signed_edge hg (r+1) c
  dsimp only at second third fourth
  rw [i1,j1] at second; rw [i2,j2] at third; rw [i3,j3] at fourth
  unfold cr; rw [first,second,third,fourth]
  rw [scalar (a:=V g (i-1)) (b:=V g i) (c:=V g (i+1)) (l:=H g (j-1)) (z:=g (i-1) (j-1)) (w:=g (i+1) (j-1)) (gap_nonzero hg _) (gap_nonzero (tr_normalized hg) _) (gap_nonzero (tr_normalized hg) _)
    (gap_nonzero (tr_normalized hg) _) (hg.1.2.1 _ _).ne' (hg.1.2.1 _ _).ne']
  have vp : V g (i-1)*V g i*V g (i+1)= -prodGap (tr g) := cyclic_product (tr g) i
  rw [cyclic_product,vp]; simp [relative,factor,i,j]

theorem factor_nonzero {g : Grid ℚ} (hg : g ∈ normalized) (r c : I) : factor g r c≠0 := by
  have nz (i j : I) := (hg.1.2.1 i j).ne'
  unfold factor
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (gap_nonzero (tr_normalized hg) _) (nz _ _)) (nz _ _))
    (mul_ne_zero (mul_ne_zero (gap_nonzero hg _) (nz _ _)) (nz _ _))

def Cube (q : ℚ) := ∃ x : ℚ, q=x^3

theorem cross_iff {g : Grid ℚ} (hg : g ∈ normalized) (r c : I) :
    Cube (cr (edge g) r c) ↔ Cube (relative g) := by
  rw [cross_formula hg]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x/factor g r c,?_⟩; rw [div_pow,eq_div_iff (pow_ne_zero _ (factor_nonzero hg r c))]
    exact h
  · rintro ⟨x,h⟩; exact ⟨x*factor g r c,by rw [h,mul_pow]⟩

theorem same_private_digit {g : Grid ℚ} (hg : g ∈ normalized) {p : ℕ} [Fact p.Prime]
    (r c : I) : padicValRat p (cr (edge g) r c)%3=padicValRat p (relative g)%3 := by
  by_cases z : relative g=0
  · simp [cross_formula hg,z]
  · rw [cross_formula hg,padicValRat.mul z (pow_ne_zero _ (factor_nonzero hg r c)),padicValRat.pow]
    push_cast; omega

#print axioms shared
#print axioms signed_edge
#print axioms gap_nonzero
#print axioms edge_nonzero
#print axioms cyclic_product
#print axioms cross_formula
#print axioms factor_nonzero
#print axioms cross_iff
#print axioms same_private_digit

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescent
