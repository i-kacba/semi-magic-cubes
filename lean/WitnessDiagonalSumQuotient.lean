import WitnessCommonProduct

/-! A plane cubic quotient of the moving rectangle with diagonal sums 12 and 13. -/

namespace OMA.WitnessDiagonalSumQuotient

def product (x : ℚ) : ℚ := (469+36*x*(12-x))/39
def disc (x : ℚ) : ℚ := 169-4*product x

def low (x y : ℚ) : ℚ := -y+39*(13*y^2-12*x^2)/469
def high (x y : ℚ) : ℚ := -x+36*(13*y^2-12*x^2)/469

def forced (x y u : ℚ) : ℚ := (low x y)^3+(low x u)^3-x^3

def offset (x : ℚ) : ℚ := 5616*x+6097

def quotient (x : ℚ) : ℚ :=
  let d := offset x
  let s := 6122*13-2*d
  let p := 6122^2*product x-6122*13*d+d^2
  s^3-3*s*p-(469*x)^3

theorem rectangle_product {x y u : ℚ} (hs : y+u=13)
    (hc : x^3+(12-x)^3=y^3+u^3) : y*u=product x := by
  have hu : u=13-y := by linarith
  rw [hu] at hc ⊢
  unfold product
  linear_combination hc / 39

theorem product_lifts {x b : ℚ} (hb : b^2=disc x) :
    let y := (13-b)/2
    let u := (13+b)/2
    y+u=13 ∧ x^3+(12-x)^3=y^3+u^3 := by
  unfold disc product at hb
  constructor
  · ring
  · linear_combination -39*hb/4

theorem square_of_rectangle {x y u : ℚ} (hs : y+u=13)
    (hc : x^3+(12-x)^3=y^3+u^3) : (u-y)^2=disc x := by
  rw [disc,←rectangle_product hs hc]
  linear_combination (y+u+13)*hs

theorem low_linear {x y u : ℚ} (hs : y+u=13) (hp : y*u=product x) :
    469*low x y=6122*y-offset x := by
  unfold low offset product at *
  linear_combination 507*(y*hs-hp)

theorem quotient_identity {x y u : ℚ} (hs : y+u=13)
    (hc : x^3+(12-x)^3=y^3+u^3) :
    469^3*forced x y u=quotient x := by
  have hp := rectangle_product hs hc
  have hy := low_linear hs hp
  have hu := low_linear (y:=u) (u:=y) ((add_comm u y).trans hs) ((mul_comm u y).trans hp)
  let d := offset x
  let r := 6122*y-d
  let s := 6122*u-d
  have sum : r+s=6122*13-2*d := by
    unfold r s
    linear_combination 6122*hs
  have prod : r*s=6122^2*product x-6122*13*d+d^2 := by
    unfold r s
    linear_combination 6122^2*hp-6122*d*hs
  calc
    469^3*forced x y u = (469*low x y)^3+(469*low x u)^3-(469*x)^3 := by
      unfold forced
      ring
    _ = r^3+s^3-(469*x)^3 := by rw [hy,hu]
    _ = (r+s)^3-3*(r+s)*(r*s)-(469*x)^3 := by ring
    _ = quotient x := by rw [sum,prod]; rfl

theorem quotient_lift_iff {x z : ℚ} (hz : z^3=quotient x) :
    (∃ y u : ℚ, y+u=13 ∧ x^3+(12-x)^3=y^3+u^3 ∧ forced x y u=(z/469)^3) ↔
      ∃ b : ℚ, b^2=disc x := by
  constructor
  · rintro ⟨y,u,hs,hc,_⟩
    exact ⟨u-y,square_of_rectangle hs hc⟩
  · rintro ⟨b,hb⟩
    obtain ⟨hs,hc⟩ := product_lifts hb
    refine ⟨(13-b)/2,(13+b)/2,hs,hc,?_⟩
    have he := quotient_identity hs hc
    rw [←hz] at he
    rw [div_pow]
    exact (eq_div_iff (by norm_num : (469:ℚ)^3≠0)).mpr (by linear_combination he)

end OMA.WitnessDiagonalSumQuotient

#print axioms OMA.WitnessDiagonalSumQuotient.rectangle_product
#print axioms OMA.WitnessDiagonalSumQuotient.product_lifts
#print axioms OMA.WitnessDiagonalSumQuotient.square_of_rectangle
#print axioms OMA.WitnessDiagonalSumQuotient.low_linear
#print axioms OMA.WitnessDiagonalSumQuotient.quotient_identity
#print axioms OMA.WitnessDiagonalSumQuotient.quotient_lift_iff
