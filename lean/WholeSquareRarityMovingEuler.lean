import WholeSquareEulerCubicSurface

/-! The root-height linear system on the moving Euler surface. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMovingEuler

open OMA.WitnessTripleContact
open scoped BigOperators

private theorem secant_pair (a b c d m : ℚ) (he : c+d ≠ 0)
    (ht : m^3 ≠ 1) (hab : a+b = m*(c+d)) :
    let u := -chordY a c (-b) (-d)
    let v := -chordX a c (-b) (-d)
    (c+d)*((m^3-1)*u) = -(c+d)*(m^3-1)*c+3*(m*a^2-c^2) ∧
      v = m*(u+c)-a := by
  dsimp only
  have hx : -b-a = -m*(c+d) := by linarith
  have hy : -d-c = -(c+d) := by ring
  have hn : m^3-1 ≠ 0 := sub_ne_zero.mpr ht
  constructor
  · rw [chordY,lam,hx,hy,show (-(c+d))^3-(-m*(c+d))^3=(c+d)^3*(m^3-1) by ring]
    field_simp [he,hn]
    ring
  · rw [chordX,chordY,hx,hy]
    ring

/-- All four exterior roots use the same homogeneous scale as the rectangle. -/
theorem affine_secants {p q : ℚ} (hq : q ≠ 0) (ht : mE p q ^ 3 ≠ 1) :
    let m := mE p q
    let x := 1-p*m
    let y := p-m^2
    let Δ := m^3-1
    Δ*(uE p q+sE p q) = 6*m^2*x ∧
    Δ*(uE p q-sE p q) = -2*(m^3+2)*y ∧
    Δ*(u2E p q+s2E p q) = 2*(2*m^3+1)*x ∧
    Δ*(u2E p q-s2E p q) = -6*m*y := by
  let m := mE p q
  let x := 1-p*m
  let y := p-m^2
  let e := (6:ℚ)*q
  let Δ := m^3-1
  have he : e ≠ 0 := mul_ne_zero (by norm_num) hq
  obtain ⟨hab,hcd⟩ := ellipse_sums p q
  have hn : cE p q+dE p q ≠ 0 := by rw [hcd]; exact he
  have hn' : dE p q+cE p q ≠ 0 := by rwa [add_comm]
  obtain ⟨hu,hv⟩ := secant_pair (aE p q) (bE p q) (cE p q) (dE p q) m hn ht hab
  obtain ⟨hs,hw⟩ := secant_pair (aE p q) (bE p q) (dE p q) (cE p q) m hn' ht
    (by simpa only [add_comm (dE p q) (cE p q)] using hab)
  change (cE p q+dE p q)*(Δ*uE p q) =
    -(cE p q+dE p q)*Δ*cE p q+3*(m*(aE p q)^2-(cE p q)^2) at hu
  change (dE p q+cE p q)*(Δ*sE p q) =
    -(dE p q+cE p q)*Δ*dE p q+3*(m*(aE p q)^2-(dE p q)^2) at hs
  change u2E p q = m*(uE p q+cE p q)-aE p q at hv
  change s2E p q = m*(sE p q+dE p q)-aE p q at hw
  rw [hcd] at hu
  rw [add_comm (dE p q) (cE p q),hcd] at hs
  have a : aE p q = 3*q*m+x := by dsimp [aE,x,m]; ring
  have c : cE p q = 3*q+y := by dsimp [cE,y,m]; ring
  have d : dE p q = 3*q-y := by dsimp [dE,y,m]; ring
  rw [a,c] at hu hv
  rw [a,d] at hs hw
  have quad : y^2-m*x^2=3*q^2*Δ := by dsimp [y,x,m,Δ,mE]; ring
  have plus : Δ*(uE p q+sE p q) = 6*m^2*x := by
    apply mul_left_cancel₀ he
    dsimp only [e,Δ] at hu hs quad ⊢
    linear_combination hu+hs-6*quad
  have minus : Δ*(uE p q-sE p q) = -2*(m^3+2)*y := by
    apply mul_left_cancel₀ he
    dsimp only [e,Δ] at hu hs ⊢
    linear_combination hu-hs
  refine ⟨plus,minus,?_,?_⟩
  · change Δ*(u2E p q+s2E p q)=2*(2*m^3+1)*x
    dsimp only [Δ] at plus ⊢
    linear_combination (m^3-1)*(hv+hw)+m*plus
  · change Δ*(u2E p q-s2E p q)=-6*m*y
    dsimp only [Δ] at minus ⊢
    linear_combination (m^3-1)*(hv-hw)+m*minus

section Coordinates
variable {K : Type*} [CommRing K]

/-- Linear combinations of the eight root coordinates after clearing the secant denominator. -/
def sections (q r m x y : K) : Fin 8 → K :=
  let Δ := m^3-r^6
  ![Δ*r*x,Δ*r*q*m,Δ*y,Δ*q*r^3,
    r^3*m^2*x,(m^3+2*r^6)*y,r*(2*m^3+r^6)*x,m*r^4*y]

def rootSections (p q r : K) : Fin 8 → K :=
  let m := p^2+3*q^2
  sections q r m (r^3-p*m) (p*r^3-m^2)

theorem root_sections_affine {p q : ℚ} (hq : q ≠ 0) (ht : mE p q ^ 3 ≠ 1) :
    let Δ := mE p q ^ 3-1
    let a := aE p q
    let b := bE p q
    let c := cE p q
    let d := dE p q
    rootSections p q 1 =
      ![Δ*(a-b)/2,Δ*(a+b)/6,Δ*(c-d)/2,Δ*(c+d)/6,
        Δ*(uE p q+sE p q)/6,-(Δ*(uE p q-sE p q))/2,
        Δ*(u2E p q+s2E p q)/2,-(Δ*(u2E p q-s2E p q))/6] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := affine_secants hq ht
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  funext i
  fin_cases i
  · simp [rootSections,sections,aE,bE,mE]; ring
  · simp [rootSections,sections,aE,bE,mE]; ring
  · simp [rootSections,sections,cE,dE,mE]; ring
  · simp [rootSections,sections,cE,dE,mE]; ring
  · simp [rootSections,sections,mE] at h₁ ⊢
    linear_combination -h₁/6
  · simp [rootSections,sections,mE] at h₂ ⊢
    linear_combination h₂/2
  · simp [rootSections,sections,mE] at h₃ ⊢
    linear_combination -h₃/2
  · simp [rootSections,sections,mE] at h₄ ⊢
    linear_combination h₄/6

def firstIso (p q r u : K) : Fin 8 → K :=
  let x := r^2-p*u
  let y := p*r-u^2
  let δ := u^3-r^3
  ![δ*x,δ*q*u,δ*y,r*δ*q,r*u^2*x,(u^3+2*r^3)*y,(2*u^3+r^3)*x,r^2*u*y]

def secondIso (p q r s : K) : Fin 8 → K :=
  let x := r-p*s
  let y := p-r*s^2
  let δ := s^3-1
  ![δ*x,δ*q*s,δ*y,δ*q,s^2*x,(s^3+2)*y,(2*s^3+1)*x,s*y]

theorem isotropic_charts (p q r u s : K) (i : Fin 8) :
    sections q r (r*u) (r^3-p*(r*u)) (p*r^3-(r*u)^2) i =
        r^5*firstIso p q r u i ∧
    firstIso p q r (r*s) i = r^4*secondIso p q r s i := by
  constructor <;> fin_cases i <;> simp [sections,firstIso,secondIso] <;> ring

theorem isotropic_complement (p q u v : K) :
    firstIso p q (u*v) u 0 = u^4*(1-v^3)*(u*v^2-p) := by
  simp [firstIso]
  ring

theorem finite_chart (a q e : K) (ha : a^3=1) :
    let p := a+q*e
    let m := p^2+3*q^2
    1-p*m = q*(-3*a^2*e-3*a*q*(e^2+1)-q^2*(e^3+3*e)) ∧
    p-m^2 = q*(-3*e-6*a^2*q*(e^2+1)-4*a*q^2*(e^3+3*e)-q^3*(e^2+3)^2) ∧
    (-3*a^2)*(-6*a^2)-(-3*a)*(-3) = 9*a := by
  dsimp only
  constructor
  · linear_combination -ha
  constructor
  · linear_combination -(a+4*q*e)*ha
  · linear_combination 18*a*ha

end Coordinates

/-- Coefficients in the total-transform basis, with the two isotropic and
three finite clusters grouped by blowup depth. -/
private def inter (a b : Fin 6 → ℤ) : ℤ :=
  a 0*b 0-2*a 1*b 1-2*a 2*b 2-2*a 3*b 3-3*a 4*b 4-3*a 5*b 5

theorem divisor_bookkeeping :
    let K : Fin 6 → ℤ := ![-3,1,1,1,1,1]
    let L : Fin 6 → ℤ := ![9,-4,-4,-1,-1,-1]
    let M : Fin 6 → ℤ := ![2,-1,-1,0,0,0]
    let C₀ : Fin 6 → ℤ := ![3,-1,-1,-1,-1,-1]
    let R : Fin 6 → ℤ := ![10,-5,-4,0,-1,-1]
    let T := K+2 • L
    K+L = 3 • M ∧ T = 6 • M+C₀ ∧
      inter M M = 0 ∧ inter T M = 2 ∧ inter L M = 2 ∧
      inter T C₀ = 9 ∧ inter R R = 12 ∧ 3*inter R R = 36 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · funext i
    fin_cases i <;> decide +kernel
  · funext i
    fin_cases i <;> decide +kernel
  · decide +kernel

/-- Summation of the uniform curve bounds, with the height bounded by X^12. -/
theorem curve_sum_bound {ι : Type*} (s : Finset ι) (d n : ι → ℕ) {X C K : ℕ}
    (degree : (∑ i ∈ s, d i) ≤ C*X^3)
    (small : ∀ i ∈ s, d i < 24 → n i ≤ K*(d i)^2*X^4)
    (large : ∀ i ∈ s, 24 ≤ d i → n i ≤ K*(d i)^2*X) :
    (∑ i ∈ s, n i) ≤ K*(24*C+C^2)*X^7 := by
  classical
  have bound (i : ι) (hi : i ∈ s) :
      n i ≤ (K*24*X^4+K*(C*X^3)*X)*d i := by
    by_cases h : d i < 24
    · have h₀ : (d i)^2 ≤ 24*d i := by
        simpa only [pow_two] using Nat.mul_le_mul_right (d i) h.le
      calc
        _ ≤ K*(d i)^2*X^4 := small i hi h
        _ ≤ K*(24*d i)*X^4 := by gcongr
        _ = (K*24*X^4)*d i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · have h₀ : d i ≤ C*X^3 := (Finset.single_le_sum (f:=d) (fun j _ => Nat.zero_le (d j)) hi).trans degree
      calc
        _ ≤ K*(d i)^2*X := large i hi (by omega)
        _ ≤ K*((C*X^3)*d i)*X := by rw [pow_two]; gcongr
        _ = (K*(C*X^3)*X)*d i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  calc
    _ ≤ ∑ i ∈ s, (K*24*X^4+K*(C*X^3)*X)*d i := Finset.sum_le_sum bound
    _ ≤ (K*24*X^4+K*(C*X^3)*X)*(C*X^3) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ degree
    _ = _ := by ring

#print axioms affine_secants
#print axioms root_sections_affine
#print axioms isotropic_charts
#print axioms isotropic_complement
#print axioms finite_chart
#print axioms divisor_bookkeeping
#print axioms curve_sum_bound

end OMA.SemiMagicCubes.WholeSquareRarityMovingEuler
