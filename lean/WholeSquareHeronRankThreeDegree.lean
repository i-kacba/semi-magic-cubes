import WholeSquareHeronRankThree

/-! The critical-contact Gauss jet and the absolute rank-three degree budget. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankThreeDegree

/-- The order-two coefficient for tangent logs uses weights 1 and 2.
The secant logs have weights 1/2 and 1/3 on the respective corrections. -/
theorem conic_secant_jet {F : Type*} [Field F] [CharZero F] {q b : F}
    (tangent : q+2*b=0) (secant : q/4+2*b/3=0) : q=0 := by
  linear_combination 4*tangent-12*secant

/-- A direction tangent to a smooth conic and itself on the conic is
radial. This is the standard conic on the chart v₀ ≠ 0. -/
theorem conic_tangent_radial {F : Type*} [Field F] [CharZero F]
    {v₀ v₁ v₂ w₀ w₁ w₂ : F} (v : v₀*v₂-v₁^2=0) (w : w₀*w₂-w₁^2=0)
    (t : v₀*w₂+v₂*w₀-2*v₁*w₁=0) (h : v₀≠0) :
    v₀*w₁=v₁*w₀ ∧ v₀*w₂=v₂*w₀ := by
  have sq : (v₀*w₁-v₁*w₀)^2=0 := by
    linear_combination -v₀^2*w-w₀^2*v+v₀*w₀*t
  have first : v₀*w₁-v₁*w₀=0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) sq
  have second : v₀*(v₀*w₂-v₂*w₀)=0 := by
    linear_combination v₀*t+2*v₁*first-2*w₀*v
  exact ⟨sub_eq_zero.mp first, sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left h)⟩

/-- The two normalized Cayley units are inverse after changing the
sign of the log. Their first regular cubic coefficients agree. -/
theorem flex_regular_sign {a b : ℚ} (positive : a=4) (inverse : -a+b=0) :
    b=4 := by linarith

/-- In the split case the same-sign Cayley ratios have a common
constant term. The first regular term imposes this nonzero cubic
on the tangent ratio. -/
theorem split_cubic_jet {F : Type*} [Field F] [CharZero F]
    {a c e d u v z w : F} (left : z=4*(a^3-c^3)*u^3)
    (right : w=4*(e^3-d^3)*v^3) (ratio : z=w) :
    (a^3-c^3)*u^3=(e^3-d^3)*v^3 := by
  have eq : (4:F)*((a^3-c^3)*u^3-(e^3-d^3)*v^3)=0 := by
    linear_combination -left+right+ratio
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))

/-- The rank-three fixed-branch caps bound the common-character
degrees in stabilizer orders two, three and six. S is measured in
sixths. -/
theorem gauss_caps {dTwo dThree dSix sTwo sThree sSix bTwo bThree bSix : ℕ}
    (two : sTwo ≤ 3 * 198) (three : sThree ≤ 4 * 243)
    (six : sSix ≤ 3 * bTwo + 4 * bThree + 5 * bSix)
    (fixTwo : 3 * bTwo + bSix ≤ 198) (fixThree : 2 * bThree + bSix ≤ 243)
    (fixSix : bSix ≤ 9)
    (gaussTwo : 6 * dTwo ≤ sTwo) (gaussThree : 6 * dThree ≤ sThree)
    (gaussSix : 6 * dSix ≤ sSix) :
    dTwo ≤ 99 ∧ dThree ≤ 162 ∧ dSix ≤ 117 := by omega

/-- A mixed pole contact is paid by its extremal mark logs and one
nonconstant phase-adjusted pair sum of ramification at least two. -/
theorem mixed_contact_charge {k u v rP rPair : ℕ} (uPos : 0<u)
    (weight : k≤18*u+6*v) (pole : u-1≤rP)
    (flex : 0<v → (u-1)+(v-1)≤rP) (pair : 2≤rPair) :
    k≤18*rP+12*rPair := by
  by_cases hv : 0<v
  · have paid := flex hv
    omega
  · omega

/-- Without a pole, a higher flex order already pays the contact. -/
theorem higher_flex_charge {k order rP : ℕ} (large : 2≤order)
    (weight : k≤6*order) (ramification : order-1≤rP) : k≤12*rP := by omega

/-- Every permutation costs at most six Gauss degrees. This includes
both flex orientations, all phases, and all lifts in the common orbit. -/
theorem critical_permutation_budget {h dg above below : ℕ}
    (pullback : above=h*below) (contacts : below≤36*dg) :
    above≤36*h*dg := by
  calc
    above = h*below := pullback
    _ ≤ h*(36*dg) := Nat.mul_le_mul_left h contacts
    _ = 36*h*dg := by ring

/-- This is the absolute degree budget from the nine mark maps, the
fifty-four pair-sum maps and the Gauss count of critical contacts. -/
theorem degree_caps {h d dg r : ℕ}
    (order : h=2 ∨ h=3 ∨ h=6)
    (r₂ : h=2 → r≤198) (r₃ : h=3 → r≤486) (r₆ : h=6 → r≤702)
    (dg₂ : h=2 → dg≤99) (dg₃ : h=3 → dg≤162) (dg₆ : h=6 → dg≤117)
    (budget : 12*h*d≤54+810*r+216*h*dg) :
    (h=2 → d≤8466) ∧ (h=3 → d≤13852) ∧ (h=6 → d≤10004) ∧ h*d≤60024 := by
  rcases order with hh | hh | hh <;> subst h
  · have hr := r₂ rfl
    have hg := dg₂ rfl
    omega
  · have hr := r₃ rfl
    have hg := dg₃ rfl
    omega
  · have hr := r₆ rfl
    have hg := dg₆ rfl
    omega

/-- The projective abscissae bound each elliptic-map degree. -/
theorem mark_degree_cap {h d u : ℕ} (root : h*d≤60024) (mark : u≤2*(h*d)) :
    u≤120048 := by omega

/-- The rank-three Plücker lattice has covolume greater than one,
so Hadamard bounds each integer by the cube of the largest length. -/
theorem plucker_box {n : ℕ} (volume : n^2≤120048^3) : n<42000000 := by
  by_contra! h
  have hv : (42000000:ℕ)^2≤n^2 := Nat.pow_le_pow_left h 2
  exact (not_le_of_gt (by norm_num : (120048:ℕ)^3<42000000^2)) (hv.trans volume)

#print axioms conic_secant_jet
#print axioms conic_tangent_radial
#print axioms flex_regular_sign
#print axioms split_cubic_jet
#print axioms gauss_caps
#print axioms mixed_contact_charge
#print axioms higher_flex_charge
#print axioms critical_permutation_budget
#print axioms degree_caps
#print axioms mark_degree_cap
#print axioms plucker_box
end OMA.SemiMagicCubes.WholeSquareHeronRankThreeDegree
