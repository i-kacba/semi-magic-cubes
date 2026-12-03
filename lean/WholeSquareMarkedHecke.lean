import WholeSquarePivotDenominatorEscape

/-! Algebraic checks for the six-point level and the cubical pole lift. -/

namespace OMA.SemiMagicCubes.WholeSquareMarkedHecke

/-- Arithmetic of the scalar endomorphism at the Eisenstein prime. -/
theorem scalar_norm {R : Type*} [CommRing R] (w : R) (hw : w^2 + w + 1 = 0) :
    (1-w)*(1-w^2)=3 ∧ (1-w)^2 = -3*w := by
  constructor
  · linear_combination (w-2)*hw
  · linear_combination hw

/-- The noncentral block, with diagonal π in the middle coordinates, scales the
    hermitian pairing by three. Primed variables stand for the conjugates. -/
theorem paraunitary_pairing {R : Type*} [CommRing R] {p q : R} (h : p*q = 3)
    (a b c d a' b' c' d' : R) :
    (2*a-d)*(2*a'-d') + (p*b)*(q*b') + (p*c)*(q*c') - (2*d-a)*(2*d'-a') =
      3 * (a*a' + b*b' + c*c' - d*d') := by
  linear_combination (b*b'+c*c')*h

/-- The first/last-coordinate block has elementary divisors 1 and 3. -/
theorem block_coordinates {R : Type*} [CommRing R] (a u : R) :
    let d := 2*a-u
    let x := 2*a-d
    let y := 2*d-a
    (x, y+2*x) = (u, 3*a) := by
  dsimp
  congr 1 <;> ring

/-- A fixed-origin difference of a marked point and its deck translate belongs
    to a branch-anchored Abel image only at fixed points. `rigid` is the
    degree-two divisor rigidity on a nonhyperelliptic curve. -/
theorem marked_fixed_only {X A : Type*} [AddCommGroup A] (ρ : X → X)
    (injective : Function.Injective ρ) (j : X → A)
    (rigid : ∀ a b c d, j a + j b = j c + j d → (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    {p q r : X} (hr : ρ r = r) (h : j p - j (ρ p) = j q - j r) : ρ p = p := by
  have hdiv : j p + j r = j (ρ p) + j q := by
    calc
      j p + j r = (j p - j (ρ p)) + j (ρ p) + j r := by abel
      _ = _ := by rw [h]; abel
  rcases rigid _ _ _ _ hdiv with h₁ | h₂
  · exact h₁.1.symm
  · have eq : r = p := injective (hr.trans h₂.2)
    exact eq ▸ hr

/-- Riemann–Hurwitz forces a map of proper curves of equal genus at least two
    to have degree one. Here `e` is the nonnegative ramification degree. -/
theorem same_genus_degree (g d e : ℤ) (hg : 2 ≤ g) (hd : 1 ≤ d)
    (hurwitz : 2*g-2 = d*(2*g-2)+e) (he : 0 ≤ e) : d = 1 := by
  by_contra h
  have hd' : 1 ≤ d-1 := by omega
  have hp := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 2*g-2 by omega)
  nlinarith only [hp, hurwitz, he, hg]

/-- Testing symmetric coefficients on the signed triples used by the fifteen
    reduced reflections suffices. The last coordinate in each triple is 1. -/
theorem reflection_tests {F : Type*} [Field F] (hfour : (4 : F) ≠ 0)
    (A B C D E G H I J K : F)
    (q : F → F → F → F → F)
    (hq : ∀ a b c d, q a b c d = A*a^2+B*b^2+C*c^2+D*d^2+E*a*b+G*a*c+H*a*d+I*b*c+J*b*d+K*c*d)
    (hA : q 1 0 0 0 = 0) (hB : q 0 1 0 0 = 0) (hC : q 0 0 1 0 = 0)
    (hAB : ∀ a b, a^2=1 → b^2=1 → q a b 0 1=0)
    (hAC : ∀ a c, a^2=1 → c^2=1 → q a 0 c 1=0)
    (hBC : ∀ b c, b^2=1 → c^2=1 → q 0 b c 1=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ G=0 ∧ H=0 ∧ I=0 ∧ J=0 ∧ K=0 := by
  simp [hq] at hA hB hC
  have signs (u v w s : F) (pp : u+v+w+s=0) (pm : u-v+w-s=0)
      (mp : u-v-w+s=0) (mm : u+v-w-s=0) : u=0 ∧ v=0 ∧ w=0 ∧ s=0 := by
    have zero (x : F) (hx : 4*x=0) : x=0 := (mul_eq_zero.mp hx).resolve_left hfour
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply zero
    · linear_combination pp+pm+mp+mm
    · linear_combination pp-pm-mp+mm
    · linear_combination pp+pm-mp-mm
    · linear_combination pp-pm+mp-mm
  have hab (a b : F) (ha : a^2=1) (hb : b^2=1) : D+E*a*b+H*a+J*b=0 := by
    simpa [hq,hA,hB,hC] using hAB a b ha hb
  have hac (a c : F) (ha : a^2=1) (hc : c^2=1) : D+G*a*c+H*a+K*c=0 := by
    simpa [hq,hA,hB,hC] using hAC a c ha hc
  have hbc (b c : F) (hb : b^2=1) (hc : c^2=1) : D+I*b*c+J*b+K*c=0 := by
    simpa [hq,hA,hB,hC] using hBC b c hb hc
  obtain ⟨hD,hE,hH,hJ⟩ := signs D E H J
    (by simpa using hab 1 1 (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hab 1 (-1) (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hab (-1) 1 (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hab (-1) (-1) (by norm_num) (by norm_num))
  obtain ⟨_,hG,_,hK⟩ := signs D G H K
    (by simpa using hac 1 1 (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hac 1 (-1) (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hac (-1) 1 (by norm_num) (by norm_num))
    (by simpa [sub_eq_add_neg] using hac (-1) (-1) (by norm_num) (by norm_num))
  have hI := hbc 1 1 (by norm_num) (by norm_num)
  simp [hA,hB,hC,hD,hE,hG,hH,hJ,hK] at hI ⊢
  exact hI

/-- Cubeness of the anchored rectangle reading detects the corner
    once its three anchored values are known nonzero cubes. -/
theorem rectangle_cube_iff {K : Type*} [Field K] (a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ x : K, a^3*d/(b^3*c^3) = x^3) ↔ ∃ x : K, d = x^3 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x*b*c/a, ?_⟩
    rw [div_pow,mul_pow,mul_pow]
    field_simp [ha,hb,hc] at hx ⊢
    linear_combination hx
  · rintro ⟨x, rfl⟩
    exact ⟨a*x/(b*c), by rw [div_pow,mul_pow,mul_pow]⟩

theorem pole_ratio {K : Type*} [Field K] (z s₀ s t₀ t : K)
    (h₁ : z-s ≠ 0) (h₂ : z-t ≠ 0) (h₃ : z-s₀ ≠ 0) (h₄ : z-t₀ ≠ 0)
    (h₅ : s₀-t₀ ≠ 0) :
    (1/(z-s)-1/(z-t))/(1/(z-s₀)-1/(z-t₀)) =
      (s-t)/(s₀-t₀) * ((z-s₀)/(z-s)) * ((z-t₀)/(z-t)) := by
  have hne : 1/(z-s₀)-1/(z-t₀) ≠ 0 := by
    rw [div_sub_div _ _ h₃ h₄]
    apply div_ne_zero _ (mul_ne_zero h₃ h₄)
    intro hz
    apply h₅
    linear_combination hz
  field_simp [h₁,h₂,h₃,h₄,h₅,hne]
  ring

/-- The diagonal character of the four pole radicals yields the sextic quotient. -/
theorem sextic_quotient {K : Type*} [Field K] (a b c d e f k l m n R S T U : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hR : R^3 = k*a/b) (hS : S^3 = l*a/c) (hT : T^3 = m*d/e) (hU : U^3 = n*d/f) :
    ((a*d)/(R*S*T*U))^3 = a*b*c*d*e*f/(k*l*m*n) := by
  simp only [div_pow,mul_pow,hR,hS,hT,hU]
  field_simp [ha,hb,hc,hd,he,hf,hk,hl,hm,hn]

def inertia {K : Type*} [Sub K] (a b c d e f : K) : Fin 4 → K :=
  ![a-b,a-c,d-e,d-f]

/-- Every dependence of the six inertia vectors respects the two triples. -/
theorem inertia_relations {K : Type*} [AddGroup K] (a b c d e f : K) :
    inertia a b c d e f = 0 ↔ (a=b ∧ a=c) ∧ (d=e ∧ d=f) := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [inertia,sub_eq_zero] using congrFun h (0 : Fin 4)
    · simpa [inertia,sub_eq_zero] using congrFun h (1 : Fin 4)
    · simpa [inertia,sub_eq_zero] using congrFun h (2 : Fin 4)
    · simpa [inertia,sub_eq_zero] using congrFun h (3 : Fin 4)
  · rintro ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    funext i
    fin_cases i <;> simp [inertia]

open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareMovingUnits (rawRoot)

theorem ellipse_mark (i j : Fin 3) :
    (ellipse 123 i 0 : ℤ) - (ellipse 123 0 0 - ellipse 123 0 j) = ellipse 123 i j := by
  have h := WholeSquarePivotDenominatorEscape.additive 123 i j
  linarith

theorem eight_but_not_nine :
    (∀ i j : Fin 3, (i,j) ≠ (2,2) → ∃ x : ℤ, ellipse 123 i j = x^3) ∧
      ¬ ∃ x : ℚ, (ellipse 123 2 2 : ℚ) = x^3 := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact ⟨_, rfl⟩ | exact False.elim (h rfl)
  · exact WholeSquarePivotDenominatorEscape.ninth_non_rational (by decide +kernel)

theorem second_pole_loses_cube :
    let z := ellipse 123 2 0 + 1
    ¬ ∃ r : ℚ, ((z - ellipse 123 0 0 : ℤ) : ℚ) /
      ((z - ellipse 123 1 0 : ℤ) : ℚ) = r^3 := by
  intro z ⟨r, hr⟩
  let a := z - ellipse 123 0 0
  let b := z - ellipse 123 1 0
  change (a : ℚ)/(b : ℚ) = r^3 at hr
  have hb : (b : ℚ) ≠ 0 := by decide +kernel
  apply OMA.WitnessTripleContact.not_rat_cube_of_zmod (p := 31) (M := a*b^2)
      (by decide +kernel)
  refine ⟨r*(b : ℚ), ?_⟩
  push_cast
  rw [mul_pow]
  field_simp [hb] at hr
  linear_combination (b : ℚ)^2 * hr

#print axioms scalar_norm
#print axioms paraunitary_pairing
#print axioms block_coordinates
#print axioms marked_fixed_only
#print axioms same_genus_degree
#print axioms reflection_tests
#print axioms rectangle_cube_iff
#print axioms pole_ratio
#print axioms sextic_quotient
#print axioms inertia_relations
#print axioms ellipse_mark
#print axioms eight_but_not_nine
#print axioms second_pole_loses_cube

end OMA.SemiMagicCubes.WholeSquareMarkedHecke
