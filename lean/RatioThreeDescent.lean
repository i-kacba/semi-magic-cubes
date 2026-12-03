import RatioThreeTripling
import RectangleQuotientRankFactorization

/-!
# The complete 3-isogeny descent on `E : Y² = X³ + (3X + 36)²`

`E` is the curve of `RectangleQuotient.PositivePoint 3 1`, with Mathlib's group law on
`WeierstrassCurve.Affine.Point`. Let `T = (0, 36)` and `φ : E → E' = E/⟨T⟩`. The cover
`H₁ : t³ − v³ − 6tvw = 72w³` is `E'`, and `φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`.

* **(S1) φ̂-descent** (`delta_class`): for every rational point with `x ≠ 0`,
  `δ = y − 3x − 36 = 3^i U³`. Coprimality of `y ∓ (3x + 36)` handles `p ≥ 5`; the local
  condition at 2 handles `p = 2` (`delta_val`); `rat_cube` converts valuations to cubes.
  `add_T` gives `δ(P + T) x³ = −5184 δ(P)`, so translation by `T` moves the class by `3`.
* **(S2) φ-descent** (`class54`, `local3`): a primitive point of `H₁` with `w ≠ 0` has
  `L₁ = (v − 2w) + (t + v)ζ = s ζ^k (√−3)^j γ³` in `ℤ[ζ]`, by unique factorization with only
  the primes `2` and `λ`, since `L₀ L₁ L̄₁ = 64w³`. The 3-adic condition, i.e. the curve
  modulo 27 and a mod-3 logarithm, forces `k = 0`. This reuses
  `RectangleQuotientRankFactorization`'s Eisenstein toolkit.
* **The cycle in Mathlib's group law** (`triple_of_trivial_class`, `third_of_cube`): from
  `L₁ = s (√−3)^j γ³` the `D₁`-point `(F, G) = (−1)^j s N(γ) (√−3)^j γ` gives
  `Q = (−72w/ℓ, −108F/ℓ) ∈ E(ℚ)`, and `3Q` has abscissa `tv/w²`. This is the polynomial
  identity `composite` modulo `D₁`. Hence a point with trivial `δ` is `±3Q`.
* `weak3 : Weak3`. With the proved termination (`RatioThreeTripling.divisible_eq_zero`) this
  gives `rational_points` (`E(ℚ) = {0, (0, ±36)}`), `no_positivePoint` and the unconditional
  `grid_ratio_three`.
-/

namespace OMA.SemiMagicCubes.RatioThreeDescent

open WeierstrassCurve WeierstrassCurve.Affine RatioThreeTripling RectangleQuotientRankDual
  NumberField

/-! ## The cover `H₁` and the dual descent element -/

/-- The descent element `L₁ = (v − 2w) + (t + v)ζ` of `H₁ : t³ − v³ − 6tvw = 72w³`. -/
def L54 (t v w : ℤ) : ℤ × ℤ := (v - 2 * w, t + v)

/-- `L₀ · N(L₁) = 64 w³ + H₁(t, v, w)`, `L₀ = t − v − 2w`. -/
theorem norm_L54 (t v w : ℤ) :
    (t - v - 2 * w) * znorm (L54 t v w) =
      64 * w ^ 3 + (t ^ 3 - v ^ 3 - 6 * t * v * w - 72 * w ^ 3) := by
  simp only [znorm, L54]; ring

/-- The candidate classes `ζ^k (√−3)^j`. -/
def e54 (k : Fin 3) (j : Fin 2) : ℤ × ℤ := zmul (zpowζ k) (sqrt3pow j)

/-! ## Division by `φ`: the cubic model `D₁` of `E` -/

/-- `D₁ : (3F²G − 3FG² − 2(F³ + G³ − 3FG²)) − 6N(F, G)M − 64M³ = 0`, a cubic model of `E`. -/
def D1 (F G M : ℚ) : ℚ :=
  (3 * F ^ 2 * G - 3 * F * G ^ 2 - 2 * (F ^ 3 + G ^ 3 - 3 * F * G ^ 2)) -
    6 * (F ^ 2 - F * G + G ^ 2) * M - 64 * M ^ 3

/-- The `D₁`-point `(F, G) = (−1)^j s N(γ) (√−3)^j γ` attached to `L₁ = s (√−3)^j γ³`. -/
def F54 (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) : ℤ := (-1) ^ (j : ℕ) * s * znorm γ * (zmul (sqrt3pow j) γ).1

def G54 (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2) : ℤ := (-1) ^ (j : ℕ) * s * znorm γ * (zmul (sqrt3pow j) γ).2

/-- `D₁(F, G, w) = H₁(t, v, w)`, and `Γ³ = N(Γ) L₁` for `Γ = F + Gζ`. -/
theorem D1_eq {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L54 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    D1 (F54 s γ j) (G54 s γ j) w = t ^ 3 - v ^ 3 - 6 * t * v * w - 72 * w ^ 3 ∧
      zcube (F54 s γ j, G54 s γ j) = zsmul (znorm (F54 s γ j, G54 s γ j)) (L54 t v w) := by
  have h1 : v - 2 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 2 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      2 * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L54, Prod.mk.injEq]
      constructor <;> ring
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L54, Prod.mk.injEq]
      constructor <;> ring
  · omega

/-- On `D₁`, `ℓ = F − 2G + 2M` vanishes only with `M`. -/
theorem ell_ne_zero {F G M : ℚ} (hD : D1 F G M = 0) (hM : M ≠ 0) : F - 2 * G + 2 * M ≠ 0 := by
  intro hl
  have hF : F = 2 * G - 2 * M := by linarith
  rw [hF] at hD
  have : -72 * M ^ 3 = 0 := by rw [← hD]; simp only [D1]; ring
  exact hM (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith))

/-- `X = −72M/ℓ`, `Y = −108F/ℓ` is a point of `E`. -/
theorem E_point {F G M : ℚ} (hD : D1 F G M = 0) (hl : F - 2 * G + 2 * M ≠ 0) :
    (-108 * F / (F - 2 * G + 2 * M)) ^ 2 = f (-72 * M / (F - 2 * G + 2 * M)) := by
  set l := F - 2 * G + 2 * M with hldef
  set X := -72 * M / l with hXdef
  set Y := -108 * F / l with hYdef
  have hX : l * X = -72 * M := by rw [hXdef]; field_simp
  have hY : l * Y = -108 * F := by rw [hYdef]; field_simp
  have h1 : l ^ 3 * (Y ^ 2 - f X) = 0 := by
    have e : l ^ 3 * (Y ^ 2 - f X) = l * (l * Y) ^ 2 - (l * X) ^ 3 -
        l * (3 * (l * X) + 36 * l) ^ 2 := by simp only [f]; ring
    rw [e, hX, hY, hldef]
    simp only [D1] at hD
    linear_combination (-5184 : ℚ) * hD
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hl)
  linear_combination h2

/-- `ℓ⁹ φ₃(−72M/ℓ)`. -/
def PhiH (M l : ℚ) : ℚ :=
  (-72 * M) ^ 9 - 2592 * (-72 * M) ^ 7 * l ^ 2 - 139968 * (-72 * M) ^ 6 * l ^ 3 -
    1119744 * (-72 * M) ^ 5 * l ^ 4 - 6718464 * (-72 * M) ^ 4 * l ^ 5 +
    161243136 * (-72 * M) ^ 3 * l ^ 6 + 2902376448 * (-72 * M) ^ 2 * l ^ 7 +
    34828517376 * (-72 * M) * l ^ 8 + 139314069504 * l ^ 9

/-- `ℓ⁴ ψ₃(−72M/ℓ)`. -/
def PsiH (M l : ℚ) : ℚ := 3 * (-72 * M) * (-72 * M + 12 * l) * ((-72 * M) ^ 2 + 432 * l ^ 2)

theorem phi3_div {M l : ℚ} (hl : l ≠ 0) : phi3 (-72 * M / l) = PhiH M l / l ^ 9 := by
  rw [eq_div_iff (pow_ne_zero 9 hl)]
  set x := -72 * M / l with hxdef
  have hx : x * l = -72 * M := by rw [hxdef]; field_simp
  simp only [phi3, PhiH]
  rw [← hx]; ring

theorem psi3_div {M l : ℚ} (hl : l ≠ 0) : psi3 (-72 * M / l) = PsiH M l / l ^ 4 := by
  rw [eq_div_iff (pow_ne_zero 4 hl)]
  set x := -72 * M / l with hxdef
  have hx : x * l = -72 * M := by rw [hxdef]; field_simp
  simp only [psi3, PsiH]
  rw [← hx]; ring

/-- **φ̂ ∘ φ = [3]** on `D₁`, in abscissas: with `Γ = F + Gζ`, `N = N(Γ)`, `Γ³ = c₁ + c₂ζ`,
`φ(F : G : M) = (c₂ − c₁ − 2MN : c₁ + 2MN : MN)` and `x(3Q) = φ₃/ψ₃²` equals `tv/w²`. -/
theorem composite {F G M : ℚ} (hD : D1 F G M = 0) (hl : F - 2 * G + 2 * M ≠ 0) :
    phi3 (-72 * M / (F - 2 * G + 2 * M)) * (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      psi3 (-72 * M / (F - 2 * G + 2 * M)) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          2 * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 2 * M * (F ^ 2 - F * G + G ^ 2)) := by
  have key : PhiH M (F - 2 * G + 2 * M) * (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      (F - 2 * G + 2 * M) * PsiH M (F - 2 * G + 2 * M) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          2 * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 2 * M * (F ^ 2 - F * G + G ^ 2)) := by
    simp only [D1] at hD
    simp only [PhiH, PsiH]
    linear_combination (-696570347520*M^2*F^10+(11005811490816*M^2*G-1671768834048*M^3)*F^9+(-74393713115136*M^2*G^2+22568879259648*M^3*G)*F^8+(276677742034944*M^2*G^3-127890315804672*M^3*G^2+115909305827328*M^5)*F^7+(-595567647129600*M^2*G^4+386178600665088*M^3*G^3-1248254062755840*M^5*G+427972821516288*M^6)*F^6+(663692227117056*M^2*G^5-631928619270144*M^3*G^4+5456653474332672*M^5*G^2-3691265585577984*M^6*G+320979616137216*M^7)*F^5+(-65198984527872*M^2*G^6+421285746180096*M^3*G^5-12446876225765376*M^5*G^3+12678694837420032*M^6*G^2-2246857312960512*M^7*G+570630428688384*M^8)*F^4+(-829197341687808*M^2*G^7+280857164120064*M^3*G^6+15959819802378240*M^5*G^4-22254586718846976*M^6*G^3+6098612706607104*M^7*G^2-1141260857376768*M^8*G)*F^3+(1076619129126912*M^2*G^8-722204136308736*M^3*G^7-11876245797076992*M^5*G^5+21826613897330688*M^6*G^4-8345470019567616*M^7*G^3+1711891286065152*M^8*G^2)*F^2+(-579546529136640*M^2*G^9+481469424205824*M^3*G^8+5492317876125696*M^5*G^6-12839184645488640*M^6*G^5+6419592322744320*M^7*G^4-1141260857376768*M^8*G^3)*F+(115909305827328*M^2*G^10-106993205379072*M^3*G^9-1569233678893056*M^5*G^7+4279728215162880*M^6*G^6-2567836929097728*M^7*G^5+570630428688384*M^8*G^4)) * hD
  rw [phi3_div hl, psi3_div hl, div_pow, ← pow_mul]
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (pow_ne_zero _ hl) (pow_ne_zero _ hl)]
  linear_combination (F - 2 * G + 2 * M) ^ 8 * key

/-- Off the 3-torsion, `ψ₃(x) ≠ 0` and `y ≠ 0`. -/
theorem psi3_f_ne_zero {x y : ℚ} (heq : y ^ 2 = f x) (hx0 : x ≠ 0) : psi3 x ≠ 0 ∧ f x ≠ 0 := by
  have hNx := N_pos hx0
  by_cases hbig : 1 ≤ padicNorm 3 x
  · obtain ⟨hf, hψ, -⟩ := big_case hbig
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, padicNorm.zero] at hψ; have := pow_pos hNx 4; linarith
    · rw [h0, padicNorm.zero] at hf; have := pow_pos hNx 3; linarith
  · obtain ⟨-, hf, hψ, -⟩ := small_case heq hx0 (not_le.mp hbig)
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, padicNorm.zero] at hψ; linarith [div_pos hNx (by norm_num : (0:ℚ) < 243)]
    · rw [h0, padicNorm.zero] at hf; norm_num at hf

/-- The tripling formula for every affine point off the 3-torsion. -/
theorem triple_of_ne_zero {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ x' * psi3 x ^ 2 = phi3 x := by
  have heq : y ^ 2 = f x := (RatioThreeTripling.equation_iff x y).mp h.1
  have key := psi3_f_ne_zero heq hx0
  have hy : y ≠ 0 := by rintro rfl; exact key.2 (by rw [← heq]; ring)
  exact triple_some h hy key.1

/-- **A trivial φ-class gives a third.** If a point of `H₁` with `w ≠ 0` has
`L₁ = s (√−3)^j γ³`, there is `Q ∈ E(ℚ)` whose triple `3Q` (Mathlib's group law) has abscissa
`tv/w²`, the abscissa of `φ̂(t : v : w)`. -/
theorem triple_of_trivial_class {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3) (hw : w ≠ 0)
    (hdec : L54 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    ∃ (xQ yQ : ℚ) (hQ : E.toAffine.Nonsingular xQ yQ) (x' y' : ℚ)
      (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some xQ yQ hQ = Point.some x' y' h' ∧ x' * (w : ℚ) ^ 2 = t * v := by
  obtain ⟨hD, hcube⟩ := D1_eq hdec
  set F : ℤ := F54 s γ j
  set G : ℤ := G54 s γ j
  have hDq : D1 F G w = 0 := by
    have h0 : (t : ℚ) ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3 := by exact_mod_cast hH
    rw [hD]; linarith
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hl := ell_ne_zero hDq hwq
  -- `N(Γ) ≠ 0`: otherwise `Γ = 0`, `L₁ = 0` and `w = 0`
  have hN : (znorm (F, G) : ℚ) ≠ 0 := by
    intro h0
    have hz : znorm (F, G) = 0 := by exact_mod_cast h0
    have hΓ := znorm_eq_zero hz
    simp only [Prod.mk.injEq] at hΓ
    rw [hΓ.1, hΓ.2] at hl
    have : 2 * (w : ℚ) ≠ 0 := by simpa using hl
    -- `Γ = 0` forces `F = G = 0`, so `D₁ = −64 w³ = 0`
    rw [hΓ.1, hΓ.2] at hDq
    simp only [D1] at hDq
    push_cast at hDq
    apply hwq
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith)
  have hP := E_point hDq hl
  have hQ := nonsingular_of hP
  have hx0 : -72 * (w : ℚ) / (F - 2 * G + 2 * w) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hwq) hl
  obtain ⟨x', y', h', he, hx'⟩ := triple_of_ne_zero hQ hx0
  refine ⟨_, _, hQ, x', y', h', he, ?_⟩
  have hc := composite hDq hl
  -- `Γ³ = N L₁` gives the two factors `N t` and `N v`
  have c1 : ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) = (znorm (F, G) : ℚ) * (v - 2 * w) := by
    have := congrArg Prod.fst hcube
    simp only [zcube, zmul, zsmul, L54] at this
    rw [show ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) =
      ((F * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ) by push_cast; ring, this]
    push_cast; ring
  have c2 : (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) = (znorm (F, G) : ℚ) * (t + v) := by
    have := congrArg Prod.snd hcube
    simp only [zcube, zmul, zsmul, L54] at this
    rw [show (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) =
      ((F * (F * G + G * F - G * G) + G * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ)
        by push_cast; ring, this]
    push_cast; ring
  have hNq : (znorm (F, G) : ℚ) = (F : ℚ) ^ 2 - F * G + G ^ 2 := by simp [znorm]
  rw [c1, c2, ← hNq] at hc
  have hψ : psi3 (-72 * (w : ℚ) / (F - 2 * G + 2 * w)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (psi3_f_ne_zero hP hx0).1
  have : (x' * (w : ℚ) ^ 2 - t * v) * (psi3 (-72 * (w : ℚ) / (F - 2 * G + 2 * w)) ^ 2 *
      (znorm (F, G) : ℚ) ^ 2) = 0 := by
    rw [← hx'] at hc; linear_combination hc
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 (mul_ne_zero hψ (pow_ne_zero 2 hN))

/-! ## The φ-class in `ℤ[ζ]`: only the primes `2` and `λ` -/

section Eisenstein

open RectangleQuotientRankFactorization

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [IsCyclotomicExtension {3} ℚ K] in
lemma prod_eq54 {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3) :
    ((t : 𝓞 K) - v - 2 * w) * (ev (η : 𝓞 K) (L54 t v w) * ev ((η : 𝓞 K) ^ 2) (L54 t v w)) =
      64 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (eta_rel hζ)]
  have h : (t - v - 2 * w) * znorm (L54 t v w) = 64 * w ^ 3 := by
    linear_combination norm_L54 t v w + hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_L54 (t v w : ℤ) {z : 𝓞 K} :
    ev z (L54 t v w) = ((v : 𝓞 K) - 2 * w) + ((t : 𝓞 K) + v) * z := by
  simp only [ev, L54]; push_cast; ring

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- No prime `z ∤ 6` divides two of `ℓ₀ = T − V − 2W`, `X = L₁(η)`, `X̄ = L₁(η²)`. -/
lemma support54 {T V W z : 𝓞 K} (hz : Prime z) (h2 : ¬ z ∣ 2) (h3 : ¬ z ∣ 3)
    (hprod : (T - V - 2 * W) * (((V - 2 * W) + (T + V) * η) *
      ((V - 2 * W) + (T + V) * η ^ 2)) = 64 * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ (V - 2 * W) + (T + V) * η ∧ z ∣ T - V - 2 * W) ∧
    ¬ (z ∣ (V - 2 * W) + (T + V) * η ∧ z ∣ (V - 2 * W) + (T + V) * η ^ 2) ∧
    ¬ (z ∣ T - V - 2 * W ∧ z ∣ (V - 2 * W) + (T + V) * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have hrel := eta_rel hζ
  have hκ : ¬ z ∣ 64 := fun h => h2 (hz.dvd_of_dvd_pow (n := 6) (by norm_num at h ⊢; exact h))
  have hW : ∀ y, z ∣ y → y ∣ 64 * W ^ 3 → z ∣ W := fun y hy hyk =>
    hz.dvd_of_dvd_pow ((hz.dvd_or_dvd (hy.trans hyk)).resolve_left hκ)
  have hfin : z ∣ T → z ∣ V → z ∣ W → False := fun h1 h2' h3' =>
    hz.not_isUnit (isUnit_of_dvd_one (by
      rw [← hbez]; exact dvd_add (dvd_add (h1.mul_left a) (h2'.mul_left b)) (h3'.mul_left c)))
  have hsq : ∀ y : 𝓞 K, y * y = -3 → z ∣ y → False := fun y hy hzy => h3 (by
    have e : (3 : 𝓞 K) = -(y * y) := by rw [hy, neg_neg]
    rw [e]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hzy y))
  refine ⟨fun ⟨hX, hA⟩ => ?_, fun ⟨hX, hY⟩ => ?_, fun ⟨hA, hY⟩ => ?_⟩
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 2 * W) + 2 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η) = ((V - 2 * W) + (T + V) * η) - (T - V - 2 * W) * η +
          2 * W * (1 - η) := by ring
      have h1 : z ∣ V * (1 + 2 * η) := by
        rw [e]; exact dvd_add (dvd_sub hX (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'
  · have hW' := hW _ hX ⟨(T - V - 2 * W) * ((V - 2 * W) + (T + V) * η ^ 2), by
      rw [← hprod]; ring⟩
    have hS : z ∣ T + V := by
      have e : (T + V) * (η - η ^ 2) =
          ((V - 2 * W) + (T + V) * η) - ((V - 2 * W) + (T + V) * η ^ 2) := by ring
      have h1 : z ∣ (T + V) * (η - η ^ 2) := by rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination ((η : 𝓞 K) ^ 2 - 3 * η + 3) * hrel) h1).elim
    have hV : z ∣ V := by
      have e : V = ((V - 2 * W) + (T + V) * η) + 2 * W - (T + V) * η := by ring
      rw [e]; exact dvd_sub (dvd_add hX (hW'.mul_left _)) (hS.mul_right _)
    have hT : z ∣ T := by
      have e : T = (T + V) - V := by ring
      rw [e]; exact dvd_sub hS hV
    exact hfin hT hV hW'
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 2 * W) + 2 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η ^ 2) = ((V - 2 * W) + (T + V) * η ^ 2) -
          (T - V - 2 * W) * η ^ 2 + 2 * W * (1 - η ^ 2) := by ring
      have h1 : z ∣ V * (1 + 2 * η ^ 2) := by
        rw [e]; exact dvd_add (dvd_sub hY (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * ((η : 𝓞 K) ^ 2 - η + 1) * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- `3 = −η² λ²`. -/
lemma three_eq_lam : (3 : 𝓞 K) = -((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1) ^ 2 := by
  linear_combination ((η : 𝓞 K) - 2) * eta_cube hζ + eta_rel hζ

/-- **The cube part of `X = L₁(η)`**: `X = 2^a λ^b d³ u` with `u` a unit. -/
theorem cube_part54 {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3) (hw : w ≠ 0) :
    ∃ (n₁ n₂ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K),
      ev (η : 𝓞 K) (L54 t v w) = 2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂ * (d ^ 3 * u) := by
  have hprod := prod_eq54 hζ hH
  have hprod' := hprod
  simp only [ev_L54] at hprod'
  set X := ev (η : 𝓞 K) (L54 t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L54 t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 2 * w with hAdef
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hW0) hprod.symm
  have i2 : Irreducible (2 : 𝓞 K) := by
    simpa using irreducible_inert hζ Nat.prime_two (by norm_num)
  have il := lam_irreducible hζ
  obtain ⟨n₁, G₁, h₁, e₁⟩ := WfDvdMonoid.max_power_factor' hX0 i2.not_isUnit
  have g₁ : G₁ ≠ 0 := by rintro rfl; exact hX0 (by rw [e₁, mul_zero])
  obtain ⟨n₂, G, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' g₁ il.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact g₁ (by rw [e₂, mul_zero])
  have c₁ : G ∣ G₁ := Dvd.intro_left _ e₂.symm
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  have hXB : X = (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂) * G := by rw [e₁, e₂]; ring
  -- the primes of `G` avoid `2` and `3`
  have noBad : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 2 ∧ ¬ z ∣ 3 := by
    intro z hz hzG
    refine ⟨fun h => h₁ ?_, fun h => h₂ ?_⟩
    · exact (hz.irreducible.associated_of_dvd i2 h).symm.dvd.trans (hzG.trans c₁)
    · rw [three_eq_lam hζ] at h
      rcases hz.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (IsUnit.neg (IsUnit.pow 2
          (IsUnit.of_mul_eq_one ((η : 𝓞 K) ^ 2) (by linear_combination eta_cube hζ))))) hz.not_isUnit
      · exact (hz.irreducible.associated_of_dvd il (hz.dvd_of_dvd_pow h)).symm.dvd.trans hzG
  have c2 : IsCoprime G 2 := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG h2 =>
    (noBad z hz hzG).1 h2
  have cl : IsCoprime G ((η : 𝓞 K) - 1) := isCoprime_of_prime_dvd (fun h => hG h.1)
    fun z hz hzG hzl => (noBad z hz hzG).2 (hzl.trans ⟨-((η : 𝓞 K) ^ 2) * ((η : 𝓞 K) - 1), by
      rw [three_eq_lam hζ]; ring⟩)
  obtain ⟨a, b, c, habc⟩ := primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b, c, by exact_mod_cast habc⟩
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA => by
    obtain ⟨n1, -, -⟩ := support54 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2 hprod' hbez
    exact n1 ⟨by rw [← ev_L54]; exact hzG.trans c₀, hzA⟩
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY => by
    obtain ⟨-, n2, -⟩ := support54 hζ hz (noBad z hz hzG).1 (noBad z hz hzG).2 hprod' hbez
    exact n2 ⟨by rw [← ev_L54]; exact hzG.trans c₀, by rw [← ev_L54]; exact hzY⟩
  have cB : IsCoprime G (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂) := c2.pow_right.mul_right cl.pow_right
  have c64 : IsCoprime G ((64 : 𝓞 K) ^ 2) := by
    have : (64 : 𝓞 K) ^ 2 = 2 ^ 12 := by norm_num
    rw [this]; exact c2.pow_right
  have hcube : G * (A * Y * (2 ^ n₁ * ((η : 𝓞 K) - 1) ^ n₂) * (64 : 𝓞 K) ^ 2) =
      ((64 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (64 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right c64) hcube
  exact ⟨n₁, n₂, u, d, by rw [hXB, hd]⟩

include hζ in
/-- The φ-class of a primitive point of `H₁`: `L₁ = s ζ^k (√−3)^j γ³`. -/
theorem class54_aux {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (j : Fin 2),
      L54 t v w = zsmul s (zmul (e54 k j) (zcube γ)) := by
  obtain ⟨n₁, n₂, u, e, he⟩ := cube_part54 hζ hprim hH hw
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ n₂
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (gl * e)
  refine ⟨2 ^ n₁ * sl * su, γ, ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, j, ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zcube (eta_rel hζ), hγ, e54, ev_zmul (eta_rel hζ),
    ev_zpowζ hζ, he, hl, hu]
  rw [hk]
  push_cast
  ring

end Eisenstein

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The φ-class (unique factorization).** Every primitive point of `H₁` with `w ≠ 0` has
`L₁ = s ζ^k (√−3)^j γ³`. -/
theorem class54 {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (j : Fin 2),
      L54 t v w = zsmul s (zmul (e54 k j) (zcube γ)) :=
  class54_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw

/-! ## The 3-adic local condition: the class `ζ^k` is trivial -/

/-- Modulo 3, `s ζ^k γ³ ≡ (c, 0)` with `3 ∤ c` forces `k = 0`. -/
lemma cube_mod3 (k : Fin 3) (s a b c : ℤ) (hc : (c : ZMod 3) ≠ 0)
    (h1 : ((s * (zmul (zpowζ k) (zcube (a, b))).1 : ℤ) : ZMod 3) = c)
    (h2 : ((s * (zmul (zpowζ k) (zcube (a, b))).2 : ℤ) : ZMod 3) = 0) : k = 0 := by
  revert hc h1 h2
  fin_cases k <;> simp [zpowζ, zmul, zcube] <;>
    generalize (s : ZMod 3) = S <;> generalize (a : ZMod 3) = A <;>
    generalize (b : ZMod 3) = B <;> generalize (c : ZMod 3) = C <;> revert S A B C <;> decide

/-- Modulo 3, `s ζ^k γ³ ≡ (c, 2c)` with `3 ∤ c` is impossible. -/
lemma cube_mod3' (k : Fin 3) (s a b c : ℤ) (hc : (c : ZMod 3) ≠ 0)
    (h1 : ((s * (zmul (zpowζ k) (zcube (a, b))).1 : ℤ) : ZMod 3) = c)
    (h2 : ((s * (zmul (zpowζ k) (zcube (a, b))).2 : ℤ) : ZMod 3) = 2 * c) : False := by
  revert hc h1 h2
  fin_cases k <;> simp [zpowζ, zmul, zcube] <;>
    generalize (s : ZMod 3) = S <;> generalize (a : ZMod 3) = A <;>
    generalize (b : ZMod 3) = B <;> generalize (c : ZMod 3) = C <;> revert S A B C <;> decide

lemma e54_zero (k : Fin 3) (c : ℤ × ℤ) : zmul (e54 k 0) c = zmul (zpowζ k) c := by
  simp only [e54, zmul, sqrt3pow, Fin.val_zero, Nat.cast_zero, mul_zero, Prod.mk.injEq]
  constructor <;> ring

lemma e54_zero' (j : Fin 2) (c : ℤ × ℤ) : zmul (e54 0 j) c = zmul (sqrt3pow j) c := by
  have h0 : zpowζ 0 = (1, 0) := rfl
  simp only [e54, zmul, h0, Prod.mk.injEq]
  constructor <;> ring

lemma e54_one (k : Fin 3) (c : ℤ × ℤ) :
    zmul (e54 k 1) c = ((zmul (zpowζ k) c).1 - 2 * (zmul (zpowζ k) c).2,
      2 * (zmul (zpowζ k) c).1 - (zmul (zpowζ k) c).2) := by
  simp only [e54, zmul, sqrt3pow, Fin.val_one, Nat.cast_one, mul_one, Prod.mk.injEq]
  constructor <;> ring

lemma lin_mod3 (S X Y C : ZMod 3) (h1 : S * (X - 2 * Y) = C) (h2 : S * (2 * X - Y) = 0) :
    C = 0 := by
  revert S X Y C; decide

lemma three_dvd_of_sq {x : ℤ} (h : (3 : ℤ) ∣ x ^ 2) : (3 : ℤ) ∣ x :=
  Int.prime_three.dvd_of_dvd_pow h

lemma cast_zero_of_dvd {x : ℤ} (h : (3 : ℤ) ∣ x) : (x : ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr (by exact_mod_cast h)

lemma cast_ne_zero_of_not_dvd {x : ℤ} (h : ¬ (3 : ℤ) ∣ x) : (x : ZMod 3) ≠ 0 :=
  fun h0 => h (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h0)

/-- **Local condition at 3.** For a primitive point of `H₁`, a factorization
`L₁ = s ζ^k (√−3)^j γ³` has `k = 0`. -/
theorem local3 {t v w s : ℤ} {γ : ℤ × ℤ} {k : Fin 3} {j : Fin 2} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3)
    (hdec : L54 t v w = zsmul s (zmul (e54 k j) (zcube γ))) : k = 0 := by
  obtain ⟨a, b⟩ := γ
  have h1 : v - 2 * w = s * (zmul (e54 k j) (zcube (a, b))).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (e54 k j) (zcube (a, b))).2 := congrArg Prod.snd hdec
  have hp3 : ¬ ((3 : ℤ) ∣ t ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w) := by
    exact_mod_cast hprim 3 Nat.prime_three
  -- `t ≡ v (mod 3)`
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ t - v := by
    have hc := congrArg (Int.cast : ℤ → ZMod 3) hH
    push_cast at hc
    have : ((t - v : ℤ) : ZMod 3) = 0 := by
      push_cast
      revert hc
      generalize (t : ZMod 3) = T; generalize (v : ZMod 3) = V; generalize (w : ZMod 3) = W
      revert T V W; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have ht : t = v + 3 * m := by linarith
  set Q := zmul (zpowζ k) (zcube (a, b)) with hQ
  by_cases hw3 : (3 : ℤ) ∣ w
  · -- `3 ∣ w`: then `3 ∤ v`, and `9 ∣ t − v − 2w`
    obtain ⟨w', hw'⟩ := hw3
    have hv3 : ¬ (3 : ℤ) ∣ v := fun hv =>
      hp3 ⟨by rw [ht]; exact dvd_add hv (dvd_mul_right 3 m), hv, ⟨w', hw'⟩⟩
    obtain ⟨n, hn⟩ : (3 : ℤ) ∣ m - 2 * w' := by
      have e9 : 9 * (v ^ 2 * (m - 2 * w') + 3 * (m ^ 2 * v + m ^ 3 - 2 * m * v * w' -
          72 * w' ^ 3)) = 9 * 0 := by
        rw [ht, hw'] at hH; linear_combination hH
      have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e9
      have hd : (3 : ℤ) ∣ v ^ 2 * (m - 2 * w') :=
        ⟨-(m ^ 2 * v + m ^ 3 - 2 * m * v * w' - 72 * w' ^ 3), by linear_combination e⟩
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · exact absurd (three_dvd_of_sq h) hv3
      · exact h
    have hvz := cast_ne_zero_of_not_dvd hv3
    rcases j with ⟨_ | _ | j, hj⟩
    · -- `j = 0`: `L₁ ≡ (v, 2v)` is not `s ζ^k γ³`
      exfalso
      rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, e54_zero] at h1 h2
      refine cube_mod3' k s a b v hvz ?_ ?_
      · rw [← h1, hw']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      · rw [← h2, ht]; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    · -- `j = 1`: divide by `√−3`
      rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, e54_one] at h1 h2
      simp only at h1 h2
      rw [← hQ] at h1 h2
      have q1 : s * Q.1 = v + 6 * w' + 6 * n := by
        have : 3 * (s * Q.1) = 3 * (v + 6 * w' + 6 * n) := by
          linear_combination h1 - 2 * h2 + 2 * ht + 2 * hw' + 6 * hn
        exact mul_left_cancel₀ (by norm_num) this
      have q2 : s * Q.2 = 6 * w' + 3 * n := by
        have : 3 * (s * Q.2) = 3 * (6 * w' + 3 * n) := by
          linear_combination 2 * h1 - h2 + ht + 4 * hw' + 3 * hn
        exact mul_left_cancel₀ (by norm_num) this
      refine cube_mod3 k s a b v hvz ?_ ?_
      · rw [← hQ, q1]; push_cast; rw [show (6 : ZMod 3) = 0 by decide]; ring
      · rw [← hQ, q2]; push_cast; rw [show (6 : ZMod 3) = 0 by decide,
          show (3 : ZMod 3) = 0 by decide]; ring
    · omega
  · -- `3 ∤ w`: then `3 ∣ v` and `L₁ ≡ (w, 0)`
    have hv3 : (3 : ℤ) ∣ v := by
      have e3 : 3 * (2 * v ^ 2 * w) =
          3 * (3 * (m * v ^ 2 + 3 * m ^ 2 * v + 3 * m ^ 3 - 2 * m * v * w - 8 * w ^ 3)) := by
        rw [ht] at hH; linear_combination -hH
      have e := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) e3
      have hd : (3 : ℤ) ∣ 2 * v ^ 2 * w := ⟨_, e⟩
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · exact absurd h (by decide)
        · exact three_dvd_of_sq h
      · exact absurd h hw3
    obtain ⟨v', hv'⟩ := hv3
    have hwz : ((-2 * w : ℤ) : ZMod 3) ≠ 0 := by
      push_cast
      have := cast_ne_zero_of_not_dvd hw3
      revert this; generalize (w : ZMod 3) = W; revert W; decide
    rcases j with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, e54_zero] at h1 h2
      refine cube_mod3 k s a b (-2 * w) hwz ?_ ?_
      · rw [← h1, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      · rw [← h2, ht, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    · -- `j = 1` is impossible: `L₁ ≡ (c, 0)` has no factor `λ`
      exfalso
      rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, e54_one] at h1 h2
      simp only at h1 h2
      apply hwz
      have htz : (t : ZMod 3) = 0 := by
        rw [ht, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      have hvz : (v : ZMod 3) = 0 := by
        rw [hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      have c1 := congrArg (Int.cast : ℤ → ZMod 3) h1
      have c2 := congrArg (Int.cast : ℤ → ZMod 3) h2
      push_cast at c1 c2 ⊢
      rw [hvz] at c1
      rw [htz, hvz] at c2
      have := lin_mod3 _ _ _ _ c1.symm (by linear_combination -c2)
      linear_combination this
    · omega

/-! ## The φ̂-class: `δ(P) = y − 3x − 36 ∈ {1, 3, 9}·ℚ*³` -/

lemma vp_small {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    padicValRat p 6 = 0 ∧ padicValRat p 12 = 0 := by
  have hpr := hp.out
  have nd : ∀ n : ℕ, n = 6 ∨ n = 12 → ¬ p ∣ n := by
    rintro n (rfl | rfl) hd
    · have := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;>
        first | omega | exact absurd hpr (by norm_num)
    · have := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;>
        first | omega | exact absurd hpr (by norm_num)
  have h6 := padicValRat.of_nat (p := p) (n := 6)
  have h12 := padicValRat.of_nat (p := p) (n := 12)
  rw [padicValNat.eq_zero_of_not_dvd (nd 6 (Or.inl rfl))] at h6
  rw [padicValNat.eq_zero_of_not_dvd (nd 12 (Or.inr rfl))] at h12
  exact ⟨by exact_mod_cast h6, by exact_mod_cast h12⟩

lemma vp_two : padicValRat 2 6 = 1 ∧ padicValRat 2 12 = 2 := by
  have h6 := padicValRat.of_nat (p := 2) (n := 6)
  have h12 := padicValRat.of_nat (p := 2) (n := 12)
  have e6 : padicValNat 2 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have e12 : padicValNat 2 12 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [e6] at h6; rw [e12] at h12
  exact ⟨by exact_mod_cast h6, by exact_mod_cast h12⟩

/-- **Valuations of `δ`.** At every prime `p ≠ 3`, `3 ∣ v_p(y − 3x − 36)`. At `p ≥ 5` this is
coprimality of `y ∓ (3x + 36)` away from `6`; at `p = 2` it is the local condition. -/
theorem delta_val {x y : ℚ} (heq : y ^ 2 = f x) (hx : x ≠ 0) {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p ≠ 3) : (3 : ℤ) ∣ padicValRat p (y - 3 * x - 36) := by
  have hAB : (y - 3 * x - 36) * (y + 3 * x + 36) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 3 * x - 36 ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 3 * x + 36 ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have hx12 : x + 12 ≠ 0 := by
    intro h
    have : x = -12 := by linarith
    rw [this] at heq; simp only [f] at heq; nlinarith [sq_nonneg y]
  have hBA : (y + 3 * x + 36) + -(y - 3 * x - 36) = 6 * (x + 12) := by ring
  have hBA0 : (y + 3 * x + 36) + -(y - 3 * x - 36) ≠ 0 := by
    rw [hBA]; exact mul_ne_zero (by norm_num) hx12
  have e1 : padicValRat p (y - 3 * x - 36) + padicValRat p (y + 3 * x + 36) =
      3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have e2 : padicValRat p ((y + 3 * x + 36) + -(y - 3 * x - 36)) =
      padicValRat p 6 + padicValRat p (x + 12) := by
    rw [hBA, padicValRat.mul (by norm_num) hx12]
  have e3 : padicValRat p (y - 3 * x - 36) ≠ padicValRat p (y + 3 * x + 36) →
      padicValRat p ((y + 3 * x + 36) + -(y - 3 * x - 36)) =
        min (padicValRat p (y + 3 * x + 36)) (padicValRat p (y - 3 * x - 36)) := fun hne => by
    rw [padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA) (by rw [padicValRat.neg]; exact hne.symm),
      padicValRat.neg]
  have e4 := padicValRat.min_le_padicValRat_add (p := p) hBA0
  rw [padicValRat.neg] at e4
  have e5 : padicValRat p x ≠ padicValRat p 12 →
      padicValRat p (x + 12) = min (padicValRat p x) (padicValRat p 12) := fun hne =>
    padicValRat.add_eq_min hx12 hx (by norm_num) hne
  have e6 := padicValRat.min_le_padicValRat_add (p := p) hx12
  have m1 := min_le_left (padicValRat p (y + 3 * x + 36)) (padicValRat p (y - 3 * x - 36))
  have m2 := min_le_right (padicValRat p (y + 3 * x + 36)) (padicValRat p (y - 3 * x - 36))
  have m3 := min_choice (padicValRat p (y + 3 * x + 36)) (padicValRat p (y - 3 * x - 36))
  have m4 := min_le_left (padicValRat p x) (padicValRat p 12)
  have m5 := min_le_right (padicValRat p x) (padicValRat p 12)
  have m6 := min_choice (padicValRat p x) (padicValRat p 12)
  generalize min (padicValRat p (y + 3 * x + 36)) (padicValRat p (y - 3 * x - 36)) = m
    at e3 e4 m1 m2 m3
  generalize min (padicValRat p x) (padicValRat p 12) = m' at e5 e6 m4 m5 m6
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨v6, v12⟩ := vp_two
    rw [v6] at e2; rw [v12] at e5 m5 m6
    omega
  · obtain ⟨v6, v12⟩ := vp_small hp2 hp3
    rw [v6] at e2; rw [v12] at e5 m5 m6
    omega

/-- A positive integer whose valuations away from 3 are multiples of 3 is `3^i m³`. -/
lemma nat_cube {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → p ≠ 3 → 3 ∣ n.factorization p) :
    ∃ i m : ℕ, i < 3 ∧ n = 3 ^ i * m ^ 3 := by
  set g : ℕ →₀ ℕ := Finsupp.mapRange (fun e => e / 3) (Nat.zero_div 3) n.factorization with hg
  have hgp : ∀ p ∈ g.support, p.Prime := by
    intro p hp
    rw [Finsupp.mem_support_iff, hg, Finsupp.mapRange_apply] at hp
    have : n.factorization p ≠ 0 := fun h0 => hp (by simp [h0])
    exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr this)
  set m := g.prod (· ^ ·) with hmdef
  have hm : m.factorization = g := Nat.prod_pow_factorization_eq_self hgp
  have hm0 : m ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hgp p hp).ne_zero
  refine ⟨n.factorization 3 % 3, m, Nat.mod_lt _ (by norm_num), ?_⟩
  apply Nat.eq_of_factorization_eq hn (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero 3 hm0))
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero 3 hm0),
    Nat.factorization_pow, Nat.factorization_pow, hm]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hg, Finsupp.mapRange_apply,
    Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hp3 : p = 3
  · subst hp3; rw [if_pos rfl]; omega
  · rw [if_neg (Ne.symm hp3), mul_zero, zero_add]
    by_cases hpp : p.Prime
    · have := h p hpp hp3; omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hpp]

/-- A nonzero rational whose valuations away from 3 are multiples of 3 is `3^i U³`. -/
theorem rat_cube {q : ℚ} (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 3 → (3 : ℤ) ∣ padicValRat p q) :
    ∃ (i : ℕ) (U : ℚ), i < 3 ∧ q = 3 ^ i * U ^ 3 := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hcop := q.reduced
  have key : ∀ p : ℕ, p.Prime → p ≠ 3 →
      3 ∣ q.num.natAbs.factorization p ∧ 3 ∣ q.den.factorization p := by
    intro p hp hp3
    have := Fact.mk hp
    have hv := h p hp hp3
    rw [padicValRat_def, padicValInt] at hv
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hd : p ∣ q.den
    · have hnd : ¬ p ∣ q.num.natAbs := fun hn =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hn hd)
      rw [padicValNat.eq_zero_of_not_dvd hnd] at hv ⊢
      refine ⟨dvd_zero 3, ?_⟩
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hd] at hv ⊢
      refine ⟨?_, dvd_zero 3⟩
      omega
  obtain ⟨i₁, m₁, hi₁, e₁⟩ := nat_cube (Int.natAbs_ne_zero.mpr hnum) fun p hp hp3 =>
    (key p hp hp3).1
  obtain ⟨i₂, m₂, hi₂, e₂⟩ := nat_cube q.den_nz fun p hp hp3 => (key p hp hp3).2
  have hm₂ : (m₂ : ℚ) ≠ 0 := by
    intro h0
    have : m₂ = 0 := by exact_mod_cast h0
    exact q.den_nz (by rw [e₂, this]; ring)
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℚ, σ ^ 3 = σ ∧ (q.num : ℚ) = σ * q.num.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_or_gt 0 (q.num : ℚ) with h0 | h0
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h0]; ring⟩
  refine ⟨(i₁ + 2 * i₂) % 3, σ * m₁ * 3 ^ ((i₁ + 2 * i₂) / 3) / (m₂ * 3 ^ i₂),
    Nat.mod_lt _ (by norm_num), ?_⟩
  have hpow : (3 : ℚ) ^ i₁ * (3 ^ i₂) ^ 3 =
      3 ^ ((i₁ + 2 * i₂) % 3) * (3 ^ ((i₁ + 2 * i₂) / 3)) ^ 3 * 3 ^ i₂ := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  rw [← Rat.num_div_den q, hsign]
  have e₁' : (q.num.natAbs : ℚ) = 3 ^ i₁ * (m₁ : ℚ) ^ 3 := by exact_mod_cast e₁
  have e₂' : (q.den : ℚ) = 3 ^ i₂ * (m₂ : ℚ) ^ 3 := by exact_mod_cast e₂
  rw [e₁', e₂']
  rw [show (3 : ℚ) ^ ((i₁ + 2 * i₂) % 3) *
      (σ * (m₁ : ℚ) * 3 ^ ((i₁ + 2 * i₂) / 3) / ((m₂ : ℚ) * 3 ^ i₂)) ^ 3 =
      σ ^ 3 * (m₁ : ℚ) ^ 3 * (3 ^ ((i₁ + 2 * i₂) % 3) * (3 ^ ((i₁ + 2 * i₂) / 3)) ^ 3 * 3 ^ i₂) /
        ((3 ^ i₂) ^ 4 * (m₂ : ℚ) ^ 3) by field_simp]
  rw [← hpow, hσ]
  field_simp

/-- **(S1), the φ̂-descent.** For every rational point `(x, y)` of `E` with `x ≠ 0`,
`y − 3x − 36 = 3^i U³` with `i < 3`: the class of `δ` lies in `δ(E(ℚ)[3]) = ⟨3⟩`. -/
theorem delta_class {x y : ℚ} (heq : y ^ 2 = f x) (hx : x ≠ 0) :
    ∃ (i : ℕ) (U : ℚ), i < 3 ∧ y - 3 * x - 36 = 3 ^ i * U ^ 3 := by
  have hA : y - 3 * x - 36 ≠ 0 := by
    have hAB : (y - 3 * x - 36) * (y + 3 * x + 36) = x ^ 3 := by
      simp only [f] at heq; linear_combination heq
    intro h; exact pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  exact rat_cube hA fun p hp hp3 => by have := Fact.mk hp; exact delta_val heq hx hp3

/-! ## Translation by the 3-torsion point `T = (0, 36)` -/

theorem hT : E.toAffine.Nonsingular 0 36 := nonsingular_of (by norm_num [f])

/-- The rational 3-torsion point `T = (0, 36)`. -/
def T : Pt := Point.some 0 36 hT

theorem three_T : (3 : ℕ) • T = 0 := triple_zero_abscissa hT

/-- `δ(P + T) x³ = −5184 δ(P)`: translation by `T` multiplies the class by `3`. -/
theorem add_T {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      Point.some x y h + T = Point.some x' y' h' ∧ x' ≠ 0 ∧
        (y' - 3 * x' - 36) * x ^ 3 = -5184 * (y - 3 * x - 36) := by
  have heq : y ^ 2 = f x := (RatioThreeTripling.equation_iff x y).mp h.1
  rw [T, Point.add_of_X_ne hx]
  refine ⟨_, _, _, rfl, ?_, ?_⟩
  · intro h0
    have h3 : (3 : ℕ) • (Point.some x y h + T) = 0 := by
      rw [T, Point.add_of_X_ne hx]; exact (three_torsion_iff _).mpr h0
    rw [nsmul_add, three_T, add_zero] at h3
    exact hx ((three_torsion_iff h).mp h3)
  rw [slope_of_X_ne hx]
  simp only [Affine.addY, Affine.negAddY, Affine.addX, negY_eq]
  generalize hl : (y - 36) / (x - 0) = l
  have hy : y = l * x + 36 := by rw [← hl, sub_zero]; field_simp; ring
  subst hy
  have hq : l ^ 2 * x + 72 * l - x ^ 2 - 9 * x - 216 = 0 := by
    have h1 : x * (l ^ 2 * x + 72 * l - x ^ 2 - 9 * x - 216) = 0 := by
      simp only [f] at heq; linear_combination heq
    exact (mul_eq_zero.mp h1).resolve_left hx
  linear_combination ((-l - 3) * x ^ 2 + 72 * x) * hq

/-! ## From a trivial class to a third -/

/-- Primitive representatives of nonzero triples. -/
lemma exists_primitive (t v w : ℤ) (hw : w ≠ 0) :
    ∃ g t₀ v₀ w₀ : ℤ, 0 < g ∧ t = g * t₀ ∧ v = g * v₀ ∧ w = g * w₀ ∧ Primitive t₀ v₀ w₀ := by
  set g : ℤ := ((Int.gcd ((Int.gcd t v : ℕ) : ℤ) w : ℕ) : ℤ) with hgdef
  have hg0 : 0 < g := by
    rw [hgdef]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hw
  have hgt : g ∣ t := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left t v)
  have hgv : g ∣ v := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right t v)
  have hgw : g ∣ w := Int.gcd_dvd_right _ _
  obtain ⟨t₀, ht⟩ := hgt
  obtain ⟨v₀, hv⟩ := hgv
  obtain ⟨w₀, hw'⟩ := hgw
  refine ⟨g, t₀, v₀, w₀, hg0, ht, hv, hw', ?_⟩
  intro q hq ⟨hqt, hqv, hqw⟩
  have h1 : g * q ∣ t := by rw [ht]; exact mul_dvd_mul_left g hqt
  have h2 : g * q ∣ v := by rw [hv]; exact mul_dvd_mul_left g hqv
  have h3 : g * q ∣ w := by rw [hw']; exact mul_dvd_mul_left g hqw
  have hqg : g * q ∣ g := Int.dvd_coe_gcd (Int.dvd_coe_gcd h1 h2) h3
  have hq1 : (q : ℤ) ∣ 1 := by
    obtain ⟨c, hc⟩ := hqg
    exact ⟨c, by
      have : g * 1 = g * ((q : ℤ) * c) := by linear_combination hc
      exact mul_left_cancel₀ hg0.ne' this⟩
  have := Int.eq_one_of_dvd_one (by positivity) hq1
  exact hq.ne_one (by exact_mod_cast this)

/-- A point with trivial `δ` lifts to a primitive point of `H₁` with `tv/w² = x`. -/
theorem H_point_of_cube {x y U : ℚ} (heq : y ^ 2 = f x) (hx : x ≠ 0)
    (hU : y - 3 * x - 36 = U ^ 3) :
    ∃ t v w : ℤ, Primitive t v w ∧ t ^ 3 - v ^ 3 - 6 * t * v * w = 72 * w ^ 3 ∧ w ≠ 0 ∧
      (t * v : ℚ) = x * w ^ 2 := by
  have hAB : (y - 3 * x - 36) * (y + 3 * x + 36) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [hU] at hAB
    exact pow_ne_zero 3 hx (by rw [← hAB]; ring)
  set V := x / U with hVdef
  have hVU : V * U = x := by rw [hVdef]; field_simp
  have hV3 : V ^ 3 = y + 3 * x + 36 := by
    have : V ^ 3 * U ^ 3 = (y + 3 * x + 36) * U ^ 3 := by
      rw [← mul_pow, hVU, ← hU, ← hAB]; ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hU0) this
  have hcurve : V ^ 3 - U ^ 3 - 6 * V * U = 72 := by
    rw [hV3, ← hU, mul_assoc, hVU]; ring
  obtain ⟨t₁, ht₁def⟩ : ∃ t₁ : ℤ, t₁ = V.num * U.den := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁def⟩ : ∃ v₁ : ℤ, v₁ = U.num * V.den := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁def⟩ : ∃ w₁ : ℤ, w₁ = (V.den : ℤ) * U.den := ⟨_, rfl⟩
  have hw₁ : w₁ ≠ 0 := by
    rw [hw₁def]; exact mul_ne_zero (by exact_mod_cast V.den_nz) (by exact_mod_cast U.den_nz)
  have ht₁ : (t₁ : ℚ) = V * w₁ := by
    rw [ht₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hv₁ : (v₁ : ℚ) = U * w₁ := by
    rw [hv₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hH₁ : t₁ ^ 3 - v₁ ^ 3 - 6 * t₁ * v₁ * w₁ = 72 * w₁ ^ 3 := by
    have : (t₁ : ℚ) ^ 3 - v₁ ^ 3 - 6 * t₁ * v₁ * w₁ = 72 * w₁ ^ 3 := by
      rw [ht₁, hv₁]; linear_combination (w₁ : ℚ) ^ 3 * hcurve
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ := exists_primitive t₁ v₁ w₁ hw₁
  have hw : w ≠ 0 := by rintro rfl; exact hw₁ (by ring)
  refine ⟨t, v, w, hprim, ?_, hw, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 6 * t * v * w) = g ^ 3 * (72 * w ^ 3) := by
      linear_combination hH₁
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have h2 : (g : ℚ) ^ 2 * (t * v) = (g : ℚ) ^ 2 * (x * w ^ 2) := by
      have e1 : ((g * t : ℤ) : ℚ) * ((g * v : ℤ) : ℚ) = V * U * ((g * w : ℤ) : ℚ) ^ 2 := by
        rw [ht₁, hv₁]; ring
      rw [hVU] at e1; push_cast at e1; linear_combination e1
    exact mul_left_cancel₀ (pow_ne_zero 2 hgq) h2

/-- **The cycle closes.** A rational point with trivial `δ` is three times a rational point,
in Mathlib's group law. -/
theorem third_of_cube {x y U : ℚ} (h : E.toAffine.Nonsingular x y) (hx : x ≠ 0)
    (hU : y - 3 * x - 36 = U ^ 3) : ∃ Q : Pt, Point.some x y h = (3 : ℕ) • Q := by
  have heq : y ^ 2 = f x := (RatioThreeTripling.equation_iff x y).mp h.1
  obtain ⟨t, v, w, hprim, hH, hw, htv⟩ := H_point_of_cube heq hx hU
  obtain ⟨s, γ, k, j, hdec⟩ := class54 hprim hH hw
  have hk := local3 hprim hH hdec
  subst hk
  rw [e54_zero'] at hdec
  obtain ⟨xQ, yQ, hQ, x', y', h', he, hx'⟩ := triple_of_trivial_class hH hw hdec
  have hwq : (w : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw)
  have hxx : x' = x := mul_right_cancel₀ hwq (by rw [hx', htv])
  rcases (Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h1 | h1
  · exact ⟨Point.some xQ yQ hQ, by rw [he, h1]⟩
  · exact ⟨-Point.some xQ yQ hQ, by rw [neg_nsmul, he, h1, neg_neg]⟩

/-! ## The descent closes: `E(ℚ) = E(ℚ)[3]` -/

/-- **`Weak3` holds**: every rational point is `3Q + t` with `3t = 0`. -/
theorem weak3 : Weak3 := by
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, 0, nsmul_zero 3, by rw [nsmul_zero, add_zero]; rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, Point.some x y h, (three_torsion_iff h).mpr hx, by rw [nsmul_zero, zero_add]⟩
  have heq : y ^ 2 = f x := (RatioThreeTripling.equation_iff x y).mp h.1
  obtain ⟨i, U, hi, hU⟩ := delta_class heq hx
  interval_cases i
  · obtain ⟨Q, hQ⟩ := third_of_cube h hx (U := U) (by rw [hU]; ring)
    exact ⟨Q, 0, nsmul_zero 3, by rw [hQ, add_zero]⟩
  · obtain ⟨x₁, y₁, h₁, e₁, hx₁, d₁⟩ := add_T h hx
    obtain ⟨x₂, y₂, h₂, e₂, hx₂, d₂⟩ := add_T h₁ hx₁
    obtain ⟨Q, hQ⟩ := third_of_cube h₂ hx₂ (U := 432 * U / (x * x₁)) (by
      rw [div_pow, eq_div_iff (pow_ne_zero 3 (mul_ne_zero hx hx₁))]
      linear_combination x ^ 3 * d₂ - 5184 * d₁ + 5184 * 5184 * hU)
    refine ⟨Q, -(T + T), ?_, ?_⟩
    · rw [neg_nsmul, nsmul_add, three_T, add_zero, neg_zero]
    · rw [← hQ, ← e₂, ← e₁]; abel
  · obtain ⟨x₁, y₁, h₁, e₁, hx₁, d₁⟩ := add_T h hx
    obtain ⟨Q, hQ⟩ := third_of_cube h₁ hx₁ (U := -36 * U / x) (by
      rw [div_pow, eq_div_iff (pow_ne_zero 3 hx)]
      linear_combination d₁ - 5184 * hU)
    refine ⟨Q, -T, ?_, ?_⟩
    · rw [neg_nsmul, three_T, neg_zero]
    · rw [← hQ, ← e₁]; abel

/-- **`E(ℚ) = {0, (0, 36), (0, −36)}`**, i.e. every rational point is 3-torsion. -/
theorem rational_points (P : Pt) : (3 : ℕ) • P = 0 := torsion_of_weak3 weak3 P

/-- `Y² = X³ + (3X + 36)²` has no rational point with `X > 0`. -/
theorem no_positivePoint : ¬ RectangleQuotient.PositivePoint 3 1 := not_positivePoint weak3

/-- **Perpendicular gap ratio 3 is impossible** in every sorted rational cube grid, in both
orientations. Unconditional. -/
theorem grid_ratio_three {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    x k 0 ^ 3 - x i 0 ^ 3 ≠ 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∧
      x 0 l ^ 3 - x 0 j ^ 3 ≠ 3 * (x k 0 ^ 3 - x i 0 ^ 3) :=
  grid_ratio_three_of_weak3 weak3 hx hik hjl

end OMA.SemiMagicCubes.RatioThreeDescent

#print axioms OMA.SemiMagicCubes.RatioThreeDescent.composite
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.triple_of_trivial_class
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.class54
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.local3
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.delta_val
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.rat_cube
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.delta_class
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.add_T
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.third_of_cube
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.weak3
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.rational_points
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.no_positivePoint
#print axioms OMA.SemiMagicCubes.RatioThreeDescent.grid_ratio_three
