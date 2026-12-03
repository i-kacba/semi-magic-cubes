import SuppliedFirstCurve
import SuppliedShapeExclusion

/-!
# Excluding the first supplied table at every scale

`ShapeTranslate.firstOffsets = {0, 1, 14, 45, 46, 59, 105, 106, 119}` (rows `0, 45, 105`, columns
`0, 1, 14`). `SuppliedShapeExclusion.first_excluded_of_points` reduces its exclusion to
`¬ PositivePoint 1 45`, the curve `E : Y² = X³ + (135X + 180)²` of `SuppliedFirstCurve`. Here it
is proved by a complete 3-isogeny descent, with the 3-adic termination of `SuppliedFirstCurve`.

The transposed ratio `45/1` (the same four offsets `0, 1, 45, 46`) is not used: its quotient has
rank 1 according to PARI.

* (S1) φ̂-side: `delta_cube`. `δ = y − 135x − 180` is a cube once `3 ∣ v₅(δ)`: valuations at
  `p ∉ {3, 5}` (`delta_val`), the 3-adic condition (`delta_three`), and `rat_cube`.
  `val5_add_T`: translation by `T` moves `v₅(δ)` by `2 (mod 3)`.
* (S2) φ-side: `H₁ : t³ − v³ − 270tvw = 360w³`, `L₁ = (v − 90w) + (t + v)ζ`,
  `L₀ L₁ L̄₁ = −728640 w³ = −2⁶·3²·5·11·23·w³`. All bad primes are inert or `λ`, so
  `L₁ = s ζ^k (√−3)^j γ³` (`class45`). The local condition at 5 (`local5`, where
  `L₁ ≡ v√−3 (mod 5)` and `√−3` is a cube in `𝔽₂₅`) forces `k = 0`.
* `triple_of_trivial_class`: the cover gives `Q` with `x(3Q) = tv/w²` in Mathlib's group law
  (`composite`, a degree-15 identity modulo `D₁`).
* `weak3`, `rational_points`, `no_positivePoint`, and `first_excluded : ¬ Realizable firstOffsets`.
-/

namespace OMA.SemiMagicCubes.SuppliedFirstDescent

open WeierstrassCurve WeierstrassCurve.Affine RectangleQuotientRankDual NumberField
open SuppliedFirstCurve

/-! ## The cover `H₁` and its descent element -/

def L45 (t v w : ℤ) : ℤ × ℤ := (v - 90 * w, t + v)

theorem norm_L45 (t v w : ℤ) :
    (t - v - 90 * w) * znorm (L45 t v w) =
      -728640 * w ^ 3 + (t ^ 3 - v ^ 3 - 270 * t * v * w - 360 * w ^ 3) := by
  simp only [znorm, L45]; ring

/-! ## Division by `φ` -/

def D1 (F G M : ℚ) : ℚ :=
  (3 * F ^ 2 * G - 3 * F * G ^ 2 - 2 * (F ^ 3 + G ^ 3 - 3 * F * G ^ 2)) -
    270 * (F ^ 2 - F * G + G ^ 2) * M + 728640 * M ^ 3

open RatioThreeDescent (F54 G54 e54 e54_zero' exists_primitive) in
theorem D1_eq {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L45 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    D1 (F54 s γ j) (G54 s γ j) w = t ^ 3 - v ^ 3 - 270 * t * v * w - 360 * w ^ 3 ∧
      zcube (F54 s γ j, G54 s γ j) = zsmul (znorm (F54 s γ j, G54 s γ j)) (L45 t v w) := by
  have h1 : v - 90 * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 90 * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      90 * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L45, Prod.mk.injEq]
      constructor <;> ring
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L45, Prod.mk.injEq]
      constructor <;> ring
  · omega

theorem ell_ne_zero {F G M : ℚ} (hD : D1 F G M = 0) (hM : M ≠ 0) : F - 2 * G + 90 * M ≠ 0 := by
  intro hl
  have hF : F = 2 * G - 90 * M := by linarith
  rw [hF] at hD
  have : -360 * M ^ 3 = 0 := by rw [← hD]; simp only [D1]; ring
  exact hM (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith))

theorem E_point {F G M : ℚ} (hD : D1 F G M = 0) (hl : F - 2 * G + 90 * M ≠ 0) :
    (-540 * F / (F - 2 * G + 90 * M)) ^ 2 = f (-360 * M / (F - 2 * G + 90 * M)) := by
  set l := F - 2 * G + 90 * M with hldef
  set X := -360 * M / l with hXdef
  set Y := -540 * F / l with hYdef
  have hX : l * X = -360 * M := by rw [hXdef]; field_simp
  have hY : l * Y = -540 * F := by rw [hYdef]; field_simp
  have h1 : l ^ 3 * (Y ^ 2 - f X) = 0 := by
    have e : l ^ 3 * (Y ^ 2 - f X) = l * (l * Y) ^ 2 - (l * X) ^ 3 -
        l * (135 * (l * X) + 180 * l) ^ 2 := by simp only [f]; ring
    rw [e, hX, hY, hldef]
    simp only [D1] at hD
    linear_combination (-129600 : ℚ) * hD
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hl)
  linear_combination h2

/-- `ℓ⁹ φ₃(−360M/ℓ)`. -/
def PhiH (M l : ℚ) : ℚ :=
  (-360 * M) ^ 9 - 583200 * (-360 * M) ^ 7 * l ^ 2 - 7088990400 * (-360 * M) ^ 6 * l ^ 3 -
    56687040000 * (-360 * M) ^ 5 * l ^ 4 - 37791360000 * (-360 * M) ^ 4 * l ^ 5 +
    918380436480000 * (-360 * M) ^ 3 * l ^ 6 + 3673320192000000 * (-360 * M) ^ 2 * l ^ 7 +
    4897760256000000 * (-360 * M) * l ^ 8 + 2176782336000000 * l ^ 9

/-- `ℓ⁴ ψ₃(−360M/ℓ)`. -/
def PsiH (M l : ℚ) : ℚ :=
  3 * (-360 * M) * ((-360 * M) ^ 3 + 24300 * (-360 * M) ^ 2 * l + 97200 * (-360 * M) * l ^ 2 +
    129600 * l ^ 3)

theorem phi3_div {M l : ℚ} (hl : l ≠ 0) : phi3 (-360 * M / l) = PhiH M l / l ^ 9 := by
  rw [eq_div_iff (pow_ne_zero 9 hl)]
  set x := -360 * M / l with hxdef
  have hx : x * l = -360 * M := by rw [hxdef]; field_simp
  simp only [phi3, PhiH]
  rw [← hx]; ring

theorem psi3_div {M l : ℚ} (hl : l ≠ 0) : psi3 (-360 * M / l) = PsiH M l / l ^ 4 := by
  rw [eq_div_iff (pow_ne_zero 4 hl)]
  set x := -360 * M / l with hxdef
  have hx : x * l = -360 * M := by rw [hxdef]; field_simp
  simp only [psi3, PsiH]
  rw [← hx]; ring

/-- **φ̂ ∘ φ = [3]** in abscissas on `D₁`. -/
theorem composite {F G M : ℚ} (hD : D1 F G M = 0) (hl : F - 2 * G + 90 * M ≠ 0) :
    phi3 (-360 * M / (F - 2 * G + 90 * M)) * (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      psi3 (-360 * M / (F - 2 * G + 90 * M)) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          90 * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 90 * M * (F ^ 2 - F * G + G ^ 2)) := by
  have key : PhiH M (F - 2 * G + 90 * M) * (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      (F - 2 * G + 90 * M) * PsiH M (F - 2 * G + 90 * M) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          90 * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 90 * M * (F ^ 2 - F * G + G ^ 2)) := by
    simp only [D1] at hD
    simp only [PhiH, PsiH]
    linear_combination (-10883911680000000*M^2*F^10+(171965804544000000*M^2*G-1175462461440000000*M^3)*F^9+(-1162401767424000000*M^2*G^2+15868743229440000000*M^3*G)*F^8+(4323089719296000000*M^2*G^3-89922878300160000000*M^3*G^2-20619178856939520000000*M^5)*F^7+(-9305744486400000000*M^2*G^4+271531828592640000000*M^3*G^3+222052695382425600000000*M^5*G-3425955871614566400000000*M^6)*F^6+(10370191048704000000*M^2*G^5-444324810424320000000*M^3*G^4-970687496957460480000000*M^5*G^2+29548869392675635200000000*M^6*G-115626010666991616000000000*M^7)*F^5+(-1018734133248000000*M^2*G^6+296216540282880000000*M^3*G^5+2214182591099043840000000*M^5*G^3-101493942696581529600000000*M^6*G^2+809382074668941312000000000*M^7*G+1155689114024647065600000000*M^8)*F^4+(-12956208463872000000*M^2*G^7+197477693521920000000*M^3*G^6-2839102319532441600000000*M^5*G^4+178149705323957452800000000*M^6*G^3-2196894202672840704000000000*M^7*G^2-2311378228049294131200000000*M^8*G)*F^3+(16822173892608000000*M^2*G^8-507799783342080000000*M^3*G^7+2112672787495649280000000*M^5*G^5-174723749452342886400000000*M^6*G^4+3006276277341782016000000000*M^7*G^3+3467067342073941196800000000*M^8*G^2)*F^2+(-9055414517760000000*M^2*G^9+338533188894720000000*M^3*G^8-977031859682672640000000*M^5*G^6+102778676148436992000000000*M^6*G^5-2312520213339832320000000000*M^7*G^4-2311378228049294131200000000*M^8*G^3)*F+(1811082903552000000*M^2*G^10-75229597532160000000*M^3*G^9+279151959909335040000000*M^5*G^7-34259558716145664000000000*M^6*G^6+925008085335932928000000000*M^7*G^5+1155689114024647065600000000*M^8*G^4)) * hD
  rw [phi3_div hl, psi3_div hl, div_pow, ← pow_mul]
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (pow_ne_zero _ hl) (pow_ne_zero _ hl)]
  linear_combination (F - 2 * G + 90 * M) ^ 8 * key

open RatioThreeDescent (F54 G54) in
/-- **A trivial φ-class gives a third** in Mathlib's group law. -/
theorem triple_of_trivial_class {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3) (hw : w ≠ 0)
    (hdec : L45 t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    ∃ (xQ yQ : ℚ) (hQ : E.toAffine.Nonsingular xQ yQ) (x' y' : ℚ)
      (h' : E.toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some xQ yQ hQ = Point.some x' y' h' ∧ x' * (w : ℚ) ^ 2 = t * v := by
  obtain ⟨hD, hcube⟩ := D1_eq hdec
  set F : ℤ := F54 s γ j
  set G : ℤ := G54 s γ j
  have hDq : D1 F G w = 0 := by
    have h0 : (t : ℚ) ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3 := by exact_mod_cast hH
    rw [hD]; linarith
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hl := ell_ne_zero hDq hwq
  have hN : (znorm (F, G) : ℚ) ≠ 0 := by
    intro h0
    have hz : znorm (F, G) = 0 := by exact_mod_cast h0
    have hΓ := znorm_eq_zero hz
    simp only [Prod.mk.injEq] at hΓ
    rw [hΓ.1, hΓ.2] at hDq
    simp only [D1] at hDq
    push_cast at hDq
    apply hwq
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith)
  have hP := E_point hDq hl
  have hQ := nonsingular_of hP
  have hx0 : -360 * (w : ℚ) / (F - 2 * G + 90 * w) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hwq) hl
  obtain ⟨x', y', h', he, hx'⟩ := triple_of_ne_zero hQ hx0
  refine ⟨_, _, hQ, x', y', h', he, ?_⟩
  have hc := composite hDq hl
  have c1 : ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) = (znorm (F, G) : ℚ) * (v - 90 * w) := by
    have := congrArg Prod.fst hcube
    simp only [zcube, zmul, zsmul, L45] at this
    rw [show ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) =
      ((F * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ) by push_cast; ring, this]
    push_cast; ring
  have c2 : (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) = (znorm (F, G) : ℚ) * (t + v) := by
    have := congrArg Prod.snd hcube
    simp only [zcube, zmul, zsmul, L45] at this
    rw [show (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) =
      ((F * (F * G + G * F - G * G) + G * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ)
        by push_cast; ring, this]
    push_cast; ring
  have hNq : (znorm (F, G) : ℚ) = (F : ℚ) ^ 2 - F * G + G ^ 2 := by simp [znorm]
  rw [c1, c2, ← hNq] at hc
  have hψ : psi3 (-360 * (w : ℚ) / (F - 2 * G + 90 * w)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (psi3_f_ne_zero hP hx0).1
  have : (x' * (w : ℚ) ^ 2 - t * v) * (psi3 (-360 * (w : ℚ) / (F - 2 * G + 90 * w)) ^ 2 *
      (znorm (F, G) : ℚ) ^ 2) = 0 := by
    rw [← hx'] at hc; linear_combination hc
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 (mul_ne_zero hψ (pow_ne_zero 2 hN))

/-! ## The φ-class in `ℤ[ζ]`: bad primes `2, 5, 11, 23` (inert) and `λ` -/

section Eisenstein

open RectangleQuotientRankFactorization

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [IsCyclotomicExtension {3} ℚ K] in
lemma prod_eq {t v w : ℤ} (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3) :
    ((t : 𝓞 K) - v - 90 * w) * (ev (η : 𝓞 K) (L45 t v w) * ev ((η : 𝓞 K) ^ 2) (L45 t v w)) =
      -728640 * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (eta_rel hζ)]
  have h : (t - v - 90 * w) * znorm (L45 t v w) = -728640 * w ^ 3 := by
    linear_combination norm_L45 t v w + hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_L45 (t v w : ℤ) {z : 𝓞 K} :
    ev z (L45 t v w) = ((v : 𝓞 K) - 90 * w) + ((t : 𝓞 K) + v) * z := by
  simp only [ev, L45]; push_cast; ring

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- No prime `z ∤ 3κ` divides two of `ℓ₀ = T − V − 90W`, `X = L₁(η)`, `X̄ = L₁(η²)`. -/
lemma support45 {T V W z : 𝓞 K} (hz : Prime z) (hκ : ¬ z ∣ (-728640 : 𝓞 K)) (h3 : ¬ z ∣ 3)
    (hprod : (T - V - 90 * W) * (((V - 90 * W) + (T + V) * η) *
      ((V - 90 * W) + (T + V) * η ^ 2)) = -728640 * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ (V - 90 * W) + (T + V) * η ∧ z ∣ T - V - 90 * W) ∧
    ¬ (z ∣ (V - 90 * W) + (T + V) * η ∧ z ∣ (V - 90 * W) + (T + V) * η ^ 2) ∧
    ¬ (z ∣ T - V - 90 * W ∧ z ∣ (V - 90 * W) + (T + V) * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have hrel := eta_rel hζ
  have hW : ∀ y, z ∣ y → y ∣ -728640 * W ^ 3 → z ∣ W := fun y hy hyk =>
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
      have e : T - V = (T - V - 90 * W) + 90 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η) = ((V - 90 * W) + (T + V) * η) - (T - V - 90 * W) * η +
          90 * W * (1 - η) := by ring
      have h1 : z ∣ V * (1 + 2 * η) := by
        rw [e]; exact dvd_add (dvd_sub hX (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'
  · have hW' := hW _ hX ⟨(T - V - 90 * W) * ((V - 90 * W) + (T + V) * η ^ 2), by
      rw [← hprod]; ring⟩
    have hS : z ∣ T + V := by
      have e : (T + V) * (η - η ^ 2) =
          ((V - 90 * W) + (T + V) * η) - ((V - 90 * W) + (T + V) * η ^ 2) := by ring
      have h1 : z ∣ (T + V) * (η - η ^ 2) := by rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination ((η : 𝓞 K) ^ 2 - 3 * η + 3) * hrel) h1).elim
    have hV : z ∣ V := by
      have e : V = ((V - 90 * W) + (T + V) * η) + 90 * W - (T + V) * η := by ring
      rw [e]; exact dvd_sub (dvd_add hX (hW'.mul_left _)) (hS.mul_right _)
    have hT : z ∣ T := by
      have e : T = (T + V) - V := by ring
      rw [e]; exact dvd_sub hS hV
    exact hfin hT hV hW'
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - 90 * W) + 90 * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η ^ 2) = ((V - 90 * W) + (T + V) * η ^ 2) -
          (T - V - 90 * W) * η ^ 2 + 90 * W * (1 - η ^ 2) := by ring
      have h1 : z ∣ V * (1 + 2 * η ^ 2) := by
        rw [e]; exact dvd_add (dvd_sub hY (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * ((η : 𝓞 K) ^ 2 - η + 1) * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'

/-- **The cube part of `X = L₁(η)`**: `X = 2^a 5^b 11^c 23^d λ^e d³ u`. -/
theorem cube_part45 {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3) (hw : w ≠ 0) :
    ∃ (n₁ n₂ n₃ n₄ n₅ : ℕ) (u : (𝓞 K)ˣ) (d : 𝓞 K),
      ev (η : 𝓞 K) (L45 t v w) = 2 ^ n₁ * 5 ^ n₂ * 11 ^ n₃ * 23 ^ n₄ * ((η : 𝓞 K) - 1) ^ n₅ *
        (d ^ 3 * u) := by
  have hprod := prod_eq hζ hH
  have hprod' := hprod
  simp only [ev_L45] at hprod'
  set X := ev (η : 𝓞 K) (L45 t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L45 t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 90 * w with hAdef
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hκ0 : (-728640 : 𝓞 K) ≠ 0 := by norm_num
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero hκ0 (pow_ne_zero 3 hW0) hprod.symm
  have i2 : Irreducible (2 : 𝓞 K) := by
    simpa using irreducible_inert hζ Nat.prime_two (by norm_num)
  have i5 : Irreducible (5 : 𝓞 K) := by
    simpa using irreducible_inert hζ (p := 5) (by norm_num) (by norm_num)
  have i11 : Irreducible (11 : 𝓞 K) := by
    simpa using irreducible_inert hζ (p := 11) (by norm_num) (by norm_num)
  have i23 : Irreducible (23 : 𝓞 K) := by
    simpa using irreducible_inert hζ (p := 23) (by norm_num) (by norm_num)
  have il := lam_irreducible hζ
  obtain ⟨n₁, G₁, h₁, e₁⟩ := WfDvdMonoid.max_power_factor' hX0 i2.not_isUnit
  have g₁ : G₁ ≠ 0 := by rintro rfl; exact hX0 (by rw [e₁, mul_zero])
  obtain ⟨n₂, G₂, h₂, e₂⟩ := WfDvdMonoid.max_power_factor' g₁ i5.not_isUnit
  have g₂ : G₂ ≠ 0 := by rintro rfl; exact g₁ (by rw [e₂, mul_zero])
  obtain ⟨n₃, G₃, h₃, e₃⟩ := WfDvdMonoid.max_power_factor' g₂ i11.not_isUnit
  have g₃ : G₃ ≠ 0 := by rintro rfl; exact g₂ (by rw [e₃, mul_zero])
  obtain ⟨n₄, G₄, h₄, e₄⟩ := WfDvdMonoid.max_power_factor' g₃ i23.not_isUnit
  have g₄ : G₄ ≠ 0 := by rintro rfl; exact g₃ (by rw [e₄, mul_zero])
  obtain ⟨n₅, G, h₅, e₅⟩ := WfDvdMonoid.max_power_factor' g₄ il.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact g₄ (by rw [e₅, mul_zero])
  have c₄ : G ∣ G₄ := Dvd.intro_left _ e₅.symm
  have c₃ : G ∣ G₃ := c₄.trans (Dvd.intro_left _ e₄.symm)
  have c₂ : G ∣ G₂ := c₃.trans (Dvd.intro_left _ e₃.symm)
  have c₁ : G ∣ G₁ := c₂.trans (Dvd.intro_left _ e₂.symm)
  have c₀ : G ∣ X := c₁.trans (Dvd.intro_left _ e₁.symm)
  have hXB : X = (2 ^ n₁ * 5 ^ n₂ * 11 ^ n₃ * 23 ^ n₄ * ((η : 𝓞 K) - 1) ^ n₅) * G := by
    rw [e₁, e₂, e₃, e₄, e₅]; ring
  have hu3 : IsUnit (-((η : 𝓞 K) ^ 2)) :=
    IsUnit.of_mul_eq_one (-(η : 𝓞 K)) (by linear_combination eta_cube hζ)
  have key : ∀ b : 𝓞 K, Irreducible b → ¬ b ∣ G → ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ b :=
    fun b ib hb z hz hzG hzb => hb ((hz.irreducible.associated_of_dvd ib hzb).symm.dvd.trans hzG)
  have n2 : ¬ (2 : 𝓞 K) ∣ G := fun h => h₁ (h.trans c₁)
  have n5 : ¬ (5 : 𝓞 K) ∣ G := fun h => h₂ (h.trans c₂)
  have n11 : ¬ (11 : 𝓞 K) ∣ G := fun h => h₃ (h.trans c₃)
  have n23 : ¬ (23 : 𝓞 K) ∣ G := fun h => h₄ (h.trans c₄)
  have nl : ¬ ((η : 𝓞 K) - 1) ∣ G := h₅
  have no3 : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 3 := fun z hz hzG h => by
    rw [RatioThreeDescent.three_eq_lam hζ] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact hz.not_isUnit (isUnit_of_dvd_unit h hu3)
    · exact key _ il nl z hz hzG (hz.dvd_of_dvd_pow h)
  have noκ : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ (-728640 : 𝓞 K) := fun z hz hzG h => by
    rw [show (-728640 : 𝓞 K) = -(2 ^ 6 * (3 * (3 * (5 * (11 * 23))))) by norm_num,
      dvd_neg] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact key _ i2 n2 z hz hzG (hz.dvd_of_dvd_pow h)
    rcases hz.dvd_or_dvd h with h | h
    · exact no3 z hz hzG h
    rcases hz.dvd_or_dvd h with h | h
    · exact no3 z hz hzG h
    rcases hz.dvd_or_dvd h with h | h
    · exact key _ i5 n5 z hz hzG h
    rcases hz.dvd_or_dvd h with h | h
    · exact key _ i11 n11 z hz hzG h
    · exact key _ i23 n23 z hz hzG h
  obtain ⟨a, b, c, habc⟩ := RectangleQuotientRankFactorization.primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b, c, by exact_mod_cast habc⟩
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA => by
    obtain ⟨n1, -, -⟩ := support45 hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n1 ⟨by rw [← ev_L45]; exact hzG.trans c₀, hzA⟩
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY => by
    obtain ⟨-, n2', -⟩ := support45 hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n2' ⟨by rw [← ev_L45]; exact hzG.trans c₀, by rw [← ev_L45]; exact hzY⟩
  have cp : ∀ b : 𝓞 K, Irreducible b → ¬ b ∣ G → IsCoprime G b := fun b ib hb =>
    isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzb => key b ib hb z hz hzG hzb
  have cB : IsCoprime G (2 ^ n₁ * 5 ^ n₂ * 11 ^ n₃ * 23 ^ n₄ * ((η : 𝓞 K) - 1) ^ n₅) :=
    ((((cp _ i2 n2).pow_right.mul_right (cp _ i5 n5).pow_right).mul_right
      (cp _ i11 n11).pow_right).mul_right (cp _ i23 n23).pow_right).mul_right
      (cp _ il nl).pow_right
  have cκ : IsCoprime G ((-728640 : 𝓞 K) ^ 2) := by
    refine IsCoprime.pow_right (isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzk =>
      noκ z hz hzG hzk)
  have hcube : G * (A * Y * (2 ^ n₁ * 5 ^ n₂ * 11 ^ n₃ * 23 ^ n₄ * ((η : 𝓞 K) - 1) ^ n₅) *
      (-728640 : 𝓞 K) ^ 2) = ((-728640 : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (-728640 : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right cB).mul_right cκ) hcube
  exact ⟨n₁, n₂, n₃, n₄, n₅, u, d, by rw [hXB, hd]⟩

include hζ in
theorem class45_aux {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (j : Fin 2),
      L45 t v w = zsmul s (zmul (RatioThreeDescent.e54 k j) (zcube γ)) := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, u, e, he⟩ := cube_part45 hζ hprim hH hw
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ n₅
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (gl * e)
  refine ⟨2 ^ n₁ * 5 ^ n₂ * 11 ^ n₃ * 23 ^ n₄ * sl * su, γ,
    ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, j, ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zcube (eta_rel hζ), hγ, RatioThreeDescent.e54,
    ev_zmul (eta_rel hζ), ev_zpowζ hζ, he, hl, hu]
  rw [hk]
  push_cast
  ring

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
/-- **The φ-class (unique factorization).** -/
theorem class45 {t v w : ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3) (hw : w ≠ 0) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (k : Fin 3) (j : Fin 2),
      L45 t v w = zsmul s (zmul (RatioThreeDescent.e54 k j) (zcube γ)) :=
  class45_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw

/-! ## The local condition at 5 -/

/-- Modulo 5, `s ζ^k (√−3)^j γ³ ≡ c·√−3` with `5 ∤ c` forces `k = 0`: `√−3` and `𝔽₅*` are cubes
in `𝔽₂₅`, and `ζ` is not. -/
lemma cube_mod5 (k : Fin 3) (j : Fin 2) (s a b c : ℤ) (hc : (c : ZMod 5) ≠ 0)
    (h1 : ((s * (zmul (RatioThreeDescent.e54 k j) (zcube (a, b))).1 : ℤ) : ZMod 5) = c)
    (h2 : ((s * (zmul (RatioThreeDescent.e54 k j) (zcube (a, b))).2 : ℤ) : ZMod 5) = 2 * c) :
    k = 0 := by
  revert hc h1 h2
  fin_cases k <;> fin_cases j <;> simp [RatioThreeDescent.e54, zpowζ, sqrt3pow, zmul, zcube] <;>
    generalize (s : ZMod 5) = S <;> generalize (a : ZMod 5) = A <;>
    generalize (b : ZMod 5) = B <;> generalize (c : ZMod 5) = C <;> revert S A B C <;> decide

/-- **Local condition at 5.** For a primitive point of `H₁`, a factorization
`L₁ = s ζ^k (√−3)^j γ³` has `k = 0`. -/
theorem local5 {t v w s : ℤ} {γ : ℤ × ℤ} {k : Fin 3} {j : Fin 2} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3)
    (hdec : L45 t v w = zsmul s (zmul (RatioThreeDescent.e54 k j) (zcube γ))) : k = 0 := by
  obtain ⟨a, b⟩ := γ
  have h1 : v - 90 * w = s * (zmul (RatioThreeDescent.e54 k j) (zcube (a, b))).1 :=
    congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (RatioThreeDescent.e54 k j) (zcube (a, b))).2 :=
    congrArg Prod.snd hdec
  have hp5 : ¬ ((5 : ℤ) ∣ t ∧ (5 : ℤ) ∣ v ∧ (5 : ℤ) ∣ w) := by
    exact_mod_cast hprim 5 (by norm_num)
  have hc5 := congrArg (Int.cast : ℤ → ZMod 5) hH
  push_cast at hc5
  -- `t ≡ v (mod 5)`
  have htv : (t : ZMod 5) = v := by
    revert hc5
    generalize (t : ZMod 5) = T; generalize (v : ZMod 5) = V; generalize (w : ZMod 5) = W
    revert T V W; decide
  -- `5 ∤ v`: otherwise `25` divides the left side but not `360 w³`
  have hv5 : (v : ZMod 5) ≠ 0 := by
    intro hv0
    have hv : (5 : ℤ) ∣ v := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).mp hv0
    have ht : (5 : ℤ) ∣ t := by
      have : (t : ZMod 5) = 0 := by rw [htv, hv0]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp this
    have hw5 : ¬ (5 : ℤ) ∣ w := fun hw => hp5 ⟨ht, hv, hw⟩
    obtain ⟨t', rfl⟩ := ht
    obtain ⟨v', rfl⟩ := hv
    have h25 : (25 : ℤ) ∣ 360 * w ^ 3 :=
      ⟨5 * t' ^ 3 - 5 * v' ^ 3 - 270 * t' * v' * w, by linear_combination -hH⟩
    have h5 : (5 : ℤ) ∣ 72 * w ^ 3 := by
      obtain ⟨q, hq⟩ := h25; exact ⟨q, by linarith⟩
    have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases p5.dvd_or_dvd h5 with h | h
    · exact absurd h (by decide)
    · exact hw5 (p5.dvd_of_dvd_pow h)
  refine cube_mod5 k j s a b v hv5 ?_ ?_
  · rw [← h1]; push_cast; rw [show (90 : ZMod 5) = 0 by decide]; ring
  · rw [← h2]; push_cast; rw [htv]; ring

/-! ## The descent closes -/

theorem H_point_of_cube {x y U : ℚ} (heq : y ^ 2 = f x) (hx : x ≠ 0)
    (hU : y - 135 * x - 180 = U ^ 3) :
    ∃ t v w : ℤ, Primitive t v w ∧ t ^ 3 - v ^ 3 - 270 * t * v * w = 360 * w ^ 3 ∧ w ≠ 0 ∧
      (t * v : ℚ) = x * w ^ 2 := by
  have hAB : (y - 135 * x - 180) * (y + 135 * x + 180) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [hU] at hAB
    exact pow_ne_zero 3 hx (by rw [← hAB]; ring)
  set V := x / U with hVdef
  have hVU : V * U = x := by rw [hVdef]; field_simp
  have hV3 : V ^ 3 = y + 135 * x + 180 := by
    have : V ^ 3 * U ^ 3 = (y + 135 * x + 180) * U ^ 3 := by
      rw [← mul_pow, hVU, ← hU, ← hAB]; ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hU0) this
  have hcurve : V ^ 3 - U ^ 3 - 270 * V * U = 360 := by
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
  have hH₁ : t₁ ^ 3 - v₁ ^ 3 - 270 * t₁ * v₁ * w₁ = 360 * w₁ ^ 3 := by
    have : (t₁ : ℚ) ^ 3 - v₁ ^ 3 - 270 * t₁ * v₁ * w₁ = 360 * w₁ ^ 3 := by
      rw [ht₁, hv₁]; linear_combination (w₁ : ℚ) ^ 3 * hcurve
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ :=
    RatioThreeDescent.exists_primitive t₁ v₁ w₁ hw₁
  have hw : w ≠ 0 := by rintro rfl; exact hw₁ (by ring)
  refine ⟨t, v, w, hprim, ?_, hw, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 270 * t * v * w) = g ^ 3 * (360 * w ^ 3) := by
      linear_combination hH₁
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have h2 : (g : ℚ) ^ 2 * (t * v) = (g : ℚ) ^ 2 * (x * w ^ 2) := by
      have e1 : ((g * t : ℤ) : ℚ) * ((g * v : ℤ) : ℚ) = V * U * ((g * w : ℤ) : ℚ) ^ 2 := by
        rw [ht₁, hv₁]; ring
      rw [hVU] at e1; push_cast at e1; linear_combination e1
    exact mul_left_cancel₀ (pow_ne_zero 2 hgq) h2

/-- **The cycle closes**: a rational point with `δ` a cube is three times a rational point. -/
theorem third_of_cube {x y U : ℚ} (h : E.toAffine.Nonsingular x y) (hx : x ≠ 0)
    (hU : y - 135 * x - 180 = U ^ 3) : ∃ Q : Pt, Point.some x y h = (3 : ℕ) • Q := by
  have heq : y ^ 2 = f x := (SuppliedFirstCurve.equation_iff x y).mp h.1
  obtain ⟨t, v, w, hprim, hH, hw, htv⟩ := H_point_of_cube heq hx hU
  obtain ⟨s, γ, k, j, hdec⟩ := class45 hprim hH hw
  have hk := local5 hprim hH hdec
  subst hk
  rw [RatioThreeDescent.e54_zero'] at hdec
  obtain ⟨xQ, yQ, hQ, x', y', h', he, hx'⟩ := triple_of_trivial_class hH hw hdec
  have hwq : (w : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw)
  have hxx : x' = x := mul_right_cancel₀ hwq (by rw [hx', htv])
  rcases (Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h1 | h1
  · exact ⟨Point.some xQ yQ hQ, by rw [he, h1]⟩
  · exact ⟨-Point.some xQ yQ hQ, by rw [neg_nsmul, he, h1, neg_neg]⟩

/-- (S1): once `3 ∣ v₅(δ)`, `δ` is a rational cube. -/
theorem delta_cube {x y : ℚ} (heq : y ^ 2 = f x) (hx : x ≠ 0)
    (h5 : (3 : ℤ) ∣ padicValRat 5 (y - 135 * x - 180)) : ∃ U : ℚ, y - 135 * x - 180 = U ^ 3 := by
  have hAB : (y - 135 * x - 180) * (y + 135 * x + 180) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hA : y - 135 * x - 180 ≠ 0 := fun h => pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  obtain ⟨i, U, hi, hU⟩ := RatioThreeDescent.rat_cube hA fun p hp hp3 => by
    by_cases hp5 : p = 5
    · subst hp5; exact h5
    · have := Fact.mk hp; exact delta_val heq hx hp3 hp5
  have hi0 := delta_three heq hx hi hU
  subst hi0
  exact ⟨U, by rw [hU]; ring⟩

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma v5_129600 : padicValRat 5 129600 = 2 := by
  have h := padicValRat.of_nat (p := 5) (n := 129600)
  have e : padicValNat 5 129600 = 2 := by
    rw [show (129600 : ℕ) = 5 ^ 2 * 5184 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [e] at h; exact_mod_cast h

/-- Translation by `T` moves `v₅(δ)` by `2` modulo 3. -/
theorem val5_add_T {x y x' y' : ℚ} (heq' : y' ^ 2 = f x') (hx : x ≠ 0) (hx' : x' ≠ 0)
    (hA : y - 135 * x - 180 ≠ 0)
    (d : (y' - 135 * x' - 180) * x ^ 3 = -129600 * (y - 135 * x - 180)) :
    padicValRat 5 (y' - 135 * x' - 180) + 3 * padicValRat 5 x =
      2 + padicValRat 5 (y - 135 * x - 180) := by
  have hAB : (y' - 135 * x' - 180) * (y' + 135 * x' + 180) = x' ^ 3 := by
    simp only [f] at heq'; linear_combination heq'
  have hA' : y' - 135 * x' - 180 ≠ 0 := fun h => pow_ne_zero 3 hx' (by rw [← hAB, h, zero_mul])
  have h := congrArg (padicValRat 5) d
  rw [padicValRat.mul hA' (pow_ne_zero 3 hx), padicValRat.pow,
    padicValRat.mul (by norm_num) hA, padicValRat.neg, v5_129600] at h
  push_cast at h; linarith

/-- **`E(ℚ) = 3E(ℚ) + E(ℚ)[3]`.** -/
theorem weak3 (P : Pt) : ∃ Q t : Pt, (3 : ℕ) • t = 0 ∧ P = (3 : ℕ) • Q + t := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, 0, nsmul_zero 3, by rw [nsmul_zero, add_zero]; rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, Point.some x y h, (three_torsion_iff h).mpr hx, by rw [nsmul_zero, zero_add]⟩
  have heq : y ^ 2 = f x := (SuppliedFirstCurve.equation_iff x y).mp h.1
  have hAB : (y - 135 * x - 180) * (y + 135 * x + 180) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hA : y - 135 * x - 180 ≠ 0 := fun h => pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  obtain ⟨x₁, y₁, h₁, e₁, hx₁, d₁⟩ := add_T h hx
  have heq₁ : y₁ ^ 2 = f x₁ := (SuppliedFirstCurve.equation_iff x₁ y₁).mp h₁.1
  have hAB₁ : (y₁ - 135 * x₁ - 180) * (y₁ + 135 * x₁ + 180) = x₁ ^ 3 := by
    simp only [f] at heq₁; linear_combination heq₁
  have hA₁ : y₁ - 135 * x₁ - 180 ≠ 0 := fun h => pow_ne_zero 3 hx₁ (by rw [← hAB₁, h, zero_mul])
  obtain ⟨x₂, y₂, h₂, e₂, hx₂, d₂⟩ := add_T h₁ hx₁
  have heq₂ : y₂ ^ 2 = f x₂ := (SuppliedFirstCurve.equation_iff x₂ y₂).mp h₂.1
  have v₁ := val5_add_T heq₁ hx hx₁ hA d₁
  have v₂ := val5_add_T heq₂ hx₁ hx₂ hA₁ d₂
  have hcase : (3 : ℤ) ∣ padicValRat 5 (y - 135 * x - 180) ∨
      (3 : ℤ) ∣ padicValRat 5 (y₁ - 135 * x₁ - 180) ∨
      (3 : ℤ) ∣ padicValRat 5 (y₂ - 135 * x₂ - 180) := by omega
  rcases hcase with hc | hc | hc
  · obtain ⟨U, hU⟩ := delta_cube heq hx hc
    obtain ⟨Q, hQ⟩ := third_of_cube h hx hU
    exact ⟨Q, 0, nsmul_zero 3, by rw [hQ, add_zero]⟩
  · obtain ⟨U, hU⟩ := delta_cube heq₁ hx₁ hc
    obtain ⟨Q, hQ⟩ := third_of_cube h₁ hx₁ hU
    refine ⟨Q, -T, ?_, ?_⟩
    · rw [neg_nsmul, three_T, neg_zero]
    · rw [← hQ, ← e₁]; abel
  · obtain ⟨U, hU⟩ := delta_cube heq₂ hx₂ hc
    obtain ⟨Q, hQ⟩ := third_of_cube h₂ hx₂ hU
    refine ⟨Q, -(T + T), ?_, ?_⟩
    · rw [neg_nsmul, nsmul_add, three_T, add_zero, neg_zero]
    · rw [← hQ, ← e₂, ← e₁]; abel

/-- **`E(ℚ) = {0, (0, ±180)}`.** -/
theorem rational_points (P : Pt) : (3 : ℕ) • P = 0 :=
  torsion_of_weak3_of tripling_bound weak3 P

/-- `Y² = X³ + (135X + 180)²` has no rational point with `X > 0`. -/
theorem no_positivePoint : ¬ RectangleQuotient.PositivePoint 1 45 := by
  unfold RectangleQuotient.PositivePoint
  rintro ⟨X, Y, hX, hXY⟩
  have h := nonsingular_of (x := X) (y := Y) (by simp only [f]; linear_combination hXY)
  have := (three_torsion_iff h).mp (rational_points _)
  linarith

/-- **The first supplied table is excluded at every positive rational scale**: no positive base
and scale make all nine offsets `{0, 1, 14, 45, 46, 59, 105, 106, 119}` positive rational
cubes. -/
theorem first_excluded : ¬ ShapeTranslate.Realizable ShapeTranslate.firstOffsets :=
  SuppliedShapeExclusion.first_excluded_of_points (Or.inl no_positivePoint)

end OMA.SemiMagicCubes.SuppliedFirstDescent

#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.composite
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.triple_of_trivial_class
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.class45
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.local5
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.delta_cube
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.third_of_cube
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.weak3
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.rational_points
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.no_positivePoint
#print axioms OMA.SemiMagicCubes.SuppliedFirstDescent.first_excluded
