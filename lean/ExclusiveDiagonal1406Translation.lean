import ExclusiveDiagonal1406Exact

/-! # Translation by `±S` in the dual descent on `y² = x³ + 16·1406²`, `S = P₁ − P₂`

The cover is `H : t³ − v³ = 11248w³` of `E₆ : y² = x³ + 5624²`, with
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))` and flex origin `O′ = (1 : 1 : 0)`.

`P₁` and `P₂` have the same rational Kummer class `(0, 0, 1)` at `(2, 19, 37)`. So
`S = P₁ − P₂ = (53183753/14884, −387988599141/1815848)` (`S_eq`) lifts to
`S′ = (−7229 : −7357 : 122)`. Its dual class is `f(S′) = (−7229 + 7357η)/128`, where
`f = (t − ηv)/(t − v)`. Up to cubes this is `c₁ = 4(−7229 + 7357η)`. The class of `−S` is
`c₂ = 4(7357 − 7229η) = η·c̄₁`.

This file proves, with no hypothesis:

* `transl_S`: class `c₁` gives `P − S ∈ 3E₆(ℚ)`.
* `transl_mS`: class `c₂` gives `P + S ∈ 3E₆(ℚ)`.

The case `x(P) = x(S)` (`P = ±S`) is excluded; `x_S` handles it directly.

How `transl_S` goes:
* `R = P′ − S′` is quadratic: the negated third point of the line through `P′` and
  `−S′ = (7357 : 7229 : 122)`.
* `H_R` is `F(R) = q·F`. `E_R` matches `x(φ̂(R))` with Mathlib's `x(P − S)`.
* `K_R`: `25461832692575449·f(R)·ℓ_A³ = (7229 + 14586η)·f(P′)·ℓ_B³`, with
  `ℓ_A = −122t + 122ηv + (7357η − 7229)w` through `S′` and `T′`, and `ℓ_B` through
  `−(S′ + T′)` and `O′`.
* `(7229 + 14586η)·c₁ = 25461832692575449·η²·1406²/42883³`. So the class becomes `η²·1406²`, and
  `ExclusiveDiagonal1406Exact.exact_class0` applies to `R`.

The cofactors were found by exact polynomial division (sympy); Lean re-checks each one with
`linear_combination`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation

open WeierstrassCurve ExclusiveDiagonal1406Curve RectangleQuotientRankDual NumberField
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₃)
open ExclusiveDiagonalReduction (negY_c)

/-! ## The point `P′ − S′` of the cover -/

def tR (t v w : ℤ) : ℤ := 53183753 * t ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2
def vR (t v w : ℤ) : ℤ := 52258441 * t * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2
def wR (t v w : ℤ) : ℤ := -897554 * t ^ 2 + 54125449 * t * w + 881938 * v ^ 2 - 52258441 * v * w

theorem H_R {t v w : ℤ} (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) :
    tR t v w ^ 3 - vR t v w ^ 3 = 11248 * wR t v w ^ 3 := by
  simp only [tR, vR, wR]
  linear_combination (158563979293406927893849*t^3 - 459283378321520859642123*t^2*v - 1471361025397623042559296*t^2*w + 443440817059935648272907*t*v^2 + 2841215537461543656102528*t*v*w + 4551061505701337533820928*t*w^2 - 142714910166801822060121*v^3 - 1371605199364880732179776*v^2*w - 4394076789701356770865152*v*w^2 - 4692290668561836447367168*w^3) * hH

/-- `x(P + (−S))·59536w²D² = (1815848(t³ + v³) − 775977198282w³)² − 4D²(14884tv + 53183753w²)`
with `D = 14884tv − 53183753w²`, and this equals `59536w²D²·t_R v_R / w_R²`. -/
theorem E_R {t v w : ℚ} (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) :
    ((1815848 * (t ^ 3 + v ^ 3) - 775977198282 * w ^ 3) ^ 2 -
        4 * (14884 * t * v - 53183753 * w ^ 2) ^ 2 * (14884 * t * v + 53183753 * w ^ 2)) *
        (-897554 * t ^ 2 + 54125449 * t * w + 881938 * v ^ 2 - 52258441 * v * w) ^ 2 =
      59536 * w ^ 2 * (14884 * t * v - 53183753 * w ^ 2) ^ 2 *
        ((53183753 * t ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2) *
          (52258441 * t * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2)) := by
  linear_combination (2656318564495710695467264*t^7 - 320369437360572845681191168*t^6*w - 5220205763963434176303616*t^5*v^2 + 309318585800751357872941312*t^5*v*w + 9659663732220223056051325504*t^5*w^2 - 2656318564495710695467264*t^4*v^3 + 314795522995729387172669696*t^4*v^2*w - 18652924883083014261239583872*t^4*v*w^2 - 2240402762685695460369844503680*t^4*w^3 + 2564691278217457228523776*t^3*v^4 + 16432498832146643959906304*t^3*v^3*w + 46971158931722612368690541376*t^3*v^2*w^2 + 270207264345551827900671246124160*t^3*w^4 + 5220205763963434176303616*t^2*v^5 - 309318585800751357872941312*t^2*v^4*w - 46316451547853527417747927872*t^2*v^3*w^2 - 293584372165303538075315363840*t^2*v^2*w^3 - 125224532417968773130082710190656*t^2*v*w^4 - 8147191982746822942070649007112480*t^2*w^5 - 314795522995729387172669696*t*v^5*w + 18652924883083014261239583872*t*v^4*w^2 + 141605095774302963506751258057280*t*v^2*w^4 + 209808099084917744410422839392256*t*v*w^5 - 24863979480079842202343388622403584*t*w^6 - 2564691278217457228523776*v^7 + 303936938528426201721284864*v^6*w - 9004754625499971361652329024*v^5*w^2 + 2220817407663949974207328806016*v^4*w^3 - 263185066229552366615488195716224*v^3*w^4 + 7797396900710795320751492487018784*v^2*w^5 - 25304232540454751567663620154243072*v*w^6 + 1499379483893011467890494345041173504*w^7) * hH

/-- The class identity `K₁·f(R)·ℓ_A³ = (7229 + 14586η)·f(P′)·ℓ_B³`, cleared of denominators. -/
theorem K_R {R : Type*} [CommRing R] {z t v w : R} (hz : z ^ 2 + z + 1 = 0)
    (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) :
    25461832692575449 * (((53183753 * t ^ 2 - 54125449 * t * v + 167415232 * v * w -
        9920038624 * w ^ 2) -
        z * (52258441 * t * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2)) *
        (t - v) * (-122 * t + 122 * z * v + (7357 * z - 7229) * w) ^ 3) =
      (7229 + 14586 * z) * ((t - z * v) *
        ((53183753 * t ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2) -
          (52258441 * t * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2)) *
        ((-881938 * z - 1779492) * t + (881938 * z + 1779492) * v + 159567643 * z * w) ^ 3) := by
  linear_combination (532144228519243228420971815376*t^3*z^4 + 3484869731011092378705746268616*t^3*z^3 + 8095732625876194775530837678896*t^3*z^2 + 7592359034634586036537214357856*t^3*z - 292507825537994375499966433000*t^3 - 532144228519243228420971815376*t^2*v*z^5 - 6145754808090082974148910545624*t^2*v*z^4 - 25521154843861164215048899916824*t^2*v*z^3 - 48073516167839290736181387123024*t^2*v*z^2 - 30337584495127735759078750136704*t^2*v*z - 5871412546223454214071857628144*t^2*v - 290515150559665175186954894477352*t^2*w*z^4 - 1319711349894671018850309444443060*t^2*w*z^3 - 1779072358472004473198422409653488*t^2*w*z^2 - 154107064163543266740887704396564*t^2*w*z - 443926658201487287505025782785340*t^2*w + 2660885077078990595443164277008*t*v^2*z^5 + 22747356306625725083742695992072*t*v^2*z^4 + 75333075132104151124669628135872*t*v^2*z^3 + 104303640437739459461525569568208*t*v^2*z^2 + 67004076201918809437744436459712*t*v^2*z + 19163855052648650411424381040216*t*v^2 + 290515150559665175186954894477352*t*v*w*z^5 + 2481860933350909634212785072094292*t*v*w*z^4 + 7058320934185508597581823762242496*t*v*w*z^3 + 6373502231186168131148488617839196*t*v*w*z^2 + 2832181388211232895273702098495612*t*v*w*z + 901491797367831820950737458080376*t*v*w + 53170355540043099527650761749607996*t*w^2*z^4 + 135475698253486337757600278563597334*t*w^2*z^3 + 29580135992213293273332656443996830*t*w^2*z^2 + 55486786937423543628734584469724476*t*w^2*z - 25434576167189699806375472390301598*t*w^2 - 5321934088640755644224633754144*v^3*z^5 - 39641707859020958840829117309472*v^3*z^4 - 102624436877871119295562127237960*v^3*z^3 - 119290116586816283612466284624016*v^3*z^2 - 80038201458755349154109394731072*v^3*z - 21958843160308285471701442645864*v^3 - 1162149583456238615362475627651232*v^2*w*z^5 - 7022517441506651004734442818936768*v^2*w*z^4 - 13693622185547069769250880537797188*v^2*w*z^3 - 11698266954669972758702073096156972*v^2*w*z^2 - 5822374180184665623751729373924364*v^2*w*z - 478024052762494883853873076442428*v^2*w - 53170355540043099527650761749607996*v*w^2*z^5 - 295002864104128640660488794151734986*v*w^2*z^4 - 408288389979004470877883208517447746*v*w^2*z^3 - 225637823942532477372481725283716336*v*w^2*z^2 - 61490126145927428589402657461722172*v*w^2*z + 50403299031303070472387515615433788*v*w^2 - 3311208678750306518481730066644488478*w^3*z^4 - 1316947586055377897993836768310960650*w^3*z^3 - 1750274762654076826351672870894599375*w^3*z^2 + 1560933916096229692130057195749889103*w^3*z - 433327176598698928357836102583638725*w^3) * hH + (4789789860121512415803661938768*t^2*v^4*z^3 + 24161098900675877552811612300688*t^2*v^4*z^2 + 24331463524255091603551389513104*t^2*v^4*z + 4961421421099123423699702349904*t^2*v^4 + 1743268865793146880351041466347760*t^2*v^3*w*z^3 + 6602592585627871464667758891180676*t^2*v^3*w*z^2 + 4033993927597508953333301655444764*t^2*v^3*w*z - 416648106739953486960810581255484*t^2*v^3*w + 159527165850642302902888515588137652*t^2*v^2*w^2*z^3 + 378708253986791177604550552073450916*t^2*v^2*w^2*z^2 - 16668611920307344907698882134754974*t^2*v^2*w^2*z - 24961567834221820816688970385386654*t^2*v^2*w^2 + 3311208678750306518481730066644488478*t^2*v*w^3*z^3 + 4620550351453900868995657262237556392*t^2*v*w^3*z^2 - 3701916522850488973958708614733466467*t^2*v*w^3*z + 803090506058961882102189563768989194*t^2*v*w^3 + 5128704301477305587094218502218103872*t^2*w^4*z^2 - 14710541275554873807636267845991953600*t^2*w^4*z - 162247888842058612337476438510116864*t^2*w^4 + 9664890506189959232430703978656*t*v^5*z^2 + 31581461460752483715433921827848*t*v^5*z + 16997421739209162048001740295960*t*v^5 - 871634432896573440175520733173880*t*v^4*w*z^3 - 1326574288565153267067663766178740*t*v^4*w*z^2 + 1303536561959278336428500841654708*t*v^4*w*z + 894672159502448370814683657697912*t*v^4*w - 159527165850642302902888515588137652*t*v^3*w^2*z^3 - 191888605061374898953104529124704082*t*v^3*w^2*z^2 + 128554882067646294120165982372165398*t*v^3*w^2*z - 25441731197081249655698545230047134*t*v^3*w^2 - 6605429774795942496888826886626949436*t*v^2*w^3*z^3 + 821944122772249801680611892702205194*t*v^2*w^3*z^2 + 1629218669427449360233007502212440330*t*v^2*w^3*z - 223540064169643707652155900284748613*t*v^2*w^3 - 6826114851930413009269599183814884096*t*v*w^4*z^3 + 26087026613881895158287082208566782976*t*v*w^4*z^2 + 41382715576768559134889493707660771520*t*v*w^4*z + 3698594186649011792028490173475552640*t*v*w^4 + 690010417633879350026620780388197440416*t*w^5*z^2 + 426347200988308975377090743117938400640*t*w^5*z - 190668489486759615816468586040404418240*t*w^5 - 4789789860121512415803661938768*v^6*z^3 - 33825989406865836785242316279344*v^6*z^2 - 55912924985007575318985311340952*v^6*z - 21958843160308285471701442645864*v^6 - 871634432896573440175520733173880*v^5*w*z^3 - 5276018297062718197600095125001936*v^5*w*z^2 - 5337530489556787289761802497099472*v^5*w*z - 478024052762494883853873076442428*v^5*w - 186819648925416278651446022948746834*v^4*w^2*z^2 - 111886270147338949212467100237410424*v^4*w^2*z + 50403299031303070472387515615433788*v^4*w^2 + 3257333122403659746828770477157226014*v^3*w^3*z^3 - 5658286330362443345282627452958302130*v^3*w^3*z^2 + 1771021519131043615810381133424362969*v^3*w^3*z - 680320244465846523343533929464316997*v^3*w^3 - 2978029249290245045824658022924918144*v^2*w^4*z^3 - 75752605631369435516417518493610509952*v^2*w^4*z^2 - 61809137222912892180084582114638107072*v^2*w^4*z - 3766468157936452321082013175071300992*v^2*w^4 - 587650996161063683592651307646332587072*v*w^5*z^3 - 2827741732281817834736255021683372359296*v*w^5*z^2 - 774720955181107866665988690328215358368*v*w^5*z + 471516684262306809067772048236691291360*v*w^5 - 37244475218583447719882499789617206400544*w^6*z^2 + 22431448770632557123247823819655521009344*w^6*z - 4874064082382165546168940481860768378800*w^6) * hz

/-! ## The points `±S` -/

theorem hSm : E6.Nonsingular (53183753 / 14884) (387988599141 / 1815848) := E6_nonsing (by norm_num)
theorem hSp : E6.Nonsingular (53183753 / 14884) (-387988599141 / 1815848) := E6_nonsing (by norm_num)

/-- `S = P₁ − P₂`. -/
def Sp : E6.Point := .some (53183753 / 14884) (-387988599141 / 1815848) hSp
/-- `−S`. -/
def Sm : E6.Point := .some (53183753 / 14884) (387988599141 / 1815848) hSm

theorem Sm_eq : Sm = -Sp := by
  rw [Sp, Affine.Point.neg_some, Sm]
  simp only [negY_c]
  norm_num

theorem S_eq : P1 + -P2 = Sp := by
  rw [P1, P2, Affine.Point.neg_some, Affine.Point.add_of_X_ne (by norm_num), Sp]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_X_ne (by norm_num)]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve_a₁, curve_a₂,
    curve_a₃]
  norm_num

/-- `x = 53183753/14884` forces `P = ±S`. -/
theorem x_S {y : ℚ} (h : E6.Nonsingular (53183753 / 14884) y) :
    Affine.Point.some (53183753 / 14884) y h = Sp ∨ Affine.Point.some (53183753 / 14884) y h = Sm := by
  have e := eqn6 h
  have hy : (y + 387988599141 / 1815848) * (y - 387988599141 / 1815848) = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp hy with h1 | h1
  · left; have : y = -387988599141 / 1815848 := by linarith
    subst this; rfl
  · right; have : y = 387988599141 / 1815848 := by linarith
    subst this; rfl

/-! ## Translation of the class `c₁ = 4(−7229 + 7357η)` -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Class `c₁ = 4(−7229 + 7357η)`: `P − S ∈ 3E₆(ℚ)`.** -/
theorem transl_S {x y : ℚ} (h : E6.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3))
    (hxS : x ≠ 53183753 / 14884) {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (4 * (-7229 + 7357 * η)) * γ ^ 3) :
    ∃ Q : E6.Point, Affine.Point.some x y h + Sm = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : (t : ℚ) ^ 3 - (v : ℚ) ^ 3 = 11248 * (w : ℚ) ^ 3 := by exact_mod_cast hH
  have hDq : 14884 * (t : ℚ) * v - 53183753 * w ^ 2 ≠ 0 := by
    intro h0; apply hxS; rw [hx]; field_simp; linear_combination h0
  have hDz : 14884 * t * v - 53183753 * w ^ 2 ≠ 0 := by
    intro h0; apply hDq; exact_mod_cast h0
  -- the cover point `R` of `P − S`
  set TR := tR t v w with hTR
  set VR := vR t v w with hVR
  set WR := wR t v w with hWR
  have hHR : TR ^ 3 - VR ^ 3 = 11248 * WR ^ 3 := H_R hH
  have eR := E_R hq
  have cTR : ((TR : ℤ) : ℚ) =
      53183753 * (t : ℚ) ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cVR : ((VR : ℤ) : ℚ) =
      52258441 * (t : ℚ) * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have cWR : ((WR : ℤ) : ℚ) =
      -897554 * (t : ℚ) ^ 2 + 54125449 * t * w + 881938 * v ^ 2 - 52258441 * v * w := by
    rw [hWR, wR]; push_cast; ring
  rw [← cTR, ← cVR, ← cWR] at eR
  -- `w_R ≠ 0`
  have hWR0 : WR ≠ 0 := by
    intro h0
    have hq0 : ((WR : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [hq0] at eR
    have hTV0q : (TR : ℚ) * VR = 0 := by
      have : 59536 * (w : ℚ) ^ 2 * (14884 * (t : ℚ) * v - 53183753 * w ^ 2) ^ 2 *
          ((TR : ℚ) * VR) = 0 := by
        rw [← eR]; ring
      exact (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')) (pow_ne_zero 2 hDq))
    have hTV0 : TR * VR = 0 := by exact_mod_cast hTV0q
    have hTV : TR = VR := by
      have : TR ^ 3 = VR ^ 3 := by rw [h0] at hHR; linear_combination hHR
      exact (Odd.pow_inj (by decide : Odd 3)).mp this
    have hT0 : TR = 0 := by
      rw [← hTV] at hTV0; exact mul_self_eq_zero.mp hTV0
    have hV0 : VR = 0 := by rw [← hTV, hT0]
    rw [hTR, tR] at hT0; rw [hVR, vR] at hV0; rw [hWR, wR] at h0
    -- `R = (−(Lv − 7229Q), −(Lt − 7357Q), Lw − 122Q)` with `L` linear and `Q` quadratic
    have et : (54125449 * t - 52258441 * v - 167415232 * w) * t -
        7357 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2) = 0 := by linear_combination -hV0
    have ev' : (54125449 * t - 52258441 * v - 167415232 * w) * v -
        7229 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2) = 0 := by linear_combination -hT0
    have ew : (54125449 * t - 52258441 * v - 167415232 * w) * w -
        122 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2) = 0 := by linear_combination h0
    have hLD : (54125449 * t - 52258441 * v - 167415232 * w) ^ 2 *
        (14884 * t * v - 53183753 * w ^ 2) = 0 := by
      linear_combination 14884 * ((54125449 * t - 52258441 * v - 167415232 * w) * v) * et +
        14884 * 7357 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2) * ev' -
        53183753 * ((54125449 * t - 52258441 * v - 167415232 * w) * w +
          122 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2)) * ew
    have hL0 : 54125449 * t - 52258441 * v - 167415232 * w = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hLD).resolve_right hDz)
    have hQ0 : 7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2 = 0 := by
      have : 122 * (7357 * t ^ 2 - 7229 * v ^ 2 - 1372256 * w ^ 2) = 0 := by
        linear_combination w * hL0 - ew
      linarith
    have hsq : 9920038624 * (122 * v - 7229 * w) ^ 2 = 0 := by
      linear_combination (54125449 * t + 52258441 * v + 167415232 * w) * hL0 - 398200928293 * hQ0
    have h3v : 122 * v - 7229 * w = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hsq).resolve_left (by norm_num))
    have h3t : 54125449 * (122 * t - 7357 * w) = 0 := by
      linear_combination 122 * hL0 + 52258441 * h3v
    have h3t' : 122 * t - 7357 * w = 0 := (mul_eq_zero.mp h3t).resolve_left (by norm_num)
    exact hDz (by linear_combination (122 * v) * h3t' + 7357 * w * h3v)
  have htvR : TR ≠ VR := by
    intro h0
    apply hWR0
    have : 11248 * WR ^ 3 = 0 := by rw [← hHR, h0]; ring
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hWRq : (WR : ℚ) ≠ 0 := by exact_mod_cast hWR0
  -- `x(P − S) = t_R v_R / w_R²`
  have hlam : (((y - 387988599141 / 1815848) / (x - 53183753 / 14884)) ^ 2 - x -
      53183753 / 14884) * (59536 * (w : ℚ) ^ 2 * (14884 * (t : ℚ) * v - 53183753 * w ^ 2) ^ 2) =
      (1815848 * ((t : ℚ) ^ 3 + v ^ 3) - 775977198282 * w ^ 3) ^ 2 -
        4 * (14884 * (t : ℚ) * v - 53183753 * w ^ 2) ^ 2 *
          (14884 * (t : ℚ) * v + 53183753 * w ^ 2) := by
    have hxw : x * (w : ℚ) ^ 2 = t * v := by rw [hx]; field_simp
    have hl : ((y - 387988599141 / 1815848) / (x - 53183753 / 14884)) *
        (244 * w * (14884 * (t : ℚ) * v - 53183753 * w ^ 2)) =
        1815848 * ((t : ℚ) ^ 3 + v ^ 3) - 775977198282 * w ^ 3 := by
      have hl0 : ((y - 387988599141 / 1815848) / (x - 53183753 / 14884)) *
          (x - 53183753 / 14884) = y - 387988599141 / 1815848 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hxS)
      have hyw : 2 * (w : ℚ) ^ 3 * y = (t : ℚ) ^ 3 + v ^ 3 := by rw [hy]; field_simp
      linear_combination (-3631696 * (w : ℚ) *
        ((y - 387988599141 / 1815848) / (x - 53183753 / 14884))) * hxw +
        3631696 * (w : ℚ) ^ 3 * hl0 + 1815848 * hyw
    linear_combination (((y - 387988599141 / 1815848) / (x - 53183753 / 14884)) *
        (244 * w * (14884 * (t : ℚ) * v - 53183753 * w ^ 2)) +
      (1815848 * ((t : ℚ) ^ 3 + v ^ 3) - 775977198282 * w ^ 3)) * hl -
      59536 * (14884 * (t : ℚ) * v - 53183753 * w ^ 2) ^ 2 * hxw
  have hx3 : E6.addX x (53183753 / 14884) (E6.slope x (53183753 / 14884) y (387988599141 / 1815848)) =
      ((TR : ℚ) * (VR : ℚ)) / (WR : ℚ) ^ 2 := by
    rw [Affine.slope_of_X_ne hxS]
    simp only [Affine.addX, curve_a₁, curve_a₂, mul_zero, add_zero, sub_zero]
    rw [eq_div_iff (pow_ne_zero 2 hWRq)]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (59536 : ℚ) ≠ 0)
      (pow_ne_zero 2 hw')) (pow_ne_zero 2 hDq))
    linear_combination (WR : ℚ) ^ 2 * hlam + eR
  -- the class of `R` is `η²·1406²`
  have hHK : (t : 𝓞 K) ^ 3 - (v : 𝓞 K) ^ 3 = 11248 * (w : 𝓞 K) ^ 3 := by exact_mod_cast hH
  have kid := K_R (R := 𝓞 K) hrel hHK
  have cT : ((TR : ℤ) : 𝓞 K) =
      53183753 * (t : 𝓞 K) ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cV : ((VR : ℤ) : 𝓞 K) =
      52258441 * (t : 𝓞 K) * v + 167415232 * t * w - 53183753 * v ^ 2 - 10095687392 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have hAP : ((t : 𝓞 K) - v) ≠ 0 := by
    rw [← Int.cast_sub]; exact_mod_cast sub_ne_zero.mpr htv
  have hK1 : (25461832692575449 : 𝓞 K) ≠ 0 := by norm_num
  have hclass : ((TR : 𝓞 K) - VR * η) *
      (42883 * δ * (-122 * (t : 𝓞 K) + 122 * η * v + (7357 * η - 7229) * w)) ^ 3 =
      ((TR - VR : ℤ) : 𝓞 K) * (η ^ 2 * 1976836) *
        (γ * ((-881938 * η - 1779492) * (t : 𝓞 K) + (881938 * η + 1779492) * v +
          159567643 * η * w)) ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero hK1 hAP)
    push_cast at he ⊢
    rw [cT, cV]
    linear_combination (42883 : 𝓞 K) ^ 3 * δ ^ 3 * kid +
      (42883 : 𝓞 K) ^ 3 * (7229 + 14586 * (η : 𝓞 K)) *
        ((53183753 * (t : 𝓞 K) ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2) -
          (52258441 * (t : 𝓞 K) * v + 167415232 * t * w - 53183753 * v ^ 2 -
            10095687392 * w ^ 2)) *
        ((-881938 * η - 1779492) * (t : 𝓞 K) + (881938 * η + 1779492) * v +
          159567643 * η * w) ^ 3 * he -
      16484353564506776222668 * ((t : 𝓞 K) - v) *
        ((53183753 * (t : 𝓞 K) ^ 2 - 54125449 * t * v + 167415232 * v * w - 9920038624 * w ^ 2) -
          (52258441 * (t : 𝓞 K) * v + 167415232 * t * w - 53183753 * v ^ 2 -
            10095687392 * w ^ 2)) * γ ^ 3 *
        ((-881938 * η - 1779492) * (t : 𝓞 K) + (881938 * η + 1779492) * v +
          159567643 * η * w) ^ 3 * hrel
  -- `ℓ_A(P′) ≠ 0`, since `P′ ≠ S′`
  have hlA : (-122 * (t : 𝓞 K) + 122 * η * v + (7357 * η - 7229) * w) ≠ 0 := by
    intro h0
    have hp : ev (η : 𝓞 K) ((-122 * t - 7229 * w, 122 * v + 7357 * w) : ℤ × ℤ) =
        ev (η : 𝓞 K) ((0, 0) : ℤ × ℤ) := by
      simp only [ev]; push_cast; linear_combination h0
    have hpp := RectangleQuotientRankFactorization.ev_inj hζ hp
    simp only [Prod.mk.injEq] at hpp
    apply hDz
    linear_combination (-122 * v) * hpp.1 - 7229 * w * hpp.2
  have hδ' : 42883 * δ * (-122 * (t : 𝓞 K) + 122 * η * v + (7357 * η - 7229) * w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hδ) hlA
  rw [Sm, Affine.Point.add_of_X_ne hxS]
  exact ExclusiveDiagonal1406Exact.exact_class0 hζ _ hHR htvR hx3 hδ' hclass

include hζ in
/-- **Class `c₂ = 4(7357 − 7229η)`: `P + S ∈ 3E₆(ℚ)`**, by conjugating to `−P`, which has
class `c₁`. -/
theorem transl_mS {x y : ℚ} (h : E6.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3))
    (hxS : x ≠ 53183753 / 14884) {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (4 * (7357 - 7229 * η)) * γ ^ 3) :
    ∃ Q : E6.Point, Affine.Point.some x y h + Sp = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hcube := RectangleQuotientRankFactorization.eta_cube hζ
  have hrel2 := root_sq hrel
  obtain ⟨dp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ δ
  obtain ⟨gp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ γ
  have eL : ∀ z : 𝓞 K, ev z ((t, -v) : ℤ × ℤ) = (t : 𝓞 K) - v * z := fun z => by
    simp only [ev]; push_cast; ring
  have eC : ∀ z : 𝓞 K, ev z ((29428, -28916) : ℤ × ℤ) = 29428 - 28916 * z := fun z => by
    simp only [ev]; push_cast; ring
  -- the class equation as pairs, then conjugated (`η ↦ η²`)
  have hp : zmul ((t, -v) : ℤ × ℤ) (zcube dp) =
      zmul (zsmul (t - v) ((29428, -28916) : ℤ × ℤ)) (zcube gp) := by
    apply RectangleQuotientRankFactorization.ev_inj hζ
    rw [ev_zmul hrel, ev_zmul hrel, ev_zcube hrel, ev_zcube hrel, ev_zsmul, eL, eC]
    push_cast at he ⊢
    linear_combination he
  have hc := congrArg (ev ((η : 𝓞 K) ^ 2)) hp
  rw [ev_zmul hrel2, ev_zmul hrel2, ev_zcube hrel2, ev_zcube hrel2, ev_zsmul, eL, eC] at hc
  push_cast at hc
  have hδ2 : ev ((η : 𝓞 K) ^ 2) dp ≠ 0 := by
    intro h0
    apply hδ
    have hn := ev_norm hrel dp
    rw [h0, mul_zero] at hn
    have : dp = (0, 0) := znorm_eq_zero (by exact_mod_cast hn.symm)
    rw [this]; simp [ev]
  -- `−P = (x, −y)` with cover point `(−v : −t : w)` of class `c₁`
  have hN : E6.Nonsingular x (-y) := E6_nonsing (by linear_combination eqn6 h)
  have hneg : -(Affine.Point.some x y h) = Affine.Point.some x (-y) hN := by
    rw [Affine.Point.neg_some]; simp only [negY6]
  obtain ⟨Q, hQ⟩ := transl_S hζ hN (t := -v) (v := -t) (w := w)
    (by linear_combination hH) hw (fun h0 => htv (by linarith)) (by rw [hx]; push_cast; ring)
    (by rw [hy]; push_cast; ring) hxS hδ2 (γ := ev ((η : 𝓞 K) ^ 2) gp) (by
      push_cast
      linear_combination (η : 𝓞 K) * hc + ((v : 𝓞 K) * (ev ((η : 𝓞 K) ^ 2) dp) ^ 3 -
        28916 * ((t : 𝓞 K) - v) * (ev ((η : 𝓞 K) ^ 2) gp) ^ 3) * hcube)
  refine ⟨-Q, ?_⟩
  rw [neg_nsmul, ← hQ, ← hneg, Sm_eq, neg_add, neg_neg, neg_neg]

end Eisenstein

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation.H_R
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation.K_R
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation.S_eq
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation.transl_S
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Translation.transl_mS
