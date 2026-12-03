import Mathlib

/-!
# Sections with denominators on the fiber `μ = 3/4`: the next positive corner families

Statements behind `witness_search_row_k3.py` and `witness_search_fresh_family.py`
(`witness_search.md` §14).  Build from the publication repository with `lake build +WitnessFreshFamily`.

The fiber is the one of `WitnessTripleContact.lean`: the rectangle `aF, bF, cF, dF`, the corner row
`uF, u2F` (`M₀ − M₁`) and the corner column `sF, s2F` (`M₀' − M₁'`).  The definitions are repeated so
that this module stands alone.  The row curve is `Y³ − X³ = cF³ − aF³` through `M₀ = (aF, cF)` and
`M₁ = (dF, bF)`.  The column curve is `Y³ − X³ = dF³ − aF³` through `M₀' = (aF, dF)` and `M₁' = (cF, bF)`.

Proved here.

1. `rect`, `corner_row`, `corner_col`: the rectangle and the two corner sections.
2. The sections with denominators of the row curve, written `(X/W, Y/W)`: `R1 = 2M₁ − M₀`, `R2 = 2M₁`
   and `R3 = 2(M₀ − M₁)`.  The column curve has `C1 = 2M₁' − M₀'`, `C2 = 2M₁'` and `C3 = 2(M₀' − M₁')`.
   - `row_R1`, `row_R2`, `row_R3` prove `Y³ − X³ = (cF³ − aF³) W³`, and `col_C1`, `col_C2`, `col_C3`
     prove `Y³ − X³ = (dF³ − aF³) W³`, as polynomial identities.
   - `neg_point` proves the negation `(X, Y) ↦ (−Y, −X)`.

   A rectangle, a row identity and a column identity make a grid additive.  So every one of the eight
   families of `witness_search_fresh_family.py` is an eight-cube family.  `family_R1` states this for
   the genus-16 family `(−1, 2; 1, −1)`: new row `R1`, new column `M₀' − M₁'`.
3. `WR1_ne_zero`: the denominator of `R1` has no rational zero, so that family is defined at every
   rational `t`.
4. `ninth_R1` and `GR1_hom`: the ninth value of the family `(−1, 2; 1, −1)` is `GR1 t / (2368 WR1 t)³`.
   `GR1` has an explicit integer homogeneous form `GR1h` of degree 18.
5. `box_R1` is the **bounded exclusion** on the genus-16 family `(−1, 2; 1, −1)`.  The ninth value is
   not a rational cube for any rational `t` whose numerator and denominator are at most 40 in absolute
   value.  This covers 1959 reduced points.  Completeness is by kernel reflection, with certificates
   modulo primes `p ≡ 1 (mod 3)`.
6. `example_family`, `example_eight_cubes` and `example_ninth_not_cube` concern the family at `t = 1`.
   Scaled by `575843136`, it is the positive integer grid

       [[ 6334274496, 27532499940, 34209167652],
        [25157147004, 33182960712, 38190461496],
        [80392692871, 81442244935, ·          ]].

   Its eight cells are distinct.  Its ninth value is `19 mod 31`, and the cubes mod 31 are
   `0, ±1, ±2, ±4, ±8, ±15`.  So the ninth value is not a rational cube: this is the obstruction
   that the example tests.

Not proved here (computational; `witness_search.md` §14 states each pending proposition):

- That the row curve has `E(ℚ(t)) = ⟨M₀, M₁⟩`.  This needs:
  - the Shioda–Tate formula;
  - the Frobenius-equivariant cycle class map `NS ⊗ ℚ_ℓ → H²` (the Tate conjecture is not needed);
  - injectivity of Néron–Severi specialization;
  - Shioda's height pairing with the type IV local contributions;
  - the point counts of `witness_search_row_k3.py`.
- The genera 16 and 22 of the cube covers.
- The sieve of the eight families to height 300 on 550 fibers.
-/

namespace OMA.WitnessFreshFamily

/- ## 1. The fiber and its corner sections -/

def aF (t : ℚ) : ℚ := -37 / 4 + 59 / 2 * t - 37 / 4 * t ^ 2
def bF (t : ℚ) : ℚ := 197 / 32 + 509 / 16 * t + 629 / 32 * t ^ 2
def cF (t : ℚ) : ℚ := -555 / 64 + 1197 / 32 * t + 1221 / 64 * t ^ 2
def dF (t : ℚ) : ℚ := 291 / 64 + 1419 / 32 * t - 333 / 64 * t ^ 2
def uF (t : ℚ) : ℚ := -333 / 64 - 357 / 32 * t + 5955 / 64 * t ^ 2
def u2F (t : ℚ) : ℚ := -37 / 32 - 157 / 16 * t + 2987 / 32 * t ^ 2
def sF (t : ℚ) : ℚ := 118809 / 2368 + 573 / 32 * t - 555 / 64 * t ^ 2
def s2F (t : ℚ) : ℚ := 59543 / 1184 + 275 / 16 * t - 37 / 32 * t ^ 2

theorem rect (t : ℚ) : aF t ^ 3 + bF t ^ 3 = cF t ^ 3 + dF t ^ 3 := by
  simp only [aF, bF, cF, dF]
  ring

theorem corner_row (t : ℚ) : u2F t ^ 3 - uF t ^ 3 = cF t ^ 3 - aF t ^ 3 := by
  simp only [uF, u2F, cF, aF]
  ring

theorem corner_col (t : ℚ) : s2F t ^ 3 - sF t ^ 3 = dF t ^ 3 - aF t ^ 3 := by
  simp only [sF, s2F, dF, aF]
  ring

/-- Negation on `Y³ − X³ = D` is `(X, Y) ↦ (−Y, −X)`; it turns `R1` into the row `M₀ − 2M₁`. -/
theorem neg_point {X Y D : ℚ} (h : Y ^ 3 - X ^ 3 = D) : (-X) ^ 3 - (-Y) ^ 3 = D := by
  linear_combination h

/- ## 2. Sections with denominators -/

/-- The section `2M₁ − M₀` of the row curve is `(XR1/WR1, YR1/WR1)`. -/
def XR1 (t : ℚ) : ℚ :=
  20781235 + 236869026 * t - 153424659 * t ^ 2 - 6462090916 * t ^ 3 + 14688722013 * t ^ 4 + 133081391202 * t ^ 5 - 2354616989 * t ^ 6
def YR1 (t : ℚ) : ℚ :=
  -26041229 - 562714590 * t - 3289421523 * t ^ 2 + 1016460380 * t ^ 3 + 46289921181 * t ^ 4 + 51888169698 * t ^ 5 + 45556698403 * t ^ 6
/-- `WR1 = 768 (131t² − 74t − 13)(22897t² + 6002t + 577)`. -/
def WR1 (t : ℚ) : ℚ :=
  -5760768 - 92716032 * t - 511658496 * t ^ 2 - 697433088 * t ^ 3 + 2303621376 * t ^ 4

/-- The section `2M₁` of the row curve is `(XR2/WR2, YR2/WR2)`. -/
def XR2 (t : ℚ) : ℚ :=
  -4680184948 + 170359117408 * t + 4303084664144 * t ^ 2 + 28740571902112 * t ^ 3 + 54259423279688 * t ^ 4 - 35970183699296 * t ^ 5 - 58684116735664 * t ^ 6 - 13988593444256 * t ^ 7 - 2597414723188 * t ^ 8
def YR2 (t : ℚ) : ℚ :=
  28425984927 + 619264798008 * t + 4474337845284 * t ^ 2 + 13294389577224 * t ^ 3 + 33250820832570 * t ^ 4 + 124734937847688 * t ^ 5 + 39043878691236 * t ^ 6 + 5281580610744 * t ^ 7 - 1338212801313 * t ^ 8
/-- `WR2 = (925t² + 4874t + 685)(2112367t⁴ + 340252t³ + 6983994t² + 1545436t + 125263), up to a constant`. -/
def WR2 (t : ℚ) : ℚ :=
  5491529920 + 106825953408 * t + 795670990656 * t ^ 2 + 2284965611264 * t ^ 3 + 612195461952 * t ^ 4 + 679066230912 * t ^ 5 + 125052126400 * t ^ 6

/-- The section `2(M₀ − M₁)` of the row curve is `(XR3/WR3, YR3/WR3)`. -/
def XR3 (t : ℚ) : ℚ :=
  5435066900 + 80514767008 * t - 363954870736 * t ^ 2 - 5716657482656 * t ^ 3 + 12030845781368 * t ^ 4 + 127466951695456 * t ^ 5 - 271650697712080 * t ^ 6 - 637234669289312 * t ^ 7 + 1249453541205524 * t ^ 8
def YR3 (t : ℚ) : ℚ :=
  -12026491137 - 98011123656 * t + 543248381604 * t ^ 2 + 4090560760584 * t ^ 3 - 13052435570310 * t ^ 4 - 29617999098744 * t ^ 5 + 116657749665828 * t ^ 6 - 502134060963912 * t ^ 7 + 1281706214449215 * t ^ 8
/-- `WR3 = (11929t² − 1342t − 407)(35575531t⁴ − 8001908t³ − 1964382t² + 306508t + 91723), up to a constant`. -/
def WR3 (t : ℚ) : ℚ :=
  -2389200704 - 15861825408 * t + 94869337920 * t ^ 2 + 611155912448 * t ^ 3 - 1739122781376 * t ^ 4 - 9164615880576 * t ^ 5 + 27160352595136 * t ^ 6

/-- The section `2M₁' − M₀'` of the column curve is `(XC1/WC1, YC1/WC1)`. -/
def XC1 (t : ℚ) : ℚ :=
  7150147988003 - 35503711646910 * t - 68099166189699 * t ^ 2 - 36035094872036 * t ^ 3 - 6001136411667 * t ^ 4 - 747441645054 * t ^ 5 - 354555652141 * t ^ 6
def YC1 (t : ℚ) : ℚ :=
  -6941558568349 - 21494526279486 * t - 52805400256707 * t ^ 2 - 48735229981412 * t ^ 3 - 13213387724883 * t ^ 4 + 2368043655042 * t ^ 5 + 1123302759443 * t ^ 6
/-- `WC1 = (1369t² + 962t − 2903)(124579t² + 428534t + 414739), up to a constant`. -/
def WC1 (t : ℚ) : ℚ :=
  -924662259456 - 649002458112 * t + 474911663616 * t ^ 2 + 542598177792 * t ^ 3 + 130981363968 * t ^ 4

/-- The section `2M₁'` of the column curve is `(XC2/WC2, YC2/WC2)`. -/
def XC2 (t : ℚ) : ℚ :=
  -158809869196 + 549006092704 * t - 2221063288144 * t ^ 2 - 43627544719520 * t ^ 3 - 33662259427912 * t ^ 4 + 36142535908192 * t ^ 5 + 49109776701104 * t ^ 6 + 18138087204256 * t ^ 7 + 2075408408180 * t ^ 8
def YC2 (t : ℚ) : ℚ :=
  -162770312865 + 877421222712 * t - 11157008711388 * t ^ 2 + 32146516166664 * t ^ 3 + 74358159953850 * t ^ 4 + 65286724409736 * t ^ 5 + 39618799813284 * t ^ 6 + 15706016637624 * t ^ 7 + 2639086693023 * t ^ 8
/-- `WC2 = (2479t² + 4430t − 161)(1537387t⁴ + 5471116t³ + 4855458t² − 866228t + 681931), up to a constant`. -/
def WC2 (t : ℚ) : ℚ :=
  -7026617024 + 202266690432 * t - 187431157056 * t ^ 2 + 1182812803328 * t ^ 3 + 2305677117120 * t ^ 4 + 1303905342336 * t ^ 5 + 243915671872 * t ^ 6

/-- The section `2(M₀' − M₁')` of the column curve is `(XC3/WC3, YC3/WC3)`. -/
def XC3 (t : ℚ) : ℚ :=
  -198313957300304195372 - 289231765414655754592 * t + 39959895953886147376 * t ^ 2 + 171280426711464410720 * t ^ 3 + 30550134515444805112 * t ^ 4 - 19278097915733498272 * t ^ 5 - 2022723337936430288 * t ^ 6 + 995265799862372000 * t ^ 7 - 47362272956670764 * t ^ 8
def YC3 (t : ℚ) : ℚ :=
  -202043329352265983247 - 270225252747602398392 * t - 175905700606719509604 * t ^ 2 - 77552441418283850376 * t ^ 3 + 9461362980113531430 * t ^ 4 + 19438162727127342072 * t ^ 5 - 87818133828500964 * t ^ 6 - 1429357376880864312 * t ^ 7 + 176976277285809585 * t ^ 8
/-- `WC3 = (23273t² − 83102t − 237895)(372958039t⁴ − 1012452164t³ − 1032212310t² + 9884067964t + 14148565303), up to a constant`. -/
def WC3 (t : ℚ) : ℚ :=
  -7970387128449014080 - 8352277991546264448 * t - 583825920123256512 * t ^ 2 + 1318190128682442496 * t ^ 3 - 67750208748470976 * t ^ 4 - 129189456145968000 * t ^ 5 + 20553890581820096 * t ^ 6

theorem row_R1 (t : ℚ) : YR1 t ^ 3 - XR1 t ^ 3 = (cF t ^ 3 - aF t ^ 3) * WR1 t ^ 3 := by
  simp only [YR1, XR1, WR1, cF, aF]
  ring

theorem row_R2 (t : ℚ) : YR2 t ^ 3 - XR2 t ^ 3 = (cF t ^ 3 - aF t ^ 3) * WR2 t ^ 3 := by
  simp only [YR2, XR2, WR2, cF, aF]
  ring

theorem row_R3 (t : ℚ) : YR3 t ^ 3 - XR3 t ^ 3 = (cF t ^ 3 - aF t ^ 3) * WR3 t ^ 3 := by
  simp only [YR3, XR3, WR3, cF, aF]
  ring

theorem col_C1 (t : ℚ) : YC1 t ^ 3 - XC1 t ^ 3 = (dF t ^ 3 - aF t ^ 3) * WC1 t ^ 3 := by
  simp only [YC1, XC1, WC1, dF, aF]
  ring

theorem col_C2 (t : ℚ) : YC2 t ^ 3 - XC2 t ^ 3 = (dF t ^ 3 - aF t ^ 3) * WC2 t ^ 3 := by
  simp only [YC2, XC2, WC2, dF, aF]
  ring

theorem col_C3 (t : ℚ) : YC3 t ^ 3 - XC3 t ^ 3 = (dF t ^ 3 - aF t ^ 3) * WC3 t ^ 3 := by
  simp only [YC3, XC3, WC3, dF, aF]
  ring

/- ## 3. The family `(−1, 2; 1, −1)` -/

theorem WR1_factor (t : ℚ) :
    WR1 t = 768 * (131 * t ^ 2 - 74 * t - 13) * (22897 * t ^ 2 + 6002 * t + 577) := by
  simp only [WR1]
  ring

theorem not_sq_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro h
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.Prime.irrational_sqrt Nat.prime_three
  have hq : (q : ℝ) ^ 2 = 3 := by exact_mod_cast h
  exact hirr ⟨|q|, by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hq]⟩

theorem WR1_ne_zero (t : ℚ) : WR1 t ≠ 0 := by
  rw [WR1_factor]
  have h2 : 0 < 22897 * t ^ 2 + 6002 * t + 577 := by nlinarith [sq_nonneg (22897 * t + 3001)]
  have h1 : 131 * t ^ 2 - 74 * t - 13 ≠ 0 := by
    intro h
    exact not_sq_three ((131 * t - 37) / 32) (by linear_combination (131 / 1024) * h)
  exact mul_ne_zero (mul_ne_zero (by norm_num) h1) h2.ne'

/-- **The genus-16 family `(−1, 2; 1, −1)`.** For every rational `t` the grid
`[[aF, cF, sF], [dF, bF, s2F], [XR1/WR1, YR1/WR1, ·]]` is additive: it is an eight-cube grid. -/
theorem family_R1 (t : ℚ) :
    aF t ^ 3 + bF t ^ 3 = cF t ^ 3 + dF t ^ 3 ∧
      (YR1 t / WR1 t) ^ 3 - (XR1 t / WR1 t) ^ 3 = cF t ^ 3 - aF t ^ 3 ∧
      s2F t ^ 3 - sF t ^ 3 = dF t ^ 3 - aF t ^ 3 := by
  refine ⟨rect t, ?_, corner_col t⟩
  rw [div_pow, div_pow, div_sub_div_same, div_eq_iff (pow_ne_zero 3 (WR1_ne_zero t))]
  exact row_R1 t

/-- `sF = SR / 2368` and `aF = AR / 4`. -/
def SR (t : ℚ) : ℚ := 118809 + 42402 * t - 20535 * t ^ 2
def AR (t : ℚ) : ℚ := -37 + 118 * t - 37 * t ^ 2
def GR1 (t : ℚ) : ℚ := (2368 * XR1 t) ^ 3 + (SR t * WR1 t) ^ 3 - (592 * AR t * WR1 t) ^ 3

theorem ninth_R1 (t : ℚ) :
    (XR1 t / WR1 t) ^ 3 + sF t ^ 3 - aF t ^ 3 = GR1 t / (2368 * WR1 t) ^ 3 := by
  have hW := WR1_ne_zero t
  simp only [GR1, SR, AR, sF, aF]
  field_simp
  ring

def XR1h (m n : ℤ) : ℤ :=
  20781235 * n ^ 6 + 236869026 * m * n ^ 5 - 153424659 * m ^ 2 * n ^ 4 - 6462090916 * m ^ 3 * n ^ 3 + 14688722013 * m ^ 4 * n ^ 2 + 133081391202 * m ^ 5 * n - 2354616989 * m ^ 6

def WR1h (m n : ℤ) : ℤ :=
  -5760768 * n ^ 4 - 92716032 * m * n ^ 3 - 511658496 * m ^ 2 * n ^ 2 - 697433088 * m ^ 3 * n + 2303621376 * m ^ 4

def SRh (m n : ℤ) : ℤ := 118809 * n ^ 2 + 42402 * m * n - 20535 * m ^ 2
def ARh (m n : ℤ) : ℤ := -37 * n ^ 2 + 118 * m * n - 37 * m ^ 2
def GR1h (m n : ℤ) : ℤ :=
  (2368 * XR1h m n) ^ 3 + (SRh m n * WR1h m n) ^ 3 - (592 * ARh m n * WR1h m n) ^ 3

theorem XR1_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : XR1 ((m : ℚ) / n) * (n : ℚ) ^ 6 = (XR1h m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [XR1, XR1h]
  push_cast
  field_simp
  try ring

theorem WR1_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : WR1 ((m : ℚ) / n) * (n : ℚ) ^ 4 = (WR1h m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [WR1, WR1h]
  push_cast
  field_simp
  try ring

theorem SR_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : SR ((m : ℚ) / n) * (n : ℚ) ^ 2 = (SRh m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [SR, SRh]
  push_cast
  field_simp
  try ring

theorem AR_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : AR ((m : ℚ) / n) * (n : ℚ) ^ 2 = (ARh m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [AR, ARh]
  push_cast
  field_simp
  try ring

theorem GR1_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    GR1 ((m : ℚ) / n) * (n : ℚ) ^ 18 = (GR1h m n : ℚ) := by
  have h1 := XR1_hom m hn
  have h2 := WR1_hom m hn
  have h3 := SR_hom m hn
  have h4 := AR_hom m hn
  simp only [GR1, GR1h]
  push_cast
  rw [← h1, ← h2, ← h3, ← h4]
  ring

/- Kernel-checked certificates (proof by reflection, `decide +kernel`), as in
`WitnessTripleContact.lean`. -/

def primesL : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]

def nonCubeRes (p r : ℕ) : Bool := (List.range p).all fun x => x * x * x % p != r

def certified (v : ℤ) : Bool :=
  primesL.any fun p => (v % (p : ℤ)).toNat != 0 && nonCubeRes p (v % (p : ℤ)).toNat

/-- The ninth value at `m/n` is a cube iff `GR1h m n` is. -/
def checkBoxR1 (H : ℕ) : Bool :=
  (List.range (2 * H + 1)).all fun i => (List.range H).all fun j =>
    (Int.gcd ((i : ℤ) - H) ((j : ℤ) + 1) != 1) || certified (GR1h ((i : ℤ) - H) ((j : ℤ) + 1))

theorem checkBoxR1_40 : checkBoxR1 40 = true := by decide +kernel

/-- An integer that is a rational cube is an integer cube. -/
theorem int_cube_of_rat_cube {M : ℤ} {r : ℚ} (h : (M : ℚ) = r ^ 3) : ∃ k : ℤ, M = k ^ 3 := by
  have hden : r.den ^ 3 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h1 | h1
    · exact h1
    · omega
  refine ⟨r.num, ?_⟩
  have hr : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one h1
  have hM : (M : ℚ) = (r.num : ℚ) ^ 3 := by rw [hr]; exact h
  exact_mod_cast hM

theorem not_rat_cube_of_zmod {p : ℕ} {M : ℤ} (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3 := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := int_cube_of_rat_cube hr
  exact hnc k (by push_cast; ring)

theorem certified_spec {v : ℤ} (h : certified v = true) : ¬ ∃ r : ℚ, (v : ℚ) = r ^ 3 := by
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpv
  obtain ⟨-, hres⟩ := hpv
  have hp0 : 0 < p := by
    simp only [primesL, List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have : NeZero p := ⟨hp0.ne'⟩
  have hvp : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hvlt : v % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
  apply not_rat_cube_of_zmod (p := p)
  intro x hx
  have hval := List.all_eq_true.mp hres x.val (List.mem_range.mpr (ZMod.val_lt x))
  simp only [bne_iff_ne, ne_eq] at hval
  apply hval
  have key : ((x.val * x.val * x.val : ℕ) : ZMod p) = (((v % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : ((((v % (p : ℤ)).toNat : ℕ) : ℤ) : ZMod p) = ((v % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hvp]
    rw [Int.cast_natCast] at e
    rw [e, ZMod.intCast_mod, ← hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [key, Nat.mod_eq_of_lt (by omega)]

lemma gcd_num_den (t : ℚ) : Int.gcd t.num t.den = 1 := by
  simpa [Int.gcd, Int.natAbs_natCast] using t.reduced

/-- **Bounded exclusion on the genus-16 family `(−1, 2; 1, −1)` of the fiber `μ = 3/4`.** For every
rational `t` whose numerator and denominator are at most 40 in absolute value, the ninth value of the
eight-cube grid of `family_R1` is not a rational cube. -/
theorem box_R1 (t : ℚ) (hnum : t.num.natAbs ≤ 40) (hden : t.den ≤ 40) :
    ¬ ∃ Z : ℚ, (XR1 t / WR1 t) ^ 3 + sF t ^ 3 - aF t ^ 3 = Z ^ 3 := by
  rintro ⟨Z, hZ⟩
  rw [ninth_R1, div_eq_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) (WR1_ne_zero t)))] at hZ
  have hn := t.den_pos
  have hrow := List.all_eq_true.mp checkBoxR1_40 (t.num + 40).toNat
    (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow (t.den - 1) (List.mem_range.mpr (by omega))
  have e1 : (((t.num + 40).toNat : ℕ) : ℤ) - (40 : ℕ) = t.num := by omega
  have e2 : (((t.den - 1 : ℕ) : ℕ) : ℤ) + 1 = (t.den : ℤ) := by omega
  simp only [e1, e2, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcell
  rcases hcell with hg | hc
  · exact hg (gcd_num_den t)
  · apply certified_spec hc
    have hhom := GR1_hom t.num t.den_nz
    rw [Rat.num_div_den] at hhom
    refine ⟨Z * (2368 * WR1 t) * (t.den : ℚ) ^ 6, ?_⟩
    rw [← hhom, hZ]
    ring

/-- **Exact open goal** (not proved): the family `(−1, 2; 1, −1)` has no rational point at all. -/
def FamilyR1OpenGoal : Prop := ∀ t : ℚ, ¬ ∃ Z : ℚ, (XR1 t / WR1 t) ^ 3 + sF t ^ 3 - aF t ^ 3 = Z ^ 3

/- ## 4. The example at `t = 1` -/

theorem example_family :
    (575843136 : ℚ) * aF 1 = 6334274496 ∧ (575843136 : ℚ) * cF 1 = 27532499940 ∧
      (575843136 : ℚ) * sF 1 = 34209167652 ∧ (575843136 : ℚ) * dF 1 = 25157147004 ∧
      (575843136 : ℚ) * bF 1 = 33182960712 ∧ (575843136 : ℚ) * s2F 1 = 38190461496 ∧
      (575843136 : ℚ) * (XR1 1 / WR1 1) = 80392692871 ∧
      (575843136 : ℚ) * (YR1 1 / WR1 1) = 81442244935 := by
  norm_num [aF, bF, cF, dF, sF, s2F, XR1, YR1, WR1]

theorem example_eight_cubes :
    ([6334274496, 27532499940, 34209167652, 25157147004, 33182960712, 38190461496, 80392692871,
        81442244935] : List ℕ).Nodup ∧
      (∀ x ∈ ([6334274496, 27532499940, 34209167652, 25157147004, 33182960712, 38190461496,
        80392692871, 81442244935] : List ℕ), 0 < x) ∧
      (6334274496 : ℤ) ^ 3 + 33182960712 ^ 3 = 27532499940 ^ 3 + 25157147004 ^ 3 ∧
      (81442244935 : ℤ) ^ 3 - 80392692871 ^ 3 = 27532499940 ^ 3 - 6334274496 ^ 3 ∧
      (38190461496 : ℤ) ^ 3 - 34209167652 ^ 3 = 25157147004 ^ 3 - 6334274496 ^ 3 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- The ninth value `80392692871³ + 34209167652³ − 6334274496³` is positive and is not a rational
cube (it is `19 mod 31`). -/
theorem example_ninth_not_cube :
    0 < (80392692871 : ℤ) ^ 3 + 34209167652 ^ 3 - 6334274496 ^ 3 ∧
      ¬ ∃ r : ℚ, ((((80392692871 : ℤ) ^ 3 + 34209167652 ^ 3 - 6334274496 ^ 3 : ℤ)) : ℚ) = r ^ 3 :=
  ⟨by norm_num, certified_spec (by decide +kernel)⟩

end OMA.WitnessFreshFamily

#print axioms OMA.WitnessFreshFamily.rect
#print axioms OMA.WitnessFreshFamily.corner_row
#print axioms OMA.WitnessFreshFamily.corner_col
#print axioms OMA.WitnessFreshFamily.neg_point
#print axioms OMA.WitnessFreshFamily.row_R1
#print axioms OMA.WitnessFreshFamily.row_R2
#print axioms OMA.WitnessFreshFamily.row_R3
#print axioms OMA.WitnessFreshFamily.col_C1
#print axioms OMA.WitnessFreshFamily.col_C2
#print axioms OMA.WitnessFreshFamily.col_C3
#print axioms OMA.WitnessFreshFamily.WR1_ne_zero
#print axioms OMA.WitnessFreshFamily.family_R1
#print axioms OMA.WitnessFreshFamily.ninth_R1
#print axioms OMA.WitnessFreshFamily.GR1_hom
#print axioms OMA.WitnessFreshFamily.box_R1
#print axioms OMA.WitnessFreshFamily.example_family
#print axioms OMA.WitnessFreshFamily.example_eight_cubes
#print axioms OMA.WitnessFreshFamily.example_ninth_not_cube
