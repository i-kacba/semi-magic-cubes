import WholeSquareFaceNormChartMinimum
import RootHeightCredit
import WholeSquareSecantArea

/-! The strip lattice, its real curvature vector, and the lattice with the
remaining determinant congruences. -/
namespace OMA.SemiMagicCubes.WholeSquareDeterminantLattices

open ResearchClaims WholeSquareMixedMinor WholeSquareFaceNormCofactor WholeSquareCubicSlopeDet
open WholeSquareFaceNormJoint WholeSquareTwoAgreementResidual WholeSquareGapRemainder

abbrev Pair := Fin 2 → ℤ

def first {R : Type} [Ring R] (g : Grid R) (i : Fin 3) := g i 1-g i 0
def last {R : Type} [Ring R] (g : Grid R) (i : Fin 3) := g i 2-g i 1

def normal {R : Type} [Ring R] (u v : Fin 3 → R) (i : Fin 3) :=
  u (next i)*v (prev i)-u (prev i)*v (next i)

def area (x y : Pair) : ℤ := x 0*y 1-x 1*y 0

def stripNormal {R : Type} [Ring R] (g : Grid R) := normal (first g) (last g)

theorem normal_determinants {R : Type} [CommRing R] (g : Grid R) :
    (stripNormal g 0+stripNormal g 1+stripNormal g 2=minor g) ∧
    (g 0 0*stripNormal g 0+g 1 0*stripNormal g 1+g 2 0*stripNormal g 2=(Matrix.of g).det) := by
  constructor
  · simp [stripNormal,normal,first,last,minor,m,next_zero,next_one,next_two,
      prev_zero,prev_one,prev_two]
    ring
  · simp [stripNormal,normal,first,last,Matrix.det_fin_three,next_zero,next_one,next_two,
      prev_zero,prev_one,prev_two]
    ring

theorem normal_cofactors {R : Type} [CommRing R] (g : Grid R) (i : Fin 3) :
    stripNormal g i=cof g i 0+cof g i 1+cof g i 2 := by
  simp [stripNormal,normal,first,last,cof,diag,anti,next_zero,next_one,next_two,
    prev_zero,prev_one,prev_two]
  ring

theorem strip_order {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < stripNormal g 0 ∧ stripNormal g 1 < 0 ∧ 0 < stripNormal g 2 := by
  have cube := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have sec (i k : Fin 3) (hk : i<k) : 0 < WholeSquareSecantArea.area (g i) (g k) :=
    (WholeSquareSecantArea.secant_area (hg.2.2.1 i) (hg.2.2.1 k) (hg.2.1 i 0) (hg.2.1 k 0)
      (sub_pos.mpr (cube (hg.2.2.2.1 0 hk)))
      (fun j => by linarith only [AxialSearch.rectangle hg i k 0 j])).1
  refine ⟨?_,?_,?_⟩
  · simpa only [stripNormal,normal,first,last,next_zero,prev_zero,WholeSquareSecantArea.area,mul_comm]
      using sec 1 2 (by decide)
  · have u := sec 0 2 (by decide)
    simp only [stripNormal,normal,first,last,next_one,prev_one]
    rw [show (g 2 1-g 2 0)*(g 0 2-g 0 1)-(g 0 1-g 0 0)*(g 2 2-g 2 1) =
      -WholeSquareSecantArea.area (g 0) (g 2) by
        unfold WholeSquareSecantArea.area
        ring]
    exact neg_neg_of_pos u
  · simpa only [stripNormal,normal,first,last,next_two,prev_two,WholeSquareSecantArea.area,mul_comm]
      using sec 0 1 (by decide)

def secondDivisor (g : Grid ℤ) := common (cof g)

theorem smith_primitive {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g) :
    (secondDivisor g)^2 ∣ (Matrix.of g).det ∧ secondDivisor g ∣ minor g := by
  have one (i j : Fin 3) : (secondDivisor g)^2 ∣ cof (cof g) i j := by
    unfold cof diag anti
    rw [pow_two]
    apply dvd_sub <;> exact mul_dvd_mul (common_dvd _ _ _) (common_dvd _ _ _)
  have both : (secondDivisor g)^2 ∣ common (cof (cof g)) := by
    apply Int.ofNat_dvd.mpr
    change ((secondDivisor g)^2).natAbs ∣
      (Finset.univ : Finset (Fin 3 × Fin 3)).gcd (fun x => (cof (cof g) x.1 x.2).natAbs)
    apply Finset.dvd_gcd
    rintro ⟨i,j⟩ _
    exact Int.natAbs_dvd_natAbs.mpr (one i j)
  constructor
  · apply Int.natAbs_dvd_natAbs.mp
    have d := Int.natAbs_dvd_natAbs.mpr both
    unfold common at d
    simpa only [Int.natAbs_natCast, coupled_gcd prim] using d
  · rw [← (normal_determinants g).1]
    have h (i : Fin 3) : secondDivisor g ∣ stripNormal g i := by
      rw [normal_cofactors]
      exact dvd_add (dvd_add (common_dvd _ _ _) (common_dvd _ _ _)) (common_dvd _ _ _)
    exact dvd_add (dvd_add (h 0) (h 1)) (h 2)

theorem smith_gap_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (S : Finset ℕ) :
    (secondDivisor g)^3 ∣
      (Int.gcd (SixGaps.gapProduct g) (minor g * multiplier g S) : ℤ) := by
  have one (i j : Fin 3) : secondDivisor g ∣ omitted g i j := by
    have e : omitted g i j = -(cof g i j * faceNorm g i j) := by
      unfold omitted
      linear_combination cof_norm hg i j
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (common_dvd _ _ _) _)
  have f : omitted g 0 0 * omitted g 1 1 * omitted g 2 2 = SixGaps.gapProduct g := by
    rw [← omitted_times_gapBlock g 0 0]
    simp only [gapBlock,omitted,next_zero,prev_zero]
    ring
  have d₁ : (secondDivisor g)^3 ∣ SixGaps.gapProduct g := by
    rw [← f, pow_succ, pow_two]
    exact mul_dvd_mul (mul_dvd_mul (one 0 0) (one 1 1)) (one 2 2)
  have d₂ : (secondDivisor g)^3 ∣ minor g * multiplier g S := by
    obtain ⟨hd,hk⟩ := smith_primitive prim
    rw [pow_succ', multiplier, ←mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hk hd) _
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact Int.dvd_gcd (Int.ofNat_dvd_left.mpr (Int.natAbs_dvd_natAbs.mpr d₁))
    (Int.ofNat_dvd_left.mpr (Int.natAbs_dvd_natAbs.mpr d₂))

/-- The second determinantal divisor alone leaves a quotient above
height to the power 7/2, up to the displayed absolute constant. -/
theorem smith_only_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {H : ℤ}
    (hH : SixGaps.gapProduct g = (secondDivisor g)^3 * H) :
    (g 2 2)^7 < 27 * H^2 := by
  have zp := hg.2.1 2 2
  have dp := RootDeterminant.det_pos_int hg
  have hD := (Int.le_of_dvd dp (smith_primitive prim).1).trans
    (RootHeightCredit.det_le_three_cubes hg)
  have hp := pow_le_pow_left₀ (sq_nonneg (secondDivisor g)) hD 3
  have h6 : (secondDivisor g)^6 ≤ 27*(g 2 2)^9 := by
    simpa only [←pow_mul,mul_pow,show (2:ℕ)*3=6 by decide,show (3:ℕ)*3=9 by decide,
      show (3:ℤ)^3=27 by decide] using hp
  have low := pow_lt_pow_left₀ (RootHeightCredit.eighth_power_lt_gap_product hg)
    (pow_nonneg zp.le 8) (by decide : (2:ℕ)≠0)
  rw [hH,mul_pow,←pow_mul,←pow_mul] at low
  have e : (g 2 2)^7 * (g 2 2)^9 < (27*H^2)*(g 2 2)^9 := by
    calc
      _ = ((g 2 2)^8)^2 := by ring
      _ < (secondDivisor g)^6 * H^2 := by simpa only [←pow_mul] using low
      _ ≤ (27*H^2)*(g 2 2)^9 := by
        have h := mul_le_mul_of_nonneg_right h6 (sq_nonneg H)
        rwa [mul_right_comm] at h
  exact lt_of_mul_lt_mul_right e (pow_nonneg zp.le 9)

def lowerGap (g : Grid ℤ) := g 0 1^3-g 0 0^3
def upperGap (g : Grid ℤ) := g 0 2^3-g 0 1^3

def curvature (g : Grid ℤ) (i : Fin 3) :=
  upperGap g*first g i-lowerGap g*last g i

theorem curvature_normal {R : Type} [CommRing R] (u v : Fin 3 → R) (h k : R) (i : Fin 3) :
    normal u (fun j => k*u j-h*v j) i = -h * normal u v i := by
  unfold normal
  ring

theorem curvature_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0 < curvature g i ∧
      9*(g i 0)^5*curvature g i ≤ lowerGap g*upperGap g*(lowerGap g+upperGap g) := by
  let a := g i 0
  let b := g i 1
  let c := g i 2
  let q := b^2+b*a+a^2
  let r := c^2+c*b+b^2
  have ap : 0 < a := hg.2.1 i 0
  have ab : a < b := hg.2.2.1 i (by decide)
  have bc : b < c := hg.2.2.1 i (by decide)
  have bp := ap.trans ab
  have cp := bp.trans bc
  have ac := ab.trans bc
  have l : lowerGap g = (b-a)*q := by
    unfold lowerGap
    linear_combination -(hg.2.2.2.2 i 1)
  have h : upperGap g = (c-b)*r := by
    unfold upperGap
    linear_combination (hg.2.2.2.2 i 1) - (hg.2.2.2.2 i 2)
  have e : curvature g i=(b-a)*(c-b)*(c-a)*(a+b+c) := by
    unfold curvature first last
    rw [l,h]
    change (c-b)*r*(b-a)-(b-a)*q*(c-b)=_
    unfold r q
    ring
  have wp : 0 < curvature g i := by
    rw [e]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc)) (sub_pos.mpr ac)) (by omega)
  refine ⟨wp, ?_⟩
  have ba : a^2 ≤ b^2 := pow_le_pow_left₀ ap.le ab.le 2
  have ca : a^2 ≤ c^2 := pow_le_pow_left₀ ap.le ac.le 2
  have qab : a*a ≤ b*a := mul_le_mul_of_nonneg_right ab.le ap.le
  have rcb : a*a ≤ c*b := mul_le_mul ac.le ab.le ap.le cp.le
  have qmin : 3*a^2 ≤ q := by dsimp [q]; nlinarith only [ba,qab]
  have rmin : 3*a^2 ≤ r := by dsimp [r]; nlinarith only [ba,ca,rcb]
  have qr : 9*a^4 ≤ q*r := by
    have z : 0 ≤ 3*a^2 := by positivity
    have hmul := mul_le_mul qmin rmin z (z.trans qmin)
    nlinarith only [hmul]
  have abc : a*b ≤ c*c := mul_le_mul ac.le bc.le bp.le cp.le
  have dr : a*(r-q) ≤ lowerGap g+upperGap g := by
    rw [l,h]
    have z := mul_nonneg (sub_nonneg.mpr ac.le) (sub_nonneg.mpr abc)
    dsimp [q,r]
    nlinarith only [z]
  have eq : q*r*curvature g i = lowerGap g*upperGap g*(r-q) := by
    rw [l,h,e]
    unfold r q
    ring
  have lh : 0 ≤ lowerGap g*upperGap g := by
    rw [l,h]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) ((by positivity : 0 ≤ 3*a^2).trans qmin))
      (mul_nonneg (sub_nonneg.mpr bc.le) ((by positivity : 0 ≤ 3*a^2).trans rmin))
  calc
    _ = (9*a^4)*(a*curvature g i) := by change 9*a^5*curvature g i = _; ring
    _ ≤ (q*r)*(a*curvature g i) :=
      mul_le_mul_of_nonneg_right qr (mul_nonneg ap.le wp.le)
    _ = a*(q*r*curvature g i) := by ring
    _ = lowerGap g*upperGap g*(a*(r-q)) := by rw [eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left dr lh

private theorem remainder_dvd' {a b k : ℤ} (ap : 0 < a) :
    remainder a b ∣ k ↔ a ∣ b*k := by
  constructor
  · intro h
    have v := mul_dvd_mul (Int.gcd_dvd_right a b) h
    rwa [mul_comm (Int.gcd a b : ℤ) (remainder a b),
      remainder, Int.ediv_mul_cancel (Int.gcd_dvd_left a b)] at v
  · exact complementary_dvd ap

private theorem remainder_pos' {a b : ℤ} (ap : 0 < a) : 0 < remainder a b := by
  have e : remainder a b * (Int.gcd a b : ℤ) = a :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (e.symm ▸ ap : 0 < remainder a b * (Int.gcd a b : ℤ)) (by positivity)

theorem cofactor_gap_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) (k : ℤ) :
    cofactor g S ∣ k ↔ SixGaps.gapProduct g ∣ multiplier g S * (minor g*k) := by
  change remainder (WholeSquareMixedVandermonde.residual g) (multiplier g S) ∣ k ↔ _
  rw [remainder_dvd' (WholeSquareMixedVandermonde.residual_pos hg)]
  change remainder (SixGaps.gapProduct g) (minor g) ∣ multiplier g S*k ↔ _
  rw [remainder_dvd' (ResidualGapProduct.gapProduct_pos hg)]
  ring_nf

theorem gap_factor {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    cofactor g S * (Int.gcd (SixGaps.gapProduct g) (minor g * multiplier g S) : ℤ) =
      SixGaps.gapProduct g := by
  let d := SixGaps.gapProduct g
  let b := minor g*multiplier g S
  have ap : 0 < d := ResidualGapProduct.gapProduct_pos hg
  have same (k : ℤ) : cofactor g S ∣ k ↔ remainder d b ∣ k := by
    rw [cofactor_gap_dvd hg S, remainder_dvd' ap]
    change d ∣ multiplier g S*(minor g*k) ↔ d ∣ (minor g*multiplier g S)*k
    rw [show multiplier g S*(minor g*k)=(minor g*multiplier g S)*k by ring]
  have eq : cofactor g S = remainder d b := le_antisymm
    (Int.le_of_dvd (remainder_pos' ap) ((same _).mpr dvd_rfl))
    (Int.le_of_dvd (WholeSquareCubicCofactor.pos hg S) ((same _).mp dvd_rfl))
  rw [eq]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem smith_remaining_needed {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (S : Finset ℕ) {J C : ℤ}
    (hj : (Int.gcd (SixGaps.gapProduct g) (minor g * multiplier g S) : ℤ) =
      (secondDivisor g)^3 * J)
    (cap : cofactor g S ≤ C*(g 2 2)^3) :
    g 2 2 < 27*C^2*J^2 := by
  have e := gap_factor hg S
  rw [hj] at e
  have hs : SixGaps.gapProduct g = (secondDivisor g)^3*(cofactor g S*J) := by
    rw [← e]
    ring
  have low := smith_only_floor hg prim hs
  have z : 0 ≤ (g 2 2)^6 := pow_nonneg (hg.2.1 2 2).le _
  apply lt_of_mul_lt_mul_right _ z
  calc
    _ = (g 2 2)^7 := by ring
    _ < 27*(cofactor g S*J)^2 := low
    _ ≤ 27*C^2*J^2*(g 2 2)^6 := by
      have b := pow_le_pow_left₀ (WholeSquareCubicCofactor.pos hg S).le cap 2
      have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (sq_nonneg J))
        (by decide : (0:ℤ) ≤ 27)
      calc
        _ = 27*((cofactor g S)^2*J^2) := by ring
        _ ≤ 27*((C*(g 2 2)^3)^2*J^2) := w
        _ = _ := by ring

def image (g : Grid ℤ) (x : Pair) (i : Fin 2) := m g i 0*x 0+m g i 1*x 1
def residualMember (g : Grid ℤ) (S : Finset ℕ) (x : Pair) : Prop :=
  ∀ i, SixGaps.gapProduct g ∣ multiplier g S * image g x i

noncomputable def reducedModulus (g : Grid ℤ) (S : Finset ℕ) :=
  remainder (SixGaps.gapProduct g) (multiplier g S)

theorem residual_period {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) (x : Pair) (t : ℤ) :
    residualMember g S (fun i => t*x i) ↔
      remainder (reducedModulus g S) (Int.gcd (image g x 0) (image g x 1) : ℤ) ∣ t := by
  let n := reducedModulus g S
  have dp := ResidualGapProduct.gapProduct_pos hg
  have np : 0 < n := remainder_pos' dp
  have f (i : Fin 2) : image g (fun j => t*x j) i = image g x i * t := by
    unfold image
    ring
  have eq : residualMember g S (fun i => t*x i) ↔
      n ∣ image g x 0 * t ∧ n ∣ image g x 1 * t := by
    constructor
    · intro h
      exact ⟨(remainder_dvd' dp).mpr (by simpa only [f] using h 0),
        (remainder_dvd' dp).mpr (by simpa only [f] using h 1)⟩
    · rintro ⟨h0,h1⟩ i
      rw [f]
      fin_cases i
      · exact (remainder_dvd' dp).mp h0
      · exact (remainder_dvd' dp).mp h1
  let a := image g x 0
  let b := image g x 1
  rw [eq, remainder_dvd' np]
  change n ∣ a*t ∧ n ∣ b*t ↔ n ∣ (Int.gcd a b : ℤ)*t
  constructor
  · rintro ⟨ha,hb⟩
    rw [Int.gcd_eq_gcd_ab, add_mul, mul_right_comm a, mul_right_comm b]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  · intro h
    exact ⟨h.trans (mul_dvd_mul (Int.gcd_dvd_left _ _) (dvd_refl _)),
      h.trans (mul_dvd_mul (Int.gcd_dvd_right _ _) (dvd_refl _))⟩

theorem residual_coordinates {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    {x : Pair} (hx : residualMember g S x) (i : Fin 2) : cofactor g S ∣ x i := by
  apply (cofactor_gap_dvd hg S _).mpr
  fin_cases i
  · have h := dvd_sub
      (dvd_mul_of_dvd_right (hx 0) (m g 1 1))
      (dvd_mul_of_dvd_right (hx 1) (m g 0 1))
    have e : m g 1 1 * (multiplier g S * image g x 0) -
        m g 0 1 * (multiplier g S * image g x 1) = multiplier g S * (minor g*x 0) := by
      unfold image minor
      ring
    rwa [e] at h
  · have h := dvd_sub
      (dvd_mul_of_dvd_right (hx 1) (m g 0 0))
      (dvd_mul_of_dvd_right (hx 0) (m g 1 0))
    have e : m g 0 0 * (multiplier g S * image g x 1) -
        m g 1 0 * (multiplier g S * image g x 0) = multiplier g S * (minor g*x 1) := by
      unfold image minor
      ring
    rwa [e] at h

theorem residual_area_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    {x y : Pair} (hx : residualMember g S x) (hy : residualMember g S y) :
    (cofactor g S)^2 ∣ area x y := by
  unfold area
  rw [pow_two]
  exact dvd_sub (mul_dvd_mul (residual_coordinates hg hx 0) (residual_coordinates hg hy 1))
    (mul_dvd_mul (residual_coordinates hg hx 1) (residual_coordinates hg hy 0))

theorem residual_area_floor {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {x y : Pair} (hx : residualMember g S x) (hy : residualMember g S y)
    (indep : area x y ≠ 0) :
    (g 2 2)^176 < (|(area x y)|)^27 := by
  have d : (cofactor g S)^2 ∣ |area x y| := by
    rcases le_total 0 (area x y) with h | h
    · rw [abs_of_nonneg h]
      exact residual_area_dvd hg hx hy
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr (residual_area_dvd hg hx hy)
  have e := Int.le_of_dvd (abs_pos.mpr indep) d
  have up := pow_le_pow_left₀ (sq_nonneg (cofactor g S)) e 27
  have low := WholeSquareCubicCofactor.height_lower hg hs
  have low₂ := pow_lt_pow_left₀ low (by positivity : 0 ≤ (g 2 2)^88) (by decide : (2:ℕ)≠0)
  rw [← pow_mul] at up
  rw [← pow_mul, ← pow_mul] at low₂
  exact low₂.trans_le (by simpa using up)

/-- In Smith coordinates the periods of the two axes multiply to the least
positive determinant, with equality at the two axis generators. -/
theorem diagonal_kernel_area {n : ℤ} (np : 0 < n) (a b : ℤ) :
    (∀ x y : Pair, n ∣ a*x 0 → n ∣ b*x 1 → n ∣ a*y 0 → n ∣ b*y 1 →
      remainder n a*remainder n b ∣ area x y) ∧
    ∃ x y : Pair, (n ∣ a*x 0) ∧ (n ∣ b*x 1) ∧ (n ∣ a*y 0) ∧ (n ∣ b*y 1) ∧
      area x y = remainder n a*remainder n b := by
  constructor
  · intro x y xa xb ya yb
    unfold area
    exact dvd_sub
      (mul_dvd_mul ((remainder_dvd' np).mpr xa) ((remainder_dvd' np).mpr yb))
      (by rw [mul_comm (x 1) (y 0)]
          exact mul_dvd_mul ((remainder_dvd' np).mpr ya) ((remainder_dvd' np).mpr xb))
  · refine ⟨![remainder n a,0], ![0,remainder n b], ?_, ?_, ?_, ?_, ?_⟩
    · exact (remainder_dvd' np).mp dvd_rfl
    · simp
    · simp
    · exact (remainder_dvd' np).mp dvd_rfl
    · simp [area]

/-- Clearing the Smith-coordinate weight identifies the weighted index
with the square of the remaining scalar cofactor. -/
theorem smith_weight_identity (n a b : ℤ) :
    let h₁ : ℤ := Int.gcd n a
    let h₂ : ℤ := Int.gcd n b
    let h : ℤ := Int.gcd n (a*b)
    (remainder n a * remainder n b)*(h₁*h₂) = (remainder n (a*b))^2*h^2 := by
  dsimp only
  have g (t : ℤ) : remainder n t*(Int.gcd n t:ℤ)=n :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  calc
    _ = (remainder n a*(Int.gcd n a:ℤ))*(remainder n b*(Int.gcd n b:ℤ)) := by ring
    _ = n*n := by rw [g a,g b]
    _ = _ := by rw [←mul_pow,g (a*b),pow_two]

#print axioms normal_determinants
#print axioms normal_cofactors
#print axioms strip_order
#print axioms smith_primitive
#print axioms smith_gap_credit
#print axioms smith_only_floor
#print axioms curvature_normal
#print axioms curvature_bound
#print axioms cofactor_gap_dvd
#print axioms gap_factor
#print axioms smith_remaining_needed
#print axioms residual_period
#print axioms residual_coordinates
#print axioms residual_area_dvd
#print axioms residual_area_floor
#print axioms diagonal_kernel_area
#print axioms smith_weight_identity

end OMA.SemiMagicCubes.WholeSquareDeterminantLattices
