import WholeSquareSpectralSmithOverlap
import WholeSquareSpectralResultant

/-! Prime fields of all three physical spectral differences and their credit
against the determinant cofactor after Smith normalization. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralResidual

open ResearchClaims WholeSquareSpectralResultant
open WholeSquareDeterminantLattices (secondDivisor)
open WholeSquareTwoAgreementResidual (cofactor multiplier)
open WholeSquareMixedMinor (minor)
open scoped BigOperators

def cutX {R : Type*} [CommRing R] (V H v w h j T : R) :=
  slopeX v w h j*T+H*h*j*(w-v)+V*v*w*(j-h)

def cutY {R : Type*} [CommRing R] (V H v w h j T : R) :=
  slopeY v w h j*T+j*w*(H*h+V*v)

def third {R : Type*} [CommRing R] (V H v w h j T : R) :=
  cutX V H v w h j T-cutY V H v w h j T

theorem scaled_forms {R : Type*} [CommRing R] (V H v w h j T : R) :
    formX (V*v) (V*w) (H*h) (H*j) T=(V*H)*cutX V H v w h j T ∧
    formY (V*v) (V*w) (H*h) (H*j) T=(V*H)*cutY V H v w h j T :=
  ⟨(normalized V H v w h j T).1,(normalized V H v w h j T).2.1⟩

/-- All three cuts on a collapsed primitive row pair. The two independent
axis contents remain in the physical cell factors. -/
theorem row01 {R : Type*} [CommRing R] (V H w h j T : R) :
    cutX V H 0 w h j T=w*j*(T+H*h) ∧ cutY V H 0 w h j T=w*h*(T+H*j) ∧
      third V H 0 w h j T=w*(j-h)*T := by
  unfold third cutX cutY slopeX slopeY
  constructor
  · ring
  constructor <;> ring

theorem row02 {R : Type*} [CommRing R] (V H v h j T : R) :
    cutX V H v 0 h j T= -(v*h*(T+H*j)) ∧ cutY V H v 0 h j T=v*(j-h)*T ∧
      third V H v 0 h j T= -(v*j*(T+H*h)) := by
  unfold third cutX cutY slopeX slopeY
  constructor
  · ring
  constructor <;> ring

theorem row12 {R : Type*} [CommRing R] (V H v h j T : R) :
    cutX V H v v h j T=v*(j-h)*(T+V*v) ∧ cutY V H v v h j T=j*v*(T+H*h+V*v) ∧
      third V H v v h j T= -(v*h*(T+H*j+V*v)) := by
  unfold third cutX cutY slopeX slopeY
  constructor
  · ring
  constructor <;> ring

theorem swap_axes {R : Type*} [CommRing R] (V H v w h j T : R) :
    cutX H V h j v w T=cutX V H v w h j T ∧ cutY H V h j v w T=cutY V H v w h j T := by
  unfold cutX cutY slopeX slopeY
  constructor <;> ring

/-- At one colliding row pair and three distinct columns, the only possible
missing unit comes from the repeated row, at the complementary cell. -/
theorem single_row_field {F : Type*} [Field F] {V H w h j T : F}
    (iso : w≠0) (hn : h≠0) (jn : j≠0) (dif : j-h≠0) :
    (cutX V H 0 w h j T=0 ↔ T+H*h=0) ∧
    (cutY V H 0 w h j T=0 ↔ T+H*j=0) ∧
    (third V H 0 w h j T=0 ↔ T=0) := by
  obtain ⟨x,y,z⟩ := row01 V H w h j T
  rw [x,y,z]
  simp [mul_eq_zero,iso,hn,jn,dif]

/-- At one colliding pair on each axis, one cut vanishes automatically.
The other two vanish exactly when the repeated rectangle has zero values. -/
theorem double_row_field {F : Type*} [Field F] {V H w h T : F}
    (wn : w≠0) (hn : h≠0) :
    third V H 0 w h h T=0 ∧
    (cutX V H 0 w h h T=0 ↔ T+H*h=0) ∧ (cutY V H 0 w h h T=0 ↔ T+H*h=0) := by
  obtain ⟨x,y,z⟩ := row01 V H w h h T
  rw [z,x,y]
  simp [mul_eq_zero,wn,hn]

theorem same_gcd (X Y : ℤ) :
    Int.gcd X (X-Y)=Int.gcd X Y ∧ Int.gcd Y (X-Y)=Int.gcd X Y := by
  constructor
  · apply Nat.dvd_antisymm <;> apply Int.natCast_dvd_natCast.mp <;> apply Int.dvd_coe_gcd
    · exact Int.gcd_dvd_left _ _
    · have h := dvd_sub (Int.gcd_dvd_left X (X-Y)) (Int.gcd_dvd_right X (X-Y))
      rwa [show X-(X-Y)=Y by ring] at h
    · exact Int.gcd_dvd_left _ _
    · exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  · apply Nat.dvd_antisymm <;> apply Int.natCast_dvd_natCast.mp <;> apply Int.dvd_coe_gcd
    · have h := dvd_add (Int.gcd_dvd_left Y (X-Y)) (Int.gcd_dvd_right Y (X-Y))
      rwa [show Y+(X-Y)=X by ring] at h
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _
    · exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

/-- The three local spectral credits share their base exponent twice in the
product beyond the exponent of their lcm. Only one direction has excess. -/
theorem triple_credit_depth (n c e : ℕ) (i : Fin 3) :
    (∑ j : Fin 3, min n (2*(c+if j=i then e else 0))) =
      2*min n (2*c)+min n (2*(c+e)) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> omega

/-- Relative to the already credited Smith quotient, spectral content outside
the determinant gcd is a factor of the actual residual. -/
theorem account (H J C : ℕ) (hH : H≠0) (hj : J∣H) (hc : C∣H) :
    H/J=(C/C.gcd J)*(H/J.lcm C) := by
  let G := J.gcd C
  let L := J.lcm C
  have jz : J≠0 := fun h => hH (zero_dvd_iff.mp (h ▸ hj))
  have gz : G≠0 := Nat.gcd_ne_zero_left jz
  have ld : L∣H := Nat.lcm_dvd hj hc
  have e : J*(C/G)=L := by
    apply mul_left_cancel₀ gz
    calc
      _ = J*((C/G)*G) := by ring
      _ = J*C := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right J C)]
      _ = _ := (Nat.gcd_mul_lcm J C).symm
  have ei : (H/L)*L=H := Nat.div_mul_cancel ld
  rw [Nat.gcd_comm C J]
  apply mul_right_cancel₀ jz
  calc
    _ = H := Nat.div_mul_cancel hj
    _ = (H/L)*L := ei.symm
    _ = (H/L)*(J*(C/G)) := congrArg (fun q => (H/L)*q) e.symm
    _ = _ := by change (H/L)*(J*(C/G)) = (C/G*(H/L))*J; ring

/-- All three squares may be considered on the same post-Smith gap budget. -/
def coverage (H : ℕ) (X Y : ℤ) : ℕ :=
  (H.gcd (X^2).natAbs).lcm ((H.gcd (Y^2).natAbs).lcm (H.gcd ((X-Y)^2).natAbs))

theorem coverage_dvd (H : ℕ) (X Y : ℤ) : coverage H X Y∣H := by
  unfold coverage
  exact Nat.lcm_dvd (Nat.gcd_dvd_left _ _)
    (Nat.lcm_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))

/-- The accounting formula applies to the actual credited cofactor, with the
same Smith normalization as in the two spectral charts. -/
theorem cofactor_account {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {d R W : ℤ} (dp : 0<d) (rp : 0<R)
    (hR : SixGaps.gapProduct g=d^3*R) (hW : minor g*multiplier g S=d^3*W)
    (X Y : ℤ) :
    let H := R.natAbs
    let J := H.gcd W.natAbs
    let C := coverage H X Y
    (cofactor g S).natAbs=(C/C.gcd J)*(H/J.lcm C) := by
  dsimp only
  rw [WholeSquareSpectralSmithOverlap.cofactor_after_smith hg S dp rp hR hW]
  change (R / (Int.gcd R W : ℤ)).natAbs = _
  rw [Int.natAbs_ediv_of_nonneg rp.le,Int.natAbs_natCast]
  exact account _ _ _ (Int.natAbs_ne_zero.mpr rp.ne') (Nat.gcd_dvd_left _ _) (coverage_dvd _ _ _)

/-- A zero rectangle gives determinant credit in every residue characteristic. -/
theorem block_dvd_det {g : Grid ℤ} {m : ℤ}
    (a : m∣g 0 0) (b : m∣g 0 1) (c : m∣g 1 0) (d : m∣g 1 1) :
    m∣(Matrix.of g).det := by
  have f : (Matrix.of g).det =
      g 0 0*(g 1 1*g 2 2-g 1 2*g 2 1)-g 0 1*(g 1 0*g 2 2-g 1 2*g 2 0)+
        g 0 2*(g 1 0*g 2 1-g 1 1*g 2 0) := by
    simp only [Matrix.det_fin_three,Matrix.of_apply]
    ring
  rw [f]
  apply dvd_add
  · apply dvd_sub
    · exact dvd_mul_of_dvd_left a _
    · exact dvd_mul_of_dvd_left b _
  · apply dvd_mul_of_dvd_right
    exact dvd_sub (dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left d _)

private theorem block_smith_unit {g : Grid ℤ} {p : ℕ} [Fact p.Prime]
    (z : (p:ℤ)∣g 0 0) (u : ¬ (p:ℤ)∣g 0 2) (v : ¬ (p:ℤ)∣g 2 0) :
    ¬ (p:ℤ)∣secondDivisor g := by
  intro h
  have e := h.trans (WholeSquareFaceNormJoint.common_dvd
    (WholeSquareFaceNormCofactor.cof g) 1 1)
  have f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e
  have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr z
  have un : (g 0 2 : ZMod p)≠0 := fun t => u ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t)
  have vn : (g 2 0 : ZMod p)≠0 := fun t => v ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp t)
  simp only [WholeSquareFaceNormCofactor.cof,WholeSquareFaceNormCofactor.diag,
    WholeSquareFaceNormCofactor.anti,WholeSquareCubicSlopeDet.next_one,
    WholeSquareCubicSlopeDet.prev_one,Int.cast_sub,Int.cast_mul,zz,mul_zero,
    zero_sub,neg_eq_zero] at f
  exact (mul_ne_zero vn un) f

/-- Actual extra credit in J at a double nonunit collision with unit cross cells.
This includes split primes, regardless of the choice of the inert factors. -/
theorem block_credit {g : Grid ℤ} {p k : ℕ} [hp : Fact p.Prime] (S : Finset ℕ)
    (kp : 0<k)
    (a : (p:ℤ)^k∣g 0 0) (b : (p:ℤ)^k∣g 0 1)
    (c : (p:ℤ)^k∣g 1 0) (d : (p:ℤ)^k∣g 1 1)
    (u : ¬ (p:ℤ)∣g 0 2) (v : ¬ (p:ℤ)∣g 2 0)
    {H W : ℤ} (hH : SixGaps.gapProduct g=(secondDivisor g)^3*H)
    (hW : minor g*multiplier g S=(secondDivisor g)^3*W) :
    (p:ℤ)^k∣(Int.gcd H W : ℤ) := by
  let q := (p:ℤ)^k
  have z : (p:ℤ)∣g 0 0 := (dvd_pow_self _ kp.ne').trans a
  have cop : IsCoprime (p:ℤ) (secondDivisor g) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd).mpr (block_smith_unit z u v)
  have cp : IsCoprime q ((secondDivisor g)^3) := cop.pow_left.pow_right
  have g0 : q∣SixGaps.gap g 0 := by
    change q∣g 1 0^3-g 0 0^3
    exact dvd_sub (c.trans (dvd_pow_self _ (by decide))) (a.trans (dvd_pow_self _ (by decide)))
  have dD : q∣SixGaps.gapProduct g := by
    unfold SixGaps.gapProduct
    exact dvd_mul_of_dvd_left (g0.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) _
  have dw : q∣minor g*multiplier g S := by
    unfold multiplier
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (block_dvd_det a b c d) _) _
  rw [hH] at dD
  rw [hW] at dw
  exact Int.dvd_coe_gcd (cp.dvd_of_dvd_mul_left dD) (cp.dvd_of_dvd_mul_left dw)

/-- Every verified lower credit in J gives an upper bound on the actual
cofactor and excludes the corresponding height region. -/
theorem credit_region {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : WholeSquareTwoAgreementResidual.Eligible g S) {d H W B : ℤ}
    (dp : 0<d) (hp : 0<H) (bp : 0<B)
    (hH : SixGaps.gapProduct g=d^3*H) (hW : minor g*multiplier g S=d^3*W)
    (bJ : B∣(Int.gcd H W : ℤ)) :
    cofactor g S*B ≤ H ∧ (g 2 2)^88*B^27 < H^27 := by
  let J : ℤ := Int.gcd H W
  have jp : 0<J := by
    change 0<(Int.gcd H W : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left W hp.ne'
  have bj : B≤J := Int.le_of_dvd jp bJ
  have eq : cofactor g S*J=H := by
    rw [WholeSquareSpectralSmithOverlap.cofactor_after_smith hg S dp hp hH hW]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have zpos := hg.2.1 2 2
  have cb := mul_le_mul_of_nonneg_left bj (WholeSquareCubicCofactor.pos hg S).le
  refine ⟨cb.trans_eq eq,?_⟩
  calc
    _ ≤ (g 2 2)^88*J^27 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le bj 27) (by positivity)
    _ < (cofactor g S)^27*J^27 :=
      mul_lt_mul_of_pos_right (WholeSquareCubicCofactor.height_lower hg hs) (pow_pos jp 27)
    _ = _ := by rw [←mul_pow,eq]

#print axioms scaled_forms
#print axioms row01
#print axioms row02
#print axioms row12
#print axioms swap_axes
#print axioms single_row_field
#print axioms double_row_field
#print axioms same_gcd
#print axioms triple_credit_depth
#print axioms account
#print axioms coverage_dvd
#print axioms cofactor_account
#print axioms block_dvd_det
#print axioms block_credit
#print axioms credit_region

end OMA.SemiMagicCubes.WholeSquareSpectralResidual
