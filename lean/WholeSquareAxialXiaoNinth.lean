import WholeSquareProjectiveUniform
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import CubeProgressions

/-! Exact center tests on the fixed additive control profile. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialXiaoNinth

open ResearchClaims

abbrev I := Fin 3

def offset (i j : I) : ℕ := (![0,9,25] : I → ℕ) i+(![0,1,3] : I → ℕ) j

def value {R : Type*} [CommRing R] (a m : R) (i j : I) : R :=
  a^3+(offset i j:R)*m

theorem offset_injective : Function.Injective2 offset := by
  unfold Function.Injective2
  decide +kernel
theorem offset_le : ∀ i j, offset i j≤28 := by decide +kernel

/-- The two mark equations are exactly a homogeneous binary cubic
equation with the remaining scale recovered by subtraction. -/
theorem center_neighbor_iff {R : Type*} [CommRing R] {a m x y : R} :
    (x^3=value a m 1 0 ∧ y^3=value a m 1 1) ↔
      10*x^3-9*y^3=a^3 ∧ m=y^3-x^3 := by
  change (x^3=a^3+9*m ∧ y^3=a^3+10*m) ↔ _
  constructor <;> rintro ⟨e,f⟩
  · exact ⟨by linear_combination 10*e-9*f,by linear_combination e-f⟩
  · exact ⟨by linear_combination e-9*f,by linear_combination e-10*f⟩

/-- With the original cubical scale the center and its left neighbor
alone contradict Fermat, even over the rationals. -/
theorem cube_scale_excluded {a t x y : ℚ} (tn : t≠0) (xn : x≠0) (yn : y≠0) :
    ¬ (x^3=value a (t^3) 1 0 ∧ y^3=value a (t^3) 1 1) := by
  intro h
  have e := (center_neighbor_iff.mp h).2
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x t y xn tn yn
    (by linear_combination e)

def centerScale (D n : ℕ) : ℕ :=
  let s := D*n
  s*(3+30*s+100*s^2)

theorem center_scale_dvd (D n : ℕ) : D∣centerScale D n := by
  refine ⟨n*(3+30*(D*n)+100*(D*n)^2),?_⟩
  unfold centerScale
  ring

theorem center_scale_growth (D n : ℕ) : D*n≤centerScale D n := by
  unfold centerScale
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem center_exact (D n : ℕ) :
    1+10*centerScale D n=(1+10*(D*n))^3 := by
  unfold centerScale
  ring

/-- At these scales even the integer values at two distinct cells are coprime. -/
theorem coprime_values {A m a b : ℕ} (prim : A.Coprime m) (fac : (Nat.factorial 28)∣m)
    (ab : a<b) (b28 : b≤28) : (A^3+m*a).Coprime (A^3+m*b) := by
  by_contra h
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have pd : p∣m*(b-a) := by
    have d := Nat.dvd_sub hb ha
    rwa [Nat.add_sub_add_left,←Nat.mul_sub_left_distrib] at d
  have pm : p∣m := (hp.dvd_mul.mp pd).elim id (fun e => e.trans
    ((Nat.dvd_factorial (by omega : 0<b-a) (by omega : b-a≤28)).trans fac))
  have pa : p∣A^3 := by simpa using Nat.dvd_sub ha (dvd_mul_of_dvd_left pm a)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hp.dvd_of_dvd_pow pa,pm⟩) prim

theorem control_pairwise_coprime {A m : ℕ} (prim : A.Coprime m) (fac : (Nat.factorial 28)∣m)
    (i j k l : I) (ne : (i,j)≠(k,l)) :
    (A^3+m*offset i j).Coprime (A^3+m*offset k l) := by
  have dd : offset i j≠offset k l := by
    intro e
    exact ne (Prod.ext (offset_injective e).1 (offset_injective e).2)
  rcases lt_or_gt_of_ne dd with h|h
  · exact coprime_values prim fac h (offset_le _ _)
  · exact (coprime_values prim fac h (offset_le _ _)).symm

/-- Bennett's uniqueness for the binomial equation at right hand side one
is the external arithmetic input for the integral anchor-one chart. -/
def BennettCubeUniqueness : Prop :=
  ∀ p q x y x' y' : ℤ, 0<p → 0<q → 0<x → 0<y → 0<x' → 0<y' →
    |p*x^3-q*y^3|=1 → |p*x'^3-q*y'^3|=1 → x=x' ∧ y=y'

theorem integral_anchor_one_excluded (U : BennettCubeUniqueness) {m x y : ℤ}
    (mp : 0 < m) (xp : 0<x) (yp : 0<y) :
    ¬ (x^3=value 1 m 1 0 ∧ y^3=value 1 m 1 1) := by
  intro h
  obtain ⟨e,rec⟩ := center_neighbor_iff.mp h
  have e₁ : |10*x^3-9*y^3|=1 := by rw [e]; norm_num
  have one := U 10 9 x y 1 1 (by decide) (by decide) xp yp (by decide) (by decide)
    e₁ (by decide)
  rw [one.1,one.2] at rec
  norm_num at rec
  omega

open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareProjectiveUniform (normalize normalize_inj)

def profileGrids : Set (Grid ℤ) :=
  {g | g∈candidates ∧ ∃ q : ℚ, ∀ i j, (normalize g i j)^3=value (1:ℚ) q i j}

def profileScale (g : Grid ℤ) : ℚ := (normalize g 1 1)^3-(normalize g 1 0)^3

def threeMarks : Set ℚ :=
  {q | ∃ x y z : ℚ, x^3=value (1:ℚ) q 1 0 ∧
    y^3=value (1:ℚ) q 1 1 ∧ z^3=value (1:ℚ) q 2 2}

private theorem profile_cubes {g : Grid ℤ} (hg : g∈profileGrids) (i j : I) :
    (normalize g i j)^3=value (1:ℚ) (profileScale g) i j := by
  obtain ⟨q,h⟩ := hg.2
  have eq : profileScale g=q := by
    unfold profileScale
    rw [h,h]
    change (1:ℚ)^3+10*q-((1:ℚ)^3+9*q)=q
    ring
  exact eq.symm ▸ h i j

/-- Each rational normalized scale fixes the entire primitive grid. -/
theorem profile_scale_injective : Set.InjOn profileScale profileGrids := by
  intro g hg h hh sc
  apply normalize_inj hg.1 hh.1
  funext i j
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  change (normalize g i j) ^ 3 = (normalize h i j) ^ 3
  rw [profile_cubes hg, profile_cubes hh, sc]

/-- Finiteness of the three marked coordinates over the fixed profile
immediately bounds the number of primitive completions. -/
theorem fixed_profile_finite (F : threeMarks.Finite) : profileGrids.Finite := by
  apply Set.Finite.of_injOn (f:=profileScale) (ht:=F)
  · intro g hg
    exact ⟨normalize g 1 0,normalize g 1 1,normalize g 2 2,
      profile_cubes hg 1 0,profile_cubes hg 1 1,profile_cubes hg 2 2⟩
  · exact profile_scale_injective

def centerSpanRatio (a x z : ℤ) : ℚ :=
  ((x^3-a^3:ℤ):ℚ)/((z^3-a^3:ℤ):ℚ)

/-- Exact conversion of the normalized center position into a binomial
Thue equation at a supplied smallest root. -/
theorem span_thue_iff {a x z d n : ℤ} (dn : d≠0) (span : z^3-a^3≠0) :
    centerSpanRatio a x z=(n:ℚ)/(d:ℚ) ↔ d*x^3-n*z^3=(d-n)*a^3 := by
  unfold centerSpanRatio
  have d0 : (d:ℚ)≠0 := by exact_mod_cast dn
  have s0 : ((z^3-a^3:ℤ):ℚ)≠0 := by exact_mod_cast span
  rw [div_eq_div_iff s0 d0]
  constructor
  · intro h
    apply Int.cast_injective (α:=ℚ)
    push_cast at h ⊢
    linear_combination h
  · intro h
    have e := congrArg (fun t : ℤ => (t:ℚ)) h
    push_cast at e ⊢
    linear_combination e

theorem center_span_range {g : Grid ℤ} (hg : SortedRootGrid g) :
    0<centerSpanRatio (g 0 0) (g 1 1) (g 2 2) ∧
      centerSpanRatio (g 0 0) (g 1 1) (g 2 2)<1 := by
  have a : g 0 0<g 1 1 :=
    (hg.2.2.1 0 (show (0:I)<1 by decide)).trans
      (hg.2.2.2.1 1 (show (0:I)<1 by decide))
  have b : g 1 1<g 2 2 :=
    (hg.2.2.1 1 (show (1:I)<2 by decide)).trans
      (hg.2.2.2.1 2 (show (1:I)<2 by decide))
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ap : 0<((g 1 1^3-g 0 0^3:ℤ):ℚ) := by
    exact_mod_cast sub_pos.mpr (mono a)
  have up : ((g 1 1^3-g 0 0^3:ℤ):ℚ)<((g 2 2^3-g 0 0^3:ℤ):ℚ) := by
    exact_mod_cast sub_lt_sub_right (mono b) _
  exact ⟨div_pos ap (ap.trans up),(div_lt_one (ap.trans up)).mpr up⟩

/-- The reducible binary cubic has an explicit estimate in place of a
Thue solver. Both multipliers can vary. -/
theorem cube_ratio_bound {a x z m n : ℤ} (ap : 0 < a) (mp : 0 < m) (zp : 0 < z)
    (mn : m < n) (e : n ^ 3 * x ^ 3 - m ^ 3 * z ^ 3 = (n ^ 3 - m ^ 3) * a ^ 3) :
    (m*z)^2≤(n^3-m^3)*a^3 := by
  let X := n*x
  let Y := m*z
  let D := (n^3-m^3)*a^3
  have ey : 0<Y := mul_pos mp zp
  have ex : X^3-Y^3=D := by dsimp [X,Y,D]; linear_combination e
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have dp : 0<D := mul_pos (sub_pos.mpr (mono mn)) (pow_pos ap 3)
  have lt : Y < X := mono.lt_iff_lt.mp (sub_pos.mp (ex.symm ▸ dp))
  have step : 1≤X-Y := by omega
  have hp : 0≤X^2+X*Y+Y^2 := by
    nlinarith only [sq_nonneg X,sq_nonneg Y,mul_pos (ey.trans lt) ey]
  change Y ^ 2 ≤ D
  calc
    _ ≤ X^2+X*Y+Y^2 := by nlinarith only [sq_nonneg X,mul_pos (ey.trans lt) ey]
    _ ≤ (X-Y)*(X^2+X*Y+Y^2) := by simpa using mul_le_mul_of_nonneg_right step hp
    _ = _ := by linear_combination ex

def centerKey (g : Grid ℤ) : ℤ × ℚ :=
  (g 0 0, centerSpanRatio (g 0 0) (g 1 1) (g 2 2))

/-- Residual of the binomial at the primitive numerator and denominator. -/
def cubicResidual (p q : ℤ) (r : ℚ) : ℤ :=
  q * r.num ^ 3 - p * (r.den : ℤ) ^ 3

private theorem reduced_solution {p q N y z : ℤ} (zp : 0 < z)
    (e : q * y ^ 3 - p * z ^ 3 = N) :
    let r := (y : ℚ) / (z : ℚ)
    ∃ k : ℤ, 0 < k ∧ z = (r.den : ℤ) * k ∧ k ^ 3 * cubicResidual p q r = N := by
  let r := (y : ℚ) / (z : ℚ)
  have dp : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  obtain ⟨k, hk⟩ : (r.den : ℤ) ∣ z := by
    simpa only [r, Rat.divInt_eq_div] using Rat.den_dvd y z
  have kp : 0 < k := pos_of_mul_pos_right (hk ▸ zp) dp.le
  have zq : (z : ℚ) ≠ 0 := by exact_mod_cast zp.ne'
  have dq : (r.den : ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have cross := (div_eq_div_iff zq dq).mp r.num_div_den.symm
  have cross' : y * (r.den : ℤ) = r.num * z := by exact_mod_cast cross
  have hy : y = r.num * k := by
    apply mul_right_cancel₀ dp.ne'
    rw [cross', hk]
    ring
  refine ⟨k, kp, hk, ?_⟩
  rw [hy, hk] at e
  unfold cubicResidual
  linear_combination e

/-- Above twice the right-hand side, every positive-denominator solution
is a convergent of the real cube root of the coefficient ratio. -/
theorem solution_convergent {p q N y z : ℤ} {α : ℝ} (pq : 0 < p) (ql : p < q)
    (Np : 0 < N) (hz : 2 * N < z) (root : (q : ℝ) * α ^ 3 = p)
    (e : q * y ^ 3 - p * z ^ 3 = N) :
    ∃ i, (y : ℚ) / (z : ℚ) = α.convergent i := by
  have zp : 0 < z := by omega
  have qpos : (0 : ℝ) < q := by exact_mod_cast pq.trans ql
  have pp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have zpos : (0 : ℝ) < z := by exact_mod_cast zp
  have npos : (0 : ℝ) < N := by exact_mod_cast Np
  have p_lt_q : (p : ℝ) < q := by exact_mod_cast ql
  let r := (y : ℚ) / (z : ℚ)
  let R : ℝ := r
  let mono := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have αcube : α ^ 3 = (p : ℝ) / q := (eq_div_iff qpos.ne').mpr (by linarith only [root])
  have αcube_pos : 0 < α ^ 3 := by
    rw [αcube]
    exact div_pos (zero_lt_one.trans_le pp) qpos
  have αcube_lt : α ^ 3 < 1 := by
    rw [αcube]
    exact (div_lt_one qpos).mpr p_lt_q
  have αp : 0 < α := mono.lt_iff_lt.mp (by simpa using αcube_pos)
  have αlt : α < 1 := mono.lt_iff_lt.mp (by simpa using αcube_lt)
  have ry : R * z = y := by
    dsimp [R, r]
    push_cast
    exact div_mul_cancel₀ _ zpos.ne'
  have ry3 : R ^ 3 * (z : ℝ) ^ 3 = (y : ℝ) ^ 3 := by
    rw [← mul_pow, ry]
  have er : (q : ℝ) * (y : ℝ) ^ 3 - (p : ℝ) * (z : ℝ) ^ 3 = N := by exact_mod_cast e
  have fac : (R ^ 3 - α ^ 3) * ((q : ℝ) * (z : ℝ) ^ 3) = N := by
    linear_combination er + (q : ℝ) * ry3 - (z : ℝ) ^ 3 * root
  have rgt : α < R := mono.lt_iff_lt.mp
    (sub_pos.mp (pos_of_mul_pos_left (fac ▸ npos) (by positivity)))
  have F : (R - α) * ((q : ℝ) * (R ^ 2 + R * α + α ^ 2)) * (z : ℝ) ^ 3 = N := by
    linear_combination fac
  have aq : (1 : ℝ) ≤ q * (R ^ 2 + R * α + α ^ 2) := by
    have le : α ^ 3 ≤ R ^ 2 + R * α + α ^ 2 := by
      nlinarith only [sq_nonneg R, mul_nonneg (αp.trans rgt).le αp.le,
        mul_nonneg (sq_nonneg α) (sub_nonneg.mpr αlt.le)]
    calc
      _ ≤ (p : ℝ) := pp
      _ = (q : ℝ) * α ^ 3 := root.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left le qpos.le
  have close : (R - α) * (z : ℝ) ^ 3 ≤ N := calc
    _ ≤ ((R - α) * ((q : ℝ) * (R ^ 2 + R * α + α ^ 2))) * (z : ℝ) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left aq (sub_nonneg.mpr rgt.le)
    _ = _ := F
  have zlarge : (2 : ℝ) * (N : ℝ) < z := by exact_mod_cast hz
  have small : R - α < 1 / (2 * (z : ℝ) ^ 2) := by
    have w : (R - α) * (z : ℝ) ^ 3 < (z : ℝ) / 2 := close.trans_lt (by linarith only [zlarge])
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (z : ℝ) ^ 2)).mpr
    refine lt_of_mul_lt_mul_right ?_ zpos.le
    linear_combination 2 * w
  have dz : (r.den : ℝ) ≤ (z : ℝ) := by
    have dz' : (r.den : ℤ) ∣ z := by simpa only [r, Rat.divInt_eq_div] using Rat.den_dvd y z
    exact_mod_cast Int.le_of_dvd zp dz'
  have denp : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  apply Real.exists_rat_eq_convergent
  change |α - R| < 1 / (2 * (r.den : ℝ) ^ 2)
  rw [abs_of_neg (sub_neg.mpr rgt), neg_sub]
  exact small.trans_le (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ denp.le dz 2) (by norm_num)))

/-- A finite list of all convergents whose primitive cubic residual can
divide the specified right-hand side. Membership of extra fractions is allowed. -/
structure ConvergentCertificate (p q N : ℤ) where
  candidates : Finset ℚ
  complete : ∃ α : ℝ, (q : ℝ) * α ^ 3 = p ∧
    ∀ i, 0 < cubicResidual p q (α.convergent i) →
      cubicResidual p q (α.convergent i) ∣ N → α.convergent i ∈ candidates

/-- Both terms of the cutoff are computed from the integer key and the
finite list. The proof of completeness is used only in the soundness proof. -/
def ConvergentCertificate.cutoff {p q N : ℤ} (c : ConvergentCertificate p q N) : ℤ :=
  max (2 * N) (N * (c.candidates.sup Rat.den : ℕ))

theorem ConvergentCertificate.bounds {p q N y z : ℤ} (c : ConvergentCertificate p q N)
    (p0 : 0 < p) (pq : p < q) (N0 : 0 < N) (zp : 0 < z)
    (e : q * y ^ 3 - p * z ^ 3 = N) : z ≤ c.cutoff := by
  by_cases small : z ≤ 2 * N
  · exact small.trans (le_max_left _ _)
  let r := (y : ℚ) / (z : ℚ)
  obtain ⟨α, root, complete⟩ := c.complete
  obtain ⟨i, hi⟩ := solution_convergent p0 pq N0 (lt_of_not_ge small) root e
  obtain ⟨k, kp, hz, he⟩ := reduced_solution zp e
  change z = (r.den : ℤ) * k at hz
  change k ^ 3 * cubicResidual p q r = N at he
  have divisor : cubicResidual p q r ∣ N := ⟨k ^ 3, by rw [mul_comm]; exact he.symm⟩
  have residual_pos : 0 < cubicResidual p q r :=
    pos_of_mul_pos_right (he ▸ N0) (pow_pos kp 3).le
  have hr : r ∈ c.candidates := by
    change r = α.convergent i at hi
    rw [hi] at residual_pos divisor ⊢
    exact complete i residual_pos divisor
  have kN : k ≤ N := calc
    k ≤ k ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : (1 : ℕ) ≤ 3)
    _ ≤ k ^ 3 * cubicResidual p q r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ cubicResidual p q r by omega)
        (pow_pos kp 3).le
    _ = N := he
  have den : (r.den : ℤ) ≤ (c.candidates.sup Rat.den : ℕ) := by
    exact_mod_cast (Finset.le_sup (f := Rat.den) hr)
  calc
    z = k * (r.den : ℤ) := by rw [hz, mul_comm]
    _ ≤ N * (c.candidates.sup Rat.den : ℕ) :=
      mul_le_mul kN den (by positivity) N0.le
    _ ≤ c.cutoff := le_max_right _ _

/-- A numerical cutoff with a kernel-checked certificate for its sorted
three-root configurations. The numerical fields suffice to search a menu. -/
structure CertifiedCenterKey where
  anchor : ℤ
  ratio : ℚ
  cutoff : ℤ
  sound : ∀ y z : ℤ, anchor < y → y < z → centerSpanRatio anchor y z = ratio → z ≤ cutoff

def certifiedConvergentKey {a p q : ℤ} (ap : 0 < a) (p0 : 0 < p) (pq : p < q)
    (c : ConvergentCertificate p q ((q - p) * a ^ 3)) : CertifiedCenterKey where
  anchor := a
  ratio := (p : ℚ) / (q : ℚ)
  cutoff := c.cutoff
  sound y z ay yz e := by
    have asc := ay.trans yz
    have zp := ap.trans asc
    have span : 0 < z ^ 3 - a ^ 3 :=
      sub_pos.mpr ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) asc)
    exact c.bounds p0 pq (mul_pos (sub_pos.mpr pq) (pow_pos ap 3)) zp
      ((span_thue_iff (p0.trans pq).ne' span.ne').mp e)

def certifiedCubeKey {a m n : ℤ} (ap : 0 < a) (mp : 0 < m) (mn : m < n) :
    CertifiedCenterKey where
  anchor := a
  ratio := ((m ^ 3 : ℤ) : ℚ) / ((n ^ 3 : ℤ) : ℚ)
  cutoff := (n ^ 3 - m ^ 3) * a ^ 3
  sound y z ay yz e := by
    have asc := ay.trans yz
    have zp := ap.trans asc
    have span : 0 < z ^ 3 - a ^ 3 :=
      sub_pos.mpr ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) asc)
    have h := cube_ratio_bound ap mp zp mn
      ((span_thue_iff (pow_ne_zero 3 (mp.trans mn).ne') span.ne').mp e)
    have le : z ≤ m * z := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) zp.le
    have big : m * z ≤ (m * z) ^ 2 := by
      nlinarith only [sq_nonneg (m * z - 1), show 1 ≤ m * z by omega]
    exact le.trans (big.trans h)

/-- The noncubical key one half admits no positive sorted triple at any anchor. -/
theorem half_ratio_excluded {a y z : ℤ} (ap : 0 < a) (ay : a < y) (yz : y < z) :
    centerSpanRatio a y z ≠ 1 / 2 := by
  intro e
  have span : 0 < z ^ 3 - a ^ 3 :=
    sub_pos.mpr ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) (ay.trans yz))
  have castEq : ((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) = (1 : ℚ) / 2 := by norm_num
  have h := (span_thue_iff (n := 1) (d := 2) (by decide) span.ne').mp (e.trans castEq.symm)
  apply CubeProgressions.no_positive_integer_cube_progression ap ay yz
  linear_combination -h

/-- Actual list for the irreducible key (1, 1/2). The descent proves
completeness even among all reduced fractions with positive residual dividing one. -/
def halfConvergentCertificate : ConvergentCertificate 1 2 1 where
  candidates := {1}
  complete := by
    let α := (1 / 2 : ℝ) ^ ((3 : ℝ)⁻¹)
    have h : α ^ 3 = 1 / 2 :=
      Real.rpow_inv_natCast_pow (x := 1 / 2) (n := 3) (by norm_num) (by decide)
    refine ⟨α, by rw [h]; norm_num, ?_⟩
    intro i pos dvd
    let r := α.convergent i
    change 0 < cubicResidual 1 2 r at pos
    change cubicResidual 1 2 r ∣ 1 at dvd
    have one : cubicResidual 1 2 r = 1 :=
      le_antisymm (Int.le_of_dvd (by decide) dvd) (by omega)
    have e : (1 : ℚ) ^ 3 + (r.den : ℚ) ^ 3 = 2 * (r.num : ℚ) ^ 3 := by
      have ei : (1 : ℤ) ^ 3 + (r.den : ℤ) ^ 3 = 2 * r.num ^ 3 := by
        unfold cubicResidual at one
        linear_combination -one
      exact_mod_cast ei
    change r ∈ ({1} : Finset ℚ)
    rcases CubeProgressions.rational_cube_progression.mp e with ⟨hn, hd⟩ | ⟨_, hneg⟩
    · rw [Finset.mem_singleton]
      calc
        r = (r.num : ℚ) / r.den := r.num_div_den.symm
        _ = 1 := by rw [← hn, (hn.trans hd).symm, div_one]
    · have dp : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
      linarith only [hneg, dp]

/-- Integer search range common to all entries of the certified menu. -/
def menuHeight (M : List CertifiedCenterKey) : ℤ :=
  (M.map CertifiedCenterKey.cutoff).foldr max 0

def searchRoots (M : List CertifiedCenterKey) : Finset ℤ := Finset.Icc 1 (menuHeight M)

/-- The noncubical example computes its search interval without evaluating reals. -/
theorem half_certificate_search :
    searchRoots [certifiedConvergentKey (a := 1) (p := 1) (q := 2)
      (by decide) (by decide) (by decide) halfConvergentCertificate] = {1, 2} := by
  decide +kernel

private theorem cutoff_le_menu {M : List CertifiedCenterKey} {k : CertifiedCenterKey}
    (hk : k ∈ M) : k.cutoff ≤ menuHeight M := by
  induction M with
  | nil => simp at hk
  | cons h M ih =>
    rw [List.mem_cons] at hk
    change k.cutoff ≤ max h.cutoff (menuHeight M)
    rcases hk with rfl | hk
    · exact le_max_left _ _
    · exact (ih hk).trans (le_max_right _ _)

/-- Every root of any covered sorted grid lies in the executable search box. -/
theorem covered_grid_search {M : List CertifiedCenterKey} {g : Grid ℤ} (hg : SortedRootGrid g)
    (covered : ∃ k ∈ M, centerKey g = (k.anchor, k.ratio)) (i j : I) :
    g i j ∈ searchRoots M := by
  obtain ⟨k, hk, e⟩ := covered
  have ay : g 0 0 < g 1 1 :=
    (hg.2.2.1 0 (show (0 : I) < 1 by decide)).trans
      (hg.2.2.2.1 1 (show (0 : I) < 1 by decide))
  have yz : g 1 1 < g 2 2 :=
    (hg.2.2.1 1 (show (1 : I) < 2 by decide)).trans
      (hg.2.2.2.1 2 (show (1 : I) < 2 by decide))
  have anchor : g 0 0 = k.anchor := congrArg Prod.fst e
  have ratio : centerSpanRatio k.anchor (g 1 1) (g 2 2) = k.ratio := by
    rw [← anchor]
    exact congrArg Prod.snd e
  have hz := k.sound (g 1 1) (g 2 2) (anchor ▸ ay) yz ratio
  have hi : g i j ≤ g i 2 := (hg.2.2.1 i).monotone (Fin.le_last j)
  have hj : g i 2 ≤ g 2 2 := (hg.2.2.2.1 2).monotone (Fin.le_last i)
  exact Finset.mem_Icc.mpr ⟨hg.2.1 i j, hi.trans (hj.trans (hz.trans (cutoff_le_menu hk)))⟩

theorem finite_of_certified_center_menu {M : List CertifiedCenterKey} {S : Set (Grid ℤ)}
    (sorted : ∀ g ∈ S, SortedRootGrid g)
    (covered : ∀ g ∈ S, ∃ k ∈ M, centerKey g = (k.anchor, k.ratio)) :
    S.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ (searchRoots M : Set ℤ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (searchRoots M).finite_toSet
  exact box.subset fun g hg i j => covered_grid_search (sorted g hg) (covered g hg) i j

#print axioms center_neighbor_iff
#print axioms cube_scale_excluded
#print axioms center_exact
#print axioms center_scale_growth
#print axioms control_pairwise_coprime
#print axioms integral_anchor_one_excluded
#print axioms profile_scale_injective
#print axioms fixed_profile_finite
#print axioms span_thue_iff
#print axioms center_span_range
#print axioms cube_ratio_bound
#print axioms solution_convergent
#print axioms ConvergentCertificate.bounds
#print axioms certifiedConvergentKey
#print axioms certifiedCubeKey
#print axioms half_ratio_excluded
#print axioms halfConvergentCertificate
#print axioms half_certificate_search
#print axioms covered_grid_search
#print axioms finite_of_certified_center_menu

end OMA.SemiMagicCubes.WholeSquareAxialXiaoNinth
