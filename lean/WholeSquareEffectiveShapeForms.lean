import WholeSquareRectangleDefectReconstruct
import LocalCubeBases
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-! Effective arithmetic for the binary forms of one normalized cube shape. -/

namespace OMA.SemiMagicCubes.WholeSquareEffectiveShapeForms

open ResearchClaims WholeSquarePrimitiveFiniteness
open scoped BigOperators
open RationalGapDenominator (Q root_congr Q_not_dvd isCoprime_of_primes)
open WholeSquareRectangleDefectReconstruct (Gaps offset rowTail colTail HasShape)

def Supported (S : Finset ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p ∈ S

theorem form_difference {P G d e x y : ℤ}
    (hx : x^3 = P-G*d) (hy : y^3 = P-G*e) : x^3-y^3 = G*(e-d) := by
  linear_combination hx-hy

/-- The entire common divisor of two forms divides their fixed offset difference. -/
theorem common_form_divisor {P G d e D : ℤ} (cop : IsCoprime P G)
    (hx : D ∣ P-G*d) (hy : D ∣ P-G*e) : D ∣ e-d := by
  have copD : IsCoprime D G := by
    apply isCoprime_of_primes
    intro p hp pd pg
    apply (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' _ pg)
    simpa using dvd_add (pd.trans hx) (pg.mul_right d)
  have he : (P-G*d)-(P-G*e)=G*(e-d) := by ring
  exact copD.dvd_of_dvd_mul_left (he ▸ dvd_sub hx hy)

/-- At every prime of the denominator all forms are units. -/
theorem form_unit_at_scale {P G d : ℤ} (cop : IsCoprime P G)
    {p : ℕ} (hp : p.Prime) (hg : (p:ℤ) ∣ G) : ¬ (p:ℤ) ∣ P-G*d := by
  intro hd
  apply (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' _ hg)
  simpa using dvd_add hd (hg.mul_right d)

/-- Every fixed list of offsets admits a simultaneous local chart with
the scale equal to the inverse cube of any nonintegral parameter. -/
theorem local_all_forms {p : ℕ} [Fact p.Prime] {a : ℚ_[p]}
    (ha : 1 < ‖a‖) (d : ℤ) : ∃ z : ℤ_[p], z^3 = 1 - (a⁻¹)^3 * (d : ℚ_[p]) := by
  obtain ⟨w, hw⟩ := LocalCubeBases.translate_nonintegral_cube ha (-(d : ℤ_[p]))
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have eq : (a⁻¹*w)^3 = 1 - (a⁻¹)^3 * (d : ℚ_[p]) := by
    rw [mul_pow, hw]
    rw [PadicInt.coe_neg, PadicInt.coe_intCast, sub_eq_add_neg]
    field_simp
  have invnorm : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ ha
  have hnorm : ‖(a⁻¹)^3 * (d : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have hd : ‖(d : ℚ_[p])‖ ≤ 1 := by
      rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
      exact PadicInt.norm_le_one _
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) invnorm.le) (norm_nonneg _) hd
  have bound : ‖a⁻¹*w‖ ≤ 1 := by
    by_contra! h
    have hc : 1 < ‖(a⁻¹*w)^3‖ := by rw [norm_pow]; exact one_lt_pow₀ h (by decide)
    rw [eq, sub_eq_add_neg] at hc
    exact hc.not_ge ((Padic.nonarchimedean _ _).trans (by simpa using hnorm))
  exact ⟨⟨a⁻¹*w,bound⟩,eq⟩

/-- The same integer scale can be used at every prime dividing it. -/
theorem local_all_forms_integer_scale {p : ℕ} [Fact p.Prime] {b : ℤ}
    (hb : b ≠ 0) (hp : (p:ℤ) ∣ b) (A d : ℤ) :
    ∃ z : ℤ_[p], (z:ℚ_[p])^3 = 1 + (b:ℚ_[p])^3*((A:ℚ_[p])-d) := by
  have nb : (b:ℚ_[p]) ≠ 0 := by exact_mod_cast hb
  have hn : 1 < ‖(b:ℚ_[p])⁻¹‖ := by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr nb)]
    exact Padic.norm_intCast_lt_one_iff.mpr hp
  obtain ⟨z,hz⟩ := local_all_forms hn (d-A)
  refine ⟨z,?_⟩
  rw [hz,inv_inv]
  push_cast
  ring

/-- The superelliptic projection used when the full denominator has fixed support. -/
theorem three_forms {P G d e x y z : ℤ} (hg : G ≠ 0)
    (hx : x^3=P) (hy : y^3=P-G*d) (hz : z^3=P-G*e) :
    ((P:ℚ)/G)*((P:ℚ)/G-d)*((P:ℚ)/G-e) = (((x*y*z:ℤ):ℚ)/G)^3 := by
  push_cast
  have hn : (G:ℚ) ≠ 0 := by exact_mod_cast hg
  have h₀ : (x:ℚ)^3 = P := by exact_mod_cast hx
  have h₁ : (y:ℚ)^3 = (P:ℚ)-G*d := by exact_mod_cast hy
  have h₂ : (z:ℚ)^3 = (P:ℚ)-G*e := by exact_mod_cast hz
  rw [div_pow, mul_pow, mul_pow, h₀,h₁,h₂]
  field_simp [hn]

/-- Eliminating the scale from three forms gives a diagonal cubic. -/
theorem three_forms_eliminate {P G d e x y z : ℤ}
    (hx : x^3=P) (hy : y^3=P-G*d) (hz : z^3=P-G*e) :
    (e-d)*x^3-e*y^3+d*z^3=0 := by
  linear_combination (e-d)*hx-e*hy+d*hz

/-- If x = a/b and 1-x = c/b with all three positive S-supported
integers, a bound for den(x) is a specialization of the effective S-unit
theorem. The written proof uses Berczes--Evertse--Gyory, Theorem 2.1. -/
def UnitDenBound (S : Finset ℕ) (K : ℕ) : Prop :=
  ∀ a c : ℤ, 0 < a → 0 < c → Supported S a → Supported S c → Supported S (a+c) →
    (((a:ℚ)/((a+c:ℤ):ℚ)).den ≤ K)

/-- A positive integer bound for the denominator in the two-term S-unit
equation, from the degree-two specialization of BEG (2.4). -/
def unitCutoff (S : Finset ℕ) : ℕ :=
  let s := S.card+1
  let Q := ∏ p ∈ S, p
  3^((12*s)^(3024*s)*Q^1260)

def BEGUnitInput : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → UnitDenBound S (unitCutoff S)

/-- Degree-three specialization of BEG (2.4) for all coefficients bounded
by M². Both rational variables are integral outside the supplied primes. -/
def fullSupportCutoff (M : ℕ) (S : Finset ℕ) : ℕ :=
  let s := S.card+1
  let Q := ∏ p ∈ S, p
  3^((18*s)^(10206*s)*Q^243*M^3888)

def BEGThreeFormsInput : Prop :=
  ∀ (M : ℕ) (S : Finset ℕ) (d e : ℤ) (T Y : ℚ),
    (∀ p ∈ S, Nat.Prime p) → 2 ≤ M → 0 < d → d < e → e ≤ (M:ℤ) →
    T*(T-d)*(T-e)=Y^3 → Supported S (T.den:ℤ) → Supported S (Y.den:ℤ) →
    T.num.natAbs ≤ fullSupportCutoff M S

theorem height_of_full_support (beg : BEGThreeFormsInput)
    {M : ℕ} {S : Finset ℕ} {P G d e x y z : ℤ}
    (primes : ∀ p ∈ S, Nat.Prime p) (hM : 2 ≤ M)
    (hd : 0 < d) (he : d < e) (hW : e ≤ (M:ℤ)) (hG : 0 < G)
    (cop : IsCoprime P G) (hx : x^3=P) (hy : y^3=P-G*d) (hz : z^3=P-G*e)
    (hS : Supported S G) :
    P.natAbs ≤ fullSupportCutoff M S := by
  let T : ℚ := (P:ℚ)/G
  let Y : ℚ := ((x*y*z:ℤ):ℚ)/G
  have den (a : ℤ) : Supported S ((((a:ℚ)/G).den:ℤ)) := by
    intro p hp hd
    have div : ((((a:ℚ)/G).den:ℤ)) ∣ G := by
      rw [← Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    exact hS p hp (hd.trans div)
  have h := beg M S d e T Y primes hM hd he hW
    (three_forms hG.ne' hx hy hz) (den P) (den (x*y*z))
  change (((P:ℚ)/G).num).natAbs ≤ _ at h
  rwa [Rat.num_div_eq_of_coprime hG (Int.isCoprime_iff_nat_coprime.mp cop)] at h

/-- Bounds for the offsets used in the three-form superelliptic specialization. -/
theorem cubic_coefficients {M d e : ℤ} (hm : 2 ≤ M) (hd : 0 < d) (he : d < e) (hM : e ≤ M) :
    |-(d+e)| ≤ M^2 ∧ |d*e| ≤ M^2 ∧ d*e*(e-d) ≠ 0 := by
  have ep : 0 < e := hd.trans he
  rw [abs_neg,abs_of_pos (add_pos hd ep),abs_of_pos (mul_pos hd ep)]
  have sum : d+e ≤ 2*M := by omega
  have ms : 2*M ≤ M^2 := by nlinarith only [mul_nonneg (by omega : 0 ≤ M) (sub_nonneg.mpr hm)]
  exact ⟨sum.trans ms, by rw [pow_two]; exact mul_le_mul (he.le.trans hM) hM ep.le (by omega),
    (mul_pos (mul_pos hd ep) (sub_pos.mpr he)).ne'⟩

/-- Equal ordinary root increments after division by their common scale
leave a quadratic with positive leading and negative constant terms. -/
theorem ordinary_gap_coefficients {m D r V M e : ℤ}
    (hm : 0 < m) (hD : 0 < D) (hr : 0 < r) (hV : r < V)
    (hrel : M*((m+D*r)^3-m^3) = e*((m+D*V)^3-m^3)) (hM : 0 < M) :
    0 < M*r-e*V ∧ 0 < e*V^3-M*r^3 := by
  let L := (m+D*r)^3-m^3
  let H := (m+D*V)^3-m^3
  have hv : 0 < V := hr.trans hV
  have hH : 0 < H := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
    (lt_add_of_pos_right _ (mul_pos hD hv)))
  have d₁ : r*H-V*L = D^2*r*V*(V-r)*(3*m+D*(V+r)) := by dsimp [L,H]; ring
  have d₂ : V^3*L-r^3*H = 3*m*D*r*V*(V-r)*(m*(V+r)+D*r*V) := by
    dsimp [L,H]; ring
  have hs : 0 < V-r := sub_pos.mpr hV
  have hp₁ : 0 < r*H-V*L := by rw [d₁]; positivity
  have hp₂ : 0 < V^3*L-r^3*H := by rw [d₂]; positivity
  have eq : M*L=e*H := hrel
  have h₁ : (M*r-e*V)*H=M*(r*H-V*L) := by linear_combination V*eq
  have h₂ : (e*V^3-M*r^3)*H=M*(V^3*L-r^3*H) := by linear_combination -V^3*eq
  exact ⟨pos_of_mul_pos_left (by rw [h₁]; exact mul_pos hM hp₁) hH.le,
    pos_of_mul_pos_left (by rw [h₂]; exact mul_pos hM hp₂) hH.le⟩

theorem height_of_ordinary_shape {m D r V M e : ℤ}
    (hm : 0 < m) (hD : 0 < D) (hr : 0 < r) (hV : r < V)
    (he : 0 < e) (heM : e < M) (cop : IsCoprime m D)
    (hrel : M*((m+D*r)^3-m^3) = e*((m+D*V)^3-m^3)) :
    m ≤ M*V^3 ∧ D ≤ 3*M*V ∧ m+D*V ≤ 4*M*V^3 := by
  have hv := hr.trans hV
  have hM := he.trans heM
  obtain ⟨ha,hc⟩ := ordinary_gap_coefficients hm hD hr hV hrel hM
  let A := M*r-e*V
  let B := M*r^2-e*V^2
  let C := e*V^3-M*r^3
  have clear : 3*A*m^2+3*B*m*D=C*D^2 := by
    apply mul_left_cancel₀ hD.ne'
    dsimp [A,B,C]
    linear_combination hrel
  have dd : D ∣ 3*A := (cop.symm.pow_right : IsCoprime D (m^2)).dvd_of_dvd_mul_right
    ⟨C*D-3*B*m, by linear_combination clear⟩
  have dm : m ∣ C := (cop.pow_right : IsCoprime m (D^2)).dvd_of_dvd_mul_right
    ⟨3*A*m+3*B*D, by linear_combination -clear⟩
  have mcap := Int.le_of_dvd hc dm
  have dcap := Int.le_of_dvd (mul_pos (by decide : (0:ℤ) < 3) ha) dd
  have m' : m ≤ M*V^3 := mcap.trans (by
    change m ≤ e*V^3-M*r^3 at mcap
    have h := mul_le_mul_of_nonneg_right heM.le (pow_nonneg hv.le 3)
    nlinarith only [h, mul_nonneg hM.le (pow_nonneg hr.le 3)])
  have d' : D ≤ 3*M*V := dcap.trans (by
    change D ≤ 3*(M*r-e*V) at dcap
    nlinarith only [mul_le_mul_of_nonneg_left hV.le hM.le, mul_nonneg he.le hv.le])
  have v1 : 1 ≤ V := by omega
  have vpow : V^2 ≤ V^3 := pow_le_pow_right₀ v1 (by decide)
  have dv := mul_le_mul_of_nonneg_right d' hv.le
  refine ⟨m',d',?_⟩
  nlinarith only [m',dv,mul_le_mul_of_nonneg_left vpow hM.le]

/-- A bound for the denominator of just one ordinary ratio on the interval
from the smallest to the largest root already bounds the full height. -/
theorem height_of_one_ratio {m x Z G M e : ℤ}
    (hm : 0 < m) (hmx : m < x) (hxZ : x < Z)
    (he : 0 < e) (heM : e < M) (cop : IsCoprime (Z^3) G)
    (hmG : Z^3-m^3=G*M) (hxG : x^3-m^3=G*e)
    {K : ℕ} (hK : ((↑(x-m) : ℚ)/↑(Z-m)).den ≤ K) :
    Z^3 ≤ 64*M^4*(K:ℤ)^9 := by
  let u : ℚ := ((x-m:ℤ):ℚ)/((Z-m:ℤ):ℚ)
  let r : ℤ := u.num
  let V : ℤ := u.den
  have hw : 0 < Z-m := sub_pos.mpr (hmx.trans hxZ)
  obtain ⟨D,hdiff,hwidth⟩ := Rat.num_den_mk (q := u) (n := x-m) hw.ne'
    (by simp [u,Rat.divInt_eq_div])
  change x-m=D*r at hdiff
  change Z-m=D*V at hwidth
  have hv : 0 < V := by dsimp [V]; exact_mod_cast u.pos
  have hd0 : 0 < D := pos_of_mul_pos_left (hwidth ▸ hw) hv.le
  have hr : 0 < r := pos_of_mul_pos_right (hdiff ▸ sub_pos.mpr hmx) hd0.le
  have hrV : r < V := by
    apply (mul_lt_mul_iff_right₀ hd0).mp
    rw [←hdiff, ←hwidth]
    omega
  let t : ℚ := (m:ℚ)/D
  let a : ℤ := t.num
  let b : ℤ := t.den
  obtain ⟨c,hmC,hDC⟩ := Rat.num_den_mk (q := t) (n := m) hd0.ne'
    (by simp [t,Rat.divInt_eq_div])
  change m=c*a at hmC
  change D=c*b at hDC
  have hb : 0 < b := by dsimp [b]; exact_mod_cast t.pos
  have hc : 0 < c := pos_of_mul_pos_left (hDC ▸ hd0) hb.le
  have ha : 0 < a := pos_of_mul_pos_right (hmC ▸ hm) hc.le
  have xeq : x=c*(a+b*r) := by
    rw [hmC,hDC] at hdiff
    linear_combination hdiff
  have zeq : Z=c*(a+b*V) := by
    rw [hmC,hDC] at hwidth
    linear_combination hwidth
  have hrel : M*((a+b*r)^3-a^3) = e*((a+b*V)^3-a^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hc.ne')
    rw [xeq,hmC] at hxG
    rw [zeq,hmC] at hmG
    linear_combination M*hxG-e*hmG
  have ab := (height_of_ordinary_shape ha hb hr hrV he heM (Rat.isCoprime_num_den t) hrel).2.2
  have cdM : c^3 ∣ M := by
    have cz : c ∣ Z := ⟨_,zeq⟩
    have cm : c ∣ m := ⟨_,hmC⟩
    have cz3 := pow_dvd_pow_of_dvd cz 3
    have cop' : IsCoprime (c^3) G := by
      apply isCoprime_of_primes
      intro p hp pc pg
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' (pc.trans cz3) pg)
    apply cop'.dvd_of_dvd_mul_left
    rw [←hmG]
    exact dvd_sub cz3 (pow_dvd_pow_of_dvd cm 3)
  have hcM := Int.le_of_dvd (he.trans heM) cdM
  have abp : 0 < a+b*V := add_pos ha (mul_pos hb hv)
  have ab3 := pow_le_pow_left₀ abp.le ab 3
  have hMp := he.trans heM
  have hz := mul_le_mul hcM ab3 (pow_nonneg abp.le 3) hMp.le
  have bound : Z^3 ≤ 64*M^4*V^9 := by
    rw [zeq,mul_pow]
    nlinarith only [hz]
  apply bound.trans
  have vv : V ≤ (K:ℤ) := by dsimp [V,u]; exact_mod_cast hK
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le vv 9) (by positivity)

/-- A prime is harmless for a reduced triple of root steps when the
three residues coincide or when they are pairwise distinct. -/
def GoodAt (p : ℕ) (m x z : ℤ) : Prop :=
  ((p:ℤ) ∣ x-m ∧ (p:ℤ) ∣ z-x) ∨
  (¬ (p:ℤ) ∣ x-m) ∧ (¬ (p:ℤ) ∣ z-x) ∧ (¬ (p:ℤ) ∣ z-m)

theorem triple_ratio_supported {m x z G L e : ℤ} (hmx : m < x) (hxz : x < z)
    (cop : IsCoprime (z^3) G) (hg : z^3-m^3=G*L) (he : x^3-m^3=G*e)
    {S : Finset ℕ}
    (offsets : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ 3*L*e*(L-e) → p ∈ S)
    (phases : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ G → p ∉ S → GoodAt p m x z) :
    let u : ℚ := ((x-m:ℤ):ℚ)/((z-m:ℤ):ℚ)
    0 < u.num ∧ 0 < (u.den:ℤ)-u.num ∧
      Supported S u.num ∧ Supported S ((u.den:ℤ)-u.num) ∧ Supported S (u.den:ℤ) := by
  let u : ℚ := ((x-m:ℤ):ℚ)/((z-m:ℤ):ℚ)
  let r : ℤ := u.num
  let V : ℤ := u.den
  change 0 < r ∧ 0 < V-r ∧ Supported S r ∧ Supported S (V-r) ∧ Supported S V
  have hw : 0 < z-m := sub_pos.mpr (hmx.trans hxz)
  obtain ⟨D,hdiff,hwidth⟩ := Rat.num_den_mk (q := u) (n := x-m) hw.ne'
    (by simp [u,Rat.divInt_eq_div])
  change x-m=D*r at hdiff
  change z-m=D*V at hwidth
  have htail : z-x=D*(V-r) := by linear_combination hwidth-hdiff
  have hv : 0 < V := by dsimp [V]; exact_mod_cast u.pos
  have hD : 0 < D := pos_of_mul_pos_left (hwidth ▸ hw) hv.le
  have hr : 0 < r := pos_of_mul_pos_right (hdiff ▸ sub_pos.mpr hmx) hD.le
  have ht : 0 < V-r := pos_of_mul_pos_right (htail ▸ sub_pos.mpr hxz) hD.le
  have a : D*r*Q x m = G*e := by rw [← hdiff]; unfold Q; linear_combination he
  have b : D*(V-r)*Q z x = G*(L-e) := by
    rw [← htail]
    unfold Q
    linear_combination hg-he
  have c : D*V*Q z m = G*L := by rw [← hwidth]; unfold Q; linear_combination hg
  have outside (p : ℕ) (hp : p.Prime) (hs : p ∉ S) :
      (¬ (p:ℤ) ∣ r) ∧ (¬ (p:ℤ) ∣ V-r) ∧ (¬ (p:ℤ) ∣ V) := by
    have pp := Nat.prime_iff_prime_int.mp hp
    have np : ¬ (p:ℤ) ∣ 3*L*e*(L-e) := fun h => hs (offsets p hp h)
    have nl : ¬ (p:ℤ) ∣ L := fun h => np ((h.mul_left 3).mul_right e |>.mul_right (L-e))
    have ne : ¬ (p:ℤ) ∣ e := fun h => np ((h.mul_left (3*L)).mul_right (L-e))
    have nt : ¬ (p:ℤ) ∣ L-e := fun h => np (h.mul_left (3*L*e))
    by_cases pg : (p:ℤ) ∣ G
    · rcases phases p hp pg hs with ⟨sameX,sameZ⟩ | ⟨diffX,diffZ,diffZX⟩
      · have unitZ : ¬ (p:ℤ) ∣ z := fun h =>
          pp.not_isUnit (cop.isUnit_of_dvd' (dvd_pow h (by decide : 3 ≠ 0)) pg)
        have unitX : ¬ (p:ℤ) ∣ x := fun h =>
          unitZ (by simpa using dvd_add sameZ h)
        have p3 : p ≠ 3 := by
          rintro rfl
          exact np (dvd_mul_right _ _ |>.mul_right e |>.mul_right (L-e))
        have qx := Q_not_dvd hp p3 unitX sameX
        have qz := Q_not_dvd hp p3 unitZ (by simpa using dvd_add sameZ sameX)
        have rt : L*r*Q x m = e*V*Q z m := by
          apply mul_left_cancel₀ hD.ne'
          linear_combination L*a-e*c
        have tt : L*(V-r)*Q z x = (L-e)*V*Q z m := by
          apply mul_left_cancel₀ hD.ne'
          linear_combination L*b-(L-e)*c
        have hc : IsCoprime r V := Rat.isCoprime_num_den u
        have nr : ¬ (p:ℤ) ∣ r := by
          intro pr
          have h : (p:ℤ) ∣ e*V*Q z m := rt ▸ ((pr.mul_left L).mul_right (Q x m))
          have pv := (pp.dvd_mul.mp ((pp.dvd_mul.mp h).resolve_right qz)).resolve_left ne
          exact pp.not_isUnit (hc.isUnit_of_dvd' pr pv)
        have nv : ¬ (p:ℤ) ∣ V := by
          intro pv
          have h : (p:ℤ) ∣ L*r*Q x m := rt.symm ▸ ((pv.mul_left e).mul_right (Q z m))
          exact nr ((pp.dvd_mul.mp ((pp.dvd_mul.mp h).resolve_right qx)).resolve_left nl)
        refine ⟨nr,?_,nv⟩
        intro pt
        have h : (p:ℤ) ∣ (L-e)*V*Q z m := tt ▸ ((pt.mul_left L).mul_right (Q z x))
        exact nv ((pp.dvd_mul.mp ((pp.dvd_mul.mp h).resolve_right qz)).resolve_left nt)
      · exact ⟨fun h => diffX (hdiff ▸ h.mul_left D),
          fun h => diffZ (htail ▸ h.mul_left D), fun h => diffZX (hwidth ▸ h.mul_left D)⟩
    · exact ⟨fun h => ne ((pp.dvd_mul.mp (a ▸ ((h.mul_left D).mul_right (Q x m)))).resolve_left pg),
        fun h => nt ((pp.dvd_mul.mp (b ▸ ((h.mul_left D).mul_right (Q z x)))).resolve_left pg),
        fun h => nl ((pp.dvd_mul.mp (c ▸ ((h.mul_left D).mul_right (Q z m)))).resolve_left pg)⟩
  exact ⟨hr,ht,
    fun p hp h => by by_contra hs; exact (outside p hp hs).1 h,
    fun p hp h => by by_contra hs; exact (outside p hp hs).2.1 h,
    fun p hp h => by by_contra hs; exact (outside p hp hs).2.2 h⟩

/-- A good triple may be internal. Its normalized width costs no loss
in the bound for the largest cube of a grid of width M. -/
theorem height_of_phase_support {m x z P G M L e d : ℤ}
    (hm : 0 < m) (hmx : m < x) (hxz : x < z)
    (he : 0 < e) (heL : e < L) (hd : 0 ≤ d) (hM : L+d ≤ M)
    (cop : IsCoprime P G) (hz : z^3=P-G*d)
    (hg : z^3-m^3=G*L) (hx : x^3-m^3=G*e)
    {S : Finset ℕ} {K : ℕ}
    (offsets : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ 3*L*e*(L-e) → p ∈ S)
    (phases : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ G → p ∉ S → GoodAt p m x z)
    (unitBound : UnitDenBound S K) :
    P ≤ 64*M^4*(K:ℤ)^9 := by
  have copz : IsCoprime (z^3) G := by
    rw [hz]
    apply isCoprime_of_primes
    intro p hp a b
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (cop.isUnit_of_dvd' (by simpa using dvd_add a (b.mul_right d)) b)
  let u : ℚ := ((x-m:ℤ):ℚ)/((z-m:ℤ):ℚ)
  obtain ⟨hr,ht,sa,sb,sc⟩ := triple_ratio_supported hmx hxz copz hg hx offsets phases
  have qeq : ((u.num:ℚ)/↑(u.num+((u.den:ℤ)-u.num))) = u := by
    rw [add_sub_cancel]
    exact Rat.num_div_den u
  have hK : u.den ≤ K :=
    qeq ▸ unitBound _ _ hr ht sa sb (by rwa [add_sub_cancel])
  have bound := height_of_one_ratio hm hmx hxz he heL copz hg hx hK
  have hpL : 0 < L := he.trans heL
  have hc : G*L ≤ z^3 := by
    linarith only [hg, pow_nonneg hm.le 3]
  have hP : P*L ≤ z^3*M := by
    have h₁ := mul_le_mul_of_nonneg_right hc hd
    have h₂ := mul_le_mul_of_nonneg_left hM (pow_nonneg (hm.trans (hmx.trans hxz)).le 3)
    linear_combination h₁+h₂-L*hz
  apply le_of_mul_le_mul_right _ hpL
  have lM : L ≤ M := by omega
  have M0 : 0 ≤ M := hpL.le.trans lM
  have h₁ := mul_le_mul_of_nonneg_right bound M0
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpL.le lM 3)
    (by positivity : 0 ≤ 64*M*(K:ℤ)^9*L)
  nlinarith only [hP,h₁,h₂]

private abbrev PhasePair := ZMod 3 × ZMod 3

private theorem pair_cap : ∀ A : Finset PhasePair, 4 < A.card →
    ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c=0 := by
  decide +kernel

private theorem phase_triple (f : Fin 9 → PhasePair) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i+f j+f k=0 := by
  let A := Finset.univ.image f
  have hit (i : Fin 9) : f i ∈ A := Finset.mem_image_of_mem f (Finset.mem_univ _)
  by_cases h : 4 < A.card
  · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hzero⟩ := pair_cap A h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hc
    refine ⟨i,j,k,?_,?_,?_,by rwa [hi,hj,hk]⟩
    · rintro rfl; exact hab (hi.symm.trans hj)
    · rintro rfl; exact hac (hi.symm.trans hk)
    · rintro rfl; exact hbc (hj.symm.trans hk)
  · have size : A.card*2 < (Finset.univ : Finset (Fin 9)).card := by
      rw [Finset.card_fin]
      omega
    obtain ⟨a,_,ha⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i _ => hit i) size
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp ha
    have same : ∀ a : PhasePair, a+a+a=0 := by decide +kernel
    refine ⟨i,j,k,hij,hik,hjk,?_⟩
    rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp hk).2]
    exact same a

/-- In nine labels over two primes one can always find an ordered
triple having only constant or all-distinct phases at each prime. -/
theorem ordered_phase_triple {x : Fin 9 → ℤ} (inj : Function.Injective x)
    (f : Fin 9 → PhasePair) :
    ∃ i j k, x i < x j ∧ x j < x k ∧ f i+f j+f k=0 := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := phase_triple f
  have ij := inj.ne hij
  have ik := inj.ne hik
  have jk := inj.ne hjk
  have order : (x i < x j ∧ x j < x k) ∨ (x i < x k ∧ x k < x j) ∨
      (x j < x i ∧ x i < x k) ∨ (x j < x k ∧ x k < x i) ∨
      (x k < x i ∧ x i < x j) ∨ (x k < x j ∧ x j < x i) := by omega
  rcases order with a|a|a|a|a|a
  · exact ⟨i,j,k,a.1,a.2,h⟩
  · exact ⟨i,k,j,a.1,a.2,by simpa only [add_assoc,add_left_comm,add_comm] using h⟩
  · exact ⟨j,i,k,a.1,a.2,by simpa only [add_assoc,add_left_comm,add_comm] using h⟩
  · exact ⟨j,k,i,a.1,a.2,by simpa only [add_assoc,add_left_comm,add_comm] using h⟩
  · exact ⟨k,i,j,a.1,a.2,by simpa only [add_assoc,add_left_comm,add_comm] using h⟩
  · exact ⟨k,j,i,a.1,a.2,by simpa only [add_assoc,add_left_comm,add_comm] using h⟩

def threePhaseControl (a : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (a.1,a.2,a.1^2+a.2^2)

/-- Nine labels can already avoid every such triple at three primes. -/
theorem three_primes_phase_obstruction : ∀ a b c : ZMod 3 × ZMod 3,
    threePhaseControl a+threePhaseControl b+threePhaseControl c=0 → a=b ∧ b=c := by
  decide +kernel

private theorem phase_code {p : ℕ} (hp : p.Prime) (x : Fin 9 → ℤ) (P : ℤ)
    (h : ∀ i, (x i : ZMod p)^3=(P : ZMod p)) :
    ∃ f : Fin 9 → ZMod 3, ∀ i j,
      (f i=f j) ↔ (p:ℤ) ∣ x i-x j := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let R := (Polynomial.nthRoots 3 (P : ZMod p)).toFinset
  have bound : R.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 (P : ZMod p))
  have hit (i : Fin 9) : (x i : ZMod p) ∈ R := by
    change (x i : ZMod p) ∈ (Polynomial.nthRoots 3 (P : ZMod p)).toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0 < 3)]
    exact h i
  refine ⟨fun i => Fin.castLE bound (R.equivFin ⟨x i,hit i⟩), fun i j => ?_⟩
  change Fin.castLE bound (R.equivFin ⟨x i,hit i⟩) =
    Fin.castLE bound (R.equivFin ⟨x j,hit j⟩) ↔ _
  rw [Fin.castLE_inj,Equiv.apply_eq_iff_eq,Subtype.mk.injEq,← sub_eq_zero,← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem phase_sum (a b c : ZMod 3) : a+b+c=0 →
    (b=a ∧ c=b) ∨ (b≠a ∧ c≠b ∧ c≠a) := by
  revert a b c
  decide +kernel

private theorem good_if_phase_sum {p : ℕ} {x : Fin 9 → ℤ} {f : Fin 9 → ZMod 3}
    (hf : ∀ i j, (f i=f j) ↔ (p:ℤ) ∣ x i-x j) {i j k : Fin 9} (h : f i+f j+f k=0) :
    GoodAt p (x i) (x j) (x k) := by
  simpa only [GoodAt, ← hf] using phase_sum (f i) (f j) (f k) h

/-- Two split primes can be omitted from S, can depend on the grid
and can have arbitrary exponents. All nonsplit support is unrestricted. -/
theorem height_of_two_moving_primes (x d : Fin 9 → ℤ) {P G M : ℤ}
    (pos : ∀ i, 0 < x i) (inj : Function.Injective x)
    (bounds : ∀ i, 0 ≤ d i ∧ d i ≤ M)
    (hG : 0 < G) (cop : IsCoprime P G)
    (fit : ∀ i, x i^3=P-G*d i)
    {S : Finset ℕ} {K p₁ p₂ : ℕ}
    (small : ∀ p : ℕ, p.Prime → (p:ℤ) ≤ max 3 M → p ∈ S)
    (exceptions : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ G → p ∉ S → p % 3 = 2 ∨ p=p₁ ∨ p=p₂)
    (unitBound : UnitDenBound S K) :
    P ≤ 64*M^4*(K:ℤ)^9 := by
  have encode (p : ℕ) (hp : p.Prime) (pg : (p:ℤ) ∣ G) := phase_code hp x P (by
    intro i
    have gzero := (ZMod.intCast_zmod_eq_zero_iff_dvd G p).mpr pg
    have eq : (x i : ZMod p)^3 = (P : ZMod p)-(G : ZMod p)*(d i : ZMod p) := by
      simpa only [Int.cast_pow,Int.cast_sub,Int.cast_mul] using
        congrArg (fun a : ℤ => (a : ZMod p)) (fit i)
    simpa [gzero] using eq)
  have code (p : ℕ) :
      ∃ f : Fin 9 → ZMod 3, ∀ i j, (p:ℤ) ∣ G → p.Prime →
        ((f i=f j) ↔ (p:ℤ) ∣ x i-x j) := by
    by_cases h : (p:ℤ) ∣ G ∧ p.Prime
    · obtain ⟨f,hf⟩ := encode p h.2 h.1
      exact ⟨f, fun i j _ _ => hf i j⟩
    · exact ⟨fun _ => 0, fun _ _ pg hp => (h ⟨pg,hp⟩).elim⟩
  obtain ⟨f,hf⟩ := code p₁
  obtain ⟨g,hg⟩ := code p₂
  obtain ⟨i,j,k,hij,hjk,hphase⟩ := ordered_phase_triple inj (fun i => (f i,g i))
  let L := d i-d k
  let e := d i-d j
  have hspan : x k^3-x i^3=G*L := form_difference (fit k) (fit i)
  have hleft : x j^3-x i^3=G*e := form_difference (fit j) (fit i)
  have hright : x k^3-x j^3=G*(L-e) := by
    dsimp [L,e]
    linear_combination fit k-fit j
  have powmono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have he : 0 < e := pos_of_mul_pos_right (hleft ▸ sub_pos.mpr (powmono hij)) hG.le
  have heL : e < L := sub_pos.mp (pos_of_mul_pos_right
    (hright ▸ sub_pos.mpr (powmono hjk)) hG.le)
  have hW : L+d k ≤ M := by dsimp [L]; linarith [(bounds i).2]
  refine height_of_phase_support (pos i) hij hjk he heL (bounds k).1 hW cop
    (fit k) hspan hleft ?_ ?_ unitBound
  · intro p hp hpD
    have pp := Nat.prime_iff_prime_int.mp hp
    have cap (n : ℤ) (hn : 0 < n) (nM : n ≤ max 3 M) (pn : (p:ℤ) ∣ n) : p ∈ S :=
      small p hp ((Int.le_of_dvd hn pn).trans nM)
    rcases pp.dvd_mul.mp hpD with hd | hd
    · rcases pp.dvd_mul.mp hd with hd | hd
      · rcases pp.dvd_mul.mp hd with hd | hd
        · exact cap 3 (by decide) (le_max_left _ _) hd
        · exact cap L (he.trans heL) (by linarith [(bounds k).1,le_max_right 3 M]) hd
      · exact cap e he (by linarith [(bounds k).1,le_max_right 3 M]) hd
    · exact cap (L-e) (sub_pos.mpr heL) (by linarith [(bounds k).1,le_max_right 3 M]) hd
  · intro p hp pg hs
    rcases exceptions p hp pg hs with inert | rfl | rfl
    · have dd (a b : Fin 9) : (p:ℤ) ∣ x b-x a := by
        apply root_congr hp inert
        · intro hx
          have h := dvd_pow (n:=3) hx (by decide : 3 ≠ 0)
          rw [fit] at h
          exact form_unit_at_scale cop hp pg h
        · rw [form_difference (fit b) (fit a)]
          exact pg.mul_right _
      exact Or.inl ⟨dd i j,dd j k⟩
    · exact good_if_phase_sum (fun a b => hf a b pg hp) (congrArg Prod.fst hphase)
    · exact good_if_phase_sum (fun a b => hg a b pg hp) (congrArg Prod.snd hphase)

open Polynomial BigOperators

/-- Nine equal cubes modulo G give a factor G^9 in the ordinary root
Vandermonde, by using a monic polynomial basis adapted to the congruence. -/
theorem nine_vandermonde_dvd (x y : Fin 9 → ℤ) (P G : ℤ)
    (h : ∀ i, x i^3 = P+G*y i) :
    G^9 ∣ (Matrix.vandermonde x).det := by
  let f : ℤ[X] := X^3-C P
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have fdeg : f.natDegree=3 := natDegree_X_pow_sub_C
  let polys (j : Fin 9) : ℤ[X] := X^(j.val%3)*f^(j.val/3)
  have hdeg (j : Fin 9) : (polys j).natDegree=j := by
    unfold polys
    rw [(monic_X_pow _).natDegree_mul (hf.pow _),natDegree_X_pow,hf.natDegree_pow,fdeg]
    omega
  have hm (j : Fin 9) : (polys j).Monic := (monic_X_pow _).mul (hf.pow _)
  let A : Matrix (Fin 9) (Fin 9) ℤ :=
    Matrix.of fun i j => x i^(j.val%3)*y i^(j.val/3)
  let B : Matrix (Fin 9) (Fin 9) ℤ := Matrix.diagonal fun j => G^(j.val/3)
  have ab : (Matrix.of fun i j => (polys j).eval (x i)) = A*B := by
    ext i j
    have eq : x i^3-P=G*y i := by rw [h]; ring
    simp [A,B,Matrix.mul_diagonal,polys,f,eq,mul_pow,mul_left_comm,mul_comm]
  have sum : (∑ j : Fin 9, j.val/3)=9 := by decide +kernel
  have bdet : B.det=G^9 := by
    dsimp [B]
    rw [Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum, sum]
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x polys hdeg hm, ab,
    Matrix.det_mul,bdet]
  exact dvd_mul_left _ _

private def upperPairs : Finset (Σ _ : Fin 9, Fin 9) :=
  Finset.univ.sigma fun i => Finset.Ioi i

/-- The factor G^9 has size at most the product of the 36 ordinary
differences, each bounded by the root width. -/
theorem scale_le_width_fourth (x y : Fin 9 → ℤ) {P G m Z : ℤ} (hg : 0 < G)
    (inj : Function.Injective x) (bounds : ∀ i, m ≤ x i ∧ x i ≤ Z)
    (h : ∀ i, x i^3 = P+G*y i) :
    G ≤ (Z-m)^4 := by
  let W := Z-m
  have hw : 0 ≤ W := by dsimp [W]; exact sub_nonneg.mpr ((bounds 0).1.trans (bounds 0).2)
  have nz := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  have dvd := nine_vandermonde_dvd x y P G h
  have da : G^9 ∣ |(Matrix.vandermonde x).det| := by
    by_cases h : 0 ≤ (Matrix.vandermonde x).det
    · simpa only [abs_of_nonneg h] using dvd
    · simpa only [abs_of_neg (lt_of_not_ge h)] using dvd_neg.mpr dvd
  have gl := Int.le_of_dvd (abs_pos.mpr nz) da
  have hprod :
      |(Matrix.vandermonde x).det| ≤ W^36 := by
    have eq : |(Matrix.vandermonde x).det| = ∏ p ∈ upperPairs, |x p.2-x p.1| := by
      simp only [Matrix.det_vandermonde,Finset.abs_prod,upperPairs,Finset.prod_sigma]
    rw [eq]
    calc
      _ ≤ ∏ _p ∈ upperPairs, W := by
        apply Finset.prod_le_prod
        · intro p _; exact abs_nonneg _
        · intro p _
          exact abs_le.mpr ⟨by dsimp [W]; linarith [(bounds p.1).2,(bounds p.2).1],
            by dsimp [W]; linarith [(bounds p.2).2,(bounds p.1).1]⟩
      _ = W^36 := by
        rw [Finset.prod_const, show upperPairs.card=36 by decide +kernel]
  have hef : (W^4)^9=W^36 := by rw [←pow_mul]
  have le : G^9 ≤ (W^4)^9 := by rw [hef]; exact gl.trans hprod
  exact (pow_le_pow_iff_left₀ hg.le (pow_nonneg hw 4) (by decide : 9≠0)).mp le

/-- Quantitative lower bound for the common scale without any prime filter. -/
theorem scale_eighth_bound (x y : Fin 9 → ℤ) {P G m Z M : ℤ}
    (hm : 0 < m) (hmZ : m < Z) (hG : 0 < G)
    (inj : Function.Injective x) (bounds : ∀ i, m≤x i ∧ x i≤Z)
    (h : ∀ i, x i^3 = P+G*y i) (span : Z^3-m^3=G*M) : Z^8 < M^4*G^3 := by
  have zp := hm.trans hmZ
  have wp := sub_pos.mpr hmZ
  have wgap : (Z-m)*Z^2 < G*M := by
    rw [← span]
    have hs : 0 < (Z-m)*m*(Z+m) := mul_pos (mul_pos wp hm) (add_pos zp hm)
    nlinarith only [hs]
  have gW := scale_le_width_fourth x y hG inj bounds h
  have h₁ := mul_le_mul_of_nonneg_right gW (pow_nonneg zp.le 8)
  have h₂ : ((Z-m)*Z^2)^4 < (G*M)^4 :=
    pow_lt_pow_left₀ wgap (mul_nonneg wp.le (sq_nonneg Z)) (by decide : 4 ≠ 0)
  have h₃ : G*Z^8 < G*(M^4*G^3) := by
    nlinarith only [h₁,h₂]
  exact lt_of_mul_lt_mul_left h₃ hG.le

theorem height_of_subcritical_scale {Z M G C : ℤ} (hz : 0 < Z)
    (floor : Z^8 < M^4*G^3) (upper : G^3 ≤ C*Z^7) :
    Z < C*M^4 := by
  have bound := floor.trans_le (mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ M^4))
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hz.le 7)
  nlinarith only [bound]

theorem height_of_power_saving_scale {Z M G C : ℤ} {n : ℕ} (hn : 0 < n) (hz : 0 < Z)
    (floor : Z^8 < M^4*G^3) (upper : (G^3)^n ≤ C*Z^(8*n-1)) :
    Z < C*(M^4)^n := by
  have powered := pow_lt_pow_left₀ floor (pow_nonneg hz.le 8) hn.ne'
  rw [←pow_mul,mul_pow] at powered
  have bound := powered.trans_le (mul_le_mul_of_nonneg_left upper
    (pow_nonneg (by positivity : 0 ≤ M^4) n))
  have split : Z^(8*n) = Z*Z^(8*n-1) := by
    rw [←pow_succ']
    congr 1
    omega
  rw [split] at bound
  have factored : Z*Z^(8*n-1) < (C*(M^4)^n)*Z^(8*n-1) := by
    calc
      _ < (M^4)^n*(C*Z^(8*n-1)) := bound
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right factored (pow_nonneg hz.le _)

/-- All shapes with G ≤ Z² have an explicit cutoff even with unrestricted
split support and with nine different rectangle ratios. -/
theorem small_scale_height (x y : Fin 9 → ℤ) {P G m Z M : ℤ}
    (hm : 0 < m) (hmZ : m < Z) (hG : 0 < G) (hM : 0 < M) (small : G ≤ Z^2)
    (inj : Function.Injective x) (bounds : ∀ i, m ≤ x i ∧ x i ≤ Z)
    (h : ∀ i, x i^3 = P+G*y i) (span : Z^3-m^3=G*M) : Z < M^2 := by
  let W := Z-m
  have wp : 0 < W := sub_pos.mpr hmZ
  have zp := hm.trans hmZ
  have wgap : W*Z^2 < G*M := by
    rw [← span]
    have hs : 0 < W*m*(Z+m) := mul_pos (mul_pos wp hm) (add_pos zp hm)
    dsimp [W] at hs ⊢
    nlinarith only [hs]
  have wM : W < M :=
    lt_of_mul_lt_mul_right (wgap.trans_le
      (by have q := mul_le_mul_of_nonneg_right small hM.le; simpa [mul_comm] using q))
      (sq_nonneg Z)
  have gW : G ≤ W^4 := scale_le_width_fourth x y hG inj bounds h
  have z2W : W*Z^2 < W*(W^3*M) := by
    have u := wgap.trans_le (mul_le_mul_of_nonneg_right gW hM.le)
    exact (by nlinarith only [u])
  have z2 : Z^2 < W^3*M := lt_of_mul_lt_mul_left z2W wp.le
  have wp3 : W^3 ≤ M^3 := pow_le_pow_left₀ wp.le wM.le 3
  have z4 : Z^2 < (M^2)^2 := by
    have u := z2.trans_le (mul_le_mul_of_nonneg_right wp3 hM.le)
    nlinarith only [u]
  exact (pow_lt_pow_iff_left₀ zp.le (sq_nonneg M) (by decide : 2≠0)).mp z4

/-- The largest offset in the common-scale model. -/
def width (s : Gaps) : ℤ := offset s (0,0)

theorem offset_bounds (s : Gaps) (i j : Fin 3) : 0 ≤ offset s (i,j) ∧ offset s (i,j) ≤ width s := by
  fin_cases i <;> fin_cases j <;> simp [width,offset,rowTail,colTail] <;> omega

theorem grid_height_of_two_moving_primes (s : Gaps) {g : Grid ℤ} (hg : g ∈ candidates)
    {P G : ℤ} (hG : 0 < G) (fit : ∀ i j, g i j^3=P-G*offset s (i,j))
    {S : Finset ℕ} {p₁ p₂ : ℕ}
    (small : ∀ p : ℕ, p.Prime → (p:ℤ) ≤ max 3 (width s) → p ∈ S)
    (primes : ∀ p ∈ S, p.Prime)
    (exceptions : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ G → p ∉ S → p % 3 = 2 ∨ p=p₁ ∨ p=p₂)
    (beg : BEGUnitInput) :
    g 2 2^3 ≤ 64*(width s)^4*(unitCutoff S:ℤ)^9 := by
  let e : (Fin 3 × Fin 3) ≃ Fin 9 := finProdFinEquiv
  let x (i : Fin 9) := g (e.symm i).1 (e.symm i).2
  let d (i : Fin 9) := offset s (e.symm i)
  obtain ⟨pn,dn⟩ := WholeSquareRectangleDefectReconstruct.primitive_reduced hg hG fit
  have cop := Rat.isCoprime_num_den ((P:ℚ)/G)
  rw [pn,dn] at cop
  have inj : Function.Injective x := by
    intro i j he
    apply e.symm.injective
    exact Prod.ext (hg.1.1 he).1 (hg.1.1 he).2
  have b := height_of_two_moving_primes x d (fun i => hg.1.2.1 _ _) inj
    (fun i => offset_bounds s _ _) hG cop (fun i => fit _ _) small exceptions (beg S primes)
  have top : g 2 2^3 = P := by simpa [offset,rowTail,colTail] using fit 2 2
  rwa [top]

def widthPrimes (M : ℤ) : Finset ℕ :=
  (Finset.range ((max 3 M).toNat+1)).filter Nat.Prime

theorem mem_widthPrimes {M : ℤ} {p : ℕ} :
    p ∈ widthPrimes M ↔ (p:ℤ) ≤ max 3 M ∧ p.Prime := by
  rw [widthPrimes, Finset.mem_filter, Finset.mem_range]
  have h : 0 ≤ max 3 M := (by decide : (0:ℤ) ≤ 3).trans (le_max_left _ _)
  have he : p ≤ (max 3 M).toNat ↔ (p:ℤ) ≤ max 3 M := by
    conv_rhs => rw [← Int.toNat_of_nonneg h]
    exact_mod_cast (Iff.rfl : p ≤ (max 3 M).toNat ↔ p ≤ (max 3 M).toNat)
  rw [Nat.lt_succ_iff, he]

def splitPrimesAboveWidth (M G : ℤ) : Finset ℕ :=
  G.natAbs.primeFactors.filter fun p => max 3 M < (p:ℤ) ∧ p % 3 = 1

/-- This cutoff depends on the width alone. The values and depths of the
two allowed larger split primes never enter the bound. -/
theorem grid_height_from_width (s : Gaps) {g : Grid ℤ} (hg : g ∈ candidates)
    {P G : ℤ} (hG : 0 < G) (fit : ∀ i j, g i j^3=P-G*offset s (i,j))
    (few : (splitPrimesAboveWidth (width s) G).card ≤ 2) (beg : BEGUnitInput) :
    g 2 2^3 ≤ 64*(width s)^4*(unitCutoff (widthPrimes (width s)):ℤ)^9 := by
  let S := widthPrimes (width s)
  let T := splitPrimesAboveWidth (width s) G
  have sizes : T.card=0 ∨ T.card=1 ∨ T.card=2 := by change T.card ≤ 2 at few; omega
  have cover : ∃ p₁ p₂ : ℕ, ∀ p ∈ T, p=p₁ ∨ p=p₂ := by
    rcases sizes with zero|one|two
    · exact ⟨0,0,by simp [Finset.card_eq_zero.mp zero]⟩
    · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
      exact ⟨p,p,by simp [hp]⟩
    · obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp two
      exact ⟨p,q,by simp [hpq]⟩
  obtain ⟨p₁,p₂,hcover⟩ := cover
  refine grid_height_of_two_moving_primes s hg hG fit (S:=S) (p₁:=p₁) (p₂:=p₂)
    (fun p hp hs => mem_widthPrimes.mpr ⟨hs,hp⟩) (fun _ hp => (mem_widthPrimes.mp hp).2)
    ?_ beg
  intro p hp pg hs
  by_cases hi : p % 3 = 2
  · exact Or.inl hi
  · have hb : max 3 (width s) < (p:ℤ) :=
      lt_of_not_ge (fun h => hs (mem_widthPrimes.mpr ⟨h,hp⟩))
    have h3 : ¬ 3 ∣ p := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      omega
    have h0 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have h1 : p % 3 = 1 := by omega
    have pG : p ∣ G.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr pg)
    have mem : p ∈ T := Finset.mem_filter.mpr
      ⟨hp.mem_primeFactors pG (Int.natAbs_ne_zero.mpr hG.ne'),hb,h1⟩
    exact Or.inr (hcover p mem)

open WholeSquareRectangleDefectReconstruct (allCubes cubeAt)

/-- The enumeration uses only a supplied bound on the largest cube. -/
def boundedTranslations (s : Gaps) (B : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B).image fun t : ℕ × ℕ => (t.1:ℚ)/t.2).filter
    (allCubes s)

theorem mem_boundedTranslations {s : Gaps} {B : ℕ} {t : ℚ} (hwidth : 1 ≤ width s) :
    t ∈ boundedTranslations s B ↔ allCubes s t ∧ t.num.natAbs ≤ B := by
  have base (h : allCubes s t) : (t.den:ℤ) < t.num := by
    have p : 0 < t.num-(t.den:ℤ)*width s := (h (0,0)).1
    have dp : 0 ≤ (t.den:ℤ) := by positivity
    nlinarith only [p, mul_nonneg dp (sub_nonneg.mpr hwidth)]
  rw [boundedTranslations, Finset.mem_filter]
  constructor
  · rintro ⟨h, cubes⟩
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp ha
    have ha₂ : (a.2:ℤ) ≠ 0 := by
      have ap : 0 < a.2 := (Finset.mem_Icc.mp hv).1
      exact_mod_cast ap.ne'
    have heq : t = Rat.divInt (a.1:ℤ) (a.2:ℤ) := by
      rw [Rat.divInt_eq_div]
      simpa using eq.symm
    have hn : t.num ∣ (a.1:ℤ) := heq ▸ Rat.num_dvd _ ha₂
    exact ⟨cubes,(Nat.le_of_dvd ((Finset.mem_Icc.mp hu).1) (by exact_mod_cast
      (Int.natAbs_dvd_natAbs.mpr hn))).trans (Finset.mem_Icc.mp hu).2⟩
  · rintro ⟨cubes,cap⟩
    have b : t.den ≤ t.num.natAbs := by
      have h := (base cubes).le
      have np : 0 ≤ t.num := le_trans (by positivity : 0 ≤ (t.den:ℤ)) h
      have cast : (t.num.natAbs:ℤ) = t.num := Int.natAbs_of_nonneg np
      exact_mod_cast h.trans_eq cast.symm
    have eq : ((t.num.natAbs:ℕ):ℚ)/(t.den:ℚ) = t := by
      have np : 0 ≤ t.num := le_trans (by positivity : 0 ≤ (t.den:ℤ)) (base cubes).le
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg np,Rat.num_div_den]
    exact ⟨Finset.mem_image.mpr ⟨(t.num.natAbs,t.den),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨t.den_pos.trans_le b,cap⟩,
        Finset.mem_Icc.mpr ⟨t.den_pos,b.trans cap⟩⟩,eq⟩,cubes⟩

#print axioms form_difference
#print axioms common_form_divisor
#print axioms form_unit_at_scale
#print axioms local_all_forms
#print axioms local_all_forms_integer_scale
#print axioms three_forms
#print axioms three_forms_eliminate
#print axioms height_of_full_support
#print axioms cubic_coefficients
#print axioms ordinary_gap_coefficients
#print axioms height_of_ordinary_shape
#print axioms height_of_one_ratio
#print axioms triple_ratio_supported
#print axioms height_of_phase_support
#print axioms ordered_phase_triple
#print axioms three_primes_phase_obstruction
#print axioms height_of_two_moving_primes
#print axioms nine_vandermonde_dvd
#print axioms scale_le_width_fourth
#print axioms scale_eighth_bound
#print axioms height_of_subcritical_scale
#print axioms height_of_power_saving_scale
#print axioms small_scale_height
#print axioms offset_bounds
#print axioms grid_height_of_two_moving_primes
#print axioms mem_widthPrimes
#print axioms grid_height_from_width
#print axioms mem_boundedTranslations

end OMA.SemiMagicCubes.WholeSquareEffectiveShapeForms
