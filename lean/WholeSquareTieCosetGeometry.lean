import WholeSquareTiePoleCoincidence
import WholeSquareTieEllipticPair
import Mathlib.RingTheory.LaurentSeries

/-! Local pole arguments for the three fixed surfaces in the valuation-plane proof. -/
namespace OMA.SemiMagicCubes.WholeSquareTieCosetGeometry

open WholeSquareTiePoleCoincidence

theorem cm_difference_square {R : Type*} [Ring R] {w : R} (h : w^2+w+1=0) :
    (w^2-w)^2=(-3:R) := by
  have third : w^3=1 := calc
    _ = w*(w^2+w+1)-(w^2+w+1)+1 := by noncomm_ring
    _ = 1 := by simp [h]
  have fourth : w^4=w := by rw [show (4:ℕ)=3+1 by decide, pow_succ, third, one_mul]
  calc
    _ = w^4-2*w^3+w^2 := by noncomm_ring
    _ = (w^2+w+1)-3 := by
      rw [fourth, third, mul_one, show (3 : R) = 2+1 by norm_num]
      abel
    _ = -3 := by rw [h,zero_sub]

variable {A : Type*} [AddCommGroup A]

/-- Apply the difference of the two CM maps a second time to obtain
multiplication by minus three. -/
theorem conjugate_difference_nontorsion (w : AddMonoid.End A) (root : w^2+w+1=0)
    {B : A} (infiniteB : ∀ n : ℤ, n ≠ 0 → n • B ≠ 0)
    (n : ℤ) (nn : n ≠ 0) : n • ((w^2) B-w B) ≠ 0 := by
  intro zero
  let d := w^2-w
  have dm : d (d B) = (-3:ℤ) • B := by
    change (d^2) B = _
    rw [cm_difference_square root, ← Int.cast_ofNat, ← Int.cast_neg]
    exact AddMonoid.End.intCast_apply _ _
  change n • d B = 0 at zero
  have e := congrArg d zero
  rw [map_zsmul, map_zero, dm, ← mul_zsmul] at e
  exact infiniteB _ (mul_ne_zero nn (by decide)) e

theorem cm_nonreal_multiples (Q : AddSubgroup A) (conj : A →+ A)
    (fixed : ∀ x ∈ Q, conj x = x) (w : AddMonoid.End A) (root : w^2+w+1=0)
    {B : A} (infiniteB : ∀ n : ℤ, n ≠ 0 → n • B ≠ 0)
    (conjugate : conj (w B) = (w^2) B) {n : ℤ} (rational : n • w B ∈ Q) : n = 0 := by
  apply nonreal_multiples Q conj (w B) fixed _ rational
  rw [conjugate]
  exact conjugate_difference_nontorsion w root infiniteB

theorem cm_nonreal_multiples_mod_torsion (Q : AddSubgroup A) (conj : A →+ A)
    (fixed : ∀ x ∈ Q, conj x = x) (w : AddMonoid.End A) (root : w^2+w+1=0)
    {B T : A} (infiniteB : ∀ n : ℤ, n ≠ 0 → n • B ≠ 0)
    (conjugate : conj (w B) = (w^2) B)
    {n k : ℤ} (kn : k ≠ 0) (tk : k • T = 0) (rational : n • w B-T ∈ Q) : n = 0 := by
  apply nonreal_multiples_mod_torsion Q conj fixed _ kn tk rational
  rw [conjugate]
  exact conjugate_difference_nontorsion w root infiniteB

open WholeSquareSixShiftArithmetic (E B Y point)
open WholeSquareSixShiftCanonical (canonical canonical_scale canonical_zero)

theorem base_nontorsion (n : ℤ) (nn : n ≠ 0) : n • B ≠ 0 := by
  have h : 0 < canonical B := by
    have low := WholeSquareTieEllipticPair.base_height_lower
    change (97:ℝ)/192 ≤ canonical B at low
    linarith
  intro z
  have eq := canonical_scale n B
  rw [z, canonical_zero] at eq
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast nn
  exact (mul_pos (sq_pos_of_ne_zero np) h).ne' eq.symm

theorem base_nontorsion_after_inclusion (f : E.Point →+ A) (inj : Function.Injective f)
    (n : ℤ) (nn : n ≠ 0) : n • f B ≠ 0 := by
  intro e
  exact base_nontorsion n nn (inj (by simpa only [map_zsmul, map_zero] using e))

/-- The arithmetic class-3 reading is the same rational function used in
the local geometry, at an affine point of the physical chamber. -/
theorem strict_shift_affine_reading {q : ℚ} (hq : WholeSquareTieEllipticPair.strictShift q) :
    ∃ T : E.Point, Y T = 3*(q^3+1) ∧ (3 < Y T ∧ Y T < 6) ∧
      WholeSquareTieEllipticPair.reading q = 3/(6-Y T) := by
  obtain ⟨lo,hi,x,hx⟩ := hq
  have lo' : 0 < q^3 := pow_pos lo 3
  have hi' : q^3 < 1 := pow_lt_one₀ lo.le hi (by decide)
  refine ⟨point (3*q*x) (3*(q^3+1)) (WholeSquareSixShiftBands.shift_curve hx), rfl, ?_, ?_⟩
  · change 3 < 3*(q^3+1) ∧ 3*(q^3+1) < 6
    constructor <;> linarith
  · change (1:ℚ)/(1-q^3) = 3/(6-3*(q^3+1))
    rw [show (6:ℚ)-3*(q^3+1) = 3*(1-q^3) by ring]
    field_simp [(sub_pos.mpr hi').ne']

/-- The ordinate determines the root ratio globally. -/
theorem strict_shift_ordinate_injective : Function.Injective (fun q : ℚ => 3*(q^3+1)) := by
  intro p q eq
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  linarith

open HahnSeries

private abbrev Series := LaurentSeries ℂ

private theorem coeff_mul_at_bound {x y : Series} {a b : ℤ}
    (hx : (a : WithTop ℤ) ≤ x.orderTop) (hy : (b : WithTop ℤ) ≤ y.orderTop) :
    (x*y).coeff (a+b) = x.coeff a * y.coeff b := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_single (a,b)
  · intro ij hij neq
    rcases ij with ⟨i,j⟩
    simp only [Finset.mem_antidiagonal, mem_support] at hij
    obtain ⟨hi,hj,e⟩ := hij
    have ia : a ≤ i := WithTop.coe_le_coe.mp (hx.trans (orderTop_le_of_coeff_ne_zero hi))
    have jb : b ≤ j := WithTop.coe_le_coe.mp (hy.trans (orderTop_le_of_coeff_ne_zero hj))
    exact (neq (Prod.ext (by omega) (by omega))).elim
  · intro absent
    by_contra nz
    apply absent
    simpa [Finset.mem_antidiagonal, mem_support, mul_ne_zero_iff] using nz

private theorem order_constant {c : ℂ} (nz : c ≠ 0) : (C c : Series).orderTop = 0 := by
  rw [C_apply, orderTop_single nz, WithTop.coe_zero]

private theorem order_constant_nonneg (c : ℂ) : 0 ≤ (C c : Series).orderTop := by
  by_cases nz : c = 0
  · simp [nz]
  · rw [order_constant nz]

/-- The local geometric data for the pullbacks of `3 / (6 - Y)`.
`expand` uses a local parameter whose differential at the centre is
the invariant differential. Constants are global constant functions. -/
structure LineExpansions (A K : Type*) [AddCommGroup A] [Field K] [Algebra ℂ K]
    (B P : A) (ζ : ℂ) where
  reading : ℤ → A → K
  expand : A → K →ₐ[ℂ] LaurentSeries ℂ
  constant : ∀ R, ∃ c : ℂ, reading 0 R = algebraMap ℂ K c
  orders : ∀ {n R X}, n ≠ 0 →
    (expand X (reading n R)).orderTop = ((-1 : ℤ) : WithTop ℤ) ∨
    (expand X (reading n R)).orderTop = 0 ∨
    (expand X (reading n R)).orderTop = ((3 : ℤ) : WithTop ℤ)
  pole : ∀ {n R X}, n ≠ 0 → ((expand X (reading n R)).orderTop = ((-1 : ℤ) : WithTop ℤ) ↔
    n • X + R = B ∨ n • X + R = P ∨ n • X + R = -B-P)
  marked : ∀ {n R X}, n ≠ 0 → n • X + R = P →
    (expand X (reading n R)).coeff (-1) = -ζ / (9*(n:ℂ))
  reflected : ∀ {n R X}, n ≠ 0 → n • X + R = -B-P →
    (expand X (reading n R)).coeff (-1) = -ζ^2 / (9*(n:ℂ))

section Lines

variable {K : Type*} [Field K] [Algebra ℂ K] {B P : A} {ζ : ℂ}

private theorem expand_scalar (M : LineExpansions A K B P ζ) (X : A) (c : ℂ) :
    M.expand X (algebraMap ℂ K c) = C c := by
  rw [AlgHom.commutes]
  exact LaurentSeries.algebraMap_apply ℂ c

private theorem line_order_bound (M : LineExpansions A K B P ζ) (n : ℤ) (R X : A) :
    ((-1 : ℤ) : WithTop ℤ) ≤ (M.expand X (M.reading n R)).orderTop := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨c,hc⟩ := M.constant R
    rw [hc, expand_scalar]
    exact (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0).trans (order_constant_nonneg c)
  · rcases M.orders (R := R) (X := X) hn with h | h | h <;> rw [h] <;> decide

private inductive PoleKind where
  | regular | original | reflected

private def weight (k : ℂ) : PoleKind → ℂ
  | .regular => 0
  | .original => 1
  | .reflected => k

private def original : PoleKind → ℚ
  | .original => 1
  | _ => 0

private def reflected : PoleKind → ℚ
  | .reflected => 1
  | _ => 0

private theorem weight_counts (k : ℂ) (t : PoleKind) :
    weight k t = (original t : ℂ) + (reflected t : ℂ) * k := by
  cases t <;> simp [weight, original, reflected]

private theorem match_original {k : ℂ} (root : k^2-k+1 = 0) (a b c : PoleKind)
    (present : a = .original ∨ b = .original ∨ c = .original)
    (balance : weight k a + weight k b - weight k c = 0) :
    (a = .original ∧ c = .original) ∨ (b = .original ∧ c = .original) := by
  have h : ((original a+original b-original c : ℚ):ℂ) +
      ((reflected a+reflected b-reflected c : ℚ):ℂ)*k = 0 := by
    push_cast
    simp only [weight_counts] at balance
    linear_combination balance
  have count := (WholeSquareTieEllipticPair.residue_independent root h).1
  cases a <;> cases b <;> cases c <;> simp_all [original]

private theorem product_weights {k : ℂ} (root : k^2-k+1 = 0) (a b : PoleKind) :
    weight k a * (weight k b - 1) ≠ 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := WholeSquareTieEllipticPair.reflected_double_pole root
  cases a <;> cases b <;> simp only [weight, zero_mul, one_mul, sub_self, mul_zero,
    zero_sub, mul_neg, mul_one, h₃] <;> first | exact h₁ | exact h₂ | norm_num

/-- At a preimage of the nonreal pole, a coincident pole belongs to one
of two residue classes. The original class also determines the entire
global function. -/
private theorem pole_profile (M : LineExpansions A K B P ζ)
    (Q : AddSubgroup A) (base : B ∈ Q) (free : ∀ k : ℤ, k • P ∈ Q → k = 0)
    {m : ℤ} {S X : A} (ms : m ≠ 0) (rs : S ∈ Q) (atP : m • X + S = P)
    {n : ℤ} {R : A} (rr : R ∈ Q) :
    ∃ t : PoleKind,
      (M.expand X (M.reading n R)).coeff (-1) = (-ζ / (9*(m:ℂ))) * weight (-ζ) t ∧
      (t = .original → M.reading n R = M.reading m S) ∧
      (n = m ∧ R = S → t = .original) := by
  let f := M.expand X (M.reading n R)
  by_cases hn : n = 0
  · subst n
    obtain ⟨c,hc⟩ := M.constant R
    exact ⟨.regular, by rw [hc, expand_scalar]; simp [C_apply, weight],
      by simp, fun h => (ms h.1.symm).elim⟩
  by_cases hp : f.orderTop = ((-1 : ℤ) : WithTop ℤ)
  · obtain ⟨eq,eqR⟩ | ⟨eq,eqR⟩ := coincident_poles Q base rs rr free hn atP ((M.pole hn).mp hp)
    · subst n R
      exact ⟨.original, by rw [M.marked ms atP, weight, mul_one], fun _ => rfl, fun _ => rfl⟩
    · subst n R
      have pos : (-m) • X + (-B-S) = -B-P := by
        rw [← atP, neg_zsmul]
        abel
      refine ⟨.reflected, ?_, by simp, fun h => ?_⟩
      · rw [M.reflected (neg_ne_zero.mpr ms) pos, weight, Int.cast_neg]
        have nz : (m:ℂ) ≠ 0 := by exact_mod_cast ms
        field_simp [nz]
      · exact (ms (by omega)).elim
  · refine ⟨.regular, ?_, by simp, fun h => ?_⟩
    · have hlt : ((-1 : ℤ) : WithTop ℤ) < f.orderTop := lt_of_le_of_ne (line_order_bound M n R X) (Ne.symm hp)
      simp only [weight, mul_zero]
      exact coeff_eq_zero_of_lt_orderTop (by simpa using hlt)
    · obtain ⟨rfl,rfl⟩ := h
      exact (hp ((M.pole ms).mpr (Or.inr (Or.inl atP)))).elim

private theorem choose_pole (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    {n : ℤ} (hn : n ≠ 0) (R P : A) : ∃ X : A, n • X + R = P := by
  obtain ⟨X,hX⟩ := surj n hn (P-R)
  change n • X = P-R at hX
  exact ⟨X, by rw [hX,sub_add_cancel]⟩

private theorem chamber_constant (M : LineExpansions A K B P ζ) {R : A} {c : ℂ}
    (h : M.reading 0 R = algebraMap ℂ K c)
    (chamber : 1 < ((M.expand 0 (M.reading 0 R)).coeff 0).re) : 1 < c.re := by
  rw [h, expand_scalar, C_apply, coeff_single_same] at chamber
  exact chamber

private theorem residue_profile (M : LineExpansions A K B P ζ)
    (Q : AddSubgroup A) (base : B ∈ Q) (hz : ζ ≠ 0)
    (free : ∀ k : ℤ, k • P ∈ Q → k = 0)
    (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q)
    {i : Fin 3} (move : n i ≠ 0) :
    ∃ (X : A) (ρ : ℂ) (t : Fin 3 → PoleKind), ρ ≠ 0 ∧ t i = .original ∧
      (∀ j, (M.expand X (M.reading (n j) (R j))).coeff (-1) = ρ * weight (-ζ) (t j)) ∧
      (∀ j, t j = .original → M.reading (n j) (R j) = M.reading (n i) (R i)) := by
  obtain ⟨X, atP⟩ := choose_pole surj move (R i) P
  choose t res ident self using fun j : Fin 3 =>
    pole_profile M Q base free move (rational i) atP (n := n j) (rational j)
  have nz : (n i:ℂ) ≠ 0 := by exact_mod_cast move
  exact ⟨X, -ζ / (9*(n i:ℂ)), t, div_ne_zero (neg_ne_zero.mpr hz) (mul_ne_zero (by norm_num) nz),
    self i ⟨rfl,rfl⟩, res, ident⟩

/-- No rational elliptic line through the strict chamber lies on either
sum surface. The two constant terms are treated by the same proof. -/
theorem no_sum_line (M : LineExpansions A K B P ζ) (Q : AddSubgroup A) (base : B ∈ Q)
    (root : ζ^2+ζ+1 = 0) (free : ∀ k : ℤ, k • P ∈ Q → k = 0)
    (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q)
    (move : ∃ i, n i ≠ 0) (chamber : ∀ i, 1 < ((M.expand 0 (M.reading (n i) (R i))).coeff 0).re)
    {e : K} (ec : e = 0 ∨ e = 1) :
    M.reading (n 0) (R 0) + M.reading (n 1) (R 1) - M.reading (n 2) (R 2) ≠ e := by
  intro eq
  obtain ⟨i, hi⟩ := move
  have hz : ζ ≠ 0 := by intro h; simp [h] at root
  obtain ⟨X,ρ,t,ρnz,sel,res,ident⟩ := residue_profile M Q base hz free surj n R rational hi
  have h := congrArg (fun u : K => (M.expand X u).coeff (-1)) eq
  have zero : (M.expand X e).coeff (-1) = 0 := by rcases ec with rfl|rfl <;> simp [coeff_one]
  simp only [map_add, map_sub, coeff_add, coeff_sub, res, zero] at h
  have balance : weight (-ζ) (t 0) + weight (-ζ) (t 1) - weight (-ζ) (t 2) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ρnz
    simpa only [mul_sub, mul_add] using h
  have root' : (-ζ)^2 - (-ζ) + 1 = 0 := by linear_combination root
  have present : t 0 = .original ∨ t 1 = .original ∨ t 2 = .original := by
    fin_cases i <;> simp_all
  obtain ⟨ha,hc⟩ | ⟨hb,hc⟩ := match_original root' _ _ _ present balance
  · rw [(ident 0 ha).trans (ident 2 hc).symm, add_comm, add_sub_cancel_right] at eq
    have h := chamber 1
    rw [eq] at h
    rcases ec with rfl|rfl <;> norm_num [coeff_one] at h
  · rw [(ident 1 hb).trans (ident 2 hc).symm, add_sub_cancel_right] at eq
    have h := chamber 0
    rw [eq] at h
    rcases ec with rfl|rfl <;> norm_num [coeff_one] at h

private theorem product_moving_middle (M : LineExpansions A K B P ζ)
    (Q : AddSubgroup A) (base : B ∈ Q) (root : ζ^2+ζ+1 = 0)
    (free : ∀ k : ℤ, k • P ∈ Q → k = 0)
    (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q) (middle : n 1 ≠ 0)
    (eq : M.reading (n 0) (R 0) * (M.reading (n 2) (R 2) - M.reading (n 1) (R 1)) =
      M.reading (n 1) (R 1) * (M.reading (n 1) (R 1)-1)) : False := by
  have hz : ζ ≠ 0 := by intro h; simp [h] at root
  obtain ⟨X,ρ,t,ρnz,sel,res,_⟩ := residue_profile M Q base hz free surj n R rational middle
  let f (i : Fin 3) := M.expand X (M.reading (n i) (R i))
  have lo (i : Fin 3) : ((-1 : ℤ) : WithTop ℤ) ≤ (f i).orderTop := line_order_bound M _ _ _
  have sublo {x y : Series} (hx : ((-1 : ℤ) : WithTop ℤ) ≤ x.orderTop) (hy : ((-1 : ℤ) : WithTop ℤ) ≤ y.orderTop) :
      ((-1 : ℤ) : WithTop ℤ) ≤ (x-y).orderTop := (le_min hx hy).trans min_orderTop_le_orderTop_sub
  have unitlo : ((-1 : ℤ) : WithTop ℤ) ≤ (1 : Series).orderTop := by rw [orderTop_one]; decide
  have eid : f 0 * (f 2 - f 1) = f 1 * (f 1 - 1) := by
    simpa only [f, map_mul, map_sub, map_one] using congrArg (M.expand X) eq
  have h := congrArg (fun u : Series => u.coeff ((-1 : ℤ) + (-1))) eid
  change ((f 0 * (f 2 - f 1)).coeff ((-1 : ℤ)+(-1))) = (f 1*(f 1-1)).coeff ((-1 : ℤ)+(-1)) at h
  rw [coeff_mul_at_bound (lo 0) (sublo (lo 2) (lo 1)),
    coeff_mul_at_bound (lo 1) (sublo (lo 1) unitlo)] at h
  simp only [coeff_sub, f, res, sel] at h
  rw [show weight (-ζ) .original = 1 from rfl, mul_one] at h
  have unit : (1 : Series).coeff (-1) = 0 := by norm_num [coeff_one]
  rw [unit, sub_zero] at h
  have he : ρ^2 * (weight (-ζ) (t 0) * (weight (-ζ) (t 2)-1) - 1) = 0 := by
    linear_combination h
  have root' : (-ζ)^2 - (-ζ) + 1 = 0 := by linear_combination root
  exact product_weights root' (t 0) (t 2) (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ρnz)))

/-- A pole in the third reading above a constant middle term would
force an order-one zero in the first reading. -/
private theorem product_constant_middle (M : LineExpansions A K B P ζ)
    (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (middle : n 1 = 0)
    (move : ∃ i, n i ≠ 0) (chamber : ∀ i, 1 < ((M.expand 0 (M.reading (n i) (R i))).coeff 0).re)
    (eq : M.reading (n 0) (R 0) * (M.reading (n 2) (R 2) - M.reading (n 1) (R 1)) =
      M.reading (n 1) (R 1) * (M.reading (n 1) (R 1)-1)) : False := by
  obtain ⟨c,hc⟩ := M.constant (R 1)
  have hc' : M.reading (n 1) (R 1) = algebraMap ℂ K c := middle ▸ hc
  have cre : 1 < c.re := chamber_constant M hc (by simpa only [middle] using chamber 1)
  have cnz : c * (c-1) ≠ 0 := by
    apply mul_ne_zero
    · intro h; norm_num [h] at cre
    · intro h; have h' := sub_eq_zero.mp h; simp [h'] at cre
  have rhs (X : A) : M.expand X (M.reading (n 1) (R 1) * (M.reading (n 1) (R 1)-1)) =
      C (c*(c-1)) := by rw [hc', ← map_one (algebraMap ℂ K), ← map_sub, ← map_mul, expand_scalar]
  have eid (X : A) : M.expand X (M.reading (n 0) (R 0)) *
      (M.expand X (M.reading (n 2) (R 2)) - C c) = C (c*(c-1)) := by
    have h := congrArg (M.expand X) eq
    rw [rhs, map_mul, map_sub, hc', expand_scalar] at h
    exact h
  by_cases third : n 2 = 0
  · have first : n 0 ≠ 0 := by
      obtain ⟨i,hi⟩ := move
      fin_cases i <;> simp_all
    obtain ⟨d,hd⟩ := M.constant (R 2)
    obtain ⟨X,hX⟩ := choose_pole surj first (R 0) P
    have ord := (M.pole first).mpr (Or.inr (Or.inl hX))
    have h := eid X
    rw [third, hd, expand_scalar, ← map_sub] at h
    have dnz : d-c ≠ 0 := by
      intro z
      rw [z, map_zero, mul_zero] at h
      exact C_ne_zero cnz h.symm
    have orders := congrArg orderTop h
    rw [orderTop_mul, ord, order_constant dnz, order_constant cnz, add_zero] at orders
    exact (by decide : (((-1 : ℤ) : WithTop ℤ)) ≠ 0) orders
  · obtain ⟨X,hX⟩ := choose_pole surj third (R 2) P
    have ord := (M.pole third).mpr (Or.inr (Or.inl hX))
    have lt : (M.expand X (M.reading (n 2) (R 2))).orderTop < (C c : Series).orderTop := by
      rw [ord]
      exact (by decide : ((-1 : ℤ) : WithTop ℤ) < 0).trans_le (order_constant_nonneg c)
    have orders := congrArg orderTop (eid X)
    rw [orderTop_mul, orderTop_sub lt, ord, order_constant cnz] at orders
    have impossible {s : WithTop ℤ} (hs : s = ((-1 : ℤ) : WithTop ℤ) ∨ s = 0 ∨ s = ((3 : ℤ) : WithTop ℤ))
        (h : s + ((-1 : ℤ) : WithTop ℤ) = 0) : False := by
      rcases hs with rfl|rfl|rfl
      · exact (by decide : ((-1 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) ≠ 0) h
      · exact (by decide : 0 + ((-1 : ℤ) : WithTop ℤ) ≠ 0) h
      · exact (by decide : ((3 : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) ≠ 0) h
    apply impossible _ orders
    by_cases first : n 0 = 0
    · obtain ⟨a,ha⟩ := M.constant (R 0)
      have are : 1 < a.re := chamber_constant M ha (by simpa only [first] using chamber 0)
      have anz : a ≠ 0 := by intro h; norm_num [h] at are
      exact Or.inr (Or.inl (by rw [first,ha,expand_scalar,order_constant anz]))
    · exact M.orders first

/-- No rational elliptic line through the strict chamber lies on the
product surface, including when its middle coordinate is constant. -/
theorem no_product_line (M : LineExpansions A K B P ζ) (Q : AddSubgroup A) (base : B ∈ Q)
    (root : ζ^2+ζ+1 = 0) (free : ∀ k : ℤ, k • P ∈ Q → k = 0)
    (surj : ∀ n : ℤ, n ≠ 0 → Function.Surjective (fun X : A => n • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q)
    (move : ∃ i, n i ≠ 0) (chamber : ∀ i, 1 < ((M.expand 0 (M.reading (n i) (R i))).coeff 0).re) :
    M.reading (n 0) (R 0) * (M.reading (n 2) (R 2) - M.reading (n 1) (R 1)) ≠
      M.reading (n 1) (R 1) * (M.reading (n 1) (R 1)-1) := by
  intro eq
  by_cases middle : n 1 = 0
  · exact product_constant_middle M surj n R middle move chamber eq
  · exact product_moving_middle M Q base root free surj n R rational middle eq

end Lines

section Weierstrass

variable {K : Type*} [Field K] [Algebra ℂ K] {B P : A} {ζ : ℂ}

/-- Raw local expansions on `Y² = X³ + 9` at the three points of `Y = 6`.
The linear coefficient `12*n` of `X` is the pullback of `dX = 2Y ω`.
At infinity the projective coordinates use `u = X/Y` and `v = Z/Y`. -/
structure WeierstrassLineExpansions (A K : Type*) [AddCommGroup A] [Field K] [Algebra ℂ K]
    (B P : A) (ζ : ℂ) where
  y : ℤ → A → K
  expand : A → K →ₐ[ℂ] LaurentSeries ℂ
  constant : ∀ R, ∃ c : ℂ, y 0 R = algebraMap ℂ K c
  atPole : ∀ {n R X}, n ≠ 0 → ∀ i : Fin 3, n • X + R = ![B,P,-B-P] i →
    ∃ x v : PowerSeries ℂ, expand X (y n R) = HahnSeries.ofPowerSeries ℤ ℂ v ∧
      PowerSeries.constantCoeff x = 3*ζ^(i:ℕ) ∧ PowerSeries.coeff 1 x = 12*(n:ℂ) ∧
      PowerSeries.constantCoeff v = 6 ∧ v^2 = x^3+9
  atInfinity : ∀ {n R X}, n ≠ 0 → n • X + R = 0 →
    ∃ u v : LaurentSeries ℂ, u.orderTop = ((1 : ℤ) : WithTop ℤ) ∧ 0 < v.orderTop ∧
      v * (1-C 9*v^2) = u^3 ∧ expand X (y n R) = 1/v
  away : ∀ {n R X}, n ≠ 0 → n • X + R ≠ 0 → (∀ i : Fin 3, n • X + R ≠ ![B,P,-B-P] i) →
    0 ≤ (expand X (y n R)).orderTop ∧ (expand X (y n R)).coeff 0 ≠ 6

private theorem order_at_coeff {x : Series} {j : ℤ} (hj : x.coeff j ≠ 0)
    (below : ∀ i : ℤ, i < j → x.coeff i = 0) : x.orderTop = (j : WithTop ℤ) := by
  apply le_antisymm (orderTop_le_of_coeff_ne_zero hj)
  apply le_orderTop_iff_forall.mpr
  intro i hi
  exact below i (WithTop.coe_lt_coe.mp hi)

private theorem of_power_series_regular (v : PowerSeries ℂ) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ ℂ v).orderTop := by
  apply le_orderTop_iff_forall.mpr
  intro j hj
  rw [HahnSeries.ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨k,hk⟩
  change (k:ℤ) = j at hk
  have neg : j < 0 := WithTop.coe_lt_coe.mp hj
  omega

private theorem order_constant_div {d : Series} {c : ℂ} {j : ℤ} (nz : c ≠ 0)
    (h : d.orderTop = (j : WithTop ℤ)) : (C c / d).orderTop = ((-j : ℤ) : WithTop ℤ) := by
  have nd : d ≠ 0 := by intro z; simp [z] at h
  have prod : d * (C c / d) = (C c : Series) := by field_simp [nd]
  have e := congrArg orderTop prod
  rw [orderTop_mul, h, order_constant nz] at e
  apply WithTop.add_left_cancel (x := (j : WithTop ℤ)) WithTop.coe_ne_top
  rw [e, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

private theorem reciprocal_order {d : Series} {j : ℤ} (h : d.orderTop = (j : WithTop ℤ)) :
    (C 3 / d).orderTop = ((-j : ℤ) : WithTop ℤ) := order_constant_div (by norm_num) h

/-- At the point at infinity, the projective equation gives order three
for `v = Z/Y`, hence order minus three for the affine ordinate `1/v`. -/
theorem infinity_ordinate_order {u v : LaurentSeries ℂ}
    (uOrder : u.orderTop = ((1 : ℤ) : WithTop ℤ)) (vPos : 0 < v.orderTop)
    (curve : v * (1-C 9*v^2) = u^3) : (1/v).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
  have squarePos : (0 : WithTop ℤ) < (v^2).orderTop := by
    rw [pow_two, orderTop_mul]
    simpa only [zero_add] using WithTop.add_lt_add vPos vPos
  have lt : (1 : Series).orderTop < (C 9 * v^2).orderTop := by
    rwa [orderTop_one, orderTop_mul, order_constant (by norm_num : (9:ℂ) ≠ 0), zero_add]
  have cubeOrder : (u^3).orderTop = ((3 : ℤ) : WithTop ℤ) := by
    rw [show (3 : ℕ) = 2+1 by decide, pow_succ, pow_two, orderTop_mul, orderTop_mul, uOrder]
    decide
  have vOrder := congrArg orderTop curve
  rw [orderTop_mul, orderTop_sub lt, orderTop_one, add_zero, cubeOrder] at vOrder
  simpa only [C_one] using order_constant_div (c := (1 : ℂ)) one_ne_zero vOrder

private theorem regular_denom {v : Series} (reg : 0 ≤ v.orderTop) (hit : v.coeff 0 ≠ 6) :
    (C 6-v).orderTop = 0 := by
  change (C 6-v).orderTop = ((0 : ℤ) : WithTop ℤ)
  apply order_at_coeff
  · rw [coeff_sub, C_apply, coeff_single_same]
    exact sub_ne_zero.mpr (Ne.symm hit)
  · intro j hj
    rw [coeff_sub, coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj).trans_le reg),
      C_apply, coeff_single_of_ne hj.ne, sub_zero]

private theorem pole_denom {x v : PowerSeries ℂ} {u : ℂ} {n : ℤ} (hn : n ≠ 0)
    (u3 : u^3 = 1) (x0 : PowerSeries.constantCoeff x = 3*u)
    (x1 : PowerSeries.coeff 1 x = 12*(n:ℂ)) (v0 : PowerSeries.constantCoeff v = 6)
    (curve : v^2 = x^3+9) :
    let d : Series := C 6-HahnSeries.ofPowerSeries ℤ ℂ v
    d.orderTop = ((1 : ℤ) : WithTop ℤ) ∧ (C 3 / d).coeff (-1) = -u/(9*(n:ℂ)) := by
  dsimp
  let d : Series := C 6-HahnSeries.ofPowerSeries ℤ ℂ v
  have nd : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have nu : u ≠ 0 := by intro e; norm_num [e] at u3
  have dv := congrArg (PowerSeries.coeff 1) curve
  simp only [map_add, PowerSeries.coeff_one_pow, x0, x1, v0] at dv
  have c9 : PowerSeries.coeff 1 (9 : PowerSeries ℂ) = 0 := by
    have e : PowerSeries.C (9 : ℂ) = (9 : PowerSeries ℂ) := map_ofNat _ _
    rw [← e, PowerSeries.coeff_C]
    norm_num
  rw [c9, add_zero] at dv
  have v1 : PowerSeries.coeff 1 v = 3*(3*u)^2*(n:ℂ) := by
    norm_num at dv
    linear_combination dv / 12
  have coeff_one_d : d.coeff 1 = -(3*(3*u)^2*(n:ℂ)) := by
    change d.coeff ((1:ℕ):ℤ) = _
    rw [show d = C 6 - HahnSeries.ofPowerSeries ℤ ℂ v from rfl, coeff_sub,
      ofPowerSeries_apply_coeff, v1, C_apply, coeff_single_of_ne (by decide), zero_sub]
  have slope : -(3*(3*u)^2*(n:ℂ)) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _
      (mul_ne_zero (by norm_num) nu))) nd)
  have dord : d.orderTop = ((1 : ℤ) : WithTop ℤ) := by
    apply order_at_coeff (coeff_one_d.symm ▸ slope)
    intro j hj
    by_cases zero : j = 0
    · subst j
      change (C 6 - HahnSeries.ofPowerSeries ℤ ℂ v).coeff ((0:ℕ):ℤ) = 0
      rw [coeff_sub, ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
        v0, C_apply]
      simp
    · have hneg : j < 0 := by omega
      change (C 6 - HahnSeries.ofPowerSeries ℤ ℂ v).coeff j = 0
      rw [coeff_sub, C_apply, coeff_single_of_ne zero,
        coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hneg).trans_le (of_power_series_regular v)),
        sub_zero]
  refine ⟨dord, ?_⟩
  have d_ne : d ≠ 0 := by intro h; simp [h] at dord
  have prod : d*(C 3/d) = (C 3 : Series) := by field_simp [d_ne]
  have e := congrArg (fun w : Series => w.coeff ((1:ℤ)+(-1))) prod
  change (d*(C 3/d)).coeff ((1:ℤ)+(-1)) = (C (3:ℂ) : Series).coeff ((1:ℤ)+(-1)) at e
  rw [coeff_mul_at_bound dord.ge (reciprocal_order dord).ge, coeff_one_d] at e
  have e' : -(3*(3*u)^2*(n:ℂ)) * (C 3/d).coeff (-1) = 3 := by
    simpa [C_apply] using e
  apply mul_left_cancel₀ slope
  rw [e']
  field_simp [nd]
  linear_combination -9 * u3

/-- The pole orders and residues follow from the raw Weierstrass jets. -/
noncomputable def WeierstrassLineExpansions.toLineExpansions
    (M : WeierstrassLineExpansions A K B P ζ) (root : ζ^2+ζ+1 = 0) :
    LineExpansions A K B P ζ := by
  let read (n : ℤ) (R : A) : K := 3/(6-M.y n R)
  have read_at (n : ℤ) (R X : A) :
      M.expand X (read n R) = C 3/(C 6-M.expand X (M.y n R)) := by
    simp only [read, map_div₀, map_sub, map_ofNat]
  have z3 : ζ^3 = 1 := by linear_combination (ζ-1)*root
  have atPole {n R X} (hn : n ≠ 0) (i : Fin 3) (hit : n • X + R = ![B,P,-B-P] i) :
      (M.expand X (read n R)).orderTop = ((-1 : ℤ) : WithTop ℤ) ∧
      (M.expand X (read n R)).coeff (-1) = -ζ^(i:ℕ)/(9*(n:ℂ)) := by
    obtain ⟨x,v,vfun,x0,x1,v0,curve⟩ := M.atPole hn i hit
    have u3 : (ζ^(i:ℕ))^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, z3, one_pow]
    obtain ⟨ord,res⟩ := pole_denom hn u3 x0 x1 v0 curve
    rw [read_at, vfun]
    exact ⟨reciprocal_order ord,res⟩
  have other {n R X} (hn : n ≠ 0) (apart : ∀ i : Fin 3, n • X + R ≠ ![B,P,-B-P] i) :
      (M.expand X (read n R)).orderTop = 0 ∨
      (M.expand X (read n R)).orderTop = ((3 : ℤ) : WithTop ℤ) := by
    rw [read_at]
    by_cases atO : n • X + R = 0
    · right
      obtain ⟨u,v,uOrder,vPos,curve,hy⟩ := M.atInfinity hn atO
      have yi : (M.expand X (M.y n R)).orderTop = ((-3 : ℤ) : WithTop ℤ) :=
        hy ▸ infinity_ordinate_order uOrder vPos curve
      have lt : (M.expand X (M.y n R)).orderTop < (C 6 : Series).orderTop := by
        rw [yi, order_constant (by norm_num : (6:ℂ) ≠ 0)]
        decide
      have ord : (C 6-M.expand X (M.y n R)).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
        rw [← neg_sub, orderTop_neg, orderTop_sub lt, yi]
      exact reciprocal_order ord
    · left
      obtain ⟨reg,miss⟩ := M.away hn atO apart
      exact reciprocal_order (regular_denom reg miss)
  refine ⟨read, M.expand, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    obtain ⟨c,hc⟩ := M.constant R
    refine ⟨3/(6-c), ?_⟩
    change (3:K)/(6-M.y 0 R) = _
    rw [hc, map_div₀, map_sub, map_ofNat, map_ofNat]
  · intro n R X hn
    by_cases hit : ∃ i : Fin 3, n • X + R = ![B,P,-B-P] i
    · obtain ⟨i,hi⟩ := hit
      exact Or.inl (atPole hn i hi).1
    · exact Or.inr (other hn (fun i hi => hit ⟨i,hi⟩))
  · intro n R X hn
    constructor
    · intro h
      by_contra miss
      have apart (i : Fin 3) : n • X + R ≠ ![B,P,-B-P] i := by
        fin_cases i <;> simp_all
      rcases other hn apart with e | e <;> rw [e] at h <;> contradiction
    · rintro (hb|hp|hq)
      · exact (atPole hn 0 hb).1
      · exact (atPole hn 1 hp).1
      · exact (atPole hn 2 hq).1
  · intro n R X hn hit
    simpa using (atPole hn 1 hit).2
  · intro n R X hn hit
    exact (atPole hn 2 hit).2

/-- At an affine centre with `3 < Y < 6`, the constant term of the
reading is real and strictly greater than one. -/
theorem weierstrass_chamber (M : WeierstrassLineExpansions A K B P ζ) (root : ζ^2+ζ+1 = 0)
    (n : ℤ) (R X : A) {v : ℝ} (low : 3 < v) (high : v < 6)
    (reg : 0 ≤ (M.expand X (M.y n R)).orderTop)
    (val : (M.expand X (M.y n R)).coeff 0 = (v:ℂ)) :
    1 < ((M.expand X ((M.toLineExpansions root).reading n R)).coeff 0).re := by
  let y := M.expand X (M.y n R)
  let d : Series := C 6-y
  change 1 < ((M.expand X (3/(6-M.y n R))).coeff 0).re
  rw [map_div₀, map_sub, map_ofNat, map_ofNat]
  change 1 < ((C 3/d).coeff 0).re
  have miss : y.coeff 0 ≠ 6 := by
    rw [val]
    exact_mod_cast high.ne
  have ord : d.orderTop = ((0 : ℤ) : WithTop ℤ) := regular_denom reg miss
  have dnz : d ≠ 0 := by intro e; simp [e] at ord
  have prod : d*(C 3/d) = (C 3 : Series) := by field_simp [dnz]
  have e := congrArg (fun w : Series => w.coeff ((0:ℤ)+0)) prod
  change (d*(C 3/d)).coeff ((0:ℤ)+0) = (C (3:ℂ) : Series).coeff ((0:ℤ)+0) at e
  have rord : (C 3/d).orderTop = ((0 : ℤ) : WithTop ℤ) := reciprocal_order ord
  rw [coeff_mul_at_bound ord.ge rord.ge, C_apply, add_zero, coeff_single_same] at e
  change ((C 6-y).coeff 0) * (C 3/d).coeff 0 = 3 at e
  rw [coeff_sub,C_apply,coeff_single_same,val] at e
  have dn : (6:ℂ)-(v:ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr high.ne' : (6:ℝ)-v ≠ 0)
  have reading : (C 3/d).coeff 0 = (3:ℂ)/(6-(v:ℂ)) := (eq_div_iff dn).mpr (by simpa only [mul_comm] using e)
  rw [reading, show (3:ℂ)/(6-(v:ℂ)) = ((3/(6-v):ℝ):ℂ) by push_cast; norm_num]
  rw [Complex.ofReal_re, lt_div_iff₀ (sub_pos.mpr high), one_mul]
  linarith

/-- The third pole is the reflected point because the three CM translates sum to zero. -/
theorem cm_third_pole (w : AddMonoid.End A) (root : w^2+w+1=0) (B : A) :
    (w^2) B = -B-w B := by
  have h := congrArg (fun u : AddMonoid.End A => u B) root
  change ((w^2) B + w B) + B = 0 at h
  calc
    _ = (((w^2) B + w B) + B) - B - w B := by abel
    _ = _ := by rw [h]; abel

/-- The Weierstrass pullbacks on a rational elliptic line with a chamber
base point satisfy none of the three surface equations. -/
theorem weierstrass_no_three_surfaces (Q : AddSubgroup A) (conj : A →+ A)
    (fixed : ∀ x ∈ Q, conj x = x) (w : AddMonoid.End A) (cm : w^2+w+1=0)
    (base : B ∈ Q) (infiniteB : ∀ m : ℤ, m ≠ 0 → m • B ≠ 0)
    (conjugate : conj (w B) = (w^2) B)
    (M : WeierstrassLineExpansions A K B (w B) ζ) (root : ζ^2+ζ+1 = 0)
    (surj : ∀ m : ℤ, m ≠ 0 → Function.Surjective (fun X : A => m • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q) (move : ∃ i, n i ≠ 0)
    (yBase : ∀ i, 0 ≤ (M.expand 0 (M.y (n i) (R i))).orderTop ∧
      ∃ v : ℝ, 3 < v ∧ v < 6 ∧ (M.expand 0 (M.y (n i) (R i))).coeff 0 = (v:ℂ)) :
    let f (i : Fin 3) := (M.toLineExpansions root).reading (n i) (R i)
    (f 0 + f 1 - f 2 ≠ 0) ∧ (f 0 + f 1 - f 2 ≠ 1) ∧
      f 0 * (f 2 - f 1) ≠ f 1 * (f 1 - 1) := by
  have free : ∀ m : ℤ, m • w B ∈ Q → m = 0 :=
    fun _ => cm_nonreal_multiples Q conj fixed w cm infiniteB conjugate
  have chamber (i : Fin 3) :
      1 < ((M.expand 0 ((M.toLineExpansions root).reading (n i) (R i))).coeff 0).re := by
    obtain ⟨reg,v,lo,hi,val⟩ := yBase i
    exact weierstrass_chamber M root (n i) (R i) 0 lo hi reg val
  exact ⟨no_sum_line (M.toLineExpansions root) Q base root free surj n R rational move chamber (Or.inl rfl),
    no_sum_line (M.toLineExpansions root) Q base root free surj n R rational move chamber (Or.inr rfl),
    no_product_line (M.toLineExpansions root) Q base root free surj n R rational move chamber⟩

end Weierstrass

#print axioms infinity_ordinate_order
#print axioms WeierstrassLineExpansions.toLineExpansions
#print axioms weierstrass_chamber
#print axioms cm_third_pole
#print axioms weierstrass_no_three_surfaces

#print axioms strict_shift_affine_reading
#print axioms strict_shift_ordinate_injective
#print axioms no_sum_line
#print axioms no_product_line

#print axioms cm_difference_square
#print axioms conjugate_difference_nontorsion
#print axioms cm_nonreal_multiples
#print axioms cm_nonreal_multiples_mod_torsion
#print axioms base_nontorsion
#print axioms base_nontorsion_after_inclusion

end OMA.SemiMagicCubes.WholeSquareTieCosetGeometry
