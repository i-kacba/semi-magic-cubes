import Mathlib

/-!
# Exact rational interval arithmetic and root isolation

Tools for the exact form of Proposition 4 of `twisted_cubic_reduction.md`:

* `RI`, `CI`: closed rational intervals and rectangles, with sound `add`, `neg`, `sub`, `mul`
  (`RI.mem_mul`, `CI.mem_mul`). Checks built from them are evaluated by the kernel.
* `Kel`: elements of `ℚ(x, r₃)` as lists of monomials `q xᵃ r₃ᵇ`, with `Kel.val` and the sound
  enclosure `Kel.ival`.
* `root_near`: if `‖p(c)‖ ≤ ‖lc p‖ Rⁿ` then a root of `p` lies within `R` of `c` (no analysis:
  `p = lc ∏ (X - r)`).
* `roots_isolated`: nine such disks that are pairwise more than `2R` apart give all roots of a
  degree-nine polynomial, one in each disk, and `p = lc ∏ (X - zᵢ)`.
-/

namespace OMA.SemiMagicCubes.TwistedCubicIntervals

open Polynomial

/-! ### Real intervals -/

structure RI where
  lo : ℚ
  hi : ℚ

namespace RI

def mem (I : RI) (r : ℝ) : Prop := (I.lo : ℝ) ≤ r ∧ r ≤ (I.hi : ℝ)

def const (q : ℚ) : RI := ⟨q, q⟩
def add (I J : RI) : RI := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : RI) : RI := ⟨-I.hi, -I.lo⟩
def sub (I J : RI) : RI := I.add J.neg
def mul (I J : RI) : RI :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩
def pow (I : RI) : ℕ → RI
  | 0 => const 1
  | n + 1 => (I.pow n).mul I

/-- The interval lies strictly on one side of zero. -/
def nz (I : RI) : Bool := decide (0 < I.lo) || decide (I.hi < 0)

theorem mem_const (q : ℚ) : (const q).mem q := ⟨le_rfl, le_rfl⟩

theorem mem_add {I J : RI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  refine ⟨?_, ?_⟩ <;> simp only [add, Rat.cast_add] <;> linarith

theorem mem_neg {I : RI} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;> simp only [neg, Rat.cast_neg] <;> linarith

theorem mem_sub {I J : RI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

theorem lin_bound {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (z : ℝ) :
    min (a * z) (b * z) ≤ x * z ∧ x * z ≤ max (a * z) (b * z) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hz),
      (mul_le_mul_of_nonneg_right h2 hz).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hz),
      (mul_le_mul_of_nonpos_right h1 hz).trans (le_max_left _ _)⟩

theorem mem_mul {I J : RI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  obtain ⟨e1, e2⟩ := lin_bound h1 h2 y
  obtain ⟨f1, f2⟩ := lin_bound h3 h4 (I.lo : ℝ)
  obtain ⟨g1, g2⟩ := lin_bound h3 h4 (I.hi : ℝ)
  have fa : min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) ≤ (I.lo : ℝ) * y := by
    rw [mul_comm (I.lo : ℝ) (J.lo : ℝ), mul_comm (I.lo : ℝ) (J.hi : ℝ), mul_comm (I.lo : ℝ) y]
    exact f1
  have fb : (I.lo : ℝ) * y ≤ max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) := by
    rw [mul_comm (I.lo : ℝ) (J.lo : ℝ), mul_comm (I.lo : ℝ) (J.hi : ℝ), mul_comm (I.lo : ℝ) y]
    exact f2
  have ga : min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) ≤ (I.hi : ℝ) * y := by
    rw [mul_comm (I.hi : ℝ) (J.lo : ℝ), mul_comm (I.hi : ℝ) (J.hi : ℝ), mul_comm (I.hi : ℝ) y]
    exact g1
  have gb : (I.hi : ℝ) * y ≤ max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) := by
    rw [mul_comm (I.hi : ℝ) (J.lo : ℝ), mul_comm (I.hi : ℝ) (J.hi : ℝ), mul_comm (I.hi : ℝ) y]
    exact g2
  simp only [mul, mem, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · refine le_trans ?_ e1
    exact le_min (le_trans (min_le_left _ _) fa) (le_trans (min_le_right _ _) ga)
  · refine le_trans e2 ?_
    exact max_le (le_trans fb (le_max_left _ _)) (le_trans gb (le_max_right _ _))

theorem mem_pow {I : RI} {x : ℝ} (hx : I.mem x) : ∀ n, (I.pow n).mem (x ^ n)
  | 0 => by simpa [pow] using mem_const 1
  | n + 1 => by rw [pow_succ]; exact mem_mul (mem_pow hx n) hx

theorem ne_zero_of_nz {I : RI} {x : ℝ} (hx : I.mem x) (h : I.nz = true) : x ≠ 0 := by
  simp only [nz, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := hx
  rcases h with h | h
  · have : (0 : ℝ) < I.lo := by exact_mod_cast h
    exact (lt_of_lt_of_le this h1).ne'
  · have : (I.hi : ℝ) < 0 := by exact_mod_cast h
    exact (lt_of_le_of_lt h2 this).ne

end RI

/-! ### Complex rectangles -/

structure CI where
  re : RI
  im : RI

namespace CI

def mem (Z : CI) (z : ℂ) : Prop := Z.re.mem z.re ∧ Z.im.mem z.im

def const (a b : ℚ) : CI := ⟨RI.const a, RI.const b⟩
def ofRI (I : RI) : CI := ⟨I, RI.const 0⟩
def add (Z W : CI) : CI := ⟨Z.re.add W.re, Z.im.add W.im⟩
def neg (Z : CI) : CI := ⟨Z.re.neg, Z.im.neg⟩
def sub (Z W : CI) : CI := ⟨Z.re.sub W.re, Z.im.sub W.im⟩
def mul (Z W : CI) : CI :=
  ⟨(Z.re.mul W.re).sub (Z.im.mul W.im), (Z.re.mul W.im).add (Z.im.mul W.re)⟩
def conj (Z : CI) : CI := ⟨Z.re, Z.im.neg⟩
/-- An enclosure of `‖z‖²`. -/
def nsq (Z : CI) : RI := (Z.re.mul Z.re).add (Z.im.mul Z.im)

theorem mem_const (a b : ℚ) : (const a b).mem ⟨a, b⟩ := ⟨RI.mem_const a, RI.mem_const b⟩

theorem mem_ofRI {I : RI} {x : ℝ} (h : I.mem x) : (ofRI I).mem (x : ℂ) := by
  refine ⟨?_, ?_⟩
  · simp only [ofRI, Complex.ofReal_re]; exact h
  · simp only [ofRI, Complex.ofReal_im]; exact_mod_cast RI.mem_const 0

theorem mem_add {Z W : CI} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) : (Z.add W).mem (z + w) := by
  refine ⟨?_, ?_⟩
  · simp only [add, Complex.add_re]; exact RI.mem_add hz.1 hw.1
  · simp only [add, Complex.add_im]; exact RI.mem_add hz.2 hw.2

theorem mem_neg {Z : CI} {z : ℂ} (hz : Z.mem z) : Z.neg.mem (-z) := by
  refine ⟨?_, ?_⟩
  · simp only [neg, Complex.neg_re]; exact RI.mem_neg hz.1
  · simp only [neg, Complex.neg_im]; exact RI.mem_neg hz.2

theorem mem_sub {Z W : CI} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) : (Z.sub W).mem (z - w) := by
  refine ⟨?_, ?_⟩
  · simp only [sub, Complex.sub_re]; exact RI.mem_sub hz.1 hw.1
  · simp only [sub, Complex.sub_im]; exact RI.mem_sub hz.2 hw.2

theorem mem_mul {Z W : CI} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) : (Z.mul W).mem (z * w) := by
  refine ⟨?_, ?_⟩
  · simp only [mul, Complex.mul_re]; exact RI.mem_sub (RI.mem_mul hz.1 hw.1) (RI.mem_mul hz.2 hw.2)
  · simp only [mul, Complex.mul_im]; exact RI.mem_add (RI.mem_mul hz.1 hw.2) (RI.mem_mul hz.2 hw.1)

theorem mem_conj {Z : CI} {z : ℂ} (hz : Z.mem z) : Z.conj.mem ((starRingEnd ℂ) z) := by
  refine ⟨?_, ?_⟩
  · simp only [conj, Complex.conj_re]; exact hz.1
  · simp only [conj, Complex.conj_im]; exact RI.mem_neg hz.2

theorem mem_nsq {Z : CI} {z : ℂ} (hz : Z.mem z) : Z.nsq.mem (‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  exact RI.mem_add (RI.mem_mul hz.1 hz.1) (RI.mem_mul hz.2 hz.2)

end CI

/-! ### Elements of `ℚ(x, r₃)` -/

/-- Monomials `q xᵃ r₃ᵇ`. -/
abbrev Kel := List (ℕ × ℕ × ℚ)

def Kel.val (xv rv : ℝ) (v : Kel) : ℝ :=
  (v.map fun m => (m.2.2 : ℝ) * xv ^ m.1 * rv ^ m.2.1).sum

def Kel.ival (XI RI3 : RI) (v : Kel) : RI :=
  v.foldr (fun m acc => (((RI.const m.2.2).mul (XI.pow m.1)).mul (RI3.pow m.2.1)).add acc)
    (RI.const 0)

theorem Kel.mem_ival {XI RI3 : RI} {xv rv : ℝ} (hx : XI.mem xv) (hr : RI3.mem rv) :
    ∀ v : Kel, (Kel.ival XI RI3 v).mem (Kel.val xv rv v)
  | [] => by simpa [Kel.ival, Kel.val] using RI.mem_const 0
  | m :: v => by
    simp only [Kel.ival, Kel.val, List.foldr_cons, List.map_cons, List.sum_cons]
    exact RI.mem_add (RI.mem_mul (RI.mem_mul (RI.mem_const _) (RI.mem_pow hx _))
      (RI.mem_pow hr _)) (Kel.mem_ival hx hr v)

/-! ### Roots near a point -/

theorem eval_eq_prod_roots {p : ℂ[X]} (hroots : p.roots.card = p.natDegree) (c : ℂ) :
    p.eval c = p.leadingCoeff * (p.roots.map fun r => c - r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 1
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by simp)

theorem norm_multiset_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun a => ‖f a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem pow_card_le_prod_real (s : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, a ≤ x) :
    a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have hb : a ≤ b := h b (Multiset.mem_cons_self b s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul hb hs (pow_nonneg ha _) (ha.trans hb)

/-- **A root near a point.** If `‖p(c)‖ ≤ ‖lc p‖ Rⁿ`, some root lies within `R` of `c`. -/
theorem root_near {p : ℂ[X]} (hp : p ≠ 0) (hn : 0 < p.natDegree) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : ‖p.eval c‖ ≤ ‖p.leadingCoeff‖ * R ^ p.natDegree) : ∃ r ∈ p.roots, ‖c - r‖ ≤ R := by
  have hroots : p.roots.card = p.natDegree :=
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hne : p.roots ≠ 0 := by
    intro e; rw [e, Multiset.card_zero] at hroots; omega
  obtain ⟨r0, hr0, hmin⟩ := Multiset.exists_min_image (fun r => ‖c - r‖) hne
  have hm : R < ‖c - r0‖ := hcon r0 hr0
  have hprod : ‖c - r0‖ ^ p.natDegree ≤ (p.roots.map fun r => ‖c - r‖).prod := by
    rw [← hroots, ← Multiset.card_map (fun r => ‖c - r‖) p.roots]
    exact pow_card_le_prod_real _ (norm_nonneg _) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hmin r hr)
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hlt : R ^ p.natDegree < ‖c - r0‖ ^ p.natDegree :=
    pow_lt_pow_left₀ hm hR (by omega)
  have heval : ‖p.eval c‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖c - r‖).prod := by
    rw [eval_eq_prod_roots hroots, norm_mul, norm_multiset_prod_map]
  have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hprod) hlc
  rw [← heval] at this
  linarith

/-- **Root isolation.** Nine disks of radius `R`, pairwise more than `2R` apart, each satisfying
the bound of `root_near`, contain all roots of a degree-nine polynomial, one in each. -/
theorem roots_isolated {p : ℂ[X]} (hdeg : p.natDegree = 9) (c : Fin 9 → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hnear : ∀ i, ‖p.eval (c i)‖ ≤ ‖p.leadingCoeff‖ * R ^ 9)
    (hdisj : ∀ i j, i ≠ j → 2 * R < ‖c i - c j‖) :
    ∃ z : Fin 9 → ℂ, (∀ i, ‖c i - z i‖ ≤ R) ∧ Function.Injective z ∧
      p = C p.leadingCoeff * ∏ i, (X - C (z i)) := by
  have hp : p ≠ 0 := by intro e; rw [e, natDegree_zero] at hdeg; omega
  have hroots : p.roots.card = p.natDegree :=
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  have hz : ∀ i, ∃ r ∈ p.roots, ‖c i - r‖ ≤ R := fun i =>
    root_near hp (by omega) hR (by rw [hdeg]; exact hnear i)
  choose z hzr hzc using hz
  have hinj : Function.Injective z := by
    intro i j e
    by_contra hij
    have := hdisj i j hij
    have h2 : ‖c i - c j‖ ≤ ‖c i - z i‖ + ‖c j - z j‖ := by
      calc ‖c i - c j‖ = ‖(c i - z i) - (c j - z j)‖ := by rw [e]; ring_nf
        _ ≤ ‖c i - z i‖ + ‖c j - z j‖ := norm_sub_le _ _
    linarith [hzc i, hzc j]
  refine ⟨z, hzc, hinj, ?_⟩
  -- the nine values are exactly the roots
  have hsub : Finset.univ.image z ⊆ p.roots.toFinset := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr (hzr i)
  have hcard : (Finset.univ.image z).card = 9 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have hle : p.roots.toFinset.card ≤ 9 := by
    rw [← hdeg, ← hroots]; exact Multiset.toFinset_card_le _
  have heq : Finset.univ.image z = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hnodup : p.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    have := Finset.card_le_card hsub
    omega
  have hval : p.roots = Finset.univ.val.map z := by
    have h1 : p.roots = p.roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr hnodup).symm.trans (Multiset.toFinset_val _).symm
    rw [h1, ← heq, Finset.image_val, Multiset.dedup_eq_self.mpr]
    exact (Finset.univ.nodup).map hinj
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hroots, hval, Multiset.map_map]
  rfl

end OMA.SemiMagicCubes.TwistedCubicIntervals

#print axioms OMA.SemiMagicCubes.TwistedCubicIntervals.RI.mem_mul
#print axioms OMA.SemiMagicCubes.TwistedCubicIntervals.CI.mem_mul
#print axioms OMA.SemiMagicCubes.TwistedCubicIntervals.Kel.mem_ival
#print axioms OMA.SemiMagicCubes.TwistedCubicIntervals.root_near
#print axioms OMA.SemiMagicCubes.TwistedCubicIntervals.roots_isolated
