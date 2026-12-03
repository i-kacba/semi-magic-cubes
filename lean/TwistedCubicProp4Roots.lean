import TwistedCubicProp4

/-!
# Proposition 4: roots and splittings of the actual polynomials

The real objects behind the checks of `TwistedCubicProp4.lean`: `x = √((1+√13)/2)`, `r₃ = √3`,
the rows `x₀, y₀, x₁, y₁` as monic real cubics, `k₁`, and `ΔA = x₀³ - k₁x₁³`,
`ΔB = x₀³ + k₁y₁³`.

* `isolate`: each of `ΔA`, `ΔB` has nine distinct complex roots `z i`: `z 0` real, `z (up k)`
  in the upper half-plane, `z (dn k) = conj (z (up k))`, each within `10⁻⁶` of its centre, and
  `Δ = lc ∏ (X - z i)` over `ℂ`.
* `reject`: for the actual roots, every splitting outside the four survivors has a nonzero
  `3 × 3` minor of `[F₀; Re F₁; Im F₁]`; `indep`: for the survivors, `Re F₁, Im F₁` have a
  nonzero `2 × 2` minor.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp4

open Polynomial OMA.SemiMagicCubes.TwistedCubicIntervals ComplexConjugate

/-! ### The field `ℚ(x, r₃)` inside `ℝ` -/

noncomputable def xv : ℝ := Real.sqrt ((1 + Real.sqrt 13) / 2)
noncomputable def rv : ℝ := Real.sqrt 3

theorem sqrt_bounds {y lo hi : ℝ} (hlo : 0 ≤ lo) (h1 : lo ^ 2 ≤ y) (hhi : 0 ≤ hi)
    (h2 : y ≤ hi ^ 2) : lo ≤ Real.sqrt y ∧ Real.sqrt y ≤ hi :=
  ⟨by rw [← Real.sqrt_sq hlo]; exact Real.sqrt_le_sqrt h1,
    by rw [← Real.sqrt_sq hhi]; exact Real.sqrt_le_sqrt h2⟩

theorem rv_mem : R3I.mem rv := by
  have a : (0 : ℚ) ≤ R3I.lo := by decide +kernel
  have b : R3I.lo ^ 2 ≤ 3 := by decide +kernel
  have c : (0 : ℚ) ≤ R3I.hi := by decide +kernel
  have d : (3 : ℚ) ≤ R3I.hi ^ 2 := by decide +kernel
  exact sqrt_bounds (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
    (by exact_mod_cast d)

theorem s13_mem : S13I.mem (Real.sqrt 13) := by
  have a : (0 : ℚ) ≤ S13I.lo := by decide +kernel
  have b : S13I.lo ^ 2 ≤ 13 := by decide +kernel
  have c : (0 : ℚ) ≤ S13I.hi := by decide +kernel
  have d : (13 : ℚ) ≤ S13I.hi ^ 2 := by decide +kernel
  exact sqrt_bounds (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
    (by exact_mod_cast d)

theorem xv_mem : XI.mem xv := by
  obtain ⟨s1, s2⟩ := s13_mem
  have a : (0 : ℚ) ≤ XI.lo := by decide +kernel
  have b : XI.lo ^ 2 ≤ (1 + S13I.lo) / 2 := by decide +kernel
  have c : (0 : ℚ) ≤ XI.hi := by decide +kernel
  have d : (1 + S13I.hi) / 2 ≤ XI.hi ^ 2 := by decide +kernel
  have b' : ((XI.lo : ℚ) : ℝ) ^ 2 ≤ (1 + (S13I.lo : ℝ)) / 2 := by exact_mod_cast b
  have d' : (1 + (S13I.hi : ℝ)) / 2 ≤ ((XI.hi : ℚ) : ℝ) ^ 2 := by exact_mod_cast d
  exact sqrt_bounds (by exact_mod_cast a) (by linarith) (by exact_mod_cast c) (by linarith)

noncomputable def kv (v : Kel) : ℝ := Kel.val xv rv v

theorem kv_mem (v : Kel) : (kI v).mem (kv v) := Kel.mem_ival xv_mem rv_mem v

/-! ### Rows and the two nonics -/

/-- The monic cubic `X³ + a₂X² + a₁X + a₀` with coefficients `l = [a₀, a₁, a₂]`. -/
noncomputable def cubR (l : List Kel) : ℝ[X] :=
  X ^ 3 + (C (kv (l.getD 2 [])) * X ^ 2 + C (kv (l.getD 1 [])) * X + C (kv (l.getD 0 [])))

noncomputable def x0 : ℝ[X] := cubR kx0
noncomputable def y0 : ℝ[X] := cubR ky0
noncomputable def x1 : ℝ[X] := cubR kx1
noncomputable def y1 : ℝ[X] := cubR ky1
noncomputable def k1 : ℝ := kv kk1

noncomputable def ΔA : ℝ[X] := x0 ^ 3 - C k1 * x1 ^ 3
noncomputable def ΔB : ℝ[X] := x0 ^ 3 + C k1 * y1 ^ 3

theorem cubR_monic (l : List Kel) : (cubR l).Monic :=
  monic_X_pow_add (lt_of_le_of_lt degree_quadratic_le (by norm_num))

theorem cubR_natDegree (l : List Kel) : (cubR l).natDegree = 3 := by
  rw [cubR, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact lt_of_le_of_lt degree_quadratic_le (by norm_num)

theorem k1_pos : 0 < k1 ∧ k1 < 1 := by
  have h := k1_bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := kv_mem kk1
  constructor
  · exact lt_of_lt_of_le (by exact_mod_cast h.1) h1
  · exact lt_of_le_of_lt h2 (by exact_mod_cast h.2)

/-- `natDegree` and leading coefficient of `p³ + κ q³` for monic cubics with `1 + κ ≠ 0`. -/
theorem nonic_deg {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic) (dp : p.natDegree = 3)
    (dq : q.natDegree = 3) {κ : ℝ} (hκ : 1 + κ ≠ 0) :
    (p ^ 3 + C κ * q ^ 3).natDegree = 9 ∧ (p ^ 3 + C κ * q ^ 3).leadingCoeff = 1 + κ := by
  have d1 : (p ^ 3).natDegree = 9 := by rw [natDegree_pow, dp]
  have d2 : (q ^ 3).natDegree = 9 := by rw [natDegree_pow, dq]
  have c1 : (p ^ 3).coeff 9 = 1 := by rw [← d1]; exact (hp.pow 3).coeff_natDegree
  have c2 : (q ^ 3).coeff 9 = 1 := by rw [← d2]; exact (hq.pow 3).coeff_natDegree
  have hc : (p ^ 3 + C κ * q ^ 3).coeff 9 = 1 + κ := by
    rw [coeff_add, coeff_C_mul, c1, c2, mul_one]
  have hle : (p ^ 3 + C κ * q ^ 3).natDegree ≤ 9 :=
    natDegree_add_le_of_degree_le d1.le ((natDegree_C_mul_le _ _).trans d2.le)
  have hdeg : (p ^ 3 + C κ * q ^ 3).natDegree = 9 :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact hκ))
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

theorem ΔA_eq : ΔA = x0 ^ 3 + C (-k1) * x1 ^ 3 := by
  rw [ΔA, map_neg, neg_mul, sub_eq_add_neg]

theorem ΔA_deg : ΔA.natDegree = 9 ∧ ΔA.leadingCoeff = 1 - k1 := by
  have := nonic_deg (cubR_monic kx0) (cubR_monic kx1) (cubR_natDegree _) (cubR_natDegree _)
    (κ := -k1) (by linarith [k1_pos.2])
  have e1 : ΔA.natDegree = 9 := by rw [ΔA_eq]; exact this.1
  have e2 : (x0 ^ 3 + C (-k1) * x1 ^ 3).leadingCoeff = 1 + -k1 := this.2
  exact ⟨e1, by rw [ΔA_eq, e2]; ring⟩

theorem ΔB_deg : ΔB.natDegree = 9 ∧ ΔB.leadingCoeff = 1 + k1 :=
  nonic_deg (cubR_monic kx0) (cubR_monic ky1) (cubR_natDegree _) (cubR_natDegree _)
    (by linarith [k1_pos.1])

/-! ### Soundness of the evaluation checks -/

theorem aeval_cubR (l : List Kel) (c : ℂ) :
    aeval c (cubR l) = ((kv (l.getD 0 []) : ℂ) + (kv (l.getD 1 []) : ℂ) * c) +
      ((kv (l.getD 2 []) : ℂ) * (c * c) + c * c * c) := by
  simp only [cubR, map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  ring

theorem cubI_mem (l : List Kel) {Z : CI} {c : ℂ} (hz : Z.mem c) :
    (cubI l Z).mem (aeval c (cubR l)) := by
  rw [aeval_cubR]
  exact CI.mem_add (CI.mem_add (CI.mem_ofRI (kv_mem _)) (CI.mem_mul (CI.mem_ofRI (kv_mem _)) hz))
    (CI.mem_add (CI.mem_mul (CI.mem_ofRI (kv_mem _)) (CI.mem_mul hz hz))
      (CI.mem_mul (CI.mem_mul hz hz) hz))

theorem cubeI_mem {Z : CI} {c : ℂ} (hz : Z.mem c) : (cubeI Z).mem (c ^ 3) := by
  rw [pow_three, ← mul_assoc]; exact CI.mem_mul (CI.mem_mul hz hz) hz

theorem deltaI_mem (sg : Bool) (l0 l1 : List Kel) {Z : CI} {c : ℂ} (hz : Z.mem c) :
    (deltaI sg l0 l1 Z).mem
      (aeval c (cubR l0 ^ 3 + C (if sg then k1 else -k1) * cubR l1 ^ 3)) := by
  have hk := CI.mem_ofRI (kv_mem kk1)
  cases sg
  · simp only [deltaI, if_false, Bool.false_eq_true, map_add, map_mul, map_pow, aeval_C,
      Complex.coe_algebraMap, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    exact CI.mem_sub (cubeI_mem (cubI_mem l0 hz)) (CI.mem_mul hk (cubeI_mem (cubI_mem l1 hz)))
  · simp only [deltaI, if_true, map_add, map_mul, map_pow, aeval_C, Complex.coe_algebraMap]
    exact CI.mem_add (cubeI_mem (cubI_mem l0 hz)) (CI.mem_mul hk (cubeI_mem (cubI_mem l1 hz)))

/-! ### Root isolation -/

/-- The centre `i` as a complex number. -/
noncomputable def ctr (cs : List (ℚ × ℚ)) (i : ℕ) : ℂ :=
  ⟨((cs.getD i (0, 0)).1 : ℝ), ((cs.getD i (0, 0)).2 : ℝ)⟩

def up (k : Fin 4) : Fin 9 := ⟨k.val + 1, by omega⟩
def dn (k : Fin 4) : Fin 9 := ⟨k.val + 5, by omega⟩

theorem up_val (k : Fin 4) : ((up k : Fin 9) : ℕ) = k.val + 1 := rfl

/-- **Isolation, general form.** -/
theorem isolate_gen (cs : List (ℚ × ℚ)) (hpos : posOK cs = true) (p : ℝ[X]) (hdeg : p.natDegree = 9)
    (hnear : ∀ i : Fin 9, ‖aeval (ctr cs i) p‖ ≤ ‖((p.leadingCoeff : ℝ) : ℂ)‖ * (Rad : ℝ) ^ 9) :
    ∃ z : Fin 9 → ℂ, Function.Injective z ∧ (∀ i : Fin 9, ‖ctr cs i - z i‖ ≤ Rad) ∧
      (z 0).im = 0 ∧ (∀ k, 0 < (z (up k)).im) ∧ (∀ k, z (dn k) = conj (z (up k))) ∧
      p.map (algebraMap ℝ ℂ) = C ((p.leadingCoeff : ℝ) : ℂ) * ∏ i, (X - C (z i)) := by
  set P := p.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hPdeg : P.natDegree = 9 := by rw [natDegree_map_eq_of_injective hinj, hdeg]
  have hPlc : P.leadingCoeff = ((p.leadingCoeff : ℝ) : ℂ) := by
    rw [leadingCoeff_map_of_injective hinj]; rfl
  have hev : ∀ w, P.eval w = aeval w p := fun w => eval_map_algebraMap p w
  simp only [posOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hpos
  obtain ⟨⟨⟨hlen, hre0⟩, hupper⟩, hdist⟩ := hpos
  have hR : (0 : ℝ) ≤ Rad := by norm_num [Rad]
  have dist_ok : ∀ i j : Fin 9, i ≠ j → 2 * (Rad : ℝ) < ‖ctr cs i - ctr cs j‖ := by
    intro i j hij
    have h := hdist i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    rcases h with h | h
    · exact absurd (Fin.ext h) hij
    · have hq : ((2 * Rad) ^ 2 : ℚ) < dist2 (cs.getD i (0, 0)) (cs.getD j (0, 0)) := h
      have hn : ‖ctr cs i - ctr cs j‖ ^ 2 = ((dist2 (cs.getD i (0, 0)) (cs.getD j (0, 0)) : ℚ) : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [ctr, Complex.sub_re, Complex.sub_im, dist2]
        push_cast; ring
      have hq' : ((2 * (Rad : ℝ)) ^ 2) < ‖ctr cs i - ctr cs j‖ ^ 2 := by
        rw [hn]; exact_mod_cast hq
      have h2 : 0 ≤ 2 * (Rad : ℝ) := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hq'
  obtain ⟨z, hzc, hzinj, hfac⟩ := roots_isolated hPdeg (fun i => ctr cs i) hR
    (fun i => by rw [hev, hPlc]; exact hnear i) dist_ok
  rw [hPlc] at hfac
  -- every root is some `z i`
  have isroot : ∀ w, aeval w p = 0 → ∃ i, w = z i := by
    intro w hw
    have : P.eval w = 0 := by rw [hev]; exact hw
    rw [hfac, eval_mul, eval_C, eval_prod, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (by
        have : p.leadingCoeff ≠ 0 := by
          intro e; rw [leadingCoeff_eq_zero] at e; rw [e, natDegree_zero] at hdeg; omega
        exact_mod_cast this)
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact ⟨i, hi⟩
  have zroot : ∀ i, aeval (z i) p = 0 := by
    intro i
    rw [← hev, hfac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
      mul_zero]
  -- the root close to a centre is the one of that centre
  have near : ∀ (w : ℂ) (i : Fin 9), aeval w p = 0 → ‖ctr cs i - w‖ ≤ Rad → w = z i := by
    intro w i hw hwi
    obtain ⟨j, rfl⟩ := isroot w hw
    by_contra hne
    have hij : i ≠ j := fun e => hne (by rw [e])
    have := dist_ok i j hij
    have h2 : ‖ctr cs i - ctr cs j‖ ≤ ‖ctr cs i - z j‖ + ‖ctr cs j - z j‖ := by
      calc ‖ctr cs i - ctr cs j‖ = ‖(ctr cs i - z j) - (ctr cs j - z j)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith [hzc j]
  have conj_root : ∀ i, aeval (conj (z i)) p = 0 := by
    intro i; rw [aeval_conj, zroot i, map_zero]
  refine ⟨z, hzinj, hzc, ?_, ?_, ?_, hfac⟩
  · -- the real root
    have h0 : (((cs.getD 0 (0, 0)).2 : ℚ) : ℝ) = 0 := by exact_mod_cast hre0
    have hc0 : conj (ctr cs (0 : Fin 9)) = ctr cs (0 : Fin 9) := by
      apply Complex.ext <;>
        simp only [ctr, Complex.conj_re, Complex.conj_im, Fin.val_zero, h0, neg_zero]
    have e := near (conj (z 0)) 0 (conj_root 0) (by
      rw [← hc0, ← map_sub, Complex.norm_conj]; exact hzc 0)
    have := congrArg Complex.im e
    simp only [Complex.conj_im] at this
    linarith
  · intro k
    have hk := hupper (k.val + 1) (by simp only [List.mem_cons]; omega)
    have hq : (Rad : ℝ) < (ctr cs (up k)).im := by
      simp only [ctr, up]; exact_mod_cast hk.1
    have := hzc (up k)
    have him : |(ctr cs (up k) - z (up k)).im| ≤ Rad :=
      (Complex.abs_im_le_norm _).trans this
    rw [Complex.sub_im] at him
    have := (abs_le.mp him).2
    linarith
  · intro k
    have hk := hupper (k.val + 1) (by simp only [List.mem_cons]; omega)
    have hcd : ctr cs (dn k) = conj (ctr cs (up k)) := by
      have e := hk.2
      simp only [ctr, up, dn]
      rw [show k.val + 5 = k.val + 1 + 4 by omega, e]
      apply Complex.ext <;> simp
    symm
    refine near (conj (z (up k))) (dn k) (conj_root _) ?_
    rw [hcd, ← map_sub, Complex.norm_conj]
    exact hzc (up k)

theorem near_of_disks (cs : List (ℚ × ℚ)) (hlen : cs.length = 9) (sg : Bool) (l0 l1 : List Kel)
    (hd : cs.all (diskOK sg l0 l1) = true) (i : Fin 9) :
    ‖aeval (ctr cs i) (cubR l0 ^ 3 + C (if sg then k1 else -k1) * cubR l1 ^ 3)‖ ≤
      |if sg then 1 + k1 else 1 - k1| * (Rad : ℝ) ^ 9 := by
  have hmem : cs.getD i (0, 0) ∈ cs := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact i.isLt)]; exact List.getElem_mem _
  have hc := List.all_eq_true.mp hd _ hmem
  simp only [diskOK, decide_eq_true_eq] at hc
  have hz : (CI.const (cs.getD i (0, 0)).1 (cs.getD i (0, 0)).2).mem (ctr cs i) := by
    have := CI.mem_const (cs.getD i (0, 0)).1 (cs.getD i (0, 0)).2
    simpa [ctr] using this
  have h1 := (CI.mem_nsq (deltaI_mem sg l0 l1 hz)).2
  have hlc : (((lcI sg).mul (lcI sg)).lo : ℝ) ≤ (if sg then 1 + k1 else 1 - k1) ^ 2 := by
    have hm : (lcI sg).mem (if sg then 1 + k1 else 1 - k1) := by
      cases sg
      · simpa [lcI, k1] using RI.mem_sub (RI.mem_const 1) (kv_mem kk1)
      · simpa [lcI, k1] using RI.mem_add (RI.mem_const 1) (kv_mem kk1)
    rw [sq]; exact (RI.mem_mul hm hm).1
  have hsq : ‖aeval (ctr cs i) (cubR l0 ^ 3 + C (if sg then k1 else -k1) * cubR l1 ^ 3)‖ ^ 2 ≤
      ((if sg then 1 + k1 else 1 - k1) ^ 2) * (Rad : ℝ) ^ 18 := by
    refine h1.trans ?_
    have hc' : (((deltaI sg l0 l1 (CI.const (cs.getD i (0, 0)).1 (cs.getD i (0, 0)).2)).nsq.hi : ℚ) : ℝ) ≤
        (((lcI sg).mul (lcI sg)).lo : ℝ) * (Rad : ℝ) ^ 18 := by exact_mod_cast hc
    refine hc'.trans ?_
    exact mul_le_mul_of_nonneg_right hlc (pow_nonneg (by norm_num [Rad]) _)
  have hR0 : (0 : ℝ) ≤ (Rad : ℝ) := by norm_num [Rad]
  have hr : 0 ≤ |if sg then 1 + k1 else 1 - k1| * (Rad : ℝ) ^ 9 :=
    mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _)
  refine le_of_pow_le_pow_left₀ two_ne_zero hr ?_
  rw [mul_pow, sq_abs, ← pow_mul]
  exact hsq


theorem posA_len : centersA.length = 9 := by
  have h := posA; simp only [posOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1
theorem posB_len : centersB.length = 9 := by
  have h := posB; simp only [posOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1

/-- **Roots of `ΔA`.** -/
theorem isolateA : ∃ z : Fin 9 → ℂ, Function.Injective z ∧
    (∀ i : Fin 9, ‖ctr centersA i - z i‖ ≤ Rad) ∧ (z 0).im = 0 ∧ (∀ k, 0 < (z (up k)).im) ∧
    (∀ k, z (dn k) = conj (z (up k))) ∧
    ΔA.map (algebraMap ℝ ℂ) = C (((1 - k1 : ℝ)) : ℂ) * ∏ i, (X - C (z i)) := by
  have h := isolate_gen centersA posA ΔA ΔA_deg.1 (fun i => by
    have := near_of_disks centersA posA_len false kx0 kx1 disksA i
    simp only [Bool.false_eq_true, if_false] at this
    rw [ΔA_deg.2, Complex.norm_real, Real.norm_eq_abs]
    rw [ΔA_eq]; exact this)
  rw [ΔA_deg.2] at h
  exact h

/-- **Roots of `ΔB`.** -/
theorem isolateB : ∃ z : Fin 9 → ℂ, Function.Injective z ∧
    (∀ i : Fin 9, ‖ctr centersB i - z i‖ ≤ Rad) ∧ (z 0).im = 0 ∧ (∀ k, 0 < (z (up k)).im) ∧
    (∀ k, z (dn k) = conj (z (up k))) ∧
    ΔB.map (algebraMap ℝ ℂ) = C (((1 + k1 : ℝ)) : ℂ) * ∏ i, (X - C (z i)) := by
  have h := isolate_gen centersB posB ΔB ΔB_deg.1 (fun i => by
    have := near_of_disks centersB posB_len true kx0 ky1 disksB i
    simp only [if_true] at this
    rw [ΔB_deg.2, Complex.norm_real, Real.norm_eq_abs]
    exact this)
  rw [ΔB_deg.2] at h
  exact h

/-- The roots lie in the boxes of the checks. -/
theorem boxes_of_near (cs : List (ℚ × ℚ)) (z : Fin 9 → ℂ)
    (hz : ∀ i : Fin 9, ‖ctr cs i - z i‖ ≤ Rad) :
    (rhoI cs).mem (z 0).re ∧ ∀ k, (boxI cs k).mem (z (up k)) := by
  have bound : ∀ i : Fin 9, |(ctr cs i - z i).re| ≤ Rad ∧ |(ctr cs i - z i).im| ≤ Rad := fun i =>
    ⟨(Complex.abs_re_le_norm _).trans (hz i), (Complex.abs_im_le_norm _).trans (hz i)⟩
  constructor
  · obtain ⟨b, -⟩ := bound 0
    rw [Complex.sub_re] at b
    obtain ⟨b1, b2⟩ := abs_le.mp b
    simp only [ctr, Fin.val_zero] at b1 b2
    refine ⟨?_, ?_⟩ <;> simp only [rhoI, Rat.cast_sub, Rat.cast_add] <;> linarith
  · intro k
    obtain ⟨b, c⟩ := bound (up k)
    rw [Complex.sub_re] at b
    rw [Complex.sub_im] at c
    obtain ⟨b1, b2⟩ := abs_le.mp b
    obtain ⟨c1, c2⟩ := abs_le.mp c
    simp only [ctr, up_val] at b1 b2 c1 c2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [boxI, Rat.cast_sub, Rat.cast_add] <;> linarith

/-! ### Splittings for the actual roots -/

/-- Coefficients (ascending) of `(X - ρ)(X - b)(X - b̄)`. -/
noncomputable def f0R (ρ : ℝ) (b : ℂ) (k : Fin 4) : ℝ :=
  match k with
  | 0 => -(ρ * (b.re * b.re + b.im * b.im))
  | 1 => 2 * b.re * ρ + (b.re * b.re + b.im * b.im)
  | 2 => -(ρ + 2 * b.re)
  | 3 => 1

/-- Coefficients (ascending) of `(X - w₀)(X - w₁)(X - w₂)`. -/
noncomputable def f1R (w0 w1 w2 : ℂ) (k : Fin 4) : ℂ :=
  match k with
  | 0 => -(w0 * w1 * w2)
  | 1 => w0 * w1 + w0 * w2 + w1 * w2
  | 2 => -(w0 + w1 + w2)
  | 3 => 1

def det3R (a b c : Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) + a k * (b i * c j - b j * c i)

noncomputable def wR (β : Fin 4 → ℂ) (k : Fin 4) (s : Bool) : ℂ := if s then conj (β k) else β k

/-- The three roots of `F₁` for the splitting `(P0, s₀, s₁, s₂)`. -/
noncomputable def ws (β : Fin 4 → ℂ) (P0 : Fin 4) (s0 s1 s2 : Bool) : Fin 3 → ℂ :=
  ![wR β ((others P0).getD 0 0) s0, wR β ((others P0).getD 1 0) s1,
    wR β ((others P0).getD 2 0) s2]

noncomputable def minorR (ρ : ℝ) (β : Fin 4 → ℂ) (P0 : Fin 4) (s0 s1 s2 : Bool) (i j k : Fin 4) :
    ℝ :=
  let w := ws β P0 s0 s1 s2
  det3R (f0R ρ (β P0)) (fun m => (f1R (w 0) (w 1) (w 2) m).re)
    (fun m => (f1R (w 0) (w 1) (w 2) m).im) i j k

theorem f0_mem {ρI : RI} {B : CI} {ρ : ℝ} {b : ℂ} (hρ : ρI.mem ρ) (hb : B.mem b) (k : Fin 4) :
    (f0I ρI B k).mem (f0R ρ b k) := by
  have h2 : (RI.const 2).mem (2 : ℝ) := by simpa using RI.mem_const 2
  have hn := RI.mem_add (RI.mem_mul hb.1 hb.1) (RI.mem_mul hb.2 hb.2)
  match k with
  | 0 => exact RI.mem_neg (RI.mem_mul hρ hn)
  | 1 => exact RI.mem_add (RI.mem_mul (RI.mem_mul h2 hb.1) hρ) hn
  | 2 => exact RI.mem_neg (RI.mem_add hρ (RI.mem_mul h2 hb.1))
  | 3 => show (RI.const 1).mem 1; simpa using RI.mem_const 1

theorem f1_mem {W0 W1 W2 : CI} {w0 w1 w2 : ℂ} (h0 : W0.mem w0) (h1 : W1.mem w1) (h2 : W2.mem w2)
    (k : Fin 4) : (f1I W0 W1 W2 k).mem (f1R w0 w1 w2 k) := by
  match k with
  | 0 => exact CI.mem_neg (CI.mem_mul (CI.mem_mul h0 h1) h2)
  | 1 => exact CI.mem_add (CI.mem_add (CI.mem_mul h0 h1) (CI.mem_mul h0 h2)) (CI.mem_mul h1 h2)
  | 2 => exact CI.mem_neg (CI.mem_add (CI.mem_add h0 h1) h2)
  | 3 =>
    show (CI.const 1 0).mem 1
    have := CI.mem_const 1 0
    refine ⟨?_, ?_⟩
    · simpa using this.1
    · simpa using this.2

theorem det3_mem {A B C : Fin 4 → RI} {a b c : Fin 4 → ℝ} (ha : ∀ m, (A m).mem (a m))
    (hb : ∀ m, (B m).mem (b m)) (hc : ∀ m, (C m).mem (c m)) (i j k : Fin 4) :
    (det3I A B C i j k).mem (det3R a b c i j k) :=
  RI.mem_add (RI.mem_sub (RI.mem_mul (ha i) (RI.mem_sub (RI.mem_mul (hb j) (hc k))
      (RI.mem_mul (hb k) (hc j))))
    (RI.mem_mul (ha j) (RI.mem_sub (RI.mem_mul (hb i) (hc k)) (RI.mem_mul (hb k) (hc i)))))
    (RI.mem_mul (ha k) (RI.mem_sub (RI.mem_mul (hb i) (hc j)) (RI.mem_mul (hb j) (hc i))))

theorem w_mem {cs : List (ℚ × ℚ)} {β : Fin 4 → ℂ} (hβ : ∀ k, (boxI cs k).mem (β k)) (k : Fin 4)
    (s : Bool) : (wI cs k s).mem (wR β k s) := by
  cases s
  · simpa [wI, wR] using hβ k
  · simpa [wI, wR] using CI.mem_conj (hβ k)

theorem minor_mem {cs : List (ℚ × ℚ)} {ρ : ℝ} {β : Fin 4 → ℂ} (hρ : (rhoI cs).mem ρ)
    (hβ : ∀ k, (boxI cs k).mem (β k)) (P0 : Fin 4) (s0 s1 s2 : Bool) (i j k : Fin 4) :
    (minorI cs P0 s0 s1 s2 i j k).mem (minorR ρ β P0 s0 s1 s2 i j k) := by
  have hw0 := w_mem hβ ((others P0).getD 0 0) s0
  have hw1 := w_mem hβ ((others P0).getD 1 0) s1
  have hw2 := w_mem hβ ((others P0).getD 2 0) s2
  exact det3_mem (f0_mem hρ (hβ P0)) (fun m => (f1_mem hw0 hw1 hw2 m).1)
    (fun m => (f1_mem hw0 hw1 hw2 m).2) i j k

theorem mem_fin4 (P0 : Fin 4) : P0 ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases P0 <;> simp

theorem mem_bools (s : Bool) : s ∈ bools := by cases s <;> simp [bools]

/-- **Rejected splittings.** Outside the survivors, some `3 × 3` minor is nonzero. -/
theorem reject {cs : List (ℚ × ℚ)} {surv : List (Fin 4 × Bool × Bool × Bool)}
    (hs : splitOK cs surv = true) {ρ : ℝ} {β : Fin 4 → ℂ} (hρ : (rhoI cs).mem ρ)
    (hβ : ∀ k, (boxI cs k).mem (β k)) {P0 : Fin 4} {s0 s1 s2 : Bool}
    (hns : (P0, s0, s1, s2) ∉ surv) :
    ∃ c ∈ colsList, minorR ρ β P0 s0 s1 s2 c.1 c.2.1 c.2.2 ≠ 0 := by
  simp only [splitOK, List.all_eq_true] at hs
  have h := hs P0 (mem_fin4 P0) s0 (mem_bools s0) s1 (mem_bools s1) s2 (mem_bools s2)
  have hc : surv.contains (P0, s0, s1, s2) = false := by
    simpa [List.contains_iff_mem] using hns
  rw [hc, if_neg Bool.false_ne_true] at h
  simp only [rejected, List.any_eq_true] at h
  obtain ⟨c, hcm, hnz⟩ := h
  exact ⟨c, hcm, RI.ne_zero_of_nz (minor_mem hρ hβ P0 s0 s1 s2 _ _ _) hnz⟩

/-- **Survivors.** For a surviving splitting, `Re F₁, Im F₁` are linearly independent. -/
theorem indep {cs : List (ℚ × ℚ)} {surv : List (Fin 4 × Bool × Bool × Bool)}
    (hs : splitOK cs surv = true) {β : Fin 4 → ℂ} (hβ : ∀ k, (boxI cs k).mem (β k))
    {P0 : Fin 4} {s0 s1 s2 : Bool} (hsv : (P0, s0, s1, s2) ∈ surv) :
    ∃ c ∈ ([(0, 1), (0, 2), (1, 2)] : List (Fin 4 × Fin 4)),
      let w := ws β P0 s0 s1 s2
      (f1R (w 0) (w 1) (w 2) c.1).re * (f1R (w 0) (w 1) (w 2) c.2).im -
        (f1R (w 0) (w 1) (w 2) c.2).re * (f1R (w 0) (w 1) (w 2) c.1).im ≠ 0 := by
  simp only [splitOK, List.all_eq_true] at hs
  have h := hs P0 (mem_fin4 P0) s0 (mem_bools s0) s1 (mem_bools s1) s2 (mem_bools s2)
  have hc : surv.contains (P0, s0, s1, s2) = true := by simpa [List.contains_iff_mem] using hsv
  rw [hc, if_pos rfl] at h
  simp only [indepF1, List.any_eq_true] at h
  obtain ⟨c, hcm, hnz⟩ := h
  have hw0 := w_mem hβ ((others P0).getD 0 0) s0
  have hw1 := w_mem hβ ((others P0).getD 1 0) s1
  have hw2 := w_mem hβ ((others P0).getD 2 0) s2
  have m1 := f1_mem hw0 hw1 hw2 c.1
  have m2 := f1_mem hw0 hw1 hw2 c.2
  exact ⟨c, hcm, RI.ne_zero_of_nz (RI.mem_sub (RI.mem_mul m1.1 m2.2) (RI.mem_mul m2.1 m1.2)) hnz⟩

end OMA.SemiMagicCubes.TwistedCubicProp4

#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.xv_mem
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.rv_mem
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.isolate_gen
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.isolateA
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.isolateB
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.boxes_of_near
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.reject
#print axioms OMA.SemiMagicCubes.TwistedCubicProp4.indep
