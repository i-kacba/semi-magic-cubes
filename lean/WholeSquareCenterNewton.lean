import WholeSquareCenterSimultaneous
import RootDeterminantUpper
import Mathlib.LinearAlgebra.Lagrange

/-! Newton forms on all nine roots, with the original and positive centers. -/
namespace OMA.SemiMagicCubes.WholeSquareCenterNewton

open Set Finset ResearchClaims RootDeterminantUpper

private theorem repeatedRolle {n : ℕ} {a b : ℝ} (F : ℕ → ℝ → ℝ)
    (d : ∀ j < n, ∀ x ∈ Icc a b, HasDerivAt (F j) (F (j + 1) x) x)
    (x : Fin (n + 1) → ℝ) (ord : StrictMono x) (mem : ∀ i, x i ∈ Icc a b)
    (hz : ∀ i, F 0 (x i) = 0) : ∃ u ∈ Icc a b, F n u = 0 := by
  induction n generalizing F with
  | zero => exact ⟨x 0, mem 0, hz 0⟩
  | succ n ih =>
    have step (i : Fin (n + 1)) : ∃ u ∈ Ioo (x i.castSucc) (x i.succ), F 1 u = 0 := by
      have sub : Icc (x i.castSucc) (x i.succ) ⊆ Icc a b :=
        fun _ h => ⟨(mem i.castSucc).1.trans h.1, h.2.trans (mem i.succ).2⟩
      exact exists_hasDerivAt_eq_zero (ord i.castSucc_lt_succ)
        (fun v hv => (d 0 (Nat.zero_lt_succ _) v (sub hv)).continuousAt.continuousWithinAt)
        ((hz i.castSucc).trans (hz i.succ).symm)
        (fun v hv => d 0 (Nat.zero_lt_succ _) v (sub ⟨hv.1.le, hv.2.le⟩))
    choose y hy zy using step
    have my (i : Fin (n+1)) : y i ∈ Icc a b :=
      ⟨(mem i.castSucc).1.trans (hy i).1.le, (hy i).2.le.trans (mem i.succ).2⟩
    have oy : StrictMono y := by
      intro i j ij
      have ij' : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact ij
      exact (lt_of_lt_of_le (hy i).2 (ord.monotone ij')).trans (hy j).1
    have shift (j : ℕ) (hj : j < n) (v : ℝ) (hv : v ∈ Icc a b) :
        HasDerivAt (F (j+1)) (F (j+1+1) v) v := d (j+1) (by omega) v hv
    exact ih (fun j => F (j+1)) shift y oy my zy

/-- Barycentric formula for a divided difference. -/
noncomputable def divided {n : ℕ} (x y : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, y i / ∏ j ∈ univ.erase i, (x i - x j)

/-- Divided-difference mean value theorem for a supplied derivative chain. -/
theorem divided_mvt {n : ℕ} {a b : ℝ} (F : ℕ → ℝ → ℝ)
    (d : ∀ j < n, ∀ x ∈ Icc a b, HasDerivAt (F j) (F (j+1) x) x)
    (x : Fin (n+1) → ℝ) (inj : Function.Injective x) (mem : ∀ i, x i ∈ Icc a b) :
    ∃ u ∈ Icc a b, (n.factorial : ℝ) * divided x (F 0 ∘ x) = F n u := by
  classical
  let s : Finset (Fin (n+1)) := univ
  let p := Lagrange.interpolate s x (F 0 ∘ x)
  let G (j : ℕ) (u : ℝ) := F j u - ((Polynomial.derivative^[j]) p).eval u
  have injOn : Set.InjOn x (↑s : Set (Fin (n+1))) := inj.injOn
  have gd (j : ℕ) (hj : j < n) (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivAt (G j) (G (j+1) u) u := by
    simpa only [G, Function.iterate_succ_apply'] using
      (d j hj u hu).fun_sub (((Polynomial.derivative^[j]) p).hasDerivAt u)
  have hc : (s.image x).card = n+1 := by simp [s, Finset.card_image_of_injective _ inj]
  let e := (s.image x).orderIsoOfFin hc
  let y (i : Fin (n+1)) : ℝ := e i
  have oy : StrictMono y := fun _ _ h => e.strictMono h
  have ym (i : Fin (n+1)) : y i ∈ s.image x := (e i).2
  have my (i : Fin (n+1)) : y i ∈ Icc a b := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (ym i)
    exact hk ▸ mem k
  have zy (i : Fin (n+1)) : G 0 (y i) = 0 := by
    obtain ⟨k, hk, ek⟩ := Finset.mem_image.mp (ym i)
    rw [← ek]
    unfold G
    simpa only [Function.iterate_zero, id_eq, sub_eq_zero, Function.comp_apply, p] using
      (Lagrange.eval_interpolate_at_node (r := F 0 ∘ x) injOn hk).symm
  obtain ⟨u, hu, zu⟩ := repeatedRolle G gd y oy my zy
  have nlt : n < s.card := by simp [s]
  have sub : s.card - (n+1) = 0 := by simp [s]
  have coeff := Lagrange.iterate_derivative_interpolate (r := F 0 ∘ x) injOn nlt
  rw [sub] at coeff
  have eval : ((Polynomial.derivative^[n]) p).eval u =
      (n.factorial : ℝ) * divided x (F 0 ∘ x) := by
    unfold p divided
    rw [coeff]
    simp [s, Polynomial.eval_finsetSum]
  exact ⟨u, hu, eval.symm.trans (sub_eq_zero.mp zu).symm⟩

private def initNode {N : ℕ} (j : Fin (N+1)) (i : Fin (j.val+1)) : Fin (N+1) :=
  ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩

/-- Newton form on the first j+1 nodes. -/
noncomputable def newton {N : ℕ} (x y : Fin (N+1) → ℝ) (j : Fin (N+1)) : ℝ :=
  divided (x ∘ initNode j) (y ∘ initNode j)

/-- The leading denominator uses all earlier nodes, independent of their order. -/
noncomputable def leadDen {N : ℕ} (x : Fin (N+1) → ℝ) (j : Fin (N+1)) : ℝ :=
  ∏ i ∈ univ.erase (Fin.last j.val), (x j - x (initNode j i))

noncomputable def scaledNewton {N : ℕ} (x y : Fin (N+1) → ℝ) (j : Fin (N+1)) : ℝ :=
  leadDen x j * newton x y j

private theorem initNode_injective {N : ℕ} (j : Fin (N+1)) :
    Function.Injective (initNode j) := by
  intro i k e
  exact Fin.ext (congrArg (fun v : Fin (N+1) => v.val) e)

private theorem initNode_last {N : ℕ} (j : Fin (N+1)) :
    initNode j (Fin.last j.val) = j := Fin.ext rfl

private theorem leadDen_ne {N : ℕ} {x : Fin (N+1) → ℝ} (inj : Function.Injective x)
    (j : Fin (N+1)) : leadDen x j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi h
  have eq := initNode_injective j ((initNode_last j).trans (inj (sub_eq_zero.mp h)))
  exact (Finset.mem_erase.mp hi).1 eq.symm

/-- The order-j form has leading coefficient one in the rescaled value variables. -/
theorem scaledNewton_diagonal {N : ℕ} {x : Fin (N+1) → ℝ}
    (inj : Function.Injective x) (j : Fin (N+1)) (b : ℝ) :
    scaledNewton x (fun i => if i = j then b else 0) j = b := by
  classical
  unfold scaledNewton newton divided
  simp only [Function.comp_apply]
  have sum : (∑ i : Fin (j.val+1),
        (if initNode j i = j then b else 0) /
          ∏ k ∈ univ.erase i, (x (initNode j i) - x (initNode j k))) =
      b / leadDen x j := by
    rw [Finset.sum_eq_single (Fin.last j.val)]
    · simp [initNode_last, leadDen]
    · intro i _ ne
      have neq : initNode j i ≠ j := fun e => ne
        (initNode_injective j (e.trans (initNode_last j).symm))
      simp [neq]
    · simp
  rw [sum, mul_comm, div_mul_cancel₀ _ (leadDen_ne inj j)]

private theorem leadDen_bound {N : ℕ} {x : Fin (N+1) → ℝ} {M : ℝ}
    (hx : ∀ i, x i ∈ Icc 0 M) (j : Fin (N+1)) :
    |leadDen x j| ≤ M ^ j.val := by
  unfold leadDen
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ univ.erase (Fin.last j.val), M :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        (fun i _ => abs_le.mpr ⟨by linarith [(hx j).1,(hx (initNode j i)).2],
          by linarith [(hx j).2,(hx (initNode j i)).1]⟩)
    _ = _ := by simp [Finset.card_erase_of_mem]

private theorem divided_mul {n : ℕ} (x y : Fin (n+1) → ℝ) (c : ℝ) :
    divided x (fun i => c * y i) = c * divided x y := by
  simp only [divided, Finset.mul_sum, mul_div_assoc]

/-- Every Newton form has the exact mean-value formula, including order zero. -/
theorem newton_cube {N : ℕ} {x y : Fin (N+1) → ℝ} {M Z t : ℝ}
    (inj : Function.Injective x) (hx : ∀ i, x i ∈ Icc 0 M)
    (base : ∀ u ∈ Icc (0:ℝ) M, 0 < t*u+1)
    (hy : ∀ i, y i = Z * Φ 0 (t*x i+1)) (j : Fin (N+1)) :
    ∃ u ∈ Icc (0:ℝ) M,
      (j.val.factorial : ℝ) * newton x y j = Z * t ^ j.val * Φ j.val (t*u+1) := by
  let F (k : ℕ) (u : ℝ) := t ^ k * Φ k (t*u+1)
  have der (k : ℕ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) M) :
      HasDerivAt (F k) (F (k+1) u) u := by
    have h := (hasDerivAt_Φ k (base u hu)).comp u
      (((hasDerivAt_id u).const_mul t).add_const 1)
    refine (h.const_mul (t ^ k)).congr_deriv ?_
    simp only [F, pow_succ]
    ring
  obtain ⟨u, hu, eq⟩ := divided_mvt F (fun k _ u hu => der k u hu)
    (x ∘ initNode j) (inj.comp (initNode_injective j)) (fun i => hx (initNode j i))
  refine ⟨u,hu,?_⟩
  have yn : newton x y j = Z * divided (x ∘ initNode j) (F 0 ∘ x ∘ initNode j) := by
    unfold newton
    rw [← divided_mul]
    congr 1
    funext i
    simp [F, hy]
  calc
    _ = Z * ((j.val.factorial : ℝ) * divided (x ∘ initNode j) (F 0 ∘ x ∘ initNode j)) := by
      rw [yn]
      ring
    _ = _ := by rw [eq]; unfold F; ring

noncomputable def constant (N : ℕ) : ℝ :=
  ∏ j : Fin (N+1), |P j.val| / (j.val.factorial : ℝ)

private theorem phi_bound {m s : ℝ} (mp : 0 < m) (ms : m ≤ s) {j : ℕ} (jp : 0 < j) :
    |Φ j s| ≤ |P j| * m ^ ((1 : ℝ)/3 - (j : ℝ)) := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast jp
  unfold Φ
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (mp.trans_le ms).le _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos mp ms (by linarith)) (abs_nonneg _)

private theorem scaled_estimate {N : ℕ} {x y : Fin (N+1) → ℝ} {M Z t B : ℝ}
    (M0 : 0 ≤ M) (Zp : 0 < Z) (inj : Function.Injective x) (hx : ∀ i, x i ∈ Icc 0 M)
    (base : ∀ u ∈ Icc (0:ℝ) M, 0 < t*u+1)
    (hy : ∀ i, y i = Z * Φ 0 (t*x i+1)) (j : Fin (N+1))
    (branch : ∀ u ∈ Icc (0:ℝ) M, |Φ j.val (t*u+1)| ≤ B * |P j.val|) :
    |scaledNewton x y j| ≤ |P j.val| / (j.val.factorial : ℝ) *
      B * Z * (M * |t|) ^ j.val := by
  obtain ⟨u, hu, eq⟩ := newton_cube inj hx base hy j
  have f : (0:ℝ) < j.val.factorial := by exact_mod_cast Nat.factorial_pos j.val
  have absEq := congrArg (fun w : ℝ => |w|) eq
  rw [abs_mul, abs_of_pos f, abs_mul, abs_mul, abs_of_pos Zp, abs_pow] at absEq
  have dd : |newton x y j| ≤ Z * |t| ^ j.val * (B * |P j.val|) / j.val.factorial := by
    apply (le_div_iff₀ f).mpr
    rw [mul_comm _ (j.val.factorial : ℝ), absEq]
    exact mul_le_mul_of_nonneg_left (branch u hu) (by positivity)
  rw [scaledNewton, abs_mul]
  calc
    _ ≤ M ^ j.val * (Z * |t| ^ j.val * (B * |P j.val|) / j.val.factorial) :=
      mul_le_mul (leadDen_bound hx j) dd (abs_nonneg _) (pow_nonneg M0 _)
    _ = _ := by rw [mul_pow]; ring

/-- Uniform product bound, with a bound on the positive bases in the derivative
formula. The order-zero value is represented by the maximum root. -/
theorem newton_product {N : ℕ} {x y : Fin (N+1) → ℝ} {M Z t B : ℝ}
    (M0 : 0 ≤ M) (Zp : 0 < Z)
    (inj : Function.Injective x) (hx : ∀ i, x i ∈ Icc 0 M)
    (base : ∀ u ∈ Icc (0:ℝ) M, 0 < t*u+1)
    (hy : ∀ i, y i = Z * Φ 0 (t*x i+1)) (x0 : x 0 = 0)
    (branch : ∀ j : Fin (N+1), j ≠ 0 → ∀ u ∈ Icc (0:ℝ) M,
      |Φ j.val (t*u+1)| ≤ B * |P j.val|) :
    (∏ j, |scaledNewton x y j|) ≤
      constant N * B ^ N * Z ^ (N+1) * (M * |t|) ^ (∑ j : Fin (N+1), j.val) := by
  classical
  have raw (j : Fin (N+1)) :
      |scaledNewton x y j| ≤ |P j.val| / (j.val.factorial : ℝ) *
        (if j = 0 then 1 else B) * Z * (M * |t|) ^ j.val := by
    by_cases hj : j = 0
    · subst j
      have empty : (univ : Finset (Fin 1)).erase 0 = ∅ := by decide +kernel
      have y0 : y 0 = Z := by simpa [x0, Φ, P] using hy 0
      have ld : leadDen x 0 = 1 := by
        change (∏ i ∈ (univ : Finset (Fin 1)).erase 0, (x 0 - x (initNode 0 i))) = 1
        rw [empty, Finset.prod_empty]
      have dd : newton x y 0 = y 0 := by
        change (∑ i : Fin 1, (y ∘ initNode 0) i /
          ∏ k ∈ univ.erase i, ((x ∘ initNode 0) i - (x ∘ initNode 0) k)) = y 0
        rw [Fin.sum_univ_one, empty, Finset.prod_empty, div_one]
        rfl
      rw [scaledNewton,ld,dd,one_mul,y0,abs_of_pos Zp]
      simp [P]
    · rw [if_neg hj]
      exact scaled_estimate M0 Zp inj hx base hy j (branch j hj)
  calc
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => raw j)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, constant]
      have hB : (∏ j : Fin (N+1), if j = 0 then (1:ℝ) else B) = B^N := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (N+1))), if_pos rfl, one_mul]
        rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)]
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
      rw [hB]

/-- All nine root factors for the zero-center basis. The least root is
the ninth form, while the other eight use the Newton nodes. -/
theorem original_product {x y : Fin 8 → ℝ} {M Z a : ℝ} (M0 : 0 ≤ M)
    (Zp : 0 < Z) (ap : 0 < a) (inj : Function.Injective x) (hx : ∀ i, x i ∈ Icc 0 M)
    (x0 : x 0 = 0)
    (hy : ∀ i, y i = Z * Φ 0 ((a/Z)^3 * x i + 1)) :
    a * (∏ j, |scaledNewton x y j|) ≤ constant 7 * M ^ 28 * a ^ 85 / Z ^ 76 := by
  let t := (a / Z) ^ 3
  have tp : 0 < t := by dsimp [t]; positivity
  have base (u : ℝ) (hu : u ∈ Icc (0:ℝ) M) : 1 ≤ t*u+1 := by
    linarith only [mul_nonneg tp.le hu.1]
  have der (j : Fin 8) (jn : j ≠ 0) (u : ℝ) (hu : u ∈ Icc (0:ℝ) M) :
      |Φ j.val (t*u+1)| ≤ 1 * |P j.val| := by
    have jp : 0 < j.val := Nat.pos_of_ne_zero (fun e => jn (Fin.ext e))
    simpa using phi_bound (by norm_num : (0:ℝ) < 1) (base u hu) jp
  have bound := newton_product (N := 7) M0 Zp inj hx
    (fun u hu => zero_lt_one.trans_le (base u hu)) hy x0 der
  have exp : (∑ j : Fin 8, j.val) = 28 := by decide +kernel
  change _ ≤ constant 7 * (1:ℝ)^7 * Z^8 * (M * |t|)^(∑ j : Fin 8, j.val) at bound
  rw [exp, one_pow, mul_one, abs_of_pos tp] at bound
  calc
    _ ≤ a * (constant 7 * Z ^ 8 * (M*t) ^ 28) := mul_le_mul_of_nonneg_left bound ap.le
    _ = _ := by
      dsimp [t]
      field_simp [Zp.ne']

/-- Exact archimedean margin for the nine-coordinate system. The scaled
forms have diagonal coefficients at least one on the physical roots. -/
theorem original_margin {x y : Fin 8 → ℝ} {M Z a δ : ℝ} (M0 : 0 ≤ M)
    (Zp : 0 < Z) (ap : 0 < a) (inj : Function.Injective x) (hx : ∀ i, x i ∈ Icc 0 M)
    (x0 : x 0 = 0) (hy : ∀ i, y i = Z * Φ 0 ((a/Z)^3 * x i + 1))
    (gate : constant 7 * M ^ 28 * a ^ 85 < Z ^ ((76:ℝ) - δ)) :
    (a * (∏ j, |scaledNewton x y j|)) / Z ^ 9 < Z ^ (-(9 + δ)) := by
  calc
    _ ≤ (constant 7 * M ^ 28 * a ^ 85 / Z ^ 76) / Z ^ 9 :=
      div_le_div_of_nonneg_right (original_product M0 Zp ap inj hx x0 hy) (by positivity)
    _ = (constant 7 * M ^ 28 * a ^ 85) / Z ^ 85 := by
      field_simp [Zp.ne']
    _ < _ := by
      apply (div_lt_iff₀ (pow_pos Zp 85)).mpr
      rw [← Real.rpow_natCast Z 85, ← Real.rpow_add Zp]
      have e : -(9 + δ) + ((85:ℕ):ℝ) = 76 - δ := by push_cast; ring
      rw [e]
      exact gate

open WholeSquareCenterSimultaneous (key key_range key_distinct)

abbrev I := Fin 3

/-- All the cells, starting with the maximum and ending with the minimum. -/
def cell (i : Fin 9) : I × I :=
  (![ (2,2), (0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (0,0) ] :
    Fin 9 → I × I) i

private theorem cell_inj : Function.Injective cell := by
  unfold Function.Injective
  decide +kernel

private theorem cell_short_ne : ∀ i : Fin 8, cell i.castSucc ≠ (0,0) := by
  decide +kernel

private theorem extreme_lt {g : Grid ℝ} (hg : SortedRootGrid g) : g 0 0 < g 2 2 :=
  (hg.2.2.1 0 (by decide : (0:I) < 2)).trans (hg.2.2.2.1 2 (by decide : (0:I) < 2))

private theorem full_key_range {g : Grid ℝ} (hg : SortedRootGrid g) (p : I × I) :
    key g p.1 p.2 ∈ Icc (0:ℝ) 1 := by
  by_cases h : p = (0,0)
  · subst p
    simp [key]
  by_cases h' : p = (2,2)
  · subst p
    have ne : g 2 2 ^ 3 - g 0 0 ^ 3 ≠ 0 :=
      sub_ne_zero.mpr ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) (extreme_lt hg)).ne'
    simp [key, ne]
  have z := key_range hg (i:=p.1) (j:=p.2) h h'
  exact ⟨z.1.le, z.2.le⟩

private theorem top_key {g : Grid ℝ} (hg : SortedRootGrid g) :
    key g 2 2 = 1 := by
  have ne : g 2 2 ^ 3 - g 0 0 ^ 3 ≠ 0 :=
    sub_ne_zero.mpr ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) (extreme_lt hg)).ne'
  exact div_self ne

noncomputable def centerBase (c r : ℝ) : ℝ := r + (1-r)*c

noncomputable def centerNode (c r : ℝ) : ℝ := (1-r) / centerBase c r

noncomputable def nodes (g : Grid ℝ) (c : ℝ) (i : Fin 9) : ℝ :=
  centerNode c (key g (cell i).1 (cell i).2)

noncomputable def values (g : Grid ℝ) (c : ℝ) (i : Fin 9) : ℝ :=
  g (cell i).1 (cell i).2 / Φ 0 (centerBase c (key g (cell i).1 (cell i).2))

private theorem node_injOn {c p q : ℝ} (hp : 0 < centerBase c p) (hq : 0 < centerBase c q)
    (eq : centerNode c p = centerNode c q) : p = q := by
  have e := (div_eq_div_iff hp.ne' hq.ne').mp eq
  unfold centerBase at e
  linear_combination -e

private theorem node0 {g : Grid ℝ} (hg : SortedRootGrid g) (c : ℝ) : nodes g c 0 = 0 := by
  change centerNode c (key g 2 2) = 0
  rw [top_key hg]
  simp [centerNode]

private theorem cube_of_root {v : ℝ} (vp : 0 < v) : (Φ 0 v)^3 = v := by
  simp only [Φ, P, Nat.cast_zero, sub_zero, one_mul]
  have h := Real.rpow_inv_natCast_pow vp.le (by decide : (3:ℕ) ≠ 0)
  norm_num at h ⊢
  exact h

private theorem positive_root {v : ℝ} (vp : 0 < v) : 0 < Φ 0 v := by
  simp only [Φ, P, Nat.cast_zero, sub_zero, one_mul]
  exact Real.rpow_pos_of_pos vp _

/-- The positive-centered affine model is exact, with the same parameter
for every physical cell. -/
theorem centered_value {g : Grid ℝ} (hg : SortedRootGrid g) (c : ℝ) (i : Fin 9)
    (bp : 0 < centerBase c (key g (cell i).1 (cell i).2)) :
    values g c i = g 2 2 * Φ 0 ((((g 0 0 / g 2 2)^3)-c) * nodes g c i + 1) := by
  let r := key g (cell i).1 (cell i).2
  let a := g 0 0
  let Z := g 2 2
  let y := g (cell i).1 (cell i).2
  let v := Φ 0 (centerBase c r)
  have Zp : 0 < Z := hg.2.1 2 2
  have yp : 0 < y := hg.2.1 _ _
  have vp : 0 < v := positive_root bp
  have vc : v^3 = centerBase c r := cube_of_root bp
  have span : Z^3-a^3 ≠ 0 :=
    sub_ne_zero.mpr ((Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) (extreme_lt hg)).ne'
  have val : y^3 = r*Z^3 + (1-r)*a^3 := by
    have e : r * (Z^3-a^3) = y^3-a^3 :=
      (eq_div_iff span).mp (rfl : r = (y^3-a^3)/(Z^3-a^3))
    linear_combination -e
  have ex : (y/v/Z)^3 = (((a/Z)^3)-c)*centerNode c r+1 := by
    rw [div_pow, div_pow, vc, val, div_pow]
    unfold centerNode
    have rb : centerBase c r ≠ 0 := bp.ne'
    field_simp [rb, Zp.ne']
    unfold centerBase
    ring
  change y/v = Z * Φ 0 ((((a/Z)^3)-c) * centerNode c r + 1)
  rw [← ex, cube_root_eq (div_pos (div_pos yp vp) Zp)]
  field_simp [Zp.ne']

private theorem centerBase_pos {c r : ℝ} (cp : 0 < c) (c1 : c ≤ 1) (r0 : 0 ≤ r) :
    0 < centerBase c r := by
  unfold centerBase
  nlinarith only [cp, mul_nonneg r0 (sub_nonneg.mpr c1)]

private theorem node_le {c r : ℝ} (cp : 0 < c) (c1 : c ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    centerNode c r ∈ Icc (0:ℝ) c⁻¹ := by
  have bp := centerBase_pos cp c1 hr.1
  unfold centerNode
  refine ⟨div_nonneg (sub_nonneg.mpr hr.2) bp.le, ?_⟩
  rw [← one_div]
  exact (div_le_div_iff₀ bp cp).mpr (by unfold centerBase; linarith only [hr.1])

private theorem zeroBase_pos {g : Grid ℝ} (hg : SortedRootGrid g) (i : Fin 8) :
    0 < centerBase 0 (key g (cell i.castSucc).1 (cell i.castSucc).2) := by
  have h : 0 < key g (cell i.castSucc).1 (cell i.castSucc).2 := by
    by_cases hz : cell i.castSucc = (2,2)
    · rw [hz, top_key hg]
      exact zero_lt_one
    · exact (key_range hg (cell_short_ne i) hz).1
  simpa [centerBase] using h

/-- The exact zero-center margin on an arbitrary full grid. The only real
shape bound is an upper bound on the seven nonzero Newton nodes. -/
theorem grid_original_margin {g : Grid ℝ} (hg : SortedRootGrid g) {M δ : ℝ}
    (cap : ∀ i : Fin 8, nodes g 0 i.castSucc ≤ M)
    (gate : constant 7 * M^28 * (g 0 0)^85 < (g 2 2)^((76:ℝ)-δ)) :
    let x := fun i : Fin 8 => nodes g 0 i.castSucc
    let y := fun i : Fin 8 => values g 0 i.castSucc
    (g 0 0 * (∏ j, |scaledNewton x y j|)) / (g 2 2)^9 < (g 2 2)^(-(9+δ)) := by
  have ip : Function.Injective (fun i : Fin 8 => nodes g 0 i.castSucc) := by
    intro i j e
    by_contra hn
    have hc : cell i.castSucc ≠ cell j.castSucc := fun ec => hn (Fin.castSucc_injective 8 (cell_inj ec))
    exact key_distinct hg hc (node_injOn (zeroBase_pos hg i) (zeroBase_pos hg j) e)
  have nonneg (i : Fin 8) : 0 ≤ nodes g 0 i.castSucc :=
    div_nonneg (sub_nonneg.mpr (full_key_range hg _).2) (zeroBase_pos hg i).le
  have M0 : 0 ≤ M := (nonneg 0).trans (cap 0)
  exact original_margin M0 (hg.2.1 2 2) (hg.2.1 0 0) ip (fun i => ⟨nonneg i,cap i⟩)
    (node0 hg 0) (fun i => by
      simpa only [sub_zero] using centered_value hg 0 i.castSucc (zeroBase_pos hg i)) gate

/-- Exponent 76/85 with an explicit budget for the node constant. -/
theorem grid_exponent_margin {g : Grid ℝ} (hg : SortedRootGrid g) {M ε δ : ℝ}
    (cap : ∀ i : Fin 8, nodes g 0 i.castSucc ≤ M)
    (anchor : g 0 0 ≤ (g 2 2)^((76:ℝ)/85-ε))
    (budget : constant 7 * M^28 < (g 2 2)^(85*ε-δ)) :
    let x := fun i : Fin 8 => nodes g 0 i.castSucc
    let y := fun i : Fin 8 => values g 0 i.castSucc
    (g 0 0 * (∏ j, |scaledNewton x y j|)) / (g 2 2)^9 < (g 2 2)^(-(9+δ)) := by
  let Z := g 2 2
  let a := g 0 0
  have Zp : 0 < Z := hg.2.1 2 2
  have ap : 0 < a := hg.2.1 0 0
  apply grid_original_margin hg cap
  have p : a ^ 85 ≤ Z ^ (76-85*ε) := calc
    _ ≤ (Z ^ ((76:ℝ)/85-ε)) ^ (85:ℕ) := pow_le_pow_left₀ ap.le anchor 85
    _ = _ := by
      rw [← Real.rpow_natCast (Z ^ ((76:ℝ)/85-ε)) 85, ← Real.rpow_mul Zp.le]
      congr 1
      push_cast
      ring
  calc
    _ < Z^(85*ε-δ)*a^85 := mul_lt_mul_of_pos_right budget (pow_pos ap _)
    _ ≤ Z^(85*ε-δ)*Z^(76-85*ε) := mul_le_mul_of_nonneg_left p (Real.rpow_nonneg Zp.le _)
    _ = _ := by
      rw [← Real.rpow_add Zp]
      congr 1
      ring

private theorem phi_half_bound {j : ℕ} (jp : 0 < j) (j8 : j ≤ 8) {s : ℝ}
    (hs : 1/2 ≤ s) : |Φ j s| ≤ (256:ℝ) * |P j| := by
  have h8 : (j:ℝ) ≤ 8 := by exact_mod_cast j8
  have hpow : (1/2:ℝ)^((1:ℝ)/3-(j:ℝ)) ≤ 256 := calc
    _ ≤ (1/2:ℝ)^(-8:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = _ := by
      rw [Real.rpow_neg (by norm_num), show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
  exact (phi_bound (by norm_num) hs jp).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpow (abs_nonneg (P j)))

private theorem centered_controls {g : Grid ℝ} (hg : SortedRootGrid g) {c : ℝ}
    (cp : 0 < c) (c1 : c ≤ 1) (near : |(g 0 0 / g 2 2)^3-c| ≤ c/2) :
    let t := (g 0 0 / g 2 2)^3-c
    Function.Injective (nodes g c) ∧ (∀ i, nodes g c i ∈ Icc (0:ℝ) c⁻¹) ∧
      (∀ u ∈ Icc (0:ℝ) c⁻¹, 1/2 ≤ t*u+1) ∧
      ∀ i, values g c i = g 2 2 * Φ 0 (t * nodes g c i + 1) := by
  let t := (g 0 0 / g 2 2)^3-c
  have bp (i : Fin 9) : 0 < centerBase c (key g (cell i).1 (cell i).2) :=
    centerBase_pos cp c1 (full_key_range hg _).1
  have ip : Function.Injective (nodes g c) := by
    intro i j e
    by_contra hn
    exact key_distinct hg (fun ec => hn (cell_inj ec)) (node_injOn (bp i) (bp j) e)
  have nd (i : Fin 9) : nodes g c i ∈ Icc (0:ℝ) c⁻¹ :=
    node_le cp c1 (full_key_range hg _)
  have near' : |t| ≤ c/2 := near
  have base (u : ℝ) (hu : u ∈ Icc (0:ℝ) c⁻¹) : 1/2 ≤ t*u+1 := by
    have e : |t*u| ≤ 1/2 := calc
      _ = |t| * u := by rw [abs_mul, abs_of_nonneg hu.1]
      _ ≤ (c/2)*c⁻¹ := mul_le_mul near' hu.2 hu.1 (by positivity)
      _ = _ := by field_simp [cp.ne']
    linarith only [(abs_le.mp e).1]
  exact ⟨ip, nd, base, fun i => centered_value hg c i (bp i)⟩

/-- On the positive-centered chart the parameter is the distance from the
center, and the nine orders are 0 through 8. -/
theorem grid_centered_product {g : Grid ℝ} (hg : SortedRootGrid g) {c : ℝ}
    (cp : 0 < c) (c1 : c ≤ 1)
    (near : |(g 0 0 / g 2 2)^3-c| ≤ c/2) :
    (∏ j, |scaledNewton (nodes g c) (values g c) j|) / (g 2 2)^9 ≤
      constant 8 * (256:ℝ)^8 * (|(g 0 0 / g 2 2)^3-c| / c)^36 := by
  let t := (g 0 0 / g 2 2)^3-c
  have Zp := hg.2.1 2 2
  obtain ⟨ip, nd, base, vals⟩ := centered_controls hg cp c1 near
  have der (j : Fin 9) (jn : j ≠ 0) (u : ℝ) (hu : u ∈ Icc (0:ℝ) c⁻¹) :
      |Φ j.val (t*u+1)| ≤ 256 * |P j.val| :=
    phi_half_bound (Nat.pos_of_ne_zero (fun e => jn (Fin.ext e))) (by omega) (base u hu)
  have h := newton_product (N := 8) (inv_nonneg.mpr cp.le) Zp
    ip nd (fun u hu => (by norm_num : (0:ℝ) < 1/2).trans_le (base u hu))
    vals (node0 hg c) der
  have exp : (∑ j : Fin 9, j.val) = 36 := by decide +kernel
  change _ ≤ constant 8 * (256:ℝ)^8 * (g 2 2)^9 *
    (c⁻¹ * |t|)^(∑ j : Fin 9, j.val) at h
  rw [exp, mul_comm c⁻¹, ← div_eq_mul_inv] at h
  apply (div_le_iff₀ (pow_pos Zp 9)).mpr
  exact h.trans_eq (by ring)

noncomputable def lastConstant : ℝ := |P 8| / (Nat.factorial 8 : ℝ) * 256

/-- The order-eight form is nonzero away from the center and has the
eighth-power error needed for the rational-height obstruction. -/
theorem grid_centered_last {g : Grid ℝ} (hg : SortedRootGrid g) {c : ℝ}
    (cp : 0 < c) (c1 : c ≤ 1) (near : |(g 0 0 / g 2 2)^3-c| ≤ c/2)
    (different : (g 0 0 / g 2 2)^3 ≠ c) :
    let v := scaledNewton (nodes g c) (values g c) (8:Fin 9)
    v ≠ 0 ∧ |v| ≤ lastConstant * g 2 2 * (|(g 0 0 / g 2 2)^3-c|/c)^8 := by
  let t := (g 0 0 / g 2 2)^3-c
  have Zp := hg.2.1 2 2
  obtain ⟨ip, nd, base, vals⟩ := centered_controls hg cp c1 near
  have bp (u : ℝ) (hu : u ∈ Icc (0:ℝ) c⁻¹) : 0 < t*u+1 :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (base u hu)
  obtain ⟨u, hu, eq⟩ := newton_cube ip nd bp vals (8:Fin 9)
  have f : Φ 8 (t*u+1) ≠ 0 := by
    unfold Φ
    exact mul_ne_zero (by norm_num [P]) (Real.rpow_pos_of_pos (bp u hu) _).ne'
  have r : newton (nodes g c) (values g c) 8 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at eq
    exact (mul_ne_zero (mul_ne_zero Zp.ne' (pow_ne_zero _ (sub_ne_zero.mpr different))) f) eq.symm
  refine ⟨mul_ne_zero (leadDen_ne ip _) r, ?_⟩
  have est := scaled_estimate (inv_nonneg.mpr cp.le) Zp ip nd bp vals (8:Fin 9)
    (fun u hu => phi_half_bound (by decide : 0 < 8) (by decide : 8 ≤ 8) (base u hu))
  change |scaledNewton (nodes g c) (values g c) 8| ≤
    lastConstant * g 2 2 * (c⁻¹ * |t|)^8 at est
  rwa [mul_comm c⁻¹, ← div_eq_mul_inv] at est

/-- A nonzero rational form of an integral vector has a nonzero integral
value after rescaling to integer coefficients. This version accepts that
rescaling as a certificate and keeps the primitive coefficient height explicit. -/
theorem rational_center_height {g : Grid ℝ} (hg : SortedRootGrid g) {c W H d : ℝ}
    (cp : 0 < c) (c1 : c ≤ 1) (near : |(g 0 0 / g 2 2)^3-c| ≤ c/2)
    (different : (g 0 0 / g 2 2)^3 ≠ c)
    (coeff : 1 ≤ W) (height : H = |d| * W) (dn : d ≠ 0)
    (integral : ∃ k : ℤ, d * scaledNewton (nodes g c) (values g c) (8:Fin 9) = k) :
    1 ≤ H * (lastConstant * g 2 2 * (|(g 0 0 / g 2 2)^3-c|/c)^8) := by
  obtain ⟨nz, est⟩ := grid_centered_last hg cp c1 near different
  obtain ⟨k, hk⟩ := integral
  have kn : k ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hk
    exact mul_ne_zero dn nz hk
  have kp : (0:ℤ) < |k| := abs_pos.mpr kn
  have k1 : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| from by omega)
  have dH : |d| ≤ H := by
    rw [height]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left coeff (abs_nonneg d)
  rw [← hk, abs_mul] at k1
  exact k1.trans (mul_le_mul dH est (abs_nonneg _) ((abs_nonneg d).trans dH))

/-- A finite collection of real centers leaves a positive gap on an interval. -/
theorem finite_centers_gap (S : Finset ℝ) {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Ioo a b, ∃ ε > 0, ∀ c ∈ S, ε ≤ |t-c| := by
  classical
  obtain ⟨t, ht, out⟩ := (Set.Ioo_infinite ab).exists_notMem_finset S
  refine ⟨t, ht, ?_⟩
  by_cases empty : S = ∅
  · subst S
    exact ⟨1, zero_lt_one, by simp⟩
  let A := S.image (fun c => |t-c|)
  have An : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image _
  refine ⟨A.min' An, ?_, ?_⟩
  · obtain ⟨c, hc, eq⟩ := Finset.mem_image.mp (A.min'_mem An)
    rw [← eq]
    exact abs_pos.mpr (sub_ne_zero.mpr (fun z => out (z ▸ hc)))
  · intro c hc
    exact A.min'_le _ (Finset.mem_image_of_mem _ hc)

#print axioms divided_mvt
#print axioms newton_cube
#print axioms scaledNewton_diagonal
#print axioms newton_product
#print axioms original_product
#print axioms original_margin
#print axioms centered_value
#print axioms grid_original_margin
#print axioms grid_centered_product
#print axioms grid_exponent_margin
#print axioms grid_centered_last
#print axioms rational_center_height
#print axioms finite_centers_gap

end OMA.SemiMagicCubes.WholeSquareCenterNewton
