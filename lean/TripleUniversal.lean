import SuppliedShapeTriples
import CubeProgressions

/-!
# Exactly the non-progression triples are realizable

`ShapeTranslate.Realizable D`: one positive base (the value at offset `0`) and one positive scale
make every offset of `D` a positive rational cube.

* `realizable_iff`: for rationals `d₁ < d₂ < d₃` of any sign,
  `Realizable {d₁, d₂, d₃} ↔ d₁ + d₃ ≠ 2 d₂`.
* `ap_not_realizable`: a progression forces `a³ + c³ = 2b³`, which `CubeProgressions` excludes.
* `density`: for coprime `p ≠ q`, the cubic `p a³ + q c³ = (p+q) b³` has rational points with
  `0 < a < b`, `0 < c` and `a/b` arbitrarily close to `1`.  The chain:
  - `gap_point` (from `SuppliedShapeTriples`) is the point `G = (4s, 4w)` on
    `y² = x³ - 432 m²`, with `s = p²+pq+q²`, `w = (p-q)(2p+q)(p+2q)`, `m = pq(p+q)`;
  - `dbl_val`, `chain`: once `3 v₂(x) < v₂(B)`, doubling lowers `v₂(x)` by exactly `2`, so the
    doublings are pairwise distinct (no Nagell–Lutz or torsion theory needed);
    `start_point`: `G` or its double satisfies the hypothesis;
  - `far_point`: infinitely many distinct points of `y² = x³ + B`, `B ≤ -1`, give points with
    arbitrarily large `x` and `y > 0` (pigeonhole on a grid plus one chord);
  - `phi_on`, `near_base`: the explicit quadratic map `phiA, phiB, phiC` sends such points to
    the cubic, near `(1 : 1 : 1)` on the side `a < b`.
-/

namespace OMA.SemiMagicCubes.TripleUniversal

open ShapeTranslate

/-! ### Progressions -/

/-- A three-term progression of offsets is never realizable. -/
theorem ap_not_realizable {d1 d2 d3 : ℚ} (h12 : d1 < d2) (h23 : d2 < d3)
    (hap : d1 + d3 = 2 * d2) : ¬ Realizable {d1, d2, d3} := by
  rintro ⟨base, L, -, hL, hD⟩
  obtain ⟨a, ha, ea⟩ := hD d1 (by simp)
  obtain ⟨b, hb, eb⟩ := hD d2 (by simp)
  obtain ⟨c, hc, ec⟩ := hD d3 (by simp)
  have hab : a < b := lt_of_pow_lt_pow_left₀ 3 hb.le (by rw [ea, eb]; nlinarith)
  have hbc : b < c := lt_of_pow_lt_pow_left₀ 3 hc.le (by rw [eb, ec]; nlinarith)
  exact CubeProgressions.no_positive_rational_cube_progression ha hab hbc
    (by rw [ea, eb, ec]; linear_combination L * hap)

/-! ### Tangent and chord on `y² = x³ + B` -/

/-- The tangent of slope `l` at `(x, y)` meets the curve again at `(l² - 2x, y + l(l² - 3x))`. -/
theorem tangent_point {B x y l : ℚ} (h : y ^ 2 = x ^ 3 + B) (hl : l * (2 * y) = 3 * x ^ 2) :
    (y + l * (l ^ 2 - 3 * x)) ^ 2 = (l ^ 2 - 2 * x) ^ 3 + B := by
  linear_combination h + (l ^ 2 - 3 * x) * hl

/-- The chord through `(x₁, y₁)` and `(x₂, y₂)` meets the curve again at
`(l² - x₁ - x₂, y₁ + l(l² - 2x₁ - x₂))`. -/
theorem chord_point {B x1 y1 x2 y2 l : ℚ} (h1 : y1 ^ 2 = x1 ^ 3 + B)
    (h2 : y2 ^ 2 = x2 ^ 3 + B) (hx : x1 ≠ x2) (hl : l * (x1 - x2) = y1 - y2) :
    (y1 + l * (l ^ 2 - 2 * x1 - x2)) ^ 2 = (l ^ 2 - x1 - x2) ^ 3 + B := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  linear_combination (l ^ 2 - x1 - x2 - x2) * h1 - (l ^ 2 - x1 - x2 - x1) * h2
    + (l ^ 2 - x1 - x2 - x1) * (2 * y2 - (l * (x1 - x2) - (y1 - y2))) * hl

/-! ### Two-adic doubling chain -/

/-- Tangent doubling in coordinates (the point `-2P`, which suffices here). -/
noncomputable def dbl (P : ℚ × ℚ) : ℚ × ℚ :=
  ((3 * P.1 ^ 2 / (2 * P.2)) ^ 2 - 2 * P.1,
    P.2 + 3 * P.1 ^ 2 / (2 * P.2) * ((3 * P.1 ^ 2 / (2 * P.2)) ^ 2 - 3 * P.1))

theorem dbl_on {B : ℚ} {P : ℚ × ℚ} (h : P.2 ^ 2 = P.1 ^ 3 + B) (hy : P.2 ≠ 0) :
    (dbl P).2 ^ 2 = (dbl P).1 ^ 3 + B :=
  tangent_point h (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy))

theorem dbl_mul {B : ℚ} {P : ℚ × ℚ} (h : P.2 ^ 2 = P.1 ^ 3 + B) (hy : P.2 ≠ 0) :
    (dbl P).1 * (4 * P.2 ^ 2) = P.1 ^ 4 - 8 * B * P.1 := by
  have hl : 3 * P.1 ^ 2 / (2 * P.2) * (2 * P.2) = 3 * P.1 ^ 2 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy)
  simp only [dbl]
  linear_combination (2 * (3 * P.1 ^ 2 / (2 * P.2)) * P.2 + 3 * P.1 ^ 2) * hl - 8 * P.1 * h

local notation "v" => padicValRat 2

theorem v_two : v (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

theorem v_two_pow (k : ℕ) : v ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, v_two]; ring

/-- Once `3 v₂(x) < v₂(B)`, doubling lowers `v₂(x)` by exactly two. -/
theorem dbl_val {B : ℚ} {P : ℚ × ℚ} (hB : B ≠ 0) (h : P.2 ^ 2 = P.1 ^ 3 + B) (hx : P.1 ≠ 0)
    (hv : 3 * v P.1 < v B) :
    P.2 ≠ 0 ∧ (dbl P).1 ≠ 0 ∧ v (dbl P).1 = v P.1 - 2 := by
  have hx3 : P.1 ^ 3 ≠ 0 := pow_ne_zero _ hx
  have v3 : v (P.1 ^ 3) = 3 * v P.1 := by rw [padicValRat.pow]; norm_num
  have v4 : v (P.1 ^ 4) = 4 * v P.1 := by rw [padicValRat.pow]; norm_num
  have hsum : P.1 ^ 3 + B ≠ 0 := by
    intro h0
    have : B = -P.1 ^ 3 := by linarith
    rw [this, padicValRat.neg, v3] at hv
    exact lt_irrefl _ hv
  have hy : P.2 ≠ 0 := by
    intro hy0
    rw [hy0] at h
    exact hsum (by simpa using h.symm)
  have vy : v (P.2 ^ 2) = 3 * v P.1 := by
    rw [h, padicValRat.add_eq_of_lt hsum hx3 hB (by rw [v3]; exact hv), v3]
  have h8 : (8 : ℚ) = 2 ^ 3 := by norm_num
  have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
  have v8 : v (-8 * B * P.1) = 3 + v B + v P.1 := by
    rw [neg_mul, neg_mul, padicValRat.neg, padicValRat.mul (by positivity) hx,
      padicValRat.mul (by norm_num) hB, h8, v_two_pow]
    norm_num
  have hlt : v (P.1 ^ 4) < v (-8 * B * P.1) := by rw [v4, v8]; linarith
  have h8B : -8 * B * P.1 ≠ 0 := by
    have : (-8 : ℚ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero this hB) hx
  have hnum : P.1 ^ 4 + -8 * B * P.1 ≠ 0 := by
    intro h0
    have e : P.1 ^ 4 = -(-8 * B * P.1) := by linarith
    have := congrArg (padicValRat 2) e
    rw [padicValRat.neg] at this
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have vnum : v (P.1 ^ 4 - 8 * B * P.1) = 4 * v P.1 := by
    have : P.1 ^ 4 - 8 * B * P.1 = P.1 ^ 4 + -8 * B * P.1 := by ring
    rw [this, padicValRat.add_eq_of_lt hnum (pow_ne_zero _ hx) h8B hlt, v4]
  have key := dbl_mul h hy
  have hden : 4 * P.2 ^ 2 ≠ 0 := by positivity
  have hx' : (dbl P).1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact hnum (by linear_combination -key)
  refine ⟨hy, hx', ?_⟩
  have := congrArg (padicValRat 2) key
  rw [padicValRat.mul hx' hden, padicValRat.mul (by norm_num) (pow_ne_zero _ hy), vy, h4,
    v_two_pow, vnum] at this
  push_cast at this
  linarith

/-- The doubling chain: every iterate stays on the curve and `v₂(x)` drops by two each time. -/
theorem chain {B : ℚ} (hB : B ≠ 0) {P : ℚ × ℚ} (h : P.2 ^ 2 = P.1 ^ 3 + B) (hx : P.1 ≠ 0)
    (hv : 3 * v P.1 < v B) (j : ℕ) :
    (dbl^[j] P).2 ^ 2 = (dbl^[j] P).1 ^ 3 + B ∧ (dbl^[j] P).1 ≠ 0 ∧
      v (dbl^[j] P).1 = v P.1 - 2 * j := by
  induction j with
  | zero => simpa using ⟨h, hx⟩
  | succ j ih =>
    obtain ⟨hj, hxj, hvj⟩ := ih
    have hv' : 3 * v (dbl^[j] P).1 < v B := by rw [hvj]; linarith
    obtain ⟨hy, hx', hval⟩ := dbl_val hB hj hxj hv'
    rw [Function.iterate_succ_apply']
    refine ⟨dbl_on hj hy, hx', ?_⟩
    rw [hval, hvj]; push_cast; ring

theorem chain_injective {B : ℚ} (hB : B ≠ 0) {P : ℚ × ℚ} (h : P.2 ^ 2 = P.1 ^ 3 + B)
    (hx : P.1 ≠ 0) (hv : 3 * v P.1 < v B) {j k : ℕ} (hjk : j ≠ k) :
    (dbl^[j] P).1 ≠ (dbl^[k] P).1 := by
  intro e
  have := congrArg (padicValRat 2) e
  rw [(chain hB h hx hv j).2.2, (chain hB h hx hv k).2.2] at this
  have : (j : ℤ) = k := by linarith
  exact hjk (by exact_mod_cast this)

/-! ### Points far out on the curve -/

theorem one_le_x {B x y : ℚ} (hB : B ≤ -1) (h : y ^ 2 = x ^ 3 + B) : 1 ≤ x := by
  by_contra hx
  push Not at hx
  nlinarith [sq_nonneg y, sq_nonneg (x + 1 / 2)]

/-- Infinitely many distinct points give points with arbitrarily large `x` and `y > 0`. -/
theorem far_point {B : ℚ} (hB : B ≤ -1) (Q : ℕ → ℚ × ℚ)
    (hQ : ∀ j, (Q j).2 ^ 2 = (Q j).1 ^ 3 + B) (hinj : ∀ j k, j ≠ k → (Q j).1 ≠ (Q k).1)
    (M : ℚ) : ∃ x y : ℚ, y ^ 2 = x ^ 3 + B ∧ M < x ∧ 0 < y := by
  set M' := max M (-B) with hM'
  have hM1 : 1 ≤ M' := le_trans (by linarith) (le_max_right M (-B))
  -- a far point has `y ≠ 0`; take `|y|`
  have out : ∀ x y : ℚ, y ^ 2 = x ^ 3 + B → M' < x → ∃ x y : ℚ, y ^ 2 = x ^ 3 + B ∧ M < x ∧ 0 < y := by
    intro x y hxy hx
    have h1 := one_le_x hB hxy
    have hBx : -B < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx3 : x ≤ x ^ 3 := by
      have : 1 ≤ x ^ 2 := by nlinarith
      nlinarith
    have hy : y ≠ 0 := by
      intro hy0
      rw [hy0] at hxy
      linarith [sq_nonneg (0 : ℚ)]
    exact ⟨x, |y|, by rw [sq_abs]; exact hxy, lt_of_le_of_lt (le_max_left _ _) hx, abs_pos.mpr hy⟩
  by_cases hfar : ∃ j, M' < (Q j).1
  · obtain ⟨j, hj⟩ := hfar
    exact out _ _ (hQ j) hj
  push Not at hfar
  -- grid of mesh `1/K`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 * M' + |M| + 1 ≤ K := ⟨⌈3 * M' + |M| + 1⌉₊, Nat.le_ceil _⟩
  have hK1 : (1 : ℚ) ≤ K := le_trans (by linarith [abs_nonneg M]) hK
  have hK0 : (0 : ℚ) < K := by linarith
  set Y := M' ^ 3 + 1
  have hx1 : ∀ j, 1 ≤ (Q j).1 := fun j => one_le_x hB (hQ j)
  have hyb : ∀ j, |(Q j).2| ≤ Y := by
    intro j
    have hy2 : (Q j).2 ^ 2 ≤ M' ^ 3 := by
      rw [hQ j]
      have := pow_le_pow_left₀ (by linarith [hx1 j]) (hfar j) 3
      linarith
    rcases le_or_gt |(Q j).2| 1 with h | h
    · have : 0 ≤ M' ^ 3 := by positivity
      linarith
    · have : |(Q j).2| ≤ (Q j).2 ^ 2 := by
        rw [← sq_abs]; nlinarith
      linarith
  let f : ℕ → ℤ × ℤ := fun j => (⌊(Q j).1 * K⌋, ⌊(Q j).2 * K⌋)
  let t : Set (ℤ × ℤ) := Set.Icc 0 ⌈M' * K⌉ ×ˢ Set.Icc (-⌈Y * K⌉) ⌈Y * K⌉
  have hf : ∀ j, f j ∈ t := by
    intro j
    have hyj := abs_le.mp (hyb j)
    refine ⟨⟨Int.floor_nonneg.mpr (by nlinarith [hx1 j]), ?_⟩, ?_, ?_⟩
    · exact (Int.floor_le_floor (mul_le_mul_of_nonneg_right (hfar j) hK0.le)).trans
        (Int.floor_le_ceil _)
    · have h := Int.floor_le_floor (mul_le_mul_of_nonneg_right hyj.1 hK0.le)
      rwa [neg_mul, Int.floor_neg] at h
    · exact (Int.floor_le_floor (mul_le_mul_of_nonneg_right hyj.2 hK0.le)).trans
        (Int.floor_le_ceil _)
  have ht : t.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  obtain ⟨j, k, hjk, hcell⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hf ht
  simp only [f, Prod.mk.injEq] at hcell
  have dx := Int.abs_sub_lt_one_of_floor_eq_floor hcell.1
  have dy := Int.abs_sub_lt_one_of_floor_eq_floor hcell.2
  rw [← sub_mul, abs_mul, abs_of_pos hK0] at dx dy
  have hj1 := hQ j
  have hk1 := hQ k
  have hxj := hx1 j
  have hxk := hx1 k
  have hfj := hfar j
  have hfk := hfar k
  set x1 := (Q j).1
  set y1 := (Q j).2
  set x2 := (Q k).1
  set y2 := (Q k).2
  have hx12 : x1 ≠ x2 := hinj j k hjk.ne
  have hy12 : y1 ≠ y2 := by
    intro e
    have : x1 ^ 3 = x2 ^ 3 := by rw [← sub_eq_zero]; linear_combination hk1 - hj1 + (y1 + y2) * e
    exact hx12 ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective this)
  have h2 : (-y2) ^ 2 = x2 ^ 3 + B := by rw [neg_sq]; exact hk1
  set l := (y1 - -y2) / (x1 - x2)
  have hl : l * (x1 - x2) = y1 - -y2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx12)
  have hS : l * (y1 - y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx12)
    linear_combination (y1 - y2) * hl + hj1 - hk1
  have hS3 : 3 ≤ x1 ^ 2 + x1 * x2 + x2 ^ 2 := by nlinarith
  have hlK : 3 * K < |l| := by
    have e : |l| * |y1 - y2| = x1 ^ 2 + x1 * x2 + x2 ^ 2 := by
      rw [← abs_mul, hS]; exact abs_of_pos (by linarith)
    have hlpos : 0 < |l| := by
      rcases (abs_nonneg l).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at e; linarith
    calc 3 * (K : ℚ) ≤ (x1 ^ 2 + x1 * x2 + x2 ^ 2) * K := by nlinarith
      _ = |l| * (|y1 - y2| * K) := by rw [← e]; ring
      _ < |l| * 1 := mul_lt_mul_of_pos_left dy hlpos
      _ = |l| := mul_one _
  have hl2 : (K : ℚ) ^ 2 < l ^ 2 := by
    rw [← sq_abs l]; nlinarith
  refine out _ _ (chord_point hj1 h2 hx12 hl) ?_
  have hK2 : (K : ℚ) ≤ K ^ 2 := by nlinarith
  linarith [abs_nonneg M]

/-! ### The map to the cubic -/

/-- The map `(x, y) ↦ (a : b : c)` from `y² = x³ - 432 (pq(p+q))²` to
`p a³ + q c³ = (p+q) b³`; it sends the point at infinity to `(1 : 1 : 1)`. -/
def phiA (p q x y : ℚ) : ℚ :=
  x ^ 2 - 12 * q * (p + q) * x - 2 * (p + 2 * q) * y + 72 * p ^ 2 * q * (p + q)

def phiB (p q x y : ℚ) : ℚ :=
  x ^ 2 + 12 * p * q * x + 2 * (q - p) * y - 72 * p * q * (p + q) ^ 2

def phiC (p q x y : ℚ) : ℚ :=
  x ^ 2 - 12 * p * (p + q) * x + 2 * (2 * p + q) * y + 72 * p * q ^ 2 * (p + q)

theorem phi_on {p q x y : ℚ} (h : y ^ 2 = x ^ 3 - 432 * (p * q * (p + q)) ^ 2) :
    p * phiA p q x y ^ 3 + q * phiC p q x y ^ 3 = (p + q) * phiB p q x y ^ 3 := by
  unfold phiA phiB phiC
  linear_combination (108 * p * q * (p + q) * (x - 4 * (p ^ 2 + p * q + q ^ 2)) ^ 2) * h

/-- `A x² + B₁ x + B₂ y + B₀ > 0` for large `x`, when `0 ≤ y` and `y² ≤ x³`. -/
theorem eventually_pos (A B1 B2 B0 : ℚ) (hA : 0 < A) :
    ∃ N : ℚ, ∀ x y : ℚ, N ≤ x → 0 ≤ y → y ^ 2 ≤ x ^ 3 →
      0 < A * x ^ 2 + B1 * x + B2 * y + B0 := by
  refine ⟨1 + 4 * |B1| / A + 4 * |B0| / A + (4 * |B2| / A) ^ 2, fun x y hx hy hxy => ?_⟩
  have u1 : 0 ≤ 4 * |B1| / A := by positivity
  have u0 : 0 ≤ 4 * |B0| / A := by positivity
  have u2 : 0 ≤ (4 * |B2| / A) ^ 2 := by positivity
  have h1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have e1 : |B1| ≤ A * x / 4 := by
    have : 4 * |B1| / A ≤ x := by linarith
    rw [div_le_iff₀ hA] at this; linarith
  have e0 : |B0| ≤ A * x / 4 := by
    have : 4 * |B0| / A ≤ x := by linarith
    rw [div_le_iff₀ hA] at this; linarith
  have e2 : |B2| * y ≤ A / 4 * x ^ 2 := by
    have hw : (4 * |B2| / A) ^ 2 ≤ x := by linarith
    have hw' : 16 * B2 ^ 2 ≤ x * A ^ 2 := by
      have : (4 * |B2| / A) ^ 2 = 16 * B2 ^ 2 / A ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]; norm_num
      rw [this, div_le_iff₀ (by positivity)] at hw
      exact hw
    have hsq : (|B2| * y) ^ 2 ≤ (A / 4 * x ^ 2) ^ 2 := by
      calc (|B2| * y) ^ 2 = B2 ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ B2 ^ 2 * x ^ 3 := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
        _ ≤ (A / 4 * x ^ 2) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hw' (pow_nonneg hx0 3)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have f1 : -(|B1| * x) ≤ B1 * x := by
    have := neg_abs_le B1; nlinarith
  have f0 : -|B0| ≤ B0 := neg_abs_le B0
  have f2 : -(|B2| * y) ≤ B2 * y := by
    have := neg_abs_le B2; nlinarith
  have g1 : |B1| * x ≤ A * x / 4 * x := mul_le_mul_of_nonneg_right e1 hx0
  have g0 : A * x ≤ A * x ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hA.le hx0) (sub_nonneg.mpr h1)]
  have g2 : 0 < A * x ^ 2 := by positivity
  nlinarith

/-- Near the point at infinity, with `y > 0`, the map lands in `0 < a < b`, `0 < c`, and
`b - a < ε b`. -/
theorem near_base {p q ε : ℚ} (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) :
    ∃ N : ℚ, ∀ x y : ℚ, y ^ 2 = x ^ 3 - 432 * (p * q * (p + q)) ^ 2 → N ≤ x → 0 < y →
      0 < phiA p q x y ∧ phiA p q x y < phiB p q x y ∧
        phiB p q x y - phiA p q x y < ε * phiB p q x y ∧ 0 < phiC p q x y := by
  obtain ⟨N1, h1⟩ := eventually_pos 1 (-12 * q * (p + q)) (-2 * (p + 2 * q))
    (72 * p ^ 2 * q * (p + q)) one_pos
  obtain ⟨N2, h2⟩ := eventually_pos 1 (-12 * p * (p + q)) (2 * (2 * p + q))
    (72 * p * q ^ 2 * (p + q)) one_pos
  obtain ⟨N3, h3⟩ := eventually_pos ε (12 * ε * p * q - 6 * q * (4 * p + 2 * q))
    (2 * ε * (q - p) - 6 * q) (-72 * ε * p * q * (p + q) ^ 2 + 72 * p * q * (p + q) * (2 * p + q)) hε
  refine ⟨max (max N1 N2) (max N3 (6 * p * (p + q) + 1)), fun x y hxy hx hy => ?_⟩
  have hN1 : N1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hN2 : N2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hN3 : N3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hN4 : 6 * p * (p + q) + 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hy2 : y ^ 2 ≤ x ^ 3 := by rw [hxy]; nlinarith [sq_nonneg (p * q * (p + q))]
  have ha := h1 x y hN1 hy.le hy2
  have hc := h2 x y hN2 hy.le hy2
  have hd := h3 x y hN3 hy.le hy2
  have hba : phiB p q x y - phiA p q x y =
      6 * q * ((4 * p + 2 * q) * x + y - 12 * p * (p + q) * (2 * p + q)) := by
    unfold phiA phiB; ring
  have hD : 0 < (4 * p + 2 * q) * x + y - 12 * p * (p + q) * (2 * p + q) := by
    nlinarith [mul_le_mul_of_nonneg_left hN4 (by positivity : (0 : ℚ) ≤ 4 * p + 2 * q)]
  refine ⟨by unfold phiA; linarith, ?_, ?_, by unfold phiC; linarith⟩
  · have := mul_pos (mul_pos (by norm_num : (0 : ℚ) < 6) hq) hD
    linarith
  · unfold phiA phiB; linarith

/-! ### A start for the doubling chain -/

theorem zmod2_odd : ∀ a b : ZMod 2, ¬ (a = 0 ∧ b = 0) → a ^ 2 + a * b + b ^ 2 ≠ 0 := by decide

theorem zmod4_w : ∀ a b : ZMod 4, a * b * (a + b) ≠ 0 → (a - b) * (2 * a + b) * (a + 2 * b) = 0 := by
  decide

theorem v_int (z : ℤ) : v (z : ℚ) = padicValInt 2 z := padicValRat.of_int

theorem two_le_v {z : ℤ} (hz : z ≠ 0) (h : (4 : ℤ) ∣ z) : 2 ≤ v (z : ℚ) := by
  rw [v_int]
  rcases (padicValInt_dvd_iff (p := 2) 2 z).mp (by norm_num; exact h) with h0 | h2
  · exact absurd h0 hz
  · exact_mod_cast h2

theorem v_le_one {z : ℤ} (h : ¬ (4 : ℤ) ∣ z) : v (z : ℚ) ≤ 1 := by
  rw [v_int]
  by_contra hc
  push Not at hc
  apply h
  have h2 : 2 ≤ padicValInt 2 z := by exact_mod_cast hc
  have := (padicValInt_dvd_iff (p := 2) 2 z).mpr (Or.inr h2)
  norm_num at this
  exact this

theorem v_odd {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) : v (z : ℚ) = 0 := by
  rw [v_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast h)]; rfl

/-- The point `G = (4s, 4w)` or its double starts a doubling chain. -/
theorem start_point {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hcop : p.Coprime q) :
    ∃ P : ℚ × ℚ, P.2 ^ 2 = P.1 ^ 3 + -432 * ((p : ℚ) * q * (p + q)) ^ 2 ∧ P.1 ≠ 0 ∧
      3 * v P.1 < v (-432 * ((p : ℚ) * q * (p + q)) ^ 2) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  set s : ℤ := (p : ℤ) ^ 2 + p * q + q ^ 2 with hs
  set w : ℤ := ((p : ℤ) - q) * (2 * p + q) * (p + 2 * q) with hw
  set m : ℤ := (p : ℤ) * q * (p + q) with hm
  have hmq : (p : ℚ) * q * (p + q) = (m : ℚ) := by rw [hm]; push_cast; ring
  rw [hmq]
  have hs0 : s ≠ 0 := by rw [hs]; nlinarith
  have hm0 : m ≠ 0 := (mul_pos (mul_pos hp' hq') (add_pos hp' hq')).ne'
  have hw0 : w ≠ 0 := by
    rw [hw]
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hpq)) ?_) ?_ <;> positivity
  have hs0' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
  have hm0' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have hw0' : (w : ℚ) ≠ 0 := by exact_mod_cast hw0
  have hnot2 : ¬ ((p : ZMod 2) = 0 ∧ (q : ZMod 2) = 0) := by
    rintro ⟨h1, h2⟩
    rw [ZMod.natCast_eq_zero_iff] at h1 h2
    have := Nat.eq_one_of_dvd_coprimes hcop h1 h2
    norm_num at this
  have hs2 : ¬ (2 : ℤ) ∣ s := by
    have := ZMod.intCast_zmod_eq_zero_iff_dvd s 2
    norm_num at this
    rw [← this, hs]
    push_cast
    exact zmod2_odd _ _ hnot2
  have vs : v (s : ℚ) = 0 := v_odd hs2
  have v4s : v (4 * (s : ℚ)) = 2 := by
    rw [padicValRat.mul (by norm_num) hs0', vs, show (4 : ℚ) = 2 ^ 2 by norm_num, v_two_pow]
    norm_num
  have vB : v (-432 * (m : ℚ) ^ 2) = 4 + 2 * v (m : ℚ) := by
    rw [neg_mul, padicValRat.neg, padicValRat.mul (by norm_num) (pow_ne_zero _ hm0'),
      padicValRat.pow, show (432 : ℚ) = 2 ^ 4 * ((27 : ℤ) : ℚ) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), v_two_pow, v_odd (by decide)]
    push_cast; ring
  have hG : (4 * (w : ℚ)) ^ 2 = (4 * (s : ℚ)) ^ 3 + -432 * (m : ℚ) ^ 2 := by
    have := SuppliedShapeTriples.gap_point (p : ℚ) q
    rw [hw, hs, hm]; push_cast
    linear_combination this
  by_cases h4 : (4 : ℤ) ∣ m
  · refine ⟨(4 * (s : ℚ), 4 * (w : ℚ)), hG, mul_ne_zero (by norm_num) hs0', ?_⟩
    have := two_le_v hm0 h4
    simp only
    rw [v4s, vB]
    linarith
  · -- here `4 ∣ w`
    have hw4 : (4 : ℤ) ∣ w := by
      have e := ZMod.intCast_zmod_eq_zero_iff_dvd w 4
      have em := ZMod.intCast_zmod_eq_zero_iff_dvd m 4
      norm_num at e em
      rw [← e, hw]
      rw [← em, hm] at h4
      push_cast at h4 ⊢
      exact zmod4_w _ _ h4
    have vw := two_le_v hw0 hw4
    have vm := v_le_one h4
    have hy : (4 * (w : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) hw0'
    set G : ℚ × ℚ := (4 * (s : ℚ), 4 * (w : ℚ)) with hGdef
    have key := dbl_mul (P := G) hG hy
    have hrel : (w : ℚ) ^ 2 = 4 * (s : ℚ) ^ 3 - 27 * (m : ℚ) ^ 2 := by linear_combination hG / 16
    have hx' : (dbl G).1 * (w : ℚ) ^ 2 = s * ((w : ℚ) ^ 2 + 243 * (m : ℚ) ^ 2) := by
      simp only [hGdef] at key
      linear_combination key / 64 - (s : ℚ) * hrel
    have hsum : 0 < (w : ℚ) ^ 2 + 243 * (m : ℚ) ^ 2 := by positivity
    have hx0 : (dbl G).1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hx'
      exact (mul_ne_zero hs0' hsum.ne') hx'.symm
    refine ⟨dbl G, dbl_on hG hy, hx0, ?_⟩
    have v243 : v (243 * (m : ℚ) ^ 2) = 2 * v (m : ℚ) := by
      rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hm0'), padicValRat.pow,
        show (243 : ℚ) = ((243 : ℤ) : ℚ) by norm_num, v_odd (by decide)]
      push_cast; ring
    have vw2 : v ((w : ℚ) ^ 2) = 2 * v (w : ℚ) := by rw [padicValRat.pow]; push_cast; ring
    have vsum : v ((w : ℚ) ^ 2 + 243 * (m : ℚ) ^ 2) = 2 * v (m : ℚ) := by
      rw [add_comm, padicValRat.add_eq_of_lt (by linarith) (by positivity)
        (pow_ne_zero _ hw0') (by rw [v243, vw2]; linarith), v243]
    have := congrArg (padicValRat 2) hx'
    rw [padicValRat.mul hx0 (pow_ne_zero _ hw0'), padicValRat.mul hs0' hsum.ne', vw2, vs,
      vsum] at this
    rw [vB]
    have vm0 : 0 ≤ v (m : ℚ) := by rw [v_int]; exact Int.natCast_nonneg _
    linarith

/-! ### Density near `(1 : 1 : 1)` and the classification -/

/-- For coprime `p ≠ q`, rational points of `p a³ + q c³ = (p+q) b³` with `0 < a < b`,
`0 < c` have `a/b` arbitrarily close to `1`. -/
theorem density {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hcop : p.Coprime q)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ a b c : ℚ, 0 < a ∧ a < b ∧ b - a < ε * b ∧ 0 < c ∧
      (p : ℚ) * a ^ 3 + q * c ^ 3 = (p + q) * b ^ 3 := by
  have hm : (1 : ℚ) ≤ (p : ℚ) * q * (p + q) := by
    have : 1 ≤ p * q * (p + q) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hB : -432 * ((p : ℚ) * q * (p + q)) ^ 2 ≤ -1 := by nlinarith
  have hB0 : -432 * ((p : ℚ) * q * (p + q)) ^ 2 ≠ 0 := by linarith
  obtain ⟨P, hP, hx, hv⟩ := start_point hp hq hpq hcop
  obtain ⟨N, hN⟩ := near_base (p := p) (q := q) (by exact_mod_cast hp) (by exact_mod_cast hq) hε
  obtain ⟨x, y, hxy, hx', hy⟩ := far_point hB (fun j => dbl^[j] P)
    (fun j => (chain hB0 hP hx hv j).1) (fun j k hjk => chain_injective hB0 hP hx hv hjk) N
  have hxy' : y ^ 2 = x ^ 3 - 432 * ((p : ℚ) * q * (p + q)) ^ 2 := by rw [hxy]; ring
  obtain ⟨ha, hab, hε', hc⟩ := hN x y hxy' hx'.le hy
  exact ⟨_, _, _, ha, hab, hε', hc, phi_on hxy'⟩

/-- Every triple of offsets that is not a progression is realizable, base at offset `0`. -/
theorem nonap_realizable {d1 d2 d3 : ℚ} (h12 : d1 < d2) (h23 : d2 < d3)
    (hap : d1 + d3 ≠ 2 * d2) : Realizable {d1, d2, d3} := by
  have hβ : 0 < d2 - d1 := sub_pos.mpr h12
  have hα : 0 < d3 - d2 := sub_pos.mpr h23
  set r := (d3 - d2) / (d2 - d1) with hr
  have hr0 : 0 < r := div_pos hα hβ
  have hnum0 : 0 < r.num := Rat.num_pos.mpr hr0
  set p := r.num.natAbs with hpdef
  set q := r.den with hqdef
  have hnum : (r.num : ℚ) = p := by
    rw [hpdef, Nat.cast_natAbs, abs_of_pos hnum0]
  have hrpq : r = p / q := by rw [← hnum]; exact (Rat.num_div_den r).symm
  have hp : 0 < p := Int.natAbs_pos.mpr hnum0.ne'
  have hq : 0 < q := r.den_pos
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq
  have hpq : p ≠ q := by
    intro e
    apply hap
    have h1 : r = 1 := by rw [hrpq, e, div_self hqpos.ne']
    rw [hr, div_eq_one_iff_eq hβ.ne'] at h1
    linarith
  have hαq : (d3 - d2) * q = (d2 - d1) * p := by
    have := hrpq
    rw [hr, div_eq_div_iff hβ.ne' hqpos.ne'] at this
    linarith
  set ε := (d2 - d1) / (3 * (|d2| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨a, b, c, ha, hab, hba, hc, hcub⟩ := density hp hq hpq r.reduced hε
  refine SuppliedShapeTriples.realizable_of_point h12 ha hab hc ?_ ?_
  · apply mul_left_cancel₀ hqpos.ne'
    linear_combination (d2 - d1) * hcub + (a ^ 3 - b ^ 3) * hαq
  · have hb : 0 < b := ha.trans hab
    have hS : a ^ 2 + a * b + b ^ 2 ≤ 3 * b ^ 2 := by nlinarith
    have hS0 : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
    have hcube : b ^ 3 - a ^ 3 ≤ 3 * ε * b ^ 3 := by
      have e : b ^ 3 - a ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
      rw [e]
      calc (b - a) * (a ^ 2 + a * b + b ^ 2) ≤ ε * b * (a ^ 2 + a * b + b ^ 2) :=
            mul_le_mul_of_nonneg_right hba.le hS0.le
        _ ≤ ε * b * (3 * b ^ 2) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ = 3 * ε * b ^ 3 := by ring
    have hdiff : 0 ≤ b ^ 3 - a ^ 3 := by
      have := pow_le_pow_left₀ ha.le hab.le 3; linarith
    have h1 : d2 * (b ^ 3 - a ^ 3) ≤ |d2| * (b ^ 3 - a ^ 3) :=
      mul_le_mul_of_nonneg_right (le_abs_self d2) hdiff
    have h2 : |d2| * (b ^ 3 - a ^ 3) ≤ |d2| * (3 * ε * b ^ 3) :=
      mul_le_mul_of_nonneg_left hcube (abs_nonneg _)
    have hεe : 3 * ε * (|d2| + 1) = d2 - d1 := by
      rw [hεdef]; field_simp
    have hb3 : 0 < b ^ 3 := by positivity
    have h3 : 0 < 3 * ε * b ^ 3 := by positivity
    nlinarith

/-- **Classification.** For rationals `d₁ < d₂ < d₃`, the triple is realizable with positive base
at offset `0` exactly when it is not an arithmetic progression. -/
theorem realizable_iff {d1 d2 d3 : ℚ} (h12 : d1 < d2) (h23 : d2 < d3) :
    Realizable {d1, d2, d3} ↔ d1 + d3 ≠ 2 * d2 :=
  ⟨fun h hap => ap_not_realizable h12 h23 hap h, nonap_realizable h12 h23⟩

/-- The same with the base at the lowest selected offset. -/
theorem lowest_base_iff {d1 d2 d3 : ℚ} (h12 : d1 < d2) (h23 : d2 < d3) :
    Realizable {0, d2 - d1, d3 - d1} ↔ d1 + d3 ≠ 2 * d2 := by
  rw [realizable_iff (by linarith) (by linarith)]
  constructor <;> intro h h' <;> apply h <;> linarith

#print axioms realizable_iff
#print axioms lowest_base_iff
#print axioms density

end OMA.SemiMagicCubes.TripleUniversal

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in import order
`ResearchClaims RectangleQuotient ShapeTranslate SuppliedShapeTriples CubeProgressions
TripleUniversal`: exit 0, no warnings; every axiom report lists only `propext`,
`Classical.choice` and `Quot.sound`; no `sorry`, `native_decide` or new axioms.  No external
input: no Nagell–Lutz, torsion classification, Mordell–Weil or real topology is assumed.
-/
