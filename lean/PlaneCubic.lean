import ConicSectionPlane
import PlaneCubicLabels

/-!
# No plane cubic through a positive distinct grid

Coordinates are those of `ConicProjective.lean`: a plane of `P⁸` is `ℝ³`, and the nine root
coordinates restricted to it are linear forms `y i j` (square layout). Polynomial (scheme)
containment of a plane cubic `F = 0` in the cube variety means that every row-minus-column
cube sum `∑ₖ y_{ik}³ - ∑ₖ y_{kj}³` restricted to the plane is a scalar multiple of `F`
(`no_plane_cubic`, hypothesis `hdiv`). Nothing is assumed about `F`: the theorem only uses that
these nine cubics span at most one dimension, so it covers every plane cubic curve, reducible or
not, and the whole plane (`F = 0`).

The proof works with the grid layout of `AdditiveGrid.lean`, where the equations are the
alternating sums of cubes around the `2 × 2` rectangles, normalized so that every root form takes
the value `1` at `P` (`Data`). Polarizing the rank condition gives `Data.rk`: for any two
rectangles `d, d'` and products of three linear forms `g, g'` on the dual plane,
`T_d(g) T_{d'}(g') = T_d(g') T_{d'}(g)`. Everything follows from this by choosing `g, g'`.
-/

namespace OMA.SemiMagicCubes.PlaneCubic

open OMA.SemiMagicCubes.ConicSection

/-! ### Vector identities -/

theorem lf_smul_left (f X : V3) (t : ℝ) : lf (t • f) X = t * lf f X := by
  simp only [lf, Pi.smul_apply, smul_eq_mul]; ring

theorem det3_smul (a b c : ℝ) (x y w : V3) :
    det3 (a • x) (b • y) (c • w) = a * b * c * det3 x y w := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem cross_cross (a b P : V3) : cross (cross a b) P = lf a P • b - lf b P • a := by
  apply v3_ext <;>
    simp only [cross, lf, vec0, vec1, vec2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem ne_zero_of_norm {a P : V3} (ha : lf a P = 1) : a ≠ 0 := by
  rintro rfl; simp [lf] at ha

theorem eq_of_cross_zero {a b P : V3} (ha : lf a P = 1) (hb : lf b P = 1) (h : cross a b = 0) :
    a = b := by
  have e := cross_cross a b P
  rw [h, ha, hb, one_smul, one_smul] at e
  have h0 : cross 0 P = 0 := by apply v3_ext <;> simp [cross]
  rw [h0] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem cross_ne {a b P : V3} (ha : lf a P = 1) (hb : lf b P = 1) (h : a ≠ b) : cross a b ≠ 0 :=
  fun hc => h (eq_of_cross_zero ha hb hc)

/-- A line through `a` avoiding `b`. -/
def killer (a b : V3) : V3 := cross a (cross b a)

theorem killer_self (a b : V3) : lf a (killer a b) = 0 := by
  rw [killer, lf_cross, det3_self12]

theorem killer_pos {a b : V3} (h : cross b a ≠ 0) : 0 < lf b (killer a b) := by
  rw [killer, lf_cross, det3_cross_self]; exact lf_self_pos h

/-- Two lines through `a` meeting `b, c` and a point `x ≠ a` on both: `a, b, c` are collinear. -/
theorem lines_meet {a b c x : V3} (h1 : det3 a b x = 0) (h2 : det3 a c x = 0)
    (hx : cross a x ≠ 0) : det3 a b c = 0 := by
  have key : det3 a b c • cross a x = det3 a x c • cross a b + det3 a b x • cross a c := by
    apply v3_ext <;>
      simp only [det3, cross, vec0, vec1, vec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have h2' : det3 a x c = 0 := by rw [det3_swap23, h2, neg_zero]
  rw [h1, h2', zero_smul, zero_smul, add_zero] at key
  exact (smul_eq_zero.mp key).resolve_right hx

/-- Three forms vanishing at a nonzero vector are dependent. -/
theorem det3_zero_of_perp {a b c n : V3} (ha : lf a n = 0) (hb : lf b n = 0) (hc : lf c n = 0)
    (hn : n ≠ 0) : det3 a b c = 0 := by
  have key : det3 a b c • n = lf a n • cross b c + lf b n • cross c a + lf c n • cross a b := by
    apply v3_ext <;>
      simp only [det3, lf, cross, vec0, vec1, vec2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      ring
  rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at key
  exact (smul_eq_zero.mp key).resolve_right hn

/-! ### Rectangle trilinear forms -/

/-- The product of the three linear forms `u, v, w` on the dual plane, at the point `x`. -/
def tri (u v w x : V3) : ℝ := lf x u * lf x v * lf x w

/-- The product of two linear forms. -/
def hq (u v x : V3) : ℝ := lf x u * lf x v

/-- The trilinear form of the rectangle `{i, i'} × {j, j'}` (normalized forms `q`, weights `z`),
evaluated at the product `g = (u, v, w)`. -/
def T (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (i i' j j' : Fin 3) (u v w : V3) : ℝ :=
  z i j * tri u v w (q i j) - z i j' * tri u v w (q i j') - z i' j * tri u v w (q i' j) +
    z i' j' * tri u v w (q i' j')

/-- `T` is linear in `w`: `T_d(u, v, w) = ⟨Vv_d(u, v), w⟩`. -/
def Vv (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (i i' j j' : Fin 3) (u v : V3) : V3 :=
  (z i j * hq u v (q i j)) • q i j - (z i j' * hq u v (q i j')) • q i j' -
    (z i' j * hq u v (q i' j)) • q i' j + (z i' j' * hq u v (q i' j')) • q i' j'

theorem T_eq (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (i i' j j' : Fin 3) (u v w : V3) :
    T q z i i' j j' u v w = lf (Vv q z i i' j j' u v) w := by
  simp only [T, Vv, tri, hq, lf_add_left, lf_sub_left, lf_smul_left]; ring

/-- The rectangle cubic `∑ ± zᵢⱼ qᵢⱼ(X)³`. -/
def Rg (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (i i' j j' : Fin 3) (X : V3) : ℝ :=
  z i j * lf (q i j) X ^ 3 - z i j' * lf (q i j') X ^ 3 - z i' j * lf (q i' j) X ^ 3 +
    z i' j' * lf (q i' j') X ^ 3

/-- Polarization of the rectangle cubic. -/
theorem polar (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (i i' j j' : Fin 3) (u v w : V3) :
    6 * T q z i i' j j' u v w = Rg q z i i' j j' (u + v + w) - Rg q z i i' j j' (u + v) -
      Rg q z i i' j j' (u + w) - Rg q z i i' j j' (v + w) + Rg q z i i' j j' u +
      Rg q z i i' j j' v + Rg q z i i' j j' w := by
  simp only [T, Rg, tri, lf_add]; ring

/-- If all rectangle cubics are multiples of one function `F`, their trilinear forms have rank at
most one. -/
theorem rk_of (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (F : V3 → ℝ)
    (hR : ∀ i i' j j', ∃ c : ℝ, ∀ X, Rg q z i i' j j' X = c * F X)
    (i i' j j' k k' l l' : Fin 3) (u v w u' v' w' : V3) :
    T q z i i' j j' u v w * T q z k k' l l' u' v' w' =
      T q z i i' j j' u' v' w' * T q z k k' l l' u v w := by
  obtain ⟨c, hc⟩ := hR i i' j j'
  obtain ⟨c', hc'⟩ := hR k k' l l'
  have key : ∀ g1 g2 g3 : V3, c' * T q z i i' j j' g1 g2 g3 = c * T q z k k' l l' g1 g2 g3 := by
    intro g1 g2 g3
    have p1 := polar q z i i' j j' g1 g2 g3
    have p2 := polar q z k k' l l' g1 g2 g3
    simp only [hc] at p1
    simp only [hc'] at p2
    linear_combination (c' * p1 - c * p2) / 6
  by_cases hc0 : c = 0
  · have z0 : ∀ g1 g2 g3 : V3, T q z i i' j j' g1 g2 g3 = 0 := by
      intro g1 g2 g3
      have p1 := polar q z i i' j j' g1 g2 g3
      simp only [hc, hc0, zero_mul, sub_zero, add_zero] at p1
      linarith
    rw [z0, z0]; ring
  · apply mul_left_cancel₀ hc0
    linear_combination T q z i i' j j' u' v' w' * key u v w - T q z i i' j j' u v w * key u' v' w'

/-! ### Normalized data -/

/-- Normalized forms `q` (value `1` at `P`), positive distinct additive weights `z = p³`, the
embedding, and the rank-one condition. -/
structure Data (q : Fin 3 → Fin 3 → V3) (z : Fin 3 → Fin 3 → ℝ) (P : V3) : Prop where
  norm : ∀ i j, lf (q i j) P = 1
  pos : ∀ i j, 0 < z i j
  inj : ∀ i j i' j', z i j = z i' j' → i = i' ∧ j = j'
  add : ∀ i i' j j', z i j + z i' j' = z i j' + z i' j
  emb : ∃ i j k l m o, det3 (q i j) (q k l) (q m o) ≠ 0
  rk : ∀ (i i' j j' k k' l l' : Fin 3) (u v w u' v' w' : V3),
    T q z i i' j j' u v w * T q z k k' l l' u' v' w' =
      T q z i i' j j' u' v' w' * T q z k k' l l' u v w

theorem fin3_cover {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by
  revert a b c x; decide

theorem fin3_third : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide

theorem fin_ne_succ : ∀ j : Fin 3, j ≠ j + 1 := by decide

/-! ### Three classes: the weight endgame -/

/-- Signed weight of label `K` in the rectangle `{i, i'} × {j, j'}`. -/
def sig (κ : Fin 3 → Fin 3 → Fin 3) (z : Fin 3 → Fin 3 → ℝ) (K i i' j j' : Fin 3) : ℝ :=
  (if κ i j = K then z i j else 0) - (if κ i j' = K then z i j' else 0) -
    (if κ i' j = K then z i' j else 0) + (if κ i' j' = K then z i' j' else 0)

theorem ite3 (k : Fin 3) (x : ℝ) :
    (if k = 0 then x else 0) + (if k = 1 then x else 0) + (if k = 2 then x else 0) = x := by
  fin_cases k <;> simp

theorem sig_sum (κ : Fin 3 → Fin 3 → Fin 3) (z : Fin 3 → Fin 3 → ℝ)
    (add : ∀ i i' j j', z i j + z i' j' = z i j' + z i' j) (i i' j j' : Fin 3) :
    sig κ z 0 i i' j j' + sig κ z 1 i i' j j' + sig κ z 2 i i' j j' = 0 := by
  have h := add i i' j j'
  have e1 := ite3 (κ i j) (z i j)
  have e2 := ite3 (κ i j') (z i j')
  have e3 := ite3 (κ i' j) (z i' j)
  have e4 := ite3 (κ i' j') (z i' j')
  simp only [sig]
  linarith

/-- A label has zero signed weight in a proper rectangle only if it covers all or none of it. -/
theorem sig_zero {κ : Fin 3 → Fin 3 → Fin 3} {z : Fin 3 → Fin 3 → ℝ} (pos : ∀ i j, 0 < z i j)
    (inj : ∀ i j i' j', z i j = z i' j' → i = i' ∧ j = j')
    (add : ∀ i i' j j', z i j + z i' j' = z i j' + z i' j) {K i i' j j' : Fin 3} (hi : i ≠ i')
    (hj : j ≠ j') (h : sig κ z K i i' j j' = 0) :
    (κ i j = K ∧ κ i j' = K ∧ κ i' j = K ∧ κ i' j' = K) ∨
      (κ i j ≠ K ∧ κ i j' ≠ K ∧ κ i' j ≠ K ∧ κ i' j' ≠ K) := by
  have p1 := pos i j
  have p2 := pos i j'
  have p3 := pos i' j
  have p4 := pos i' j'
  have hadd := add i i' j j'
  have n1 : z i j ≠ z i j' := fun e => hj (inj _ _ _ _ e).2
  have n2 : z i j ≠ z i' j := fun e => hi (inj _ _ _ _ e).1
  have n3 : z i' j ≠ z i' j' := fun e => hj (inj _ _ _ _ e).2
  have n4 : z i j' ≠ z i' j' := fun e => hi (inj _ _ _ _ e).1
  unfold sig at h
  by_cases e1 : κ i j = K <;> by_cases e2 : κ i j' = K <;> by_cases e3 : κ i' j = K <;>
    by_cases e4 : κ i' j' = K <;> simp only [e1, e2, e3, e4, if_true, if_false] at h
  all_goals first
    | exact Or.inl ⟨e1, e2, e3, e4⟩
    | exact Or.inr ⟨e1, e2, e3, e4⟩
    | (exfalso; linarith)
    | exact absurd (by linarith) n1
    | exact absurd (by linarith) n2

/-- A label with zero weight in every proper rectangle is used everywhere or nowhere. -/
theorem sig_mixed {κ : Fin 3 → Fin 3 → Fin 3} {z : Fin 3 → Fin 3 → ℝ} (pos : ∀ i j, 0 < z i j)
    (inj : ∀ i j i' j', z i j = z i' j' → i = i' ∧ j = j')
    (add : ∀ i i' j j', z i j + z i' j' = z i j' + z i' j) {K : Fin 3}
    (h0 : ∀ i i' j j', i ≠ i' → j ≠ j' → sig κ z K i i' j j' = 0) {a b a' b' : Fin 3}
    (ha : κ a b = K) (hb : κ a' b' ≠ K) : False := by
  by_cases hii : a = a'
  · subst hii
    have hbb : b ≠ b' := by rintro rfl; exact hb ha
    rcases sig_zero pos inj add (fin_ne_succ a) hbb (h0 a (a + 1) b b' (fin_ne_succ a) hbb) with
      ⟨_, e2, _, _⟩ | ⟨e1, _, _, _⟩
    · exact hb e2
    · exact e1 ha
  · by_cases hbb : b = b'
    · subst hbb
      rcases sig_zero pos inj add hii (fin_ne_succ b) (h0 a a' b (b + 1) hii (fin_ne_succ b)) with
        ⟨_, _, e3, _⟩ | ⟨e1, _, _, _⟩
      · exact hb e3
      · exact e1 ha
    · rcases sig_zero pos inj add hii hbb (h0 a a' b b' hii hbb) with ⟨_, _, _, e4⟩ | ⟨e1, _, _, _⟩
      · exact hb e4
      · exact e1 ha

/-- **Three-class endgame.** Weights `z` (positive, distinct, additive) on a grid labelled by three
used labels, whose signed label weights in rectangles have rank one, do not exist. -/
theorem e3comb (κ : Fin 3 → Fin 3 → Fin 3) (z : Fin 3 → Fin 3 → ℝ) (pos : ∀ i j, 0 < z i j)
    (inj : ∀ i j i' j', z i j = z i' j' → i = i' ∧ j = j')
    (add : ∀ i i' j j', z i j + z i' j' = z i j' + z i' j)
    (hprop : ∀ K K' i i' j j' k k' l l', sig κ z K i i' j j' * sig κ z K' k k' l l' =
      sig κ z K k k' l l' * sig κ z K' i i' j j')
    (hused : ∀ K, ∃ i j, κ i j = K) : False := by
  obtain ⟨a0, b0, ha0⟩ := hused 0
  obtain ⟨a1, b1, ha1⟩ := hused 1
  have base : ∃ i i' j j', sig κ z 0 i i' j j' ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact sig_mixed pos inj add (fun i i' j j' _ _ => hn i i' j j') ha0 (by rw [ha1]; decide)
  obtain ⟨i0, i0', j0, j0', hs0⟩ := base
  have hs : ∀ K, sig κ z K i0 i0' j0 j0' ≠ 0 := by
    intro K hK
    obtain ⟨a, b, hab⟩ := hused K
    obtain ⟨a', b', hab'⟩ := hused (K + 1)
    refine sig_mixed pos inj add (K := K) (fun i i' j j' _ _ => ?_) hab
      (by rw [hab']; exact (fin_ne_succ K).symm)
    have h1 := hprop K 0 i i' j j' i0 i0' j0 j0'
    rw [hK, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right hs0
  -- every proper rectangle is uniform or shows all three labels
  have P1 : ∀ x x' y y', x ≠ x' → y ≠ y' → (κ x y' = κ x y ∧ κ x' y = κ x y ∧ κ x' y' = κ x y) ∨
      ∀ K, κ x y = K ∨ κ x y' = K ∨ κ x' y = K ∨ κ x' y' = K := by
    intro x x' y y' hx hy
    by_cases hz : ∀ K, sig κ z K x x' y y' = 0
    · left
      rcases sig_zero pos inj add hx hy (hz (κ x y)) with ⟨_, e2, e3, e4⟩ | ⟨e1, _⟩
      · exact ⟨e2, e3, e4⟩
      · exact absurd rfl e1
    · right
      simp only [not_forall] at hz
      obtain ⟨K0, hK0⟩ := hz
      intro K
      have hK : sig κ z K x x' y y' ≠ 0 := by
        intro h0
        have h1 := hprop K K0 x x' y y' i0 i0' j0 j0'
        rw [h0, zero_mul] at h1
        exact mul_ne_zero (hs K) hK0 h1.symm
      by_contra hn
      simp only [not_or] at hn
      obtain ⟨n1, n2, n3, n4⟩ := hn
      apply hK
      simp [sig, n1, n2, n3, n4]
  -- the label of odd sign
  have hsum := sig_sum κ z add i0 i0' j0 j0'
  have sel : ∃ A B C : Fin 3, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      sig κ z A i0 i0' j0 j0' * sig κ z B i0 i0' j0 j0' < 0 ∧
      sig κ z A i0 i0' j0 j0' * sig κ z C i0 i0' j0 j0' < 0 := by
    rcases lt_or_gt_of_ne (hs 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hs 1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hs 2) with h2 | h2
    · exfalso; linarith
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by nlinarith, by nlinarith⟩
    · exfalso; linarith
  obtain ⟨A, B, C, hAB, hAC, hBC, sAB, sAC⟩ := sel
  -- the third label of an opposite-sign pair is closed under rectangle completion
  have rc : ∀ A B C : Fin 3, A ≠ B → A ≠ C → B ≠ C →
      sig κ z A i0 i0' j0 j0' * sig κ z B i0 i0' j0 j0' < 0 →
      ∀ x y x' y', κ x y = C → κ x' y' = C → κ x y' = C := by
    intro A B C hAB hAC hBC hsAB
    set sA := sig κ z A i0 i0' j0 j0'
    set sB := sig κ z B i0 i0' j0 j0'
    let g : Fin 3 → Fin 3 → ℝ := fun x y =>
      sB * (sB * (if κ x y = A then z x y else 0) - sA * (if κ x y = B then z x y else 0))
    have gadd : ∀ x x' y y', g x y + g x' y' = g x y' + g x' y := by
      intro x x' y y'
      have h1 := hprop A B x x' y y' i0 i0' j0 j0'
      have h2 : g x y + g x' y' - (g x y' + g x' y) =
          sB * (sig κ z A x x' y y' * sB - sA * sig κ z B x x' y y') := by
        simp only [g, sig]; ring
      linear_combination h2 + sB * h1
    have gC : ∀ x y, κ x y = C → g x y = 0 := by
      intro x y h
      simp only [g, h, if_neg hAC.symm, if_neg hBC.symm]; ring
    have gpos : ∀ x y, κ x y ≠ C → 0 < g x y := by
      intro x y h
      have hz := pos x y
      have hB0 : sB ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsAB; exact lt_irrefl _ hsAB
      rcases fin3_cover hAB hAC hBC (κ x y) with e | e | e
      · simp only [g, e, if_pos, if_neg hAB]
        nlinarith [mul_pos (mul_self_pos.mpr hB0) hz]
      · simp only [g, e, if_neg hAB.symm, if_pos]
        nlinarith [mul_pos (neg_pos.mpr hsAB) hz]
      · exact absurd e h
    intro x y x' y' h1 h2
    by_contra h3
    have e := gadd x x' y y'
    rw [gC x y h1, gC x' y' h2] at e
    have := gpos x y' h3
    by_cases h4 : κ x' y = C
    · rw [gC x' y h4] at e; linarith
    · have := gpos x' y h4; linarith
  exact PlaneCubicLabels.labels_contra κ P1 hused hBC
    (rc A C B hAC hAB hBC.symm sAC) (rc A B C hAB hAC hBC sAB)

section
variable {q : Fin 3 → Fin 3 → V3} {z : Fin 3 → Fin 3 → ℝ} {P : V3}

theorem Data.not_perp (D : Data q z P) {n : V3} (hn : n ≠ 0) (h : ∀ i j, lf (q i j) n = 0) :
    False := by
  obtain ⟨i, j, k, l, m, o, hd⟩ := D.emb
  exact hd (det3_zero_of_perp (h _ _) (h _ _) (h _ _) hn)

theorem Data.not_all_in_two (D : Data q z P) {a b : V3} (h : ∀ i j, q i j = a ∨ q i j = b) :
    False := by
  obtain ⟨i, j, k, l, m, o, hd⟩ := D.emb
  rcases h i j with e1 | e1 <;> rcases h k l with e2 | e2 <;> rcases h m o with e3 | e3 <;>
    rw [e1, e2, e3] at hd <;> exact hd (by simp only [det3]; ring)

/-- Three rectangles and two products: the rank-one condition forbids
`T_{d₁}(g) ≠ 0`, `T_{d₁}(g') = 0`, `T_{d₂}(g') ≠ 0`. -/
theorem Data.kill (D : Data q z P) {i i' j j' k k' l l' : Fin 3} {u v w u' v' w' : V3}
    (h1 : T q z i i' j j' u v w ≠ 0) (h2 : T q z i i' j j' u' v' w' = 0)
    (h3 : T q z k k' l l' u' v' w' ≠ 0) : False := by
  have := D.rk i i' j j' k k' l l' u v w u' v' w'
  rw [h2, zero_mul] at this
  exact mul_ne_zero h1 h3 this

theorem Data.vzero (D : Data q z P) {i i' j j' : Fin 3} {g1 g2 g3 u v : V3}
    (hg : T q z i i' j j' g1 g2 g3 ≠ 0) (hV : Vv q z i i' j j' u v = 0) (k k' l l' : Fin 3) :
    Vv q z k k' l l' u v = 0 := by
  by_contra hne
  refine D.kill (k := k) (k' := k') (l := l) (l' := l') (u' := u) (v' := v)
    (w' := Vv q z k k' l l' u v) hg ?_ ?_
  · rw [T_eq, hV, lf_zero_left]
  · rw [T_eq]; exact (lf_self_pos hne).ne'

theorem Data.pair_zero (D : Data q z P) {i j i' j' : Fin 3} (hc : ¬(i = i' ∧ j = j')) {u v : V3}
    (h : (z i j * hq u v (q i j)) • q i j = (z i' j' * hq u v (q i' j')) • q i' j') :
    hq u v (q i j) = 0 ∧ hq u v (q i' j') = 0 := by
  have hP := congrArg (fun X => lf X P) h
  simp only [lf_smul_left, D.norm, mul_one] at hP
  by_cases hqq : q i j = q i' j'
  · rw [hqq] at hP
    have hz : z i j ≠ z i' j' := fun e => hc (D.inj _ _ _ _ e)
    have h0 : (z i j - z i' j') * hq u v (q i' j') = 0 := by linear_combination hP
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1) hz
    · exact ⟨by rw [hqq]; exact h1, h1⟩
  · rw [hP] at h
    have h0 : (z i' j' * hq u v (q i' j')) • (q i j - q i' j') = 0 := by rw [smul_sub, h, sub_self]
    rcases smul_eq_zero.mp h0 with h1 | h1
    · have h2 : z i j * hq u v (q i j) = 0 := by rw [hP]; exact h1
      exact ⟨(mul_eq_zero.mp h2).resolve_left (D.pos i j).ne',
        (mul_eq_zero.mp h1).resolve_left (D.pos i' j').ne'⟩
    · exact absurd (sub_eq_zero.mp h1) hqq

/-- **Pair test.** If `T_{d₁} ≢ 0` on products and `u v` vanishes at the four forms of the block
`d₁ = {i₁, i₂} × {j₁, j₂}`, then `u v` vanishes at all nine forms. -/
theorem Data.pt (D : Data q z P) {i1 i2 i3 j1 j2 j3 : Fin 3} (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3)
    (hi23 : i2 ≠ i3) (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3) {g1 g2 g3 u v : V3}
    (hg : T q z i1 i2 j1 j2 g1 g2 g3 ≠ 0)
    (h11 : hq u v (q i1 j1) = 0) (h12 : hq u v (q i1 j2) = 0) (h21 : hq u v (q i2 j1) = 0)
    (h22 : hq u v (q i2 j2) = 0) : ∀ i j, hq u v (q i j) = 0 := by
  have hV : Vv q z i1 i2 j1 j2 u v = 0 := by
    simp only [Vv, h11, h12, h21, h22, mul_zero, zero_smul, sub_zero, add_zero]
  have V := D.vzero hg hV
  have c3 : hq u v (q i1 j3) = 0 ∧ hq u v (q i2 j3) = 0 := by
    have h := V i1 i2 j1 j3
    rw [Vv, h11, h21, mul_zero, mul_zero, zero_smul, zero_smul, zero_sub, sub_zero,
      neg_add_eq_zero] at h
    exact D.pair_zero (fun e => hi12 e.1) h
  have r3 : hq u v (q i3 j1) = 0 ∧ hq u v (q i3 j2) = 0 := by
    have h := V i1 i3 j1 j2
    rw [Vv, h11, h12, mul_zero, mul_zero, zero_smul, zero_smul, sub_zero, zero_sub,
      neg_add_eq_zero] at h
    exact D.pair_zero (fun e => hj12 e.2) h
  have c33 : hq u v (q i3 j3) = 0 := by
    have h := V i1 i3 j1 j3
    rw [Vv, h11, c3.1, r3.1, mul_zero, mul_zero, mul_zero, zero_smul, zero_smul, zero_smul,
      sub_zero, sub_zero, zero_add] at h
    rcases smul_eq_zero.mp h with h0 | h0
    · exact (mul_eq_zero.mp h0).resolve_left (D.pos i3 j3).ne'
    · exact absurd h0 (ne_zero_of_norm (D.norm i3 j3))
  intro i j
  rcases fin3_cover hi12 hi13 hi23 i with rfl | rfl | rfl <;>
    rcases fin3_cover hj12 hj13 hj23 j with rfl | rfl | rfl
  exacts [h11, h12, c3.1, h21, h22, c3.2, r3.1, r3.2, c33]

/-- A line through `x` avoiding `c` when `x ≠ c`, and the line `c` itself otherwise. -/
noncomputable def pick (c x : V3) : V3 := by
  classical exact if x = c then c else killer x c

theorem pick_c {c x : V3} (hc : lf c P = 1) (hx : lf x P = 1) : lf c (pick c x) ≠ 0 := by
  unfold pick
  split_ifs with h
  · exact (lf_self_pos (ne_zero_of_norm hc)).ne'
  · exact (killer_pos (cross_ne hc hx (Ne.symm h))).ne'

theorem pick_x {c x : V3} (h : x ≠ c) : lf x (pick c x) = 0 := by
  unfold pick
  rw [if_neg h]
  exact killer_self x c

/-- **A rectangle whose four forms are not all proportional has `T ≢ 0` on products.** The class
of the first cell has nonzero signed weight sum by distinctness and additivity. -/
theorem Data.nz (D : Data q z P) {i i' j j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j')
    (hne : ¬(q i j' = q i j ∧ q i' j = q i j ∧ q i' j' = q i j)) :
    ∃ g1 g2 g3, T q z i i' j j' g1 g2 g3 ≠ 0 := by
  classical
  set c := q i j with hcdef
  have hc : lf c P = 1 := D.norm i j
  set g1 := pick c (q i j')
  set g2 := pick c (q i' j)
  set g3 := pick c (q i' j')
  refine ⟨g1, g2, g3, ?_⟩
  have t0 : tri g1 g2 g3 c ≠ 0 := by
    simp only [tri]
    exact mul_ne_zero (mul_ne_zero (pick_c hc (D.norm i j')) (pick_c hc (D.norm i' j)))
      (pick_c hc (D.norm i' j'))
  have v2 : tri g1 g2 g3 (q i j') = if q i j' = c then tri g1 g2 g3 c else 0 := by
    split_ifs with h
    · rw [h]
    · simp only [tri, g1, pick_x h, zero_mul]
  have v3 : tri g1 g2 g3 (q i' j) = if q i' j = c then tri g1 g2 g3 c else 0 := by
    split_ifs with h
    · rw [h]
    · simp only [tri, g2, pick_x h, mul_zero, zero_mul]
  have v4 : tri g1 g2 g3 (q i' j') = if q i' j' = c then tri g1 g2 g3 c else 0 := by
    split_ifs with h
    · rw [h]
    · simp only [tri, g3, pick_x h, mul_zero]
  have key : T q z i i' j j' g1 g2 g3 = tri g1 g2 g3 c * (z i j -
      (if q i j' = c then z i j' else 0) - (if q i' j = c then z i' j else 0) +
      (if q i' j' = c then z i' j' else 0)) := by
    simp only [T]
    rw [v2, v3, v4]
    split_ifs <;> ring
  rw [key]
  refine mul_ne_zero t0 ?_
  have p1 := D.pos i j
  have p2 := D.pos i j'
  have p3 := D.pos i' j
  have p4 := D.pos i' j'
  have hadd := D.add i i' j j'
  have n1 : z i j ≠ z i j' := fun e => hj (D.inj _ _ _ _ e).2
  have n2 : z i j ≠ z i' j := fun e => hi (D.inj _ _ _ _ e).1
  split_ifs with e2 e3 e4 e4 e3 e4 e4
  · exact absurd ⟨e2, e3, e4⟩ hne
  all_goals first
    | (intro h0; linarith)
    | (intro h0; exact n1 (by linarith))
    | (intro h0; exact n2 (by linarith))

/-! ### Grids with a repeated form -/

/-- If every rectangle has four equal or four pairwise distinct entries, then the grid is constant
or injective. -/
theorem allEq_or_distinct {α : Type*} (f : Fin 3 → Fin 3 → α)
    (h : ∀ i i' j j', i ≠ i' → j ≠ j' → (f i j' = f i j ∧ f i' j = f i j ∧ f i' j' = f i j) ∨
      (f i j ≠ f i j' ∧ f i j ≠ f i' j ∧ f i j ≠ f i' j' ∧ f i j' ≠ f i' j ∧ f i j' ≠ f i' j' ∧
        f i' j ≠ f i' j')) :
    (∀ i j, f i j = f 0 0) ∨ (∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') := by
  have row : ∀ r a b, a ≠ b → f r a = f r b → ∀ i j, f i j = f r a := by
    intro r a b hab hr
    have colab : ∀ i, f i a = f r a ∧ f i b = f r a := by
      intro i
      by_cases hi : i = r
      · subst hi; exact ⟨rfl, hr.symm⟩
      · rcases h r i a b (Ne.symm hi) hab with ⟨_, e2, e3⟩ | ⟨d1, -⟩
        · exact ⟨e2, e3⟩
        · exact absurd hr d1
    intro i j
    by_cases hja : j = a
    · subst hja; exact (colab i).1
    · have hi1 : i ≠ i + 1 := fin_ne_succ i
      rcases h i (i + 1) a j hi1 (Ne.symm hja) with ⟨e1, -, -⟩ | ⟨-, d2, -⟩
      · rw [e1]; exact (colab i).1
      · exact absurd ((colab i).1.trans (colab (i + 1)).1.symm) d2
  by_cases hd : ∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j'
  · exact Or.inr hd
  · left
    simp only [not_forall, not_and] at hd
    obtain ⟨i, j, i', j', he, hne⟩ := hd
    have hrow : ∃ r a b, a ≠ b ∧ f r a = f r b := by
      by_cases hii : i = i'
      · subst hii; exact ⟨i, j, j', hne rfl, he⟩
      · by_cases hjj : j = j'
        · subst hjj
          have hj1 : j ≠ j + 1 := fin_ne_succ j
          rcases h i i' j (j + 1) hii hj1 with ⟨e1, -, -⟩ | ⟨-, d2, -⟩
          · exact ⟨i, j, j + 1, hj1, e1.symm⟩
          · exact absurd he d2
        · rcases h i i' j j' hii hjj with ⟨e1, -, -⟩ | ⟨-, -, d3, -⟩
          · exact ⟨i, j, j', hjj, e1.symm⟩
          · exact absurd he d3
    obtain ⟨r, a, b, hab, hr⟩ := hrow
    intro i j
    rw [row r a b hab hr i j, row r a b hab hr 0 0]

theorem hq_zero {u v x : V3} (h : lf x u = 0 ∨ lf x v = 0) : hq u v x = 0 := by
  rcases h with h | h <;> simp [hq, h]

/-! ### Three non-collinear classes -/

/-- If every form is one of three non-collinear normalized forms, the rank condition fails. -/
theorem Data.e3 (D : Data q z P) {a b c : V3} (ha : lf a P = 1) (hb : lf b P = 1)
    (hc : lf c P = 1) (hdet : det3 a b c ≠ 0) (hall : ∀ i j, q i j = a ∨ q i j = b ∨ q i j = c) :
    False := by
  classical
  have hab : a ≠ b := by rintro rfl; exact hdet (det3_self12 _ _)
  have hac : a ≠ c := by rintro rfl; exact hdet (det3_self13 _ _)
  have hbc : b ≠ c := by rintro rfl; exact hdet (det3_self23 _ _)
  let κ : Fin 3 → Fin 3 → Fin 3 := fun i j => if q i j = a then 0 else if q i j = b then 1 else 2
  have κa : ∀ i j, q i j = a → κ i j = 0 := fun i j h => by simp [κ, h]
  have κb : ∀ i j, q i j = b → κ i j = 1 := fun i j h => by simp [κ, h, hab.symm]
  have κc : ∀ i j, q i j = c → κ i j = 2 := fun i j h => by simp [κ, h, hac.symm, hbc.symm]
  let pt : Fin 3 → V3 := ![a, b, c]
  let G1 : Fin 3 → V3 := ![killer b a, killer a b, killer a c]
  let G2 : Fin 3 → V3 := ![killer c a, killer c b, killer b c]
  have pab := killer_pos (cross_ne ha hb hab)
  have pac := killer_pos (cross_ne ha hc hac)
  have pba := killer_pos (cross_ne hb ha hab.symm)
  have pbc := killer_pos (cross_ne hb hc hbc)
  have pca := killer_pos (cross_ne hc ha hac.symm)
  have pcb := killer_pos (cross_ne hc hb hbc.symm)
  have saa := lf_self_pos (ne_zero_of_norm ha)
  have sbb := lf_self_pos (ne_zero_of_norm hb)
  have scc := lf_self_pos (ne_zero_of_norm hc)
  have tK : ∀ K, tri (G1 K) (G2 K) (pt K) (pt K) ≠ 0 := by
    intro K
    fin_cases K
    · exact mul_ne_zero (mul_ne_zero pab.ne' pac.ne') saa.ne'
    · exact mul_ne_zero (mul_ne_zero pba.ne' pbc.ne') sbb.ne'
    · exact mul_ne_zero (mul_ne_zero pca.ne' pcb.ne') scc.ne'
  have cellK : ∀ K i j, z i j * tri (G1 K) (G2 K) (pt K) (q i j) =
      tri (G1 K) (G2 K) (pt K) (pt K) * (if κ i j = K then z i j else 0) := by
    intro K i j
    rcases hall i j with e | e | e
    · rw [κa i j e, e]
      fin_cases K <;> simp [tri, G1, G2, pt, killer_self]
      ring
    · rw [κb i j e, e]
      fin_cases K <;> simp [tri, G1, G2, pt, killer_self]
      ring
    · rw [κc i j e, e]
      fin_cases K <;> simp [tri, G1, G2, pt, killer_self]
      ring
  have Tsig : ∀ K i i' j j', T q z i i' j j' (G1 K) (G2 K) (pt K) =
      tri (G1 K) (G2 K) (pt K) (pt K) * sig κ z K i i' j j' := by
    intro K i i' j j'
    simp only [T, sig]
    rw [cellK K i j, cellK K i j', cellK K i' j, cellK K i' j']
    ring
  have hprop : ∀ K K' i i' j j' k k' l l', sig κ z K i i' j j' * sig κ z K' k k' l l' =
      sig κ z K k k' l l' * sig κ z K' i i' j j' := by
    intro K K' i i' j j' k k' l l'
    have h := D.rk i i' j j' k k' l l' (G1 K) (G2 K) (pt K) (G1 K') (G2 K') (pt K')
    simp only [Tsig] at h
    apply mul_left_cancel₀ (mul_ne_zero (tK K) (tK K'))
    linear_combination h
  have hused : ∀ K, ∃ i j, κ i j = K := by
    intro K
    by_contra hn
    simp only [not_exists] at hn
    fin_cases K
    · exact D.not_all_in_two (a := b) (b := c) fun i j => by
        rcases hall i j with e | e | e
        · exact absurd (κa i j e) (hn i j)
        · exact Or.inl e
        · exact Or.inr e
    · exact D.not_all_in_two (a := a) (b := c) fun i j => by
        rcases hall i j with e | e | e
        · exact Or.inl e
        · exact absurd (κb i j e) (hn i j)
        · exact Or.inr e
    · exact D.not_all_in_two (a := a) (b := b) fun i j => by
        rcases hall i j with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd (κc i j e) (hn i j)
  exact e3comb κ z D.pos D.inj D.add hprop hused

/-! ### A rectangle with a repeated form -/

/-- A non-uniform rectangle whose four forms lie among three normalized forms `a, b, c`. -/
theorem Data.caseI (D : Data q z P) {i i' j j' : Fin 3} (hi : i ≠ i') (hj : j ≠ j') {a b c : V3}
    (ha : lf a P = 1) (hb : lf b P = 1) (hc : lf c P = 1)
    (c1 : q i j = a ∨ q i j = b ∨ q i j = c) (c2 : q i j' = a ∨ q i j' = b ∨ q i j' = c)
    (c3 : q i' j = a ∨ q i' j = b ∨ q i' j = c) (c4 : q i' j' = a ∨ q i' j' = b ∨ q i' j' = c)
    (hne : ¬(q i j' = q i j ∧ q i' j = q i j ∧ q i' j' = q i j)) : False := by
  obtain ⟨g1, g2, g3, hg⟩ := D.nz hi hj hne
  obtain ⟨i3, hi3, hi'3⟩ := fin3_third i i' hi
  obtain ⟨j3, hj3, hj'3⟩ := fin3_third j j' hj
  have PT : ∀ u v : V3, (∀ x, (x = a ∨ x = b ∨ x = c) → hq u v x = 0) →
      ∀ x y, hq u v (q x y) = 0 := fun u v h =>
    D.pt hi hi3 hi'3 hj hj3 hj'3 hg (h _ c1) (h _ c2) (h _ c3) (h _ c4)
  by_cases hdet : det3 a b c = 0
  · have key : ∀ {r s t : V3}, lf r P = 1 → lf s P = 1 → r ≠ s → det3 r s t = 0 →
        (∀ x, (x = a ∨ x = b ∨ x = c) → x = r ∨ x = s ∨ x = t) → False := by
      intro r s t hr hs hrs hd hcov
      have hn := cross_ne hr hs hrs
      have hperp : ∀ x, (x = r ∨ x = s ∨ x = t) → lf x (cross r s) = 0 := by
        intro x hx
        rw [lf_cross]
        rcases hx with rfl | rfl | rfl
        · exact det3_self12 _ _
        · exact det3_self13 _ _
        · rw [det3_cycle]; exact hd
      have h := PT (cross r s) (cross r s) fun x hx => hq_zero (Or.inl (hperp x (hcov x hx)))
      exact D.not_perp hn fun x y => mul_self_eq_zero.mp (h x y)
    by_cases hab : a = b
    · by_cases hac : a = c
      · apply hne
        subst hab hac
        have e1 : q i j = a := by rcases c1 with e | e | e <;> exact e
        have e2 : q i j' = a := by rcases c2 with e | e | e <;> exact e
        have e3 : q i' j = a := by rcases c3 with e | e | e <;> exact e
        have e4 : q i' j' = a := by rcases c4 with e | e | e <;> exact e
        rw [e1, e2, e3, e4]; exact ⟨rfl, rfl, rfl⟩
      · refine key ha hc hac (by rw [det3_swap23, hdet, neg_zero]) fun x hx => ?_
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl hab.symm
        · exact Or.inr (Or.inl rfl)
    · exact key ha hb hab hdet fun x hx => hx
  · have hab : a ≠ b := by rintro rfl; exact hdet (det3_self12 _ _)
    have hac : a ≠ c := by rintro rfl; exact hdet (det3_self13 _ _)
    have hbc : b ≠ c := by rintro rfl; exact hdet (det3_self23 _ _)
    refine D.e3 ha hb hc hdet fun x y => ?_
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨na, nb, nc⟩ := hn
    have hw := D.norm x y
    -- the form `w = q x y` lies on the lines `ab` and `ac`
    have d1 : det3 a b (q x y) = 0 := by
      have h := PT (cross a b) (killer c (q x y)) (fun v hv => hq_zero (by
        rcases hv with rfl | rfl | rfl
        · left; rw [lf_cross]; exact det3_self12 _ _
        · left; rw [lf_cross]; exact det3_self13 _ _
        · right; exact killer_self _ _)) x y
      have hp := killer_pos (cross_ne hw hc nc)
      simp only [hq] at h
      rw [← det3_cycle, ← lf_cross]
      exact (mul_eq_zero.mp h).resolve_right hp.ne'
    have d2 : det3 a c (q x y) = 0 := by
      have h := PT (cross a c) (killer b (q x y)) (fun v hv => hq_zero (by
        rcases hv with rfl | rfl | rfl
        · left; rw [lf_cross]; exact det3_self12 _ _
        · right; exact killer_self _ _
        · left; rw [lf_cross]; exact det3_self13 _ _)) x y
      have hp := killer_pos (cross_ne hw hb nb)
      simp only [hq] at h
      rw [← det3_cycle, ← lf_cross]
      exact (mul_eq_zero.mp h).resolve_right hp.ne'
    exact hdet (lines_meet d1 d2 (cross_ne ha hw (Ne.symm na)))

/-! ### Nine distinct forms -/

/-- One form off the line of the other eight. -/
theorem Data.eight (D : Data q z P) (hd : ∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j')
    {n : V3} {a s : Fin 3} (h : ∀ i j, ¬(i = a ∧ j = s) → lf (q i j) n = 0)
    (hoff : lf (q a s) n ≠ 0) : False := by
  have f1 : ∀ x : Fin 3, x + 1 ≠ x + 2 := by decide
  have f2 : ∀ x : Fin 3, x + 1 ≠ x := by decide
  have f3 : ∀ x : Fin 3, x + 2 ≠ x := by decide
  have hne : ¬(q (a + 1) (s + 2) = q (a + 1) (s + 1) ∧ q (a + 2) (s + 1) = q (a + 1) (s + 1) ∧
      q (a + 2) (s + 2) = q (a + 1) (s + 1)) := fun e => f1 s (hd _ _ _ _ e.1).2.symm
  obtain ⟨g1, g2, g3, hg⟩ := D.nz (f1 a) (f1 s) hne
  have hz : ∀ i j, ¬(i = a ∧ j = s) → hq n n (q i j) = 0 := fun i j hij =>
    hq_zero (Or.inl (h i j hij))
  have := D.pt (f1 a) (f2 a) (f3 a) (f1 s) (f2 s) (f3 s) hg (hz _ _ fun e => f2 a e.1)
    (hz _ _ fun e => f2 a e.1) (hz _ _ fun e => f3 a e.1) (hz _ _ fun e => f3 a e.1) a s
  exact hoff (mul_self_eq_zero.mp this)

/-- Outside points of a block with exactly three collinear forms lie on that line. -/
theorem outside_on_line {r1 r2 r3 r4 x : V3} (h13 : cross r1 r3 ≠ 0) (h23 : cross r2 r3 ≠ 0)
    (h4x : cross r4 x ≠ 0) (hc : det3 r1 r2 r3 = 0) (hoff : det3 r1 r2 r4 ≠ 0)
    (P1 : det3 x r1 r2 = 0 ∨ det3 x r3 r4 = 0) (P2 : det3 x r1 r3 = 0 ∨ det3 x r2 r4 = 0) :
    det3 x r1 r2 = 0 := by
  by_contra hx
  have e34 := P1.resolve_left hx
  rcases P2 with e13 | e24
  · apply hx
    have h1 : det3 r1 x r3 = 0 := by simp only [det3] at e13 ⊢; linear_combination -e13
    have h2 : det3 r1 r2 r3 = 0 := hc
    have := lines_meet h1 h2 h13
    simp only [det3] at this ⊢; linear_combination -this
  · have h1 : det3 r4 r2 x = 0 := by simp only [det3] at e24 ⊢; linear_combination -e24
    have h2 : det3 r4 r3 x = 0 := by simp only [det3] at e34 ⊢; linear_combination -e34
    have m := lines_meet h1 h2 h4x
    have h1' : det3 r2 r1 r3 = 0 := by simp only [det3] at hc ⊢; linear_combination -hc
    have h2' : det3 r2 r4 r3 = 0 := by simp only [det3] at m ⊢; linear_combination -m
    have m' := lines_meet h1' h2' h23
    apply hoff
    simp only [det3] at m' ⊢; linear_combination -m'

/-- Two pair conditions at a point off a four-point block force three block points on a line. -/
theorem some_triple {b1 b2 b3 b4 x : V3} (h1 : cross b1 x ≠ 0) (h2 : cross b2 x ≠ 0)
    (h3 : cross b3 x ≠ 0) (h4 : cross b4 x ≠ 0)
    (P1 : det3 x b1 b2 = 0 ∨ det3 x b3 b4 = 0) (P2 : det3 x b1 b3 = 0 ∨ det3 x b2 b4 = 0) :
    det3 b1 b2 b3 = 0 ∨ det3 b1 b2 b4 = 0 ∨ det3 b1 b3 b4 = 0 ∨ det3 b2 b3 b4 = 0 := by
  rcases P1 with e1 | e1 <;> rcases P2 with e2 | e2
  · left
    refine lines_meet ?_ ?_ h1
    · simp only [det3] at e1 ⊢; linear_combination e1
    · simp only [det3] at e2 ⊢; linear_combination e2
  · right; left
    have m := lines_meet (b := b1) (c := b4) (by simp only [det3] at e1 ⊢; linear_combination -e1)
      (by simp only [det3] at e2 ⊢; linear_combination e2) h2
    simp only [det3] at m ⊢; linear_combination -m
  · right; right; left
    have m := lines_meet (b := b4) (c := b1) (by simp only [det3] at e1 ⊢; linear_combination e1)
      (by simp only [det3] at e2 ⊢; linear_combination -e2) h3
    simp only [det3] at m ⊢; linear_combination m
  · right; right; right
    have m := lines_meet (b := b3) (c := b2) (by simp only [det3] at e1 ⊢; linear_combination -e1)
      (by simp only [det3] at e2 ⊢; linear_combination -e2) h4
    simp only [det3] at m ⊢; linear_combination -m

/-- A collinear triple of block forms with the fourth form `q a s` off their line. -/
theorem Data.tri_case (D : Data q z P) (hd : ∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j')
    {r1 r2 r3 : V3} {a s : Fin 3} (hr1 : lf r1 P = 1) (hr2 : lf r2 P = 1) (hr3 : lf r3 P = 1)
    (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) (hc : det3 r1 r2 r3 = 0)
    (hoff : det3 r1 r2 (q a s) ≠ 0)
    (P1 : ∀ i j, det3 (q i j) r1 r2 = 0 ∨ det3 (q i j) r3 (q a s) = 0)
    (P2 : ∀ i j, det3 (q i j) r1 r3 = 0 ∨ det3 (q i j) r2 (q a s) = 0) : False := by
  refine D.eight hd (n := cross r1 r2) (a := a) (s := s) (fun i j hij => ?_) ?_
  · rw [lf_cross]
    by_cases e1 : q i j = r1
    · rw [e1]; exact det3_self12 _ _
    by_cases e2 : q i j = r2
    · rw [e2]; exact det3_self13 _ _
    by_cases e3 : q i j = r3
    · rw [e3, det3_cycle]; exact hc
    have e4 : q a s ≠ q i j := fun e => hij ⟨(hd _ _ _ _ e).1.symm, (hd _ _ _ _ e).2.symm⟩
    exact outside_on_line (cross_ne hr1 hr3 h13) (cross_ne hr2 hr3 h23)
      (cross_ne (D.norm a s) (D.norm i j) e4) hc hoff (P1 i j) (P2 i j)
  · rw [lf_cross, det3_cycle]; exact hoff

/-- **Nine pairwise distinct forms.** -/
theorem Data.distinct (D : Data q z P) (hd : ∀ i j i' j', q i j = q i' j' → i = i' ∧ j = j') :
    False := by
  have ne : ∀ {i j i' j' : Fin 3}, ¬(i = i' ∧ j = j') → q i j ≠ q i' j' := fun h e => h (hd _ _ _ _ e)
  have cn : ∀ {i j i' j' : Fin 3}, ¬(i = i' ∧ j = j') → cross (q i j) (q i' j') ≠ 0 :=
    fun h => cross_ne (D.norm _ _) (D.norm _ _) (ne h)
  have hne : ¬(q 1 2 = q 1 1 ∧ q 2 1 = q 1 1 ∧ q 2 2 = q 1 1) :=
    fun e => ne (by decide) e.1
  obtain ⟨g1, g2, g3, hg⟩ := D.nz (by decide : (1 : Fin 3) ≠ 2) (by decide) hne
  have PT : ∀ u v : V3, hq u v (q 1 1) = 0 → hq u v (q 1 2) = 0 → hq u v (q 2 1) = 0 →
      hq u v (q 2 2) = 0 → ∀ x y, hq u v (q x y) = 0 := fun u v h11 h12 h21 h22 =>
    D.pt (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
      hg h11 h12 h21 h22
  set b1 := q 1 1
  set b2 := q 1 2
  set b3 := q 2 1
  set b4 := q 2 2
  have on : ∀ x y : V3, lf x (cross x y) = 0 := fun x y => by rw [lf_cross]; exact det3_self12 _ _
  have on' : ∀ x y : V3, lf y (cross x y) = 0 := fun x y => by rw [lf_cross]; exact det3_self13 _ _
  -- the three pairings of the block
  have pair : ∀ x y, (det3 (q x y) b1 b2 = 0 ∨ det3 (q x y) b3 b4 = 0) ∧
      (det3 (q x y) b1 b3 = 0 ∨ det3 (q x y) b2 b4 = 0) ∧
      (det3 (q x y) b1 b4 = 0 ∨ det3 (q x y) b2 b3 = 0) := by
    intro x y
    have p1 := PT (cross b1 b2) (cross b3 b4) (hq_zero (Or.inl (on _ _)))
      (hq_zero (Or.inl (on' _ _))) (hq_zero (Or.inr (on _ _))) (hq_zero (Or.inr (on' _ _))) x y
    have p2 := PT (cross b1 b3) (cross b2 b4) (hq_zero (Or.inl (on _ _)))
      (hq_zero (Or.inr (on _ _))) (hq_zero (Or.inl (on' _ _))) (hq_zero (Or.inr (on' _ _))) x y
    have p3 := PT (cross b1 b4) (cross b2 b3) (hq_zero (Or.inl (on _ _)))
      (hq_zero (Or.inr (on _ _))) (hq_zero (Or.inr (on' _ _))) (hq_zero (Or.inl (on' _ _))) x y
    simp only [hq, lf_cross] at p1 p2 p3
    exact ⟨mul_eq_zero.mp p1, mul_eq_zero.mp p2, mul_eq_zero.mp p3⟩
  -- four collinear block forms
  by_cases h4 : det3 b1 b2 b3 = 0 ∧ det3 b1 b2 b4 = 0
  · have hn := cn (i := 1) (j := 1) (i' := 1) (j' := 2) (by decide)
    have hp : ∀ w, (w = b1 ∨ w = b2 ∨ w = b3 ∨ w = b4) → lf w (cross b1 b2) = 0 := by
      intro w hw
      rw [lf_cross]
      rcases hw with rfl | rfl | rfl | rfl
      · exact det3_self12 _ _
      · exact det3_self13 _ _
      · rw [det3_cycle]; exact h4.1
      · rw [det3_cycle]; exact h4.2
    have h := PT (cross b1 b2) (cross b1 b2) (hq_zero (Or.inl (hp _ (Or.inl rfl))))
      (hq_zero (Or.inl (hp _ (Or.inr (Or.inl rfl)))))
      (hq_zero (Or.inl (hp _ (Or.inr (Or.inr (Or.inl rfl))))))
      (hq_zero (Or.inl (hp _ (Or.inr (Or.inr (Or.inr rfl))))))
    exact D.not_perp hn fun x y => mul_self_eq_zero.mp (h x y)
  -- otherwise a collinear triple with the fourth form off its line
  have c01 : ∀ {i j : Fin 3}, ¬(i = 0 ∧ j = 0) → cross (q i j) (q 0 0) ≠ 0 := fun h => cn h
  have tr := some_triple (c01 (by decide)) (c01 (by decide)) (c01 (by decide)) (c01 (by decide))
    (pair 0 0).1 (pair 0 0).2.1
  have n13 := ne (i := 1) (j := 1) (i' := 2) (j' := 1) (by decide)
  have n14 := ne (i := 1) (j := 1) (i' := 2) (j' := 2) (by decide)
  have n23 := ne (i := 1) (j := 2) (i' := 2) (j' := 1) (by decide)
  have n24 := ne (i := 1) (j := 2) (i' := 2) (j' := 2) (by decide)
  have n34 := ne (i := 2) (j := 1) (i' := 2) (j' := 2) (by decide)
  have sw : ∀ {w x y : V3}, det3 w x y = 0 ∨ det3 w y x = 0 → det3 w x y = 0 := by
    intro w x y h
    rcases h with h | h
    · exact h
    · rw [det3_swap23, h, neg_zero]
  have or_sw : ∀ {w x y w' x' y' : V3}, det3 w x y = 0 ∨ det3 w' x' y' = 0 →
      det3 w x y = 0 ∨ det3 w' y' x' = 0 := by
    intro w x y w' x' y' h
    rcases h with h | h
    · exact Or.inl h
    · right; rw [det3_swap23, h, neg_zero]
  have hb1 := D.norm 1 1
  have hb2 := D.norm 1 2
  have hb3 := D.norm 2 1
  have hb4 := D.norm 2 2
  rcases tr with t | t | t | t
  · -- `b1 b2 b3` collinear, `b4` off
    have hoff : det3 b1 b2 b4 ≠ 0 := fun h => h4 ⟨t, h⟩
    exact D.tri_case hd (a := 2) (s := 2) hb1 hb2 hb3 n13 n23 t hoff
      (fun x y => (pair x y).1) (fun x y => (pair x y).2.1)
  · -- `b1 b2 b4` collinear, `b3` off
    have hoff : det3 b1 b2 b3 ≠ 0 := fun h => h4 ⟨h, t⟩
    exact D.tri_case hd (a := 2) (s := 1) hb1 hb2 hb4 n14 n24 t hoff
      (fun x y => or_sw (pair x y).1) (fun x y => (pair x y).2.2)
  · -- `b1 b3 b4` collinear, `b2` off
    have hoff : det3 b1 b3 b2 ≠ 0 := by
      intro h
      apply h4
      have h' : det3 b1 b2 b3 = 0 := by simp only [det3] at h ⊢; linear_combination -h
      refine ⟨h', ?_⟩
      have h2 : det3 b1 b4 b3 = 0 := by simp only [det3] at t ⊢; linear_combination -t
      exact lines_meet h' h2 (cn (i := 1) (j := 1) (i' := 2) (j' := 1) (by decide))
    exact D.tri_case hd (a := 1) (s := 2) hb1 hb3 hb4 n14 n34 t hoff
      (fun x y => or_sw (pair x y).2.1) (fun x y => or_sw (pair x y).2.2)
  · -- `b2 b3 b4` collinear, `b1` off
    have hoff : det3 b2 b3 b1 ≠ 0 := by
      intro h
      apply h4
      have h' : det3 b1 b2 b3 = 0 := by simp only [det3] at h ⊢; linear_combination h
      refine ⟨h', ?_⟩
      have g1 : det3 b2 b1 b3 = 0 := by simp only [det3] at h' ⊢; linear_combination -h'
      have g2 : det3 b2 b4 b3 = 0 := by simp only [det3] at t ⊢; linear_combination -t
      have m := lines_meet g1 g2 (cn (i := 1) (j := 2) (i' := 2) (j' := 1) (by decide))
      simp only [det3] at m ⊢; linear_combination -m
    have P1 : ∀ x y, det3 (q x y) b2 b3 = 0 ∨ det3 (q x y) b4 b1 = 0 := by
      intro x y
      rcases (pair x y).2.2 with h | h
      · right; rw [det3_swap23, h, neg_zero]
      · exact Or.inl h
    have P2 : ∀ x y, det3 (q x y) b2 b4 = 0 ∨ det3 (q x y) b3 b1 = 0 := by
      intro x y
      rcases (pair x y).2.1 with h | h
      · right; rw [det3_swap23, h, neg_zero]
      · exact Or.inl h
    exact D.tri_case hd (a := 1) (s := 1) hb2 hb3 hb4 n24 n34 t hoff P1 P2

/-- **Grid form of the theorem.** -/
theorem Data.false (D : Data q z P) : False := by
  by_cases hB : ∀ i i' j j', i ≠ i' → j ≠ j' →
      (q i j' = q i j ∧ q i' j = q i j ∧ q i' j' = q i j) ∨
      (q i j ≠ q i j' ∧ q i j ≠ q i' j ∧ q i j ≠ q i' j' ∧ q i j' ≠ q i' j ∧ q i j' ≠ q i' j' ∧
        q i' j ≠ q i' j')
  · rcases allEq_or_distinct q hB with h | h
    · exact D.not_all_in_two (a := q 0 0) (b := q 0 0) fun i j => Or.inl (h i j)
    · exact D.distinct h
  · have hex : ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧
        ¬(q i j' = q i j ∧ q i' j = q i j ∧ q i' j' = q i j) ∧
        ¬(q i j ≠ q i j' ∧ q i j ≠ q i' j ∧ q i j ≠ q i' j' ∧ q i j' ≠ q i' j ∧
          q i j' ≠ q i' j' ∧ q i' j ≠ q i' j') := by
      by_contra hc
      apply hB
      intro i i' j j' hi hj
      by_contra h2
      exact hc ⟨i, i', j, j', hi, hj, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
    obtain ⟨i, i', j, j', hi, hj, hne, hnd⟩ := hex
    have n1 := D.norm i j
    have n2 := D.norm i j'
    have n3 := D.norm i' j
    have n4 := D.norm i' j'
    have hrep : q i j = q i j' ∨ q i j = q i' j ∨ q i j = q i' j' ∨ q i j' = q i' j ∨
        q i j' = q i' j' ∨ q i' j = q i' j' := by
      by_contra hc
      simp only [not_or] at hc
      exact hnd hc
    rcases hrep with e | e | e | e | e | e
    · exact D.caseI hi hj n1 n3 n4 (Or.inl rfl) (Or.inl e.symm) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr rfl)) hne
    · exact D.caseI hi hj n1 n2 n4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl e.symm)
        (Or.inr (Or.inr rfl)) hne
    · exact D.caseI hi hj n1 n2 n3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Or.inl e.symm) hne
    · exact D.caseI hi hj n1 n2 n4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl e.symm))
        (Or.inr (Or.inr rfl)) hne
    · exact D.caseI hi hj n1 n2 n3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Or.inr (Or.inl e.symm)) hne
    · exact D.caseI hi hj n1 n2 n3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (Or.inr (Or.inr e.symm)) hne

end

/-! ### Square layout -/

/-- The grid layout of `AdditiveGrid.lean`: grid cell `(a, s)` holds the root form of square
cell `(2s + a + 1, a + s)`. -/
def toGrid (y : Fin 3 → Fin 3 → V3) : Fin 3 → Fin 3 → V3 :=
  ![![y 1 0, y 0 1, y 2 2], ![y 2 1, y 1 2, y 0 0], ![y 0 2, y 2 0, y 1 1]]

/-- The square cell of grid cell `(a, s)`. -/
def gi (a s : Fin 3) : Fin 3 × Fin 3 := (2 * s + a + 1, a + s)

theorem toGrid_eq (y : Fin 3 → Fin 3 → V3) (a s : Fin 3) :
    toGrid y a s = y (gi a s).1 (gi a s).2 := by
  fin_cases a <;> fin_cases s <;> rfl

theorem gi_inj : ∀ a s a' s' : Fin 3, gi a s = gi a' s' → a = a' ∧ s = s' := by decide

theorem gi_surj : ∀ i j : Fin 3, ∃ a s, gi a s = (i, j) := by decide

/-- Row `i` minus column `j` of the cube sums. -/
def dd (y : Fin 3 → Fin 3 → V3) (i j : Fin 3) (X : V3) : ℝ :=
  ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3

/-- The grid rectangle cubic through the corner `(0, 0)`. -/
def Bg (y : Fin 3 → Fin 3 → V3) (a s : Fin 3) (X : V3) : ℝ :=
  lf (toGrid y a s) X ^ 3 - lf (toGrid y a 0) X ^ 3 - lf (toGrid y 0 s) X ^ 3 +
    lf (toGrid y 0 0) X ^ 3

/-- Each grid rectangle cubic is a fixed combination of row-minus-column cubics. -/
theorem Bg_comb (y : Fin 3 → Fin 3 → V3) (a s : Fin 3) : ∃ k0 k1 k2 k3 : ℝ, ∀ X,
    Bg y a s X = k0 * dd y 0 0 X + k1 * dd y 0 1 X + k2 * dd y 0 2 X + k3 * dd y 1 0 X := by
  rcases PlaneCubicLabels.fin3_cases a with rfl | rfl | rfl <;>
    rcases PlaneCubicLabels.fin3_cases s with rfl | rfl | rfl
  · exact ⟨0, 0, 0, 0, fun X => by simp only [Bg]; ring⟩
  · exact ⟨0, 0, 0, 0, fun X => by simp only [Bg]; ring⟩
  · exact ⟨0, 0, 0, 0, fun X => by simp only [Bg]; ring⟩
  · exact ⟨0, 0, 0, 0, fun X => by simp only [Bg]; ring⟩
  · refine ⟨-1, 1, 0, 1, fun X => ?_⟩
    simp only [Bg, dd, Fin.sum_univ_three]
    show lf (y 1 2) X ^ 3 - lf (y 2 1) X ^ 3 - lf (y 0 1) X ^ 3 + lf (y 1 0) X ^ 3 = _
    ring
  · refine ⟨-1, 1, 1, 1, fun X => ?_⟩
    simp only [Bg, dd, Fin.sum_univ_three]
    show lf (y 0 0) X ^ 3 - lf (y 2 1) X ^ 3 - lf (y 2 2) X ^ 3 + lf (y 1 0) X ^ 3 = _
    ring
  · exact ⟨0, 0, 0, 0, fun X => by simp only [Bg]; ring⟩
  · refine ⟨-1, 0, 0, 0, fun X => ?_⟩
    simp only [Bg, dd, Fin.sum_univ_three]
    show lf (y 2 0) X ^ 3 - lf (y 0 2) X ^ 3 - lf (y 0 1) X ^ 3 + lf (y 1 0) X ^ 3 = _
    ring
  · refine ⟨-1, 0, 1, 1, fun X => ?_⟩
    simp only [Bg, dd, Fin.sum_univ_three]
    show lf (y 1 1) X ^ 3 - lf (y 0 2) X ^ 3 - lf (y 2 2) X ^ 3 + lf (y 1 0) X ^ 3 = _
    ring

theorem cube_term {p : ℝ} (hp : p ≠ 0) (f X : V3) : p ^ 3 * lf (p⁻¹ • f) X ^ 3 = lf f X ^ 3 := by
  rw [lf_smul_left, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]

/-- The normalized grid data of a plane whose row-minus-column cubics are multiples of `F`. -/
theorem data_of (y : Fin 3 → Fin 3 → V3) (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0)
    (F : V3 → ℝ) (hdiv : ∀ i j, ∃ c : ℝ, ∀ X : V3, dd y i j X = c * F X)
    (P : V3) (hP : ∀ i j, dd y i j P = 0) (hpos : ∀ i j, 0 < lf (y i j) P)
    (hinj : Function.Injective2 fun i j => lf (y i j) P) :
    Data (fun a s => (lf (toGrid y a s) P)⁻¹ • toGrid y a s)
      (fun a s => lf (toGrid y a s) P ^ 3) P := by
  have hp : ∀ a s, 0 < lf (toGrid y a s) P := fun a s => by rw [toGrid_eq]; exact hpos _ _
  have hBF : ∀ a s, ∃ c, ∀ X, Bg y a s X = c * F X := by
    intro a s
    obtain ⟨k0, k1, k2, k3, hk⟩ := Bg_comb y a s
    obtain ⟨c0, h0⟩ := hdiv 0 0
    obtain ⟨c1, h1⟩ := hdiv 0 1
    obtain ⟨c2, h2⟩ := hdiv 0 2
    obtain ⟨c3, h3⟩ := hdiv 1 0
    exact ⟨k0 * c0 + k1 * c1 + k2 * c2 + k3 * c3, fun X => by
      rw [hk X, h0 X, h1 X, h2 X, h3 X]; ring⟩
  have hBP : ∀ a s, Bg y a s P = 0 := by
    intro a s
    obtain ⟨k0, k1, k2, k3, hk⟩ := Bg_comb y a s
    rw [hk P, hP, hP, hP, hP]; ring
  have rect : ∀ i i' j j' X, lf (toGrid y i j) X ^ 3 - lf (toGrid y i j') X ^ 3 -
      lf (toGrid y i' j) X ^ 3 + lf (toGrid y i' j') X ^ 3 =
      Bg y i j X - Bg y i j' X - Bg y i' j X + Bg y i' j' X := by
    intro i i' j j' X; simp only [Bg]; ring
  refine ⟨fun a s => ?_, fun a s => pow_pos (hp a s) 3, fun a s a' s' h => ?_,
    fun i i' j j' => ?_, ?_, rk_of _ _ F fun i i' j j' => ?_⟩
  · rw [lf_smul_left]; exact inv_mul_cancel₀ (hp a s).ne'
  · have e := cube_inj h
    rw [toGrid_eq, toGrid_eq] at e
    obtain ⟨e1, e2⟩ := hinj e
    exact gi_inj _ _ _ _ (Prod.ext e1 e2)
  · have := rect i i' j j' P
    rw [hBP, hBP, hBP, hBP] at this
    linarith
  · obtain ⟨i, j, k, l, m, o, hd⟩ := hemb
    obtain ⟨a1, s1, e1⟩ := gi_surj i j
    obtain ⟨a2, s2, e2⟩ := gi_surj k l
    obtain ⟨a3, s3, e3⟩ := gi_surj m o
    refine ⟨a1, s1, a2, s2, a3, s3, ?_⟩
    rw [det3_smul, toGrid_eq, toGrid_eq, toGrid_eq, e1, e2, e3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hpos _ _).ne')
      (inv_ne_zero (hpos _ _).ne')) (inv_ne_zero (hpos _ _).ne')) hd
  · obtain ⟨c1, e1⟩ := hBF i j
    obtain ⟨c2, e2⟩ := hBF i j'
    obtain ⟨c3, e3⟩ := hBF i' j
    obtain ⟨c4, e4⟩ := hBF i' j'
    refine ⟨c1 - c2 - c3 + c4, fun X => ?_⟩
    simp only [Rg]
    rw [cube_term (hp i j).ne', cube_term (hp i j').ne', cube_term (hp i' j).ne',
      cube_term (hp i' j').ne', rect, e1, e2, e3, e4]
    ring

/-- **No plane cubic through a positive distinct grid.** Let `y i j` be the nine root forms on a
plane `ℝ³` (square layout), three of them independent. Suppose every row-minus-column cube sum is
a scalar multiple of one function `F` on `ℝ³` (polynomial containment of the cubic `F = 0`, or of
the whole plane when all multiples vanish), and `P` is a semi-magic point of the plane with
positive pairwise distinct root values. Then we have a contradiction. -/
theorem no_plane_cubic (y : Fin 3 → Fin 3 → V3)
    (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0) (F : V3 → ℝ)
    (hdiv : ∀ i j, ∃ c : ℝ, ∀ X : V3, ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = c * F X)
    (P : V3) (hP : ∀ i j, ∑ k, lf (y i k) P ^ 3 = ∑ k, lf (y k j) P ^ 3)
    (hpos : ∀ i j, 0 < lf (y i j) P) (hinj : Function.Injective2 fun i j => lf (y i j) P) :
    False :=
  (data_of y hemb F hdiv P (fun i j => by rw [dd, hP i j, sub_self]) hpos hinj).false

/-- The same with the point on the curve: `F P = 0` replaces the semi-magic condition. -/
theorem no_plane_cubic_of_mem (y : Fin 3 → Fin 3 → V3)
    (hemb : ∃ i j k l m o, det3 (y i j) (y k l) (y m o) ≠ 0) (F : V3 → ℝ)
    (hdiv : ∀ i j, ∃ c : ℝ, ∀ X : V3, ∑ k, lf (y i k) X ^ 3 - ∑ k, lf (y k j) X ^ 3 = c * F X)
    (P : V3) (hFP : F P = 0) (hpos : ∀ i j, 0 < lf (y i j) P)
    (hinj : Function.Injective2 fun i j => lf (y i j) P) : False :=
  no_plane_cubic y hemb F hdiv P (fun i j => by
    obtain ⟨c, hc⟩ := hdiv i j
    have := hc P
    rw [hFP, mul_zero] at this
    linarith) hpos hinj

end OMA.SemiMagicCubes.PlaneCubic

#print axioms OMA.SemiMagicCubes.PlaneCubic.rk_of
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.kill
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.pt
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.nz
#print axioms OMA.SemiMagicCubes.PlaneCubic.allEq_or_distinct
#print axioms OMA.SemiMagicCubes.PlaneCubic.sig_zero
#print axioms OMA.SemiMagicCubes.PlaneCubic.e3comb
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.e3
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.caseI
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.eight
#print axioms OMA.SemiMagicCubes.PlaneCubic.outside_on_line
#print axioms OMA.SemiMagicCubes.PlaneCubic.some_triple
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.tri_case
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.distinct
#print axioms OMA.SemiMagicCubes.PlaneCubic.Data.false
#print axioms OMA.SemiMagicCubes.PlaneCubic.Bg_comb
#print axioms OMA.SemiMagicCubes.PlaneCubic.data_of
#print axioms OMA.SemiMagicCubes.PlaneCubic.no_plane_cubic
#print axioms OMA.SemiMagicCubes.PlaneCubic.no_plane_cubic_of_mem
