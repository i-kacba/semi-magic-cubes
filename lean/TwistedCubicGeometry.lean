import ConicSectionLines

/-!
# Twisted cubics: the binary cubic reductions

A real twisted cubic through a grid point is parametrized by `ℙ¹(ℝ)`. In an affine chart the nine
root coordinates restrict to real polynomials `f i j` (binary cubics of degree at most three; the
general lemmas below need no degree bound), in the additive grid layout of `AdditiveGrid.lean`:
every rectangle satisfies `f i j ³ + f k l ³ = f i l ³ + f k j ³` as polynomials (`TwGrid.rect`).
The point `P` is the parameter `t₀` with positive pairwise distinct values (`TwGrid.pos`,
`TwGrid.inj`), and the nine forms are not all proportional (`TwGrid.span`, implied by spanning
the binary cubics).

This file proves Lemma 1 of `twisted_cubic_reduction.md` and its common-zero statements:

* `cube_rel`: a relation `α u³ + β v³ + γ w³ = 0` with nonzero coefficients among nonzero real
  polynomials makes them proportional (Mathlib's `Polynomial.flt_catalan`, after removing the
  gcd).
* `binary_indep`: for independent `g, h`, the four cubic monomials in `g, h` are independent.
* `TwGrid.no_rank_one`, `TwGrid.no_rank_two`: every rectangle has rank at least three.
* `TwGrid.nonproportional`: the nine forms are pairwise nonproportional.
* `TwGrid.col_zero_iff`, `TwGrid.row_zero_iff`: at a real parameter, two columns agree in one row
  exactly when they agree in every row (likewise for rows).
* `TwGrid.base_point_real`, `TwGrid.base_point_unique`, `TwGrid.base_point_unique_infty`: the
  common zeros in `ℙ¹(ℂ)` of the four forms of a rectangle are at most one point, and it is real.
* `TwGrid.cube_diff`, `TwGrid.cube_diff_eq`: the "cube difference" linear conditions of the
  base-point section, `f m j - f m l ∈ ⟨(X - z)³⟩`.
* `no_common_zero`, `no_common_zero_infty`: spanning forms have no common zero, finite or at `∞`
  (so no block is `3 × 3`).
* `TwGrid.pair_count` (**conditional** on the hypothesis `hline`, the intersection number one with
  the real line `a = d, b = c`, which is not proved here): two base-point rectangles in a pair of
  rows force the third.
* `prop3_quadric`, `prop3_generator`: the positivity statements quoted in Proposition 3 for its
  six positive-dimensional components (the Singular decomposition itself is not checked).
-/

namespace OMA.SemiMagicCubes.TwistedCubicGeometry

open Polynomial OMA.SemiMagicCubes.ConicSection

/-! ### Cube relations among real polynomials -/

/-- **Three-term cube relation.** If `α u³ + β v³ + γ w³ = 0` with `α, β, γ, u, v, w` nonzero,
then `v` and `w` are constant multiples of `u`. -/
theorem cube_rel {u v w : ℝ[X]} {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : C α * u ^ 3 + C β * v ^ 3 + C γ * w ^ 3 = 0) :
    ∃ b c : ℝ, v = C b * u ∧ w = C c * u := by
  have hd0 : gcd u v ≠ 0 := fun e => hv ((gcd_eq_zero_iff u v).mp e).2
  obtain ⟨u', v', hu', hv', hunit⟩ := extract_gcd u v
  have hcop : IsCoprime u' v' := (gcd_isUnit_iff u' v').mp hunit
  set d := gcd u v
  have hwd : d ∣ w := by
    have e : C γ * w ^ 3 = d ^ 3 * (-(C α * u' ^ 3 + C β * v' ^ 3)) := by
      rw [hu', hv'] at h; linear_combination h
    have h3 : d ^ 3 ∣ C γ * w ^ 3 := ⟨_, e⟩
    rw [(isUnit_C.mpr hγ.isUnit).dvd_mul_left] at h3
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num)).mp h3
  obtain ⟨w', hw'⟩ := hwd
  have h' : C α * u' ^ 3 + C β * v' ^ 3 + C γ * w' ^ 3 = 0 := by
    have e : d ^ 3 * (C α * u' ^ 3 + C β * v' ^ 3 + C γ * w' ^ 3) = 0 := by
      rw [hu', hv', hw'] at h; linear_combination h
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 3 hd0)
  have nu : u' ≠ 0 := fun e => hu (by rw [hu', e, mul_zero])
  have nv : v' ≠ 0 := fun e => hv (by rw [hv', e, mul_zero])
  have nw : w' ≠ 0 := fun e => hw (by rw [hw', e, mul_zero])
  obtain ⟨d1, d2, d3⟩ := flt_catalan (k := ℝ) (p := 3) (q := 3) (r := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) nu nv nw
    hcop hα hβ hγ h'
  obtain ⟨a, ha⟩ : ∃ a, u' = C a := ⟨_, eq_C_of_natDegree_eq_zero d1⟩
  obtain ⟨b, hb⟩ : ∃ b, v' = C b := ⟨_, eq_C_of_natDegree_eq_zero d2⟩
  obtain ⟨c, hc⟩ : ∃ c, w' = C c := ⟨_, eq_C_of_natDegree_eq_zero d3⟩
  have ha0 : a ≠ 0 := fun e => nu (by rw [ha, e, C_0])
  refine ⟨b / a, c / a, ?_, ?_⟩
  · rw [hv', hu', ha, hb, mul_left_comm, ← C_mul, div_mul_cancel₀ b ha0]
  · rw [hw', hu', ha, hc, mul_left_comm, ← C_mul, div_mul_cancel₀ c ha0]

/-- A cube relation with two terms: `v³ = κ u³` and `u(t₀) ≠ 0` make `v` a multiple of `u`. -/
theorem cube_root_prop {u v : ℝ[X]} {κ : ℝ} {t₀ : ℝ} (hu : u.eval t₀ ≠ 0)
    (h : v ^ 3 = C κ * u ^ 3) : ∃ ρ : ℝ, v = C ρ * u := by
  refine ⟨v.eval t₀ / u.eval t₀, Polynomial.funext fun t => ?_⟩
  have e0 := congrArg (eval t₀) h
  have e1 := congrArg (eval t) h
  simp only [eval_pow, eval_mul, eval_C] at e0 e1
  simp only [eval_mul, eval_C]
  apply cube_inj
  have hκ : κ = (v.eval t₀ / u.eval t₀) ^ 3 := by
    field_simp
    linarith
  rw [e1, hκ]
  ring

/-! ### Cubic monomials in two independent polynomials -/

theorem lead_zero {p q : ℝ[X]} {a : ℝ} (hp : p ≠ 0) (hq : q.natDegree < p.natDegree)
    (h : C a * p + q = 0) : a = 0 := by
  have e := congrArg (fun r => r.coeff p.natDegree) h
  simp only [coeff_add, coeff_C_mul, coeff_zero] at e
  rw [coeff_eq_zero_of_natDegree_lt hq, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right (leadingCoeff_ne_zero.mpr hp)

theorem natDegree_C_mul_add_le {p q : ℝ[X]} {a : ℝ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : (C a * p + q).natDegree ≤ n :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le a p).trans hp) hq

/-- Four polynomials of strictly decreasing degrees are independent. -/
theorem four_deg {p0 p1 p2 p3 : ℝ[X]} (h0 : p0 ≠ 0) (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (h3 : p3 ≠ 0)
    (d01 : p1.natDegree < p0.natDegree) (d12 : p2.natDegree < p1.natDegree)
    (d23 : p3.natDegree < p2.natDegree) {c0 c1 c2 c3 : ℝ}
    (h : C c0 * p0 + C c1 * p1 + C c2 * p2 + C c3 * p3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have e0 : c0 = 0 := by
    refine lead_zero h0 (q := C c1 * p1 + (C c2 * p2 + C c3 * p3)) ?_ (by rw [← h]; ring)
    refine lt_of_le_of_lt (natDegree_C_mul_add_le le_rfl ?_) d01
    exact natDegree_C_mul_add_le d12.le ((natDegree_C_mul_le _ _).trans (d23.trans d12).le)
  rw [e0, C_0, zero_mul, zero_add] at h
  have e1 : c1 = 0 := by
    refine lead_zero h1 (q := C c2 * p2 + C c3 * p3) ?_ (by rw [← h]; ring)
    exact lt_of_le_of_lt (natDegree_C_mul_add_le le_rfl ((natDegree_C_mul_le _ _).trans d23.le))
      d12
  rw [e1, C_0, zero_mul, zero_add] at h
  have e2 : c2 = 0 :=
    lead_zero h2 (q := C c3 * p3) (lt_of_le_of_lt (natDegree_C_mul_le _ _) d23) h
  rw [e2, C_0, zero_mul, zero_add] at h
  refine ⟨e0, e1, e2, ?_⟩
  rcases mul_eq_zero.mp h with e | e
  · exact C_eq_zero.mp e
  · exact absurd e h3

theorem binary_indep_lt {g h : ℝ[X]} (hg : g ≠ 0) (hh : h ≠ 0) (hlt : h.natDegree < g.natDegree)
    {c0 c1 c2 c3 : ℝ}
    (hc : C c0 * g ^ 3 + C c1 * (g ^ 2 * h) + C c2 * (g * h ^ 2) + C c3 * h ^ 3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have g2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  refine four_deg (pow_ne_zero 3 hg) (mul_ne_zero g2 hh) (mul_ne_zero hg h2) (pow_ne_zero 3 hh)
    ?_ ?_ ?_ hc
  · rw [natDegree_mul g2 hh, natDegree_pow, natDegree_pow]; omega
  · rw [natDegree_mul g2 hh, natDegree_mul hg h2, natDegree_pow, natDegree_pow]; omega
  · rw [natDegree_mul hg h2, natDegree_pow, natDegree_pow]; omega

/-- **Independence of cubic monomials.** If `g, h` are linearly independent, then
`g³, g²h, gh², h³` are linearly independent. -/
theorem binary_indep {g h : ℝ[X]} (hgh : ∀ x y : ℝ, C x * g + C y * h = 0 → x = 0 ∧ y = 0)
    {c0 c1 c2 c3 : ℝ}
    (hc : C c0 * g ^ 3 + C c1 * (g ^ 2 * h) + C c2 * (g * h ^ 2) + C c3 * h ^ 3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have hg : g ≠ 0 := fun e => one_ne_zero (hgh 1 0 (by rw [e]; simp)).1
  have hh : h ≠ 0 := fun e => one_ne_zero (hgh 0 1 (by rw [e]; simp)).2
  -- the case of distinct degrees, in either order
  have swap : h.natDegree ≠ g.natDegree → ∀ {e0 e1 e2 e3 : ℝ},
      C e0 * g ^ 3 + C e1 * (g ^ 2 * h) + C e2 * (g * h ^ 2) + C e3 * h ^ 3 = 0 →
      e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 0 := by
    intro hne e0 e1 e2 e3 he
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact binary_indep_lt hg hh hlt he
    · obtain ⟨a, b, c, d⟩ := binary_indep_lt hh hg hlt (c0 := e3) (c1 := e2) (c2 := e1) (c3 := e0)
        (by linear_combination he)
      exact ⟨d, c, b, a⟩
  by_cases hne : h.natDegree = g.natDegree
  · -- equal degrees: replace `g` by `g' = g - λ h` of lower degree
    set l := g.leadingCoeff / h.leadingCoeff
    have hl : l ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh)
    set g' := g - C l * h
    have hg' : g' ≠ 0 := by
      intro e
      exact one_ne_zero (hgh 1 (-l) (by rw [sub_eq_zero] at e; rw [e]; simp)).1
    have hdeg : g'.natDegree < h.natDegree := by
      have hdg : g.degree = (C l * h).degree := by
        rw [degree_C_mul hl, degree_eq_natDegree hg, degree_eq_natDegree hh, hne]
      have hlc : g.leadingCoeff = (C l * h).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hh)]
      have := degree_sub_lt_left hdg hg hlc
      rw [hne]
      exact natDegree_lt_natDegree hg' this
    have hgh' : ∀ x y : ℝ, C x * g' + C y * h = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy
      have e := hgh x (y - x * l) (by rw [← hxy]; simp only [g', map_sub, map_mul]; ring)
      exact ⟨e.1, by rw [e.1, zero_mul, sub_zero] at e; exact e.2⟩
    have hg'h : h.natDegree ≠ g'.natDegree := fun e => (lt_irrefl _ (e ▸ hdeg))
    have key : C c0 * g' ^ 3 + C (3 * l * c0 + c1) * (g' ^ 2 * h) +
        C (3 * l ^ 2 * c0 + 2 * l * c1 + c2) * (g' * h ^ 2) +
        C (l ^ 3 * c0 + l ^ 2 * c1 + l * c2 + c3) * h ^ 3 = 0 := by
      rw [← hc]
      simp only [g', map_add, map_mul, map_pow, map_ofNat]
      ring
    have hg'0 : g' ≠ 0 := hg'
    obtain ⟨a, b, c, d⟩ : c0 = 0 ∧ 3 * l * c0 + c1 = 0 ∧ 3 * l ^ 2 * c0 + 2 * l * c1 + c2 = 0 ∧
        l ^ 3 * c0 + l ^ 2 * c1 + l * c2 + c3 = 0 := by
      rcases lt_or_gt_of_ne hg'h with hlt | hlt
      · exact binary_indep_lt hg'0 hh hlt key
      · obtain ⟨a, b, c, d⟩ := binary_indep_lt hh hg'0 hlt
          (c0 := l ^ 3 * c0 + l ^ 2 * c1 + l * c2 + c3) (c1 := 3 * l ^ 2 * c0 + 2 * l * c1 + c2)
          (c2 := 3 * l * c0 + c1) (c3 := c0) (by linear_combination key)
        exact ⟨d, c, b, a⟩
    have e1 : c1 = 0 := by rw [a] at b; linarith
    have e2 : c2 = 0 := by rw [a, e1] at c; linarith
    have e3 : c3 = 0 := by rw [a, e1, e2] at d; linarith
    exact ⟨a, e1, e2, e3⟩
  · exact swap hne hc

/-! ### The grid -/

/-- A real parametrized grid of root forms with a positive distinct point at `t₀`. -/
structure TwGrid (f : Fin 3 → Fin 3 → ℝ[X]) (t₀ : ℝ) : Prop where
  rect : ∀ i k j l, f i j ^ 3 + f k l ^ 3 = f i l ^ 3 + f k j ^ 3
  pos : ∀ i j, 0 < (f i j).eval t₀
  inj : ∀ i j i' j', (f i j).eval t₀ = (f i' j').eval t₀ → i = i' ∧ j = j'
  span : ¬ ∃ h : ℝ[X], ∀ i j, ∃ c : ℝ, f i j = C c * h

theorem fin3_third : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide

theorem fin3_cover : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by
  decide

theorem fin3_ne_succ : ∀ a : Fin 3, a ≠ a + 1 := by decide

theorem cube_ne {x y : ℝ} (h : x ≠ y) : x ^ 3 ≠ y ^ 3 := fun e => h (cube_inj e)

section
variable {f : Fin 3 → Fin 3 → ℝ[X]} {t₀ : ℝ}

theorem TwGrid.ne_zero (G : TwGrid f t₀) (i j : Fin 3) : f i j ≠ 0 := by
  intro e
  have := G.pos i j
  rw [e, eval_zero] at this
  exact lt_irrefl _ this

theorem TwGrid.val_ne (G : TwGrid f t₀) {i j i' j' : Fin 3} (h : ¬(i = i' ∧ j = j')) :
    (f i j).eval t₀ ≠ (f i' j').eval t₀ := fun e => h (G.inj _ _ _ _ e)

/-- **No rectangle of rank one.** -/
theorem TwGrid.no_rank_one (G : TwGrid f t₀) {i k j l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l)
    {h : ℝ[X]} {a b c d : ℝ} (ha : f i j = C a * h) (hb : f k l = C b * h)
    (hc : f i l = C c * h) (hd : f k j = C d * h) : False := by
  have ev : ∀ {x : ℝ} {p : ℝ[X]}, p = C x * h → p.eval t₀ = x * h.eval t₀ := fun e => by
    rw [e, eval_mul, eval_C]
  have hh0 : h.eval t₀ ≠ 0 := fun e => by
    have := G.pos i j; rw [ev ha, e, mul_zero] at this; exact lt_irrefl _ this
  have hh : h ≠ 0 := fun e => hh0 (by rw [e, eval_zero])
  obtain ⟨m, him, hkm⟩ := fin3_third i k hik
  obtain ⟨n, hjn, hln⟩ := fin3_third j l hjl
  -- third row in columns `j, l`
  have hac : a ≠ c := fun e => G.val_ne (fun x => hjl x.2) (by rw [ev ha, ev hc, e])
  obtain ⟨x1, x2, ex1, ex2⟩ : ∃ x1 x2 : ℝ, f m j = C x1 * h ∧ f m l = C x2 * h := by
    obtain ⟨x1, x2, e1, e2⟩ := cube_rel (u := h) (v := f m j) (w := f m l)
      (α := a ^ 3 - c ^ 3) (β := -1) (γ := 1) (sub_ne_zero.mpr (cube_ne hac)) (by norm_num)
      one_ne_zero hh (G.ne_zero m j) (G.ne_zero m l) (by
        have e := G.rect i m j l
        rw [ha, hc] at e
        simp only [map_sub, map_pow, map_neg, map_one]
        linear_combination e)
    exact ⟨x1, x2, e1, e2⟩
  -- third column in rows `i, k`
  have had : a ≠ d := fun e => G.val_ne (fun x => hik x.1) (by rw [ev ha, ev hd, e])
  obtain ⟨y1, y2, ey1, ey2⟩ : ∃ y1 y2 : ℝ, f k n = C y1 * h ∧ f i n = C y2 * h := by
    obtain ⟨y1, y2, e1, e2⟩ := cube_rel (u := h) (v := f k n) (w := f i n)
      (α := a ^ 3 - d ^ 3) (β := 1) (γ := -1) (sub_ne_zero.mpr (cube_ne had)) one_ne_zero
      (by norm_num) hh (G.ne_zero k n) (G.ne_zero i n) (by
        have e := G.rect i k j n
        rw [ha, hd] at e
        simp only [map_sub, map_pow, map_neg, map_one]
        linear_combination e)
    exact ⟨y1, y2, e1, e2⟩
  -- the last cell
  obtain ⟨z1, ez1⟩ : ∃ z1 : ℝ, f m n = C z1 * h := by
    refine cube_root_prop (κ := y2 ^ 3 + x1 ^ 3 - a ^ 3) hh0 ?_
    have e := G.rect i m j n
    rw [ha, ey2, ex1] at e
    simp only [map_sub, map_add, map_pow]
    linear_combination e
  apply G.span
  refine ⟨h, fun x y => ?_⟩
  rcases fin3_cover i k m x hik him hkm with rfl | rfl | rfl <;>
    rcases fin3_cover j l n y hjl hjn hln with rfl | rfl | rfl
  exacts [⟨_, ha⟩, ⟨_, hc⟩, ⟨_, ey2⟩, ⟨_, hd⟩, ⟨_, hb⟩, ⟨_, ey1⟩, ⟨_, ex1⟩, ⟨_, ex2⟩, ⟨_, ez1⟩]

theorem prop_of_minor {xa ya xb yb : ℝ} (h0 : ¬(xa = 0 ∧ ya = 0)) (hm : xa * yb - ya * xb = 0) :
    ∃ μ : ℝ, xb = μ * xa ∧ yb = μ * ya := by
  by_cases hx : xa = 0
  · have hy : ya ≠ 0 := fun e => h0 ⟨hx, e⟩
    refine ⟨yb / ya, ?_, by field_simp⟩
    rw [hx, mul_zero]
    rw [hx, zero_mul, zero_sub, neg_eq_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hy
  · refine ⟨xb / xa, by field_simp, ?_⟩
    field_simp
    linarith

/-- **No rectangle of rank at most two.** -/
theorem TwGrid.no_rank_two (G : TwGrid f t₀) {i k j l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l)
    {g h : ℝ[X]} {xa ya xb yb xc yc xd yd : ℝ} (ha : f i j = C xa * g + C ya * h)
    (hb : f k l = C xb * g + C yb * h) (hc : f i l = C xc * g + C yc * h)
    (hd : f k j = C xd * g + C yd * h) : False := by
  have ev : ∀ {x y : ℝ} {p : ℝ[X]}, p = C x * g + C y * h →
      p.eval t₀ = x * g.eval t₀ + y * h.eval t₀ := fun e => by
    rw [e, eval_add, eval_mul, eval_mul, eval_C, eval_C]
  by_cases hgh : ∀ x y : ℝ, C x * g + C y * h = 0 → x = 0 ∧ y = 0
  · have hrel := G.rect i k j l
    rw [ha, hb, hc, hd] at hrel
    obtain ⟨e0, e1, e2, e3⟩ := binary_indep hgh
      (c0 := xa ^ 3 + xb ^ 3 - xc ^ 3 - xd ^ 3)
      (c1 := 3 * (xa ^ 2 * ya + xb ^ 2 * yb - xc ^ 2 * yc - xd ^ 2 * yd))
      (c2 := 3 * (xa * ya ^ 2 + xb * yb ^ 2 - xc * yc ^ 2 - xd * yd ^ 2))
      (c3 := ya ^ 3 + yb ^ 3 - yc ^ 3 - yd ^ 3) (by
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        linear_combination hrel)
    have hS : OnSurface xa ya xb yb xc yc xd yd :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    by_cases hr : RankTwo xa ya xb yb xc yc xd yd
    · refine no_rankTwo_line_through_positive hr (lineOn_iff_onSurface.mpr hS)
        (σ := g.eval t₀) (τ := h.eval t₀) ?_ ?_ ?_ ?_
      · rw [← ev ha]; exact G.pos i j
      · rw [← ev hb]; exact G.pos k l
      · rw [← ev ha, ← ev hc]; exact G.val_ne fun x => hjl x.2
      · rw [← ev ha, ← ev hd]; exact G.val_ne fun x => hik x.1
    · simp only [RankTwo, not_or, not_not] at hr
      obtain ⟨m1, m2, m3, -, -, -⟩ := hr
      have h0 : ¬(xa = 0 ∧ ya = 0) := fun ⟨e1, e2⟩ => G.ne_zero i j (by rw [ha, e1, e2]; simp)
      obtain ⟨μb, hb1, hb2⟩ := prop_of_minor h0 m1
      obtain ⟨μc, hc1, hc2⟩ := prop_of_minor h0 m2
      obtain ⟨μd, hd1, hd2⟩ := prop_of_minor h0 m3
      have scale : ∀ {μ x y : ℝ}, x = μ * xa → y = μ * ya →
          C x * g + C y * h = C μ * f i j := fun e1 e2 => by
        rw [ha, e1, e2]; simp only [map_mul]; ring
      exact G.no_rank_one hik hjl (h := f i j) (a := 1) (b := μb) (c := μc) (d := μd)
        (by rw [C_1, one_mul]) (by rw [hb]; exact scale hb1 hb2) (by rw [hc]; exact scale hc1 hc2)
        (by rw [hd]; exact scale hd1 hd2)
  · simp only [not_forall, not_and_or] at hgh
    obtain ⟨x, y, hxy, hne⟩ := hgh
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by rcases hne with h' | h'; exacts [absurd hx h', h']
      have hh : h = 0 := by
        rw [hx, C_0, zero_mul, zero_add] at hxy
        exact (mul_eq_zero.mp hxy).resolve_left (C_ne_zero.mpr hy)
      have red : ∀ {p : ℝ[X]} {u v : ℝ}, p = C u * g + C v * h → p = C u * g := fun e => by
        rw [e, hh, mul_zero, add_zero]
      exact G.no_rank_one hik hjl (red ha) (red hb) (red hc) (red hd)
    · have hg : g = C (-y / x) * h := by
        have e : C x * g = -(C y * h) := eq_neg_of_add_eq_zero_left hxy
        have hx' : C x ≠ 0 := C_ne_zero.mpr hx
        apply mul_left_cancel₀ hx'
        rw [e, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hx, map_neg, neg_mul]
      have red : ∀ {p : ℝ[X]} {u v : ℝ}, p = C u * g + C v * h → p = C (u * (-y / x) + v) * h :=
        fun e => by rw [e, hg]; simp only [map_add, map_mul]; ring
      exact G.no_rank_one hik hjl (red ha) (red hb) (red hc) (red hd)

/-- **The nine forms are pairwise nonproportional.** -/
theorem TwGrid.nonproportional (G : TwGrid f t₀) {i j k l : Fin 3} (hne : ¬(i = k ∧ j = l))
    (μ : ℝ) : f k l ≠ C μ * f i j := by
  intro hμ
  have ev : (f k l).eval t₀ = μ * (f i j).eval t₀ := by rw [hμ, eval_mul, eval_C]
  have hμ1 : μ ≠ 1 := fun e => G.val_ne (fun x => hne ⟨x.1.symm, x.2.symm⟩)
    (by rw [ev, e, one_mul])
  have hμ3 : 1 - μ ^ 3 ≠ 0 := sub_ne_zero.mpr fun e => hμ1 (cube_inj (by rw [← e]; ring))
  have one : f i j = C 1 * f i j := by rw [C_1, one_mul]
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun e => hne ⟨rfl, e⟩
    obtain ⟨m, hm⟩ : ∃ m, i ≠ m := ⟨i + 1, fin3_ne_succ i⟩
    obtain ⟨b, c, eb, ec⟩ := cube_rel (u := f i j) (v := f m l) (w := f m j) (α := 1 - μ ^ 3)
      (β := 1) (γ := -1) hμ3 one_ne_zero (by norm_num) (G.ne_zero i j) (G.ne_zero m l)
      (G.ne_zero m j) (by
        have e := G.rect i m j l
        rw [hμ] at e
        simp only [map_sub, map_pow, map_one, map_neg]
        linear_combination e)
    exact G.no_rank_one hm hjl one eb hμ ec
  · by_cases hjl : j = l
    · subst hjl
      obtain ⟨n, hn⟩ : ∃ n, j ≠ n := ⟨j + 1, fin3_ne_succ j⟩
      obtain ⟨b, c, eb, ec⟩ := cube_rel (u := f i j) (v := f k n) (w := f i n) (α := 1 - μ ^ 3)
        (β := 1) (γ := -1) hμ3 one_ne_zero (by norm_num) (G.ne_zero i j) (G.ne_zero k n)
        (G.ne_zero i n) (by
          have e := G.rect i k j n
          rw [hμ] at e
          simp only [map_sub, map_pow, map_one, map_neg]
          linear_combination e)
      exact G.no_rank_one hik hn one eb ec hμ
    · have hμp : 0 < μ := by
        have h1 := G.pos k l
        have h2 := G.pos i j
        rw [ev] at h1
        exact pos_of_mul_pos_left h1 h2.le
      have hμ3' : 1 + μ ^ 3 ≠ 0 := by positivity
      obtain ⟨b, c, eb, ec⟩ := cube_rel (u := f i j) (v := f i l) (w := f k j) (α := 1 + μ ^ 3)
        (β := -1) (γ := -1) hμ3' (by norm_num) (by norm_num) (G.ne_zero i j) (G.ne_zero i l)
        (G.ne_zero k j) (by
          have e := G.rect i k j l
          rw [hμ] at e
          simp only [map_add, map_pow, map_one, map_neg]
          linear_combination e)
      exact G.no_rank_one hik hjl one hμ eb ec

/-! ### Common zeros -/

/-- At a real parameter, columns `j, l` agree in row `i` exactly when they agree in row `k`. -/
theorem TwGrid.col_zero_iff (G : TwGrid f t₀) (i k j l : Fin 3) (t : ℝ) :
    (f i j).eval t = (f i l).eval t ↔ (f k j).eval t = (f k l).eval t := by
  have e := congrArg (eval t) (G.rect i k j l)
  simp only [eval_add, eval_pow] at e
  constructor
  · intro h; exact cube_inj (by rw [h] at e; linarith)
  · intro h; exact cube_inj (by rw [h] at e; linarith)

/-- At a real parameter, rows `i, k` agree in column `j` exactly when they agree in column `l`. -/
theorem TwGrid.row_zero_iff (G : TwGrid f t₀) (i k j l : Fin 3) (t : ℝ) :
    (f i j).eval t = (f k j).eval t ↔ (f i l).eval t = (f k l).eval t := by
  have e := congrArg (eval t) (G.rect i k j l)
  simp only [eval_add, eval_pow] at e
  constructor
  · intro h; exact cube_inj (by rw [h] at e; linarith)
  · intro h; exact cube_inj (by rw [h] at e; linarith)

/-- A form of degree at most three divisible by a quadratic `q` lies in `⟨q, X q⟩`. -/
theorem in_span_of_dvd {p q : ℝ[X]} (hp : p.natDegree ≤ 3) (hq : q.natDegree = 2)
    (hdvd : q ∣ p) : ∃ x y : ℝ, p = C x * q + C y * (X * q) := by
  obtain ⟨r, hr⟩ := hdvd
  have hr1 : r.natDegree ≤ 1 := by
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]; exact zero_le_one
    · have hq0 : q ≠ 0 := fun e => by rw [e, natDegree_zero] at hq; exact absurd hq (by norm_num)
      have := natDegree_mul hq0 h0
      rw [← hr] at this
      omega
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hr, eq_X_add_C_of_natDegree_le_one hr1]
  ring

/-- A form of degree at most two divisible by a linear `X - z` lies in `⟨X - z, X (X - z)⟩`. -/
theorem in_span_of_dvd_lin {p : ℝ[X]} (hp : p.natDegree ≤ 2) (z : ℝ) (hdvd : (X - C z) ∣ p) :
    ∃ x y : ℝ, p = C x * (X - C z) + C y * (X * (X - C z)) := by
  obtain ⟨r, hr⟩ := hdvd
  have hr1 : r.natDegree ≤ 1 := by
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]; exact zero_le_one
    · have := natDegree_mul (X_sub_C_ne_zero z) h0
      rw [← hr, natDegree_X_sub_C] at this
      omega
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hr, eq_X_add_C_of_natDegree_le_one hr1]
  ring

/-- **A base point is real.** The four forms of a rectangle (degree at most three) have no common
nonreal root. -/
theorem TwGrid.base_point_real (G : TwGrid f t₀) (hdeg : ∀ i j, (f i j).natDegree ≤ 3)
    {i k j l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) {z : ℂ} (hz : z.im ≠ 0)
    (h1 : aeval z (f i j) = 0) (h2 : aeval z (f k l) = 0) (h3 : aeval z (f i l) = 0)
    (h4 : aeval z (f k j) = 0) : False := by
  set q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
  have hq : q.natDegree = 2 := by
    have : q = X ^ 2 + (-(C (2 * z.re) * X) + C (‖z‖ ^ 2)) := by simp only [q]; ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by norm_num : 1 < 2)
    · rw [natDegree_neg]; exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; exact zero_le_one
  have sp : ∀ {a b : Fin 3}, aeval z (f a b) = 0 → ∃ x y : ℝ, f a b = C x * q + C y * (X * q) :=
    fun h => in_span_of_dvd (hdeg _ _) hq (quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ h hz)
  obtain ⟨xa, ya, ea⟩ := sp h1
  obtain ⟨xb, yb, eb⟩ := sp h2
  obtain ⟨xc, yc, ec⟩ := sp h3
  obtain ⟨xd, yd, ed⟩ := sp h4
  exact G.no_rank_two hik hjl ea eb ec ed

/-- **A base point is unique.** The four forms of a rectangle (degree at most three) have no two
distinct common real roots. -/
theorem TwGrid.base_point_unique (G : TwGrid f t₀) (hdeg : ∀ i j, (f i j).natDegree ≤ 3)
    {i k j l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) {z z' : ℝ} (hzz : z ≠ z')
    (h1 : (f i j).IsRoot z ∧ (f i j).IsRoot z') (h2 : (f k l).IsRoot z ∧ (f k l).IsRoot z')
    (h3 : (f i l).IsRoot z ∧ (f i l).IsRoot z') (h4 : (f k j).IsRoot z ∧ (f k j).IsRoot z') :
    False := by
  set q : ℝ[X] := (X - C z) * (X - C z')
  have hq : q.natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero z) (X_sub_C_ne_zero z'), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hcop : IsCoprime (X - C z) (X - C z') :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hzz).isUnit
  have sp : ∀ {p : ℝ[X]}, p.natDegree ≤ 3 → p.IsRoot z ∧ p.IsRoot z' →
      ∃ x y : ℝ, p = C x * q + C y * (X * q) := fun hp h =>
    in_span_of_dvd hp hq (hcop.mul_dvd (dvd_iff_isRoot.mpr h.1) (dvd_iff_isRoot.mpr h.2))
  obtain ⟨xa, ya, ea⟩ := sp (hdeg _ _) h1
  obtain ⟨xb, yb, eb⟩ := sp (hdeg _ _) h2
  obtain ⟨xc, yc, ec⟩ := sp (hdeg _ _) h3
  obtain ⟨xd, yd, ed⟩ := sp (hdeg _ _) h4
  exact G.no_rank_two hik hjl ea eb ec ed

/-- **A base point at infinity is unique.** If the four forms of a rectangle vanish at `∞`
(degree at most two), they have no common real root. -/
theorem TwGrid.base_point_unique_infty (G : TwGrid f t₀) {i k j l : Fin 3} (hik : i ≠ k)
    (hjl : j ≠ l) (d1 : (f i j).natDegree ≤ 2) (d2 : (f k l).natDegree ≤ 2)
    (d3 : (f i l).natDegree ≤ 2) (d4 : (f k j).natDegree ≤ 2) {z : ℝ} (h1 : (f i j).IsRoot z)
    (h2 : (f k l).IsRoot z) (h3 : (f i l).IsRoot z) (h4 : (f k j).IsRoot z) : False := by
  obtain ⟨xa, ya, ea⟩ := in_span_of_dvd_lin d1 z (dvd_iff_isRoot.mpr h1)
  obtain ⟨xb, yb, eb⟩ := in_span_of_dvd_lin d2 z (dvd_iff_isRoot.mpr h2)
  obtain ⟨xc, yc, ec⟩ := in_span_of_dvd_lin d3 z (dvd_iff_isRoot.mpr h3)
  obtain ⟨xd, yd, ed⟩ := in_span_of_dvd_lin d4 z (dvd_iff_isRoot.mpr h4)
  exact G.no_rank_two hik hjl ea eb ec ed

/-! ### Linear conditions at a base point -/

/-- **Cube differences at a base point.** If `(i, j), (i, l)` vanish at `z` while row `m` agrees in
columns `j, l` at `z` with a nonzero value, then `(X - z)³` divides `f m j - f m l`. -/
theorem TwGrid.cube_diff (G : TwGrid f t₀) {i m j l : Fin 3} {z : ℝ} (hij : (f i j).IsRoot z)
    (hil : (f i l).IsRoot z) (hval : (f m j).eval z ≠ 0)
    (heq : (f m j).eval z = (f m l).eval z) : (X - C z) ^ 3 ∣ f m j - f m l := by
  have hD : (X - C z) ^ 3 ∣ (f m j - f m l) * (f m j ^ 2 + f m j * f m l + f m l ^ 2) := by
    have e : (f m j - f m l) * (f m j ^ 2 + f m j * f m l + f m l ^ 2) = f i j ^ 3 - f i l ^ 3 := by
      have r := G.rect i m j l
      linear_combination -r
    rw [e]
    exact dvd_sub (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hij) 3)
      (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hil) 3)
  have hnot : ¬(f m j ^ 2 + f m j * f m l + f m l ^ 2).IsRoot z := by
    simp only [IsRoot, eval_add, eval_pow, eval_mul, ← heq]
    intro h0
    apply hval
    nlinarith [sq_nonneg ((f m j).eval z)]
  have hcop : IsCoprime ((X - C z) ^ 3) (f m j ^ 2 + f m j * f m l + f m l ^ 2) :=
    ((irreducible_X_sub_C z).coprime_iff_not_dvd.mpr fun h => hnot (dvd_iff_isRoot.mp h)).pow_left
  exact hcop.dvd_of_dvd_mul_right hD

/-- With degree at most three, the cube difference is a multiple of `(X - z)³`. -/
theorem TwGrid.cube_diff_eq (G : TwGrid f t₀) (hdeg : ∀ i j, (f i j).natDegree ≤ 3)
    {i m j l : Fin 3} {z : ℝ} (hij : (f i j).IsRoot z) (hil : (f i l).IsRoot z)
    (hval : (f m j).eval z ≠ 0) (heq : (f m j).eval z = (f m l).eval z) :
    ∃ c : ℝ, f m j - f m l = C c * (X - C z) ^ 3 := by
  obtain ⟨r, hr⟩ := G.cube_diff hij hil hval heq
  have hq : ((X - C z) ^ 3).natDegree = 3 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hr0 : r.natDegree = 0 := by
    by_cases h0 : r = 0
    · rw [h0, natDegree_zero]
    · have hsub : (f m j - f m l).natDegree ≤ 3 :=
        (natDegree_sub_le _ _).trans (max_le (hdeg m j) (hdeg m l))
      have := natDegree_mul (pow_ne_zero 3 (X_sub_C_ne_zero z)) h0
      rw [← hr, hq] at this
      omega
  refine ⟨r.coeff 0, ?_⟩
  conv_lhs => rw [hr, eq_C_of_natDegree_eq_zero hr0]
  ring

/-- If the nine forms span the binary cubics (so the constant `1` lies in their span), they have
no common real zero. -/
theorem no_common_zero (f : Fin 3 → Fin 3 → ℝ[X])
    (hspan : (1 : ℝ[X]) ∈ Submodule.span ℝ (Set.range fun c : Fin 3 × Fin 3 => f c.1 c.2))
    (z : ℝ) : ¬ ∀ i j, (f i j).IsRoot z := by
  intro h
  have hle : Submodule.span ℝ (Set.range fun c : Fin 3 × Fin 3 => f c.1 c.2) ≤
      LinearMap.ker (leval z) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact h c.1 c.2
  have := hle hspan
  simp [leval] at this

/-- If the nine forms span the binary cubics (so `X³` lies in their span), they do not all vanish
at `∞` (degree at most two). -/
theorem no_common_zero_infty (f : Fin 3 → Fin 3 → ℝ[X])
    (hspan : (X ^ 3 : ℝ[X]) ∈ Submodule.span ℝ (Set.range fun c : Fin 3 × Fin 3 => f c.1 c.2)) :
    ¬ ∀ i j, (f i j).natDegree ≤ 2 := by
  intro h
  have hle : Submodule.span ℝ (Set.range fun c : Fin 3 × Fin 3 => f c.1 c.2) ≤
      LinearMap.ker (lcoeff ℝ 3) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h c.1 c.2) (by norm_num))
  have := hle hspan
  simp at this

/-- **Base-point rectangles in a pair of rows** (conditional). Suppose that for the rectangle on
columns `l, l'` of rows `i, k`, unless its four forms share a real zero, the two equal-row
differences share at most one real zero (`hline`: the intersection number one with the real
line `a = d, b = c`, which is not proved here). If the rectangles on columns `j, l` and `j, l'` have
base points, so does the rectangle on `l, l'`. -/
theorem TwGrid.pair_count (G : TwGrid f t₀) {i k j l l' : Fin 3}
    (hline : (¬ ∃ w : ℝ, (f i l).IsRoot w ∧ (f k l).IsRoot w ∧ (f i l').IsRoot w ∧
        (f k l').IsRoot w) →
      ∀ w w' : ℝ, (f i l).eval w = (f k l).eval w → (f i l').eval w = (f k l').eval w →
        (f i l).eval w' = (f k l).eval w' → (f i l').eval w' = (f k l').eval w' → w = w')
    {z z' : ℝ} (hz : (f i j).IsRoot z ∧ (f k j).IsRoot z ∧ (f i l).IsRoot z ∧ (f k l).IsRoot z)
    (hz' : (f i j).IsRoot z' ∧ (f k j).IsRoot z' ∧ (f i l').IsRoot z' ∧ (f k l').IsRoot z') :
    ∃ w : ℝ, (f i l).IsRoot w ∧ (f k l).IsRoot w ∧ (f i l').IsRoot w ∧ (f k l').IsRoot w := by
  by_contra hno
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  simp only [IsRoot] at a1 a2 a3 a4 b1 b2 b3 b4
  have zj : (f i j).eval z = (f k j).eval z := by rw [a1, a2]
  have zj' : (f i j).eval z' = (f k j).eval z' := by rw [b1, b2]
  have e := hline hno z z' (by rw [a3, a4]) ((G.row_zero_iff i k j l' z).mp zj)
    ((G.row_zero_iff i k j l z').mp zj') (by rw [b3, b4])
  subst e
  exact hno ⟨z, a3, a4, b3, b4⟩

end

/-! ### Real-point exclusions quoted in Proposition 3 -/

/-- The quadrics `x² + 3y² ± 2y + 3` of four positive-dimensional components have no real
zeros. -/
theorem prop3_quadric (x y : ℝ) : 0 < x ^ 2 + 3 * y ^ 2 + 2 * y + 3 ∧
    0 < x ^ 2 + 3 * y ^ 2 - 2 * y + 3 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (3 * y + 1), sq_nonneg (3 * y - 1)]

/-- The generators `y₂²(y₃² ∓ y₃ + 1) + y₂(y₃² ± y₃) + y₃²` of the remaining two components are
positive for `y₂, y₃ > 0`. -/
theorem prop3_generator {y2 y3 : ℝ} (h2 : 0 < y2) (h3 : 0 < y3) :
    0 < y2 ^ 2 * (y3 ^ 2 - y3 + 1) + y2 * (y3 ^ 2 + y3) + y3 ^ 2 ∧
      0 < y2 ^ 2 * (y3 ^ 2 + y3 + 1) + y2 * (y3 ^ 2 - y3) + y3 ^ 2 := by
  have hA : 0 < y3 ^ 2 - y3 + 1 := by nlinarith [sq_nonneg (y3 - 1 / 2)]
  constructor
  · positivity
  · nlinarith [sq_nonneg (2 * (y3 ^ 2 + y3 + 1) * y2 + (y3 ^ 2 - y3)), mul_pos h2 h3,
      mul_pos (mul_pos h3 h3) (mul_pos h3 h3), sq_nonneg (y2 * y3 - y3), sq_nonneg (y2 - 1)]

end OMA.SemiMagicCubes.TwistedCubicGeometry

#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.cube_rel
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.cube_root_prop
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.four_deg
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.binary_indep
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.no_rank_one
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.no_rank_two
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.nonproportional
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.col_zero_iff
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.row_zero_iff
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.base_point_real
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.base_point_unique
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.base_point_unique_infty
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.cube_diff
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.cube_diff_eq
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.no_common_zero
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.no_common_zero_infty
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.TwGrid.pair_count
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.prop3_quadric
#print axioms OMA.SemiMagicCubes.TwistedCubicGeometry.prop3_generator
