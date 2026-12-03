import FormalConjectures.Wikipedia.MagicSquares

/-!
# Semi-magic squares of cubes as additive grids

The upstream target `MagicSquares.exists_semi_magic_square_cubes` asks for a `3 × 3` square of
nine distinct positive cubes with equal row and column sums. This file proves, using only the
*type* of that declaration (never the upstream theorem itself), that it is equivalent to:

* `semiMagic_iff_additive`: a `3 × 3` grid of nine distinct positive cubes satisfying the
  rectangle identities `g a s + g 0 0 = g a 0 + g 0 s` (so `g a s = base a + shift s`);
* `semiMagic_iff_translated`: three translated triples `x a, x a + p, x a + q` with `0 < p < q`
  whose nine entries are distinct positive cubes.

The square and the grid are related by the explicit bijection `cell` of `Fin 3 × Fin 3`,
`(i, j) ↦ (1 - i - j, i - j + 2)` in `ZMod 3` arithmetic: position `(i, j)` of the square holds
grid entry `cell (i, j)`. Every row and every column of the square meets each grid row and each
grid column exactly once, which is why row and column sums agree.
-/

namespace OMA.SemiMagicCubes

open Function

/-- Nine distinct positive natural cubes arranged in a `3 × 3` array. -/
def CubeGrid (g : Fin 3 → Fin 3 → ℕ) : Prop :=
  g.Injective2 ∧ ∀ i j, ∃ n : ℕ, 0 < n ∧ g i j = n ^ 3

/-- Rectangle identities: `g` is additive, `g a s = g a 0 + g 0 s - g 0 0`. -/
def IsAdditive (g : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ a s, g a s + g 0 0 = g a 0 + g 0 s

/-- Each choice of two rows and two columns has equal sums of opposite entries. -/
theorem IsAdditive.rectangle {g : Fin 3 → Fin 3 → ℕ} (h : IsAdditive g)
    (i k j l : Fin 3) : g i j + g k l = g i l + g k j := by
  have hij := h i j
  have hkl := h k l
  have hil := h i l
  have hkj := h k j
  omega

/-- Three translated triples: row `a` is `x a, x a + p, x a + q`. -/
def translatedGrid (x : Fin 3 → ℕ) (p q : ℕ) : Fin 3 → Fin 3 → ℕ :=
  fun a s => x a + ![0, p, q] s

/-- Position `(i, j)` of the square holds grid entry `cell (i, j)`. -/
def cell : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun p := (1 - p.1 - p.2, p.1 - p.2 + 2)
  invFun q := (2 * q.2 + q.1 + 1, q.1 + q.2)
  left_inv := by decide
  right_inv := by decide

/-- The semi-magic square read off an additive grid. -/
def toSquare (g : Fin 3 → Fin 3 → ℕ) : Fin 3 → Fin 3 → ℕ :=
  fun i j => g (cell (i, j)).1 (cell (i, j)).2

/-- The additive grid read off a square. -/
def toGrid (m : Fin 3 → Fin 3 → ℕ) : Fin 3 → Fin 3 → ℕ :=
  fun a s => m (cell.symm (a, s)).1 (cell.symm (a, s)).2

lemma injective2_iff {g : Fin 3 → Fin 3 → ℕ} : g.Injective2 ↔ Injective (uncurry g) :=
  ⟨Injective2.uncurry, fun h _ _ _ _ hab => Prod.mk_inj.mp (h hab)⟩

/-- Reindexing a grid by a bijection of its cells preserves distinctness and positive cubes. -/
lemma cubeGrid_reindex (e : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3) (g : Fin 3 → Fin 3 → ℕ) :
    CubeGrid (fun i j => g (e (i, j)).1 (e (i, j)).2) ↔ CubeGrid g := by
  have hu : uncurry (fun i j => g (e (i, j)).1 (e (i, j)).2) = uncurry g ∘ e := by
    funext ⟨i, j⟩; rfl
  unfold CubeGrid
  rw [injective2_iff, injective2_iff, hu, e.injective_comp]
  refine and_congr_right fun _ => ⟨fun h a s => ?_, fun h i j => h _ _⟩
  simpa using h (e.symm (a, s)).1 (e.symm (a, s)).2

/-- `toSquare` written out: base index `1 - i - j`, shift index `i - j + 2`. -/
lemma toSquare_eq (g : Fin 3 → Fin 3 → ℕ) :
    toSquare g = ![![g 1 2, g 0 1, g 2 0], ![g 0 0, g 2 2, g 1 1], ![g 2 1, g 1 0, g 0 2]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `toGrid` written out; it inverts the table in `toSquare_eq`. -/
lemma toGrid_eq (m : Fin 3 → Fin 3 → ℕ) :
    toGrid m = ![![m 1 0, m 0 1, m 2 2], ![m 2 1, m 1 2, m 0 0], ![m 0 2, m 2 0, m 1 1]] := by
  funext a s; fin_cases a <;> fin_cases s <;> rfl

/-- Rows and columns of `toSquare g` share the sum of its first row. -/
theorem toSquare_semiMagic {g : Fin 3 → Fin 3 → ℕ} (hg : IsAdditive g) :
    (∀ i, ∑ j, toSquare g i j = ∑ j, toSquare g 0 j) ∧
      (∀ j, ∑ i, toSquare g i j = ∑ j, toSquare g 0 j) := by
  have := hg 1 1; have := hg 1 2; have := hg 2 1; have := hg 2 2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_three, toSquare_eq] <;> omega
  · fin_cases j <;> simp [Fin.sum_univ_three, toSquare_eq] <;> omega

/-- Equal row and column sums make the reindexed grid additive. -/
theorem toGrid_additive {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) : IsAdditive (toGrid m) := by
  have := hrow 0; have := hrow 1; have := hrow 2
  have := hcol 0; have := hcol 1; have := hcol 2
  simp only [Fin.sum_univ_three] at *
  intro a s
  fin_cases a <;> fin_cases s <;> simp [toGrid_eq] <;> omega

/-- The upstream target is equivalent to an additive grid of nine distinct positive cubes. -/
theorem semiMagic_iff_additive :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ g : Fin 3 → Fin 3 → ℕ, CubeGrid g ∧ IsAdditive g := by
  constructor
  · rintro ⟨m, t, hinj, hcube, hrow, hcol⟩
    refine ⟨toGrid m, ?_, toGrid_additive hrow hcol⟩
    exact (cubeGrid_reindex cell.symm m).mpr ⟨hinj, hcube⟩
  · rintro ⟨g, hcg, hadd⟩
    obtain ⟨hinj, hcube⟩ := (cubeGrid_reindex cell g).mpr hcg
    exact ⟨toSquare g, _, hinj, hcube, (toSquare_semiMagic hadd).1, (toSquare_semiMagic hadd).2⟩

/-- Additive cube grids are exactly three translated triples with shifts `0 < p < q`. -/
theorem additive_iff_translated :
    (∃ g : Fin 3 → Fin 3 → ℕ, CubeGrid g ∧ IsAdditive g) ↔
      ∃ (x : Fin 3 → ℕ) (p q : ℕ), 0 < p ∧ p < q ∧ CubeGrid (translatedGrid x p q) := by
  constructor
  · rintro ⟨g, hcg, hadd⟩
    -- Sort the columns by their first-row entries; additivity makes the order row-independent.
    set τ := Tuple.sort (g 0)
    have hstrict : StrictMono (g 0 ∘ τ) :=
      (Tuple.monotone_sort (g 0)).strictMono_iff_injective.mpr
        ((hcg.1.right 0).comp τ.injective)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (hstrict (by decide : (0 : Fin 3) < 1))
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (hstrict (by decide : (1 : Fin 3) < 2))
    simp only [comp_apply] at hp hq
    have hcol : translatedGrid (fun a => g a (τ 0)) (p + 1) (p + q + 2) =
        fun a s => g a (τ s) := by
      funext a s
      have := hadd a (τ 0); have := hadd a (τ 1); have := hadd a (τ 2)
      fin_cases s <;> simp [translatedGrid] <;> omega
    refine ⟨fun a => g a (τ 0), p + 1, p + q + 2, by omega, by omega, ?_⟩
    rw [hcol]
    exact (cubeGrid_reindex ((Equiv.refl _).prodCongr τ) g).mpr hcg
  · rintro ⟨x, p, q, -, -, hcg⟩
    refine ⟨_, hcg, fun a s => ?_⟩
    fin_cases s <;> simp [translatedGrid] <;> omega

/-- The upstream target is equivalent to three translated triples of distinct positive cubes. -/
theorem semiMagic_iff_translated :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ (x : Fin 3 → ℕ) (p q : ℕ), 0 < p ∧ p < q ∧ CubeGrid (translatedGrid x p q) :=
  semiMagic_iff_additive.trans additive_iff_translated

end OMA.SemiMagicCubes

#print axioms OMA.SemiMagicCubes.semiMagic_iff_additive
#print axioms OMA.SemiMagicCubes.semiMagic_iff_translated
#print axioms OMA.SemiMagicCubes.IsAdditive.rectangle
