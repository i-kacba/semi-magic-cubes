import PrimitiveRowFibers
import SlopeQuarticFibers

/-! # The primitive row census as an exact bounded obstruction

`witness_search_row_classes.py` enumerates primitive integer rows `0 < x < y < z`,
collides them on the key `(y³ - x³)/(z³ - x³)` and, inside one key, compares the cube
classes of the contents `g = gcd(y³ - x³, z³ - x³)`. This file proves that this test is
exact:

* `Row.Prim.atBase`, `row_of_atBase`, `base_inj`: primitive rows and admissible bases of
  `PrimitiveRowFibers` correspond one to one; the reduced denominator of the base of a
  primitive row is its content (`Row.Prim.base_den`), so the census value
  `g / gcd(g, x³)` is `g` (`Row.Prim.census_den`).
* `shape_eq_iff_key`: two primitive rows have one shape iff their gap pairs have the same
  ratio, i.e. the exact census key.
* `cube_div_iff`: the census class test `den₁ · den₀²` is an integer cube iff
  `den₁ / den₀` is a rational cube.
* `collision_iff_scale`: one shape and one cube class iff some positive rational multiple
  of the first row has exactly the two gaps of the second.
* `bounded_iff`: three distinct positive rows over one gap pair, each a positive multiple of
  a primitive integer row with largest entry `≤ N`, exist iff the census at bound `N`
  contains three rows of one shape in one cube class (`CensusTriple N`).
* `official_iff_exists_census`: the official problem is `∃ N, CensusTriple N`.
-/

namespace OMA.SemiMagicCubes.PrimitiveRowCensus

open CommonBaseDenominator FourRectangles ThreeRationalTranslates CubeProgressions

/-- An integer row `(x, y, z)` of cube roots. -/
abbrev Row := ℕ × ℕ × ℕ

namespace Row

/-- First gap `y³ - x³`. -/
def H (r : Row) : ℕ := r.2.1^3 - r.1^3
/-- Second gap `z³ - x³`. -/
def K (r : Row) : ℕ := r.2.2^3 - r.1^3
/-- The content `gcd(H, K)`. -/
def g (r : Row) : ℕ := Nat.gcd r.H r.K
/-- Positive, strictly increasing and primitive. -/
def Prim (r : Row) : Prop :=
  0 < r.1 ∧ r.1 < r.2.1 ∧ r.2.1 < r.2.2 ∧ Nat.gcd (Nat.gcd r.1 r.2.1) r.2.2 = 1
/-- The census shape `(H/g, K/g)`. -/
def shape (r : Row) : ℕ × ℕ := (r.H / r.g, r.K / r.g)
/-- The census base `x³/g`. -/
def base (r : Row) : ℚ := ((r.1^3 : ℕ) : ℚ) / r.g

end Row

variable {r s : Row}

private theorem cube_lt {a b : ℕ} (h : a < b) : a^3 < b^3 :=
  Nat.pow_lt_pow_left h (by norm_num)

theorem Row.Prim.y_cube (h : r.Prim) : r.1^3 + r.H = r.2.1^3 :=
  Nat.add_sub_cancel' (cube_lt h.2.1).le

theorem Row.Prim.z_cube (h : r.Prim) : r.1^3 + r.K = r.2.2^3 :=
  Nat.add_sub_cancel' (cube_lt (h.2.1.trans h.2.2.1)).le

theorem Row.Prim.H_pos (h : r.Prim) : 0 < r.H :=
  Nat.sub_pos_of_lt (cube_lt h.2.1)

theorem Row.Prim.H_lt_K (h : r.Prim) : r.H < r.K := by
  have := h.y_cube
  have := h.z_cube
  have := cube_lt h.2.2.1
  omega

theorem Row.Prim.g_pos (h : r.Prim) : 0 < r.g := Nat.gcd_pos_of_pos_left _ h.H_pos

theorem Row.Prim.H_eq (_h : r.Prim) : r.g * r.shape.1 = r.H :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem Row.Prim.K_eq (_h : r.Prim) : r.g * r.shape.2 = r.K :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- The census shape is a coprime pair `0 < m < n`. -/
theorem Row.Prim.shape_spec (h : r.Prim) :
    0 < r.shape.1 ∧ r.shape.1 < r.shape.2 ∧ r.shape.1.Coprime r.shape.2 := by
  have hH := h.H_eq
  have hK := h.K_eq
  have lt := h.H_lt_K
  have gp := h.g_pos
  refine ⟨Nat.pos_of_ne_zero fun e => ?_, ?_, Nat.coprime_div_gcd_div_gcd gp⟩
  · rw [e, mul_zero] at hH
    exact h.H_pos.ne hH
  · rw [← hH, ← hK] at lt
    exact Nat.lt_of_mul_lt_mul_left lt

/-- A prime dividing the content and `x` divides the whole row; so the content of a
primitive row is coprime to `x`. -/
theorem Row.Prim.coprime_g (h : r.Prim) : Nat.Coprime r.g r.1 := by
  by_contra hn
  obtain ⟨p, hp, hpg, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have px3 : p ∣ r.1^3 := dvd_pow hpx (by norm_num)
  have py : p ∣ r.2.1 := hp.dvd_of_dvd_pow (n := 3) (by
    rw [← h.y_cube]; exact dvd_add px3 (hpg.trans (Nat.gcd_dvd_left _ _)))
  have pz : p ∣ r.2.2 := hp.dvd_of_dvd_pow (n := 3) (by
    rw [← h.z_cube]; exact dvd_add px3 (hpg.trans (Nat.gcd_dvd_right _ _)))
  have := Nat.dvd_gcd (Nat.dvd_gcd hpx py) pz
  rw [h.2.2.2] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- The census reports `g / gcd(g, x³)`; for a primitive row this is `g`. -/
theorem Row.Prim.census_den (h : r.Prim) : r.g / Nat.gcd r.g (r.1^3) = r.g := by
  rw [Nat.Coprime.gcd_eq_one (h.coprime_g.pow_right 3), Nat.div_one]

/-- The base `x³/g` of a primitive row is already reduced. -/
theorem Row.Prim.base_den (h : r.Prim) : r.base.den = r.g ∧ r.base.num = ((r.1^3 : ℕ) : ℤ) := by
  have hb : r.base = (((r.1^3 : ℕ) : ℤ) : ℚ) / (((r.g : ℕ) : ℤ) : ℚ) := by
    simp only [Row.base, Int.cast_natCast]
  have cop : Nat.Coprime (((r.1^3 : ℕ) : ℤ)).natAbs (((r.g : ℕ) : ℤ)).natAbs := by
    simpa only [Int.natAbs_natCast] using (h.coprime_g.pow_right 3).symm
  have gp : (0 : ℤ) < ((r.g : ℕ) : ℤ) := by exact_mod_cast h.g_pos
  refine ⟨?_, by rw [hb, Rat.num_div_eq_of_coprime gp cop]⟩
  have := Rat.den_div_eq_of_coprime gp cop
  rw [← hb] at this
  exact_mod_cast this

theorem Row.Prim.base_pos (h : r.Prim) : 0 < r.base :=
  div_pos (by exact_mod_cast pow_pos h.1 3) (by exact_mod_cast h.g_pos)

/-- Every primitive row is an admissible base of its shape (`PrimitiveRowFibers`). -/
theorem Row.Prim.atBase (h : r.Prim) : AtBase [0, r.shape.1, r.shape.2] r.base := by
  obtain ⟨_, _, cop⟩ := h.shape_spec
  refine (PrimitiveRowFibers.row_test cop h.base_pos).mpr ?_
  obtain ⟨hd, hn⟩ := h.base_den
  have hnum : r.base.num.natAbs = r.1^3 := by rw [hn, Int.natAbs_natCast]
  intro d hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl | rfl
  · exact ⟨r.1, by rw [hnum, mul_zero, add_zero]⟩
  · exact ⟨r.2.1, by rw [hnum, hd, h.H_eq, h.y_cube]⟩
  · exact ⟨r.2.2, by rw [hnum, hd, h.K_eq, h.z_cube]⟩

/-- Every admissible base of a coprime shape comes from a primitive row. -/
theorem row_of_atBase {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hc : m.Coprime n) {T : ℚ}
    (hT : AtBase [0, m, n] T) : ∃ r : Row, r.Prim ∧ r.shape = (m, n) ∧ r.base = T := by
  have cells := (PrimitiveRowFibers.row_test hc hT.1).mp hT
  obtain ⟨x, hx⟩ := cells 0 (by simp)
  obtain ⟨y, hy⟩ := cells m (by simp)
  obtain ⟨z, hz⟩ := cells n (by simp)
  rw [mul_zero, add_zero] at hx
  have qpos := T.den_pos
  have apos : 0 < T.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hT.1).ne'
  have qm : 0 < T.den * m := Nat.mul_pos qpos hm
  have qmn : T.den * m < T.den * n := Nat.mul_lt_mul_of_pos_left hmn qpos
  have hH : Row.H (x, y, z) = T.den * m := by simp only [Row.H]; omega
  have hK : Row.K (x, y, z) = T.den * n := by simp only [Row.K]; omega
  have hg : Row.g (x, y, z) = T.den := by
    simp only [Row.g, hH, hK, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  have xy : x < y := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp (by omega)
  have yz : y < z := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp (by omega)
  have xp : 0 < x := Nat.pos_of_ne_zero fun e => by subst e; omega
  have prim : Row.Prim (x, y, z) := by
    refine ⟨xp, xy, yz, ?_⟩
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    have px : p ∣ x := (hpd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
    have py : p ∣ y := (hpd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
    have pz : p ∣ z := hpd.trans (Nat.gcd_dvd_right _ _)
    have pa : p ∣ T.num.natAbs := hx ▸ dvd_pow px (by norm_num)
    have pq : p.Coprime T.den := hp.coprime_iff_not_dvd.mpr fun pd =>
      hp.one_lt.ne' (Nat.dvd_one.mp (T.reduced ▸ Nat.dvd_gcd pa pd))
    have pm : p ∣ m := pq.dvd_of_dvd_mul_left (by
      rw [← hH]; exact Nat.dvd_sub (dvd_pow py (by norm_num)) (dvd_pow px (by norm_num)))
    have pn : p ∣ n := pq.dvd_of_dvd_mul_left (by
      rw [← hK]; exact Nat.dvd_sub (dvd_pow pz (by norm_num)) (dvd_pow px (by norm_num)))
    exact hp.one_lt.ne' (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd pm pn))
  refine ⟨(x, y, z), prim, ?_, ?_⟩
  · simp only [Row.shape, hH, hK, hg, Nat.mul_div_cancel_left _ qpos]
  · have num : ((T.num.natAbs : ℕ) : ℚ) = T.num := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast Rat.num_pos.mpr hT.1)]
    simp only [Row.base, hg]
    rw [← hx, num]
    exact Rat.num_div_den T

/-- A primitive row is determined by its shape and base. -/
theorem base_inj (hr : r.Prim) (hs : s.Prim) (hsh : r.shape = s.shape)
    (hb : r.base = s.base) : r = s := by
  obtain ⟨dr, nr⟩ := hr.base_den
  obtain ⟨ds, ns⟩ := hs.base_den
  have gg : r.g = s.g := by rw [← dr, ← ds, hb]
  have xx : r.1^3 = s.1^3 := by exact_mod_cast nr.symm.trans (hb ▸ ns)
  have HH : r.H = s.H := by rw [← hr.H_eq, ← hs.H_eq, gg, hsh]
  have KK : r.K = s.K := by rw [← hr.K_eq, ← hs.K_eq, gg, hsh]
  have inj := Nat.pow_left_injective (by norm_num : 3 ≠ 0)
  have e1 : r.1 = s.1 := inj xx
  have e2 : r.2.1 = s.2.1 := inj (show r.2.1^3 = s.2.1^3 by rw [← hr.y_cube, ← hs.y_cube, xx, HH])
  have e3 : r.2.2 = s.2.2 := inj (show r.2.2^3 = s.2.2^3 by rw [← hr.z_cube, ← hs.z_cube, xx, KK])
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- The exact census key: one shape iff the two gap pairs have the same ratio. -/
theorem shape_eq_iff_key (hr : r.Prim) (hs : s.Prim) :
    r.shape = s.shape ↔ r.H * s.K = s.H * r.K := by
  constructor
  · intro e
    rw [← hr.H_eq, ← hr.K_eq, ← hs.H_eq, ← hs.K_eq, e]
    ring
  · intro e
    rw [← hr.H_eq, ← hr.K_eq, ← hs.H_eq, ← hs.K_eq] at e
    obtain ⟨mr, _, cr⟩ := hr.shape_spec
    obtain ⟨ms, _, cs⟩ := hs.shape_spec
    have e' : r.shape.1 * s.shape.2 = s.shape.1 * r.shape.2 := by
      have gp : 0 < r.g * s.g := Nat.mul_pos hr.g_pos hs.g_pos
      apply Nat.eq_of_mul_eq_mul_left gp
      calc r.g * s.g * (r.shape.1 * s.shape.2) = r.g * r.shape.1 * (s.g * s.shape.2) := by ring
        _ = s.g * s.shape.1 * (r.g * r.shape.2) := e
        _ = r.g * s.g * (s.shape.1 * r.shape.2) := by ring
    have d1 : r.shape.1 ∣ s.shape.1 := cr.dvd_of_dvd_mul_right ⟨s.shape.2, by rw [e', mul_comm]⟩
    have d2 : s.shape.1 ∣ r.shape.1 := cs.dvd_of_dvd_mul_right ⟨r.shape.2, by rw [← e', mul_comm]⟩
    have m_eq := Nat.dvd_antisymm d1 d2
    rw [m_eq] at e'
    exact Prod.ext m_eq (Nat.eq_of_mul_eq_mul_left ms e').symm

/-- The key as a ratio: one shape iff the gap pairs are proportional. -/
theorem shape_eq_iff_proportional (hr : r.Prim) (hs : s.Prim) :
    r.shape = s.shape ↔ ∃ c : ℚ, 0 < c ∧ c * r.H = s.H ∧ c * r.K = s.K := by
  rw [shape_eq_iff_key hr hs]
  have Hr : (0 : ℚ) < r.H := by exact_mod_cast hr.H_pos
  constructor
  · intro e
    refine ⟨(s.H : ℚ) / r.H, div_pos (by exact_mod_cast hs.H_pos) Hr, by field_simp, ?_⟩
    have e' : (r.H : ℚ) * s.K = s.H * r.K := by exact_mod_cast e
    rw [div_mul_eq_mul_div, div_eq_iff Hr.ne']
    linear_combination -e'
  · rintro ⟨c, _, h1, h2⟩
    have : (r.H : ℚ) * s.K = s.H * r.K := by rw [← h1, ← h2]; ring
    exact_mod_cast this

/-- The census class test: `den₁ · den₀²` is an integer cube iff `den₁ / den₀` is a
rational cube. -/
theorem cube_div_iff {a b : ℕ} (hb : 0 < b) :
    Cube ((a : ℚ) / b) ↔ ∃ k : ℕ, a * b^2 = k^3 := by
  have bq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · rintro ⟨t, ht⟩
    have e : (((a * b^2 : ℕ) : ℤ) : ℚ) = (b * t)^3 := by
      push_cast
      rw [mul_pow, ht]
      field_simp
    obtain ⟨k, hk⟩ := OMA.WitnessSearch.int_cube_of_rat_cube e
    refine ⟨k.natAbs, ?_⟩
    have := congrArg Int.natAbs hk
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_pow] using this
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℚ) / b, ?_⟩
    rw [div_pow, ← Nat.cast_pow, ← hk]
    push_cast
    field_simp

theorem Row.Prim.H_cast (h : r.Prim) : (r.H : ℚ) = (r.2.1 : ℚ)^3 - (r.1 : ℚ)^3 := by
  have e : ((r.1^3 + r.H : ℕ) : ℚ) = ((r.2.1^3 : ℕ) : ℚ) := by rw [h.y_cube]
  push_cast at e
  linarith

theorem Row.Prim.K_cast (h : r.Prim) : (r.K : ℚ) = (r.2.2 : ℚ)^3 - (r.1 : ℚ)^3 := by
  have e : ((r.1^3 + r.K : ℕ) : ℚ) = ((r.2.2^3 : ℕ) : ℚ) := by rw [h.z_cube]
  push_cast at e
  linarith

/-- One shape and contents in one cube class iff the gap pairs differ by a positive
rational cube factor. -/
theorem collision_iff_gaps (hr : r.Prim) (hs : s.Prim) :
    (r.shape = s.shape ∧ Cube ((s.g : ℚ) / r.g)) ↔
      ∃ t : ℚ, 0 < t ∧ t^3 * r.H = s.H ∧ t^3 * r.K = s.K := by
  have gr : (0 : ℚ) < r.g := by exact_mod_cast hr.g_pos
  have Hr : (r.H : ℚ) = r.g * r.shape.1 := by exact_mod_cast hr.H_eq.symm
  have Kr : (r.K : ℚ) = r.g * r.shape.2 := by exact_mod_cast hr.K_eq.symm
  have Hs : (s.H : ℚ) = s.g * s.shape.1 := by exact_mod_cast hs.H_eq.symm
  have Ks : (s.K : ℚ) = s.g * s.shape.2 := by exact_mod_cast hs.K_eq.symm
  constructor
  · rintro ⟨e, t, ht⟩
    have tp : 0 < t := (Odd.pow_pos_iff (by decide : Odd 3)).mp
      (ht ▸ div_pos (by exact_mod_cast hs.g_pos) gr)
    refine ⟨t, tp, ?_, ?_⟩
    · rw [ht, Hr, Hs, e]; field_simp
    · rw [ht, Kr, Ks, e]; field_simp
  · rintro ⟨t, tp, h1, h2⟩
    have e : r.shape = s.shape :=
      (shape_eq_iff_proportional hr hs).mpr ⟨t^3, pow_pos tp 3, h1, h2⟩
    refine ⟨e, t, ?_⟩
    have m0 : (0 : ℚ) < s.shape.1 := by exact_mod_cast hs.shape_spec.1
    rw [Hr, Hs, e] at h1
    have : t^3 * r.g = s.g := mul_right_cancel₀ m0.ne' (by rw [← h1]; ring)
    rw [← this]
    field_simp

/-- A collision in one cube class is a rescaling: the rows have one shape and contents in
one cube class iff a positive rational multiple of the first row has exactly the two gaps
of the second. -/
theorem collision_iff_scale (hr : r.Prim) (hs : s.Prim) :
    (r.shape = s.shape ∧ Cube ((s.g : ℚ) / r.g)) ↔
      ∃ t : ℚ, 0 < t ∧ (t * r.2.1)^3 - (t * r.1)^3 = s.H ∧
        (t * r.2.2)^3 - (t * r.1)^3 = s.K := by
  rw [collision_iff_gaps hr hs, hr.H_cast, hr.K_cast]
  constructor <;> rintro ⟨t, tp, h1, h2⟩ <;>
    exact ⟨t, tp, by linear_combination h1, by linear_combination h2⟩

/-- Two primitive rows proportional by a positive rational are equal. -/
theorem eq_of_proportional (hr : r.Prim) (hs : s.Prim) {c : ℚ} (hc : 0 < c)
    (h1 : c * r.1 = s.1) (h2 : c * r.2.1 = s.2.1) (h3 : c * r.2.2 = s.2.2) : r = s := by
  have gH : c^3 * r.H = s.H := by
    rw [hr.H_cast, hs.H_cast, ← h1, ← h2]; ring
  have gK : c^3 * r.K = s.K := by
    rw [hr.K_cast, hs.K_cast, ← h1, ← h3]; ring
  have col := (collision_iff_gaps hr hs).mpr ⟨c, hc, gH, gK⟩
  apply base_inj hr hs col.1
  have Hr : (r.H : ℚ) = r.g * r.shape.1 := by exact_mod_cast hr.H_eq.symm
  have Hs : (s.H : ℚ) = s.g * s.shape.1 := by exact_mod_cast hs.H_eq.symm
  have m0 : (0 : ℚ) < s.shape.1 := by exact_mod_cast hs.shape_spec.1
  have gg : (s.g : ℚ) = c^3 * r.g := by
    rw [Hr, Hs, col.1] at gH
    exact mul_right_cancel₀ m0.ne' (by rw [← gH]; ring)
  have gr : (0 : ℚ) < r.g := by exact_mod_cast hr.g_pos
  simp only [Row.base, gg]
  push_cast
  rw [← h1]
  field_simp

/-- The census obstruction at bound `N`: three distinct primitive rows with largest entry at
most `N`, of one shape, whose contents lie in one rational cube class. -/
def CensusTriple (N : ℕ) : Prop :=
  ∃ r : Fin 3 → Row, Function.Injective r ∧ (∀ i, (r i).Prim ∧ (r i).2.2 ≤ N) ∧
    (∀ i, (r i).shape = (r 0).shape) ∧ ∀ i, Cube (((r 0).g : ℚ) / (r i).g)

/-- Three distinct positive rational rows over one pair of gaps `0 < H < K`, each a
positive rational multiple of a primitive integer row whose largest entry is at most `N`. -/
def BoundedSolution (N : ℕ) : Prop :=
  ∃ H K : ℚ, 0 < H ∧ H < K ∧ ∃ a : Fin 3 → ℚ, Function.Injective a ∧ ∀ i,
    ∃ (r : Row) (c : ℚ), r.Prim ∧ r.2.2 ≤ N ∧ 0 < c ∧
      a i = (c * r.1)^3 ∧ a i + H = (c * r.2.1)^3 ∧ a i + K = (c * r.2.2)^3

private theorem cube_inj {a b : ℚ} (h : a^3 = b^3) : a = b :=
  (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective h

/-- The census triple is exactly the bounded obstruction, including primitivity of each row
and positivity and distinctness of the three rows. -/
theorem bounded_iff (N : ℕ) : BoundedSolution N ↔ CensusTriple N := by
  constructor
  · rintro ⟨H, K, hH, hK, a, ai, ha⟩
    choose r c hp hN hc e0 e1 e2 using ha
    have gH (i : Fin 3) : (c i)^3 * (r i).H = H := by
      rw [(hp i).H_cast]; linear_combination e0 i - e1 i
    have gK (i : Fin 3) : (c i)^3 * (r i).K = K := by
      rw [(hp i).K_cast]; linear_combination e0 i - e2 i
    have c0 : (c 0)^3 ≠ 0 := pow_ne_zero 3 (hc 0).ne'
    have col (i : Fin 3) := (collision_iff_gaps (hp i) (hp 0)).mpr ⟨c i / c 0,
      div_pos (hc i) (hc 0),
      by rw [div_pow, div_mul_eq_mul_div, gH i, ← gH 0, mul_div_cancel_left₀ _ c0],
      by rw [div_pow, div_mul_eq_mul_div, gK i, ← gK 0, mul_div_cancel_left₀ _ c0]⟩
    refine ⟨r, ?_, fun i => ⟨hp i, hN i⟩, fun i => (col i).1, fun i => (col i).2⟩
    intro i j e
    apply ai
    have h1 := (gH i).trans (gH j).symm
    rw [e] at h1
    have Hj : ((r j).H : ℚ) ≠ 0 := by exact_mod_cast (hp j).H_pos.ne'
    have cc : c i = c j := cube_inj (mul_right_cancel₀ Hj h1)
    rw [e0 i, e0 j, e, cc]
  · rintro ⟨r, ri, hp, hsh, hcl⟩
    have col (i : Fin 3) := (collision_iff_gaps (hp i).1 (hp 0).1).mp ⟨hsh i, hcl i⟩
    choose t tp tH tK using col
    refine ⟨(r 0).H, (r 0).K, by exact_mod_cast (hp 0).1.H_pos,
      by exact_mod_cast (hp 0).1.H_lt_K, fun i => (t i * (r i).1)^3, ?_,
      fun i => ⟨r i, t i, (hp i).1, (hp i).2, tp i, rfl, ?_, ?_⟩⟩
    · intro i j e
      have e' : (t i * (r i).1)^3 = (t j * (r j).1)^3 := e
      have ey : (t i * (r i).2.1)^3 = (t j * (r j).2.1)^3 := by
        have hi := tH i
        have hj := tH j
        rw [(hp i).1.H_cast] at hi
        rw [(hp j).1.H_cast] at hj
        linear_combination hi - hj + e'
      have ez : (t i * (r i).2.2)^3 = (t j * (r j).2.2)^3 := by
        have hi := tK i
        have hj := tK j
        rw [(hp i).1.K_cast] at hi
        rw [(hp j).1.K_cast] at hj
        linear_combination hi - hj + e'
      have tj := (tp j).ne'
      apply ri
      refine eq_of_proportional (hp i).1 (hp j).1 (div_pos (tp i) (tp j)) ?_ ?_ ?_
      · rw [div_mul_eq_mul_div, cube_inj e']; field_simp
      · rw [div_mul_eq_mul_div, cube_inj ey]; field_simp
      · rw [div_mul_eq_mul_div, cube_inj ez]; field_simp
    · rw [← tH i, (hp i).1.H_cast]; ring
    · rw [← tK i, (hp i).1.K_cast]; ring

/-- Every positive row of a gap pair is a positive multiple of a primitive integer row
(through `primitive_shape`, `PrimitiveRowFibers.scaled_row` and `row_of_atBase`). -/
theorem start_normal {H K t : ℚ} (hH : 0 < H) (hK : H < K) (ht : t ∈ starts H K) :
    ∃ (r : Row) (c : ℚ), r.Prim ∧ 0 < c ∧
      t = (c * r.1)^3 ∧ t + H = (c * r.2.1)^3 ∧ t + K = (c * r.2.2)^3 := by
  obtain ⟨m, n, s, hm, hmn, hc, hs, rfl, rfl⟩ := primitive_shape hH hK
  have eq : s * (t / s) = t := mul_div_cancel₀ t hs.ne'
  rw [← eq] at ht
  obtain ⟨hT, hcube⟩ := (PrimitiveRowFibers.scaled_row hc hs).mp ht
  obtain ⟨r, hp, hsh, hb⟩ := row_of_atBase hm hmn hc hT
  obtain ⟨hd, _⟩ := hp.base_den
  rw [← hb, hd] at hcube
  obtain ⟨c, hc3⟩ := hcube
  have gq : (0 : ℚ) < r.g := by exact_mod_cast hp.g_pos
  have cp : 0 < c := (Odd.pow_pos_iff (by decide : Odd 3)).mp (hc3 ▸ div_pos hs gq)
  have Hm : (r.H : ℚ) = r.g * m := by
    have := hp.H_eq; rw [hsh] at this; exact_mod_cast this.symm
  have Kn : (r.K : ℚ) = r.g * n := by
    have := hp.K_eq; rw [hsh] at this; exact_mod_cast this.symm
  have ey := hp.H_cast
  have ez := hp.K_cast
  rw [← eq, ← hb]
  simp only [Row.base, mul_pow]
  push_cast
  refine ⟨r, c, hp, cp, ?_, ?_, ?_⟩
  · rw [hc3]; field_simp
  · rw [show ((r.2.1 : ℚ))^3 = (r.1 : ℚ)^3 + r.g * m by linarith, hc3]
    field_simp
  · rw [show ((r.2.2 : ℚ))^3 = (r.1 : ℚ)^3 + r.g * n by linarith, hc3]
    field_simp

/-- Every solution of the official problem is bounded for some `N`. -/
theorem official_iff_exists_bounded :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔ ∃ N, BoundedSolution N := by
  rw [official_iff_three_starts]
  constructor
  · rintro ⟨H, K, hH, hK, a, ai, ha⟩
    choose r c hp hc e0 e1 e2 using fun i => start_normal hH hK (ha i)
    refine ⟨(r 0).2.2 + (r 1).2.2 + (r 2).2.2, H, K, hH, hK, a, ai,
      fun i => ⟨r i, c i, hp i, ?_, hc i, e0 i, e1 i, e2 i⟩⟩
    fin_cases i <;> simp <;> omega
  · rintro ⟨N, H, K, hH, hK, a, ai, ha⟩
    refine ⟨H, K, hH, hK, a, ai, fun i => ?_⟩
    obtain ⟨r, c, hp, -, hc, e0, e1, e2⟩ := ha i
    exact ⟨by rw [e0]; exact pow_pos (mul_pos hc (by exact_mod_cast hp.1)) 3,
      ⟨_, e0.symm⟩, ⟨_, e1.symm⟩, ⟨_, e2.symm⟩⟩

/-- The official problem is exactly the union over `N` of the census obstructions. -/
theorem official_iff_exists_census :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔ ∃ N, CensusTriple N := by
  rw [official_iff_exists_bounded]
  exact exists_congr bounded_iff

/-- The census at bound `N` enumerates exactly the data of
`PrimitiveRowFibers.official_iff_three_denominators` whose largest cell `num + den·n` is at
most `N³`. -/
theorem census_iff_bases (N : ℕ) : CensusTriple N ↔
    ∃ m n : ℕ, 0 < m ∧ m < n ∧ m.Coprime n ∧ ∃ T : Fin 3 → ℚ,
      Function.Injective T ∧ (∀ i, AtBase [0, m, n] (T i)) ∧
      (∀ i, Cube (((T 0).den : ℚ) / (T i).den)) ∧
      ∀ i, (T i).num.natAbs + (T i).den * n ≤ N^3 := by
  constructor
  · rintro ⟨r, ri, hp, hsh, hcl⟩
    obtain ⟨hm, hmn, hc⟩ := (hp 0).1.shape_spec
    refine ⟨(r 0).shape.1, (r 0).shape.2, hm, hmn, hc, fun i => (r i).base, ?_, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    · intro i j e
      exact ri (base_inj (hp i).1 (hp j).1 ((hsh i).trans (hsh j).symm) e)
    · have := (hp i).1.atBase; rwa [hsh i] at this
    · rw [((hp 0).1.base_den).1, ((hp i).1.base_den).1]; exact hcl i
    · obtain ⟨hd, hn⟩ := (hp i).1.base_den
      rw [hn, hd, Int.natAbs_natCast, ← hsh i, (hp i).1.K_eq, (hp i).1.z_cube]
      exact Nat.pow_le_pow_left (hp i).2 3
  · rintro ⟨m, n, hm, hmn, hc, T, Ti, hT, hcl, hN⟩
    choose r hp hsh hb using fun i => row_of_atBase hm hmn hc (hT i)
    refine ⟨r, fun i j e => Ti (by rw [← hb i, ← hb j, e]), fun i => ⟨hp i, ?_⟩,
      fun i => (hsh i).trans (hsh 0).symm, fun i => ?_⟩
    · have := hN i
      obtain ⟨hd, hn⟩ := (hp i).base_den
      rw [← hb i, hn, hd, Int.natAbs_natCast, ← (hsh i ▸ rfl : (r i).shape.2 = n),
        (hp i).K_eq, (hp i).z_cube] at this
      exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp this
    · have := hcl i
      rwa [← hb 0, ← hb i, ((hp 0).base_den).1, ((hp i).base_den).1] at this

/-- The slope `(y - x)/(z - x)` of `SlopeQuarticFibers`. -/
def Row.slope (r : Row) : ℚ := ((r.2.1 : ℚ) - r.1) / ((r.2.2 : ℚ) - r.1)

/-- A census triple is three distinct slopes on the single quartic of
`SlopeQuarticFibers` for the gaps of its first row, i.e. the data of
`SlopeQuarticFibers.official_iff_three_slopes` with `k = K/H`. -/
theorem census_slopes {r : Fin 3 → Row} (ri : Function.Injective r) (hp : ∀ i, (r i).Prim)
    (hsh : ∀ i, (r i).shape = (r 0).shape) (hcl : ∀ i, Cube (((r 0).g : ℚ) / (r i).g)) :
    Function.Injective (fun i => (r i).slope) ∧ ∀ i, 0 < (r i).slope ∧ (r i).slope < 1 ∧
      RowSlopeSquare.HasRow (r 0).H (r 0).K (r i).slope 1 := by
  have col (i : Fin 3) := (collision_iff_scale (hp i) (hp 0)).mp ⟨hsh i, hcl i⟩
  choose t tp tH tK using col
  have xy (i : Fin 3) : ((r i).1 : ℚ) < (r i).2.1 := by exact_mod_cast (hp i).2.1
  have yz (i : Fin 3) : ((r i).2.1 : ℚ) < (r i).2.2 := by exact_mod_cast (hp i).2.2.1
  have xp (i : Fin 3) : (0 : ℚ) < (r i).1 := by exact_mod_cast (hp i).1
  have dz (i : Fin 3) : (0 : ℚ) < (r i).2.2 - (r i).1 := by linarith [xy i, yz i]
  have lift (i : Fin 3) : 0 < t i * (r i).1 ∧ 0 < t i * ((r i).2.2 - (r i).1) ∧
      (t i * (r i).1 + (r i).slope * (t i * ((r i).2.2 - (r i).1)))^3 =
        (t i * (r i).1)^3 + (r 0).H ∧
      (t i * (r i).1 + 1 * (t i * ((r i).2.2 - (r i).1)))^3 = (t i * (r i).1)^3 + (r 0).K := by
    refine ⟨mul_pos (tp i) (xp i), mul_pos (tp i) (dz i), ?_, ?_⟩
    · rw [← tH i]
      simp only [Row.slope]
      field_simp [(dz i).ne']
      ring
    · rw [← tK i]
      ring
  refine ⟨fun i j e => ?_, fun i => ⟨div_pos (by linarith [xy i]) (dz i),
    (div_lt_one (dz i)).mpr (by linarith [yz i]), ?_⟩⟩
  · have e' : (r i).slope = (r j).slope := e
    obtain ⟨xi, di, bi, ci⟩ := lift i
    obtain ⟨xj, dj, bj, cj⟩ := lift j
    rw [e'] at bi
    have q0 : 0 < (r j).slope := div_pos (by linarith [xy j]) (dz j)
    have q1 : (r j).slope < 1 := (div_lt_one (dz j)).mpr (by linarith [yz j])
    obtain ⟨ex, ed⟩ := RowSlopeSquare.unique_lift q0 q1 xi di bi ci xj dj bj cj
    apply ri
    refine eq_of_proportional (hp i) (hp j) (div_pos (tp i) (tp j)) ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, ex]; field_simp [(tp j).ne']
    · have : t i * (r i).2.1 = t j * (r j).2.1 := by
        have hi : t i * (r i).2.1 = t i * (r i).1 + (r i).slope * (t i * ((r i).2.2 - (r i).1)) := by
          simp only [Row.slope]; field_simp [(dz i).ne']; ring
        have hj : t j * (r j).2.1 = t j * (r j).1 + (r j).slope * (t j * ((r j).2.2 - (r j).1)) := by
          simp only [Row.slope]; field_simp [(dz j).ne']; ring
        rw [hi, hj, e', ex, ed]
      rw [div_mul_eq_mul_div, this]; field_simp [(tp j).ne']
    · have : t i * (r i).2.2 = t j * (r j).2.2 := by linear_combination ed + ex
      rw [div_mul_eq_mul_div, this]; field_simp [(tp j).ne']
  · obtain ⟨xi, di, bi, ci⟩ := lift i
    exact ⟨_, _, xi, di, bi, ci⟩

/-- Cross-check through the slope route: a census triple gives the official square by
`SlopeQuarticFibers.official_iff_three_slopes`. -/
theorem official_of_census_slopes {N : ℕ} (h : CensusTriple N) :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) := by
  obtain ⟨r, ri, hp, hsh, hcl⟩ := h
  obtain ⟨qi, hq⟩ := census_slopes ri (fun i => (hp i).1) hsh hcl
  have H0 : (0 : ℚ) < (r 0).H := by exact_mod_cast (hp 0).1.H_pos
  have HK : ((r 0).H : ℚ) < (r 0).K := by exact_mod_cast (hp 0).1.H_lt_K
  refine SlopeQuarticFibers.official_iff_three_slopes.mpr ⟨(r 0).H, ((r 0).K : ℚ) / (r 0).H, H0,
    (one_lt_div H0).mpr HK, fun i => (r i).slope, qi, fun i => ⟨(hq i).1, (hq i).2.1, ?_⟩⟩
  rw [mul_div_cancel₀ _ H0.ne']
  exact (hq i).2.2

/-- The pending proposition of `witness_search.md` §16 for the `z ≤ 4000` census. It is a
finite computational claim; it is **not** proved here. -/
def CensusBox4000Goal : Prop := ¬ CensusTriple 4000

#print axioms Row.Prim.census_den
#print axioms Row.Prim.base_den
#print axioms Row.Prim.atBase
#print axioms row_of_atBase
#print axioms base_inj
#print axioms shape_eq_iff_key
#print axioms shape_eq_iff_proportional
#print axioms cube_div_iff
#print axioms collision_iff_gaps
#print axioms collision_iff_scale
#print axioms eq_of_proportional
#print axioms bounded_iff
#print axioms start_normal
#print axioms official_iff_exists_bounded
#print axioms official_iff_exists_census
#print axioms census_iff_bases
#print axioms census_slopes
#print axioms official_of_census_slopes

end OMA.SemiMagicCubes.PrimitiveRowCensus
