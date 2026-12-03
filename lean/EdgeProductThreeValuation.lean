import Mathlib

/-!
# The 3-adic valuation of a cube difference and of a rectangle edge product

For nonzero distinct integers `x, y` (`cube_sub_val`):

  `v₃(x³ - y³) = v₃(x - y) + 2 min(v₃ x, v₃ y) + sameLead x y`,

where `sameLead x y` is `1` exactly when `x, y` have equal valuation and equal leading unit
digit (`unitPart3 x ≡ unitPart3 y mod 3`). Equivalently (`sameLead_eq_excess`) it is `1` exactly
when `v₃(x³ - y³) > min(v₃ x³, v₃ y³)`, and that minimum is `3 min(v₃ x, v₃ y)`
(`min_val_cubes`).

In an additive grid of cubes, write the entries as affine marks `r i - c j = x i j ^ 3`
(`additive_marks` supplies integral marks for any integral additive grid). A horizontal edge
`x i l - x i j` has cube difference `c j - c l`, a vertical edge `x k j - x i j` has cube
difference `r k - r i`, and its two endpoint cubes are the mixed marks `r · - c ·`. Summing the
edge formula over the four edges gives `rectangle_val`, stated for one rectangle with row marks
`ri, rk`, column marks `cj, cl` and corner roots `a, b, c, d`: the valuation of the edge product
`P = (b - a)(c - a)(d - b)(d - c)` in terms of the four marks only. `rectangle_residue` turns it
into the parity equation used by `edge_product_three_adic.py`, whose only arithmetic input is
`v₃ P mod 4`; `rectangle_class` specializes it to `P = D t⁴` with `D ∈ {9, 27}`.

`edge_product_slope_three` computes that input for any rectangle of cubes from `12 P = m⁴ + 3 n²`
(`m = b + c - a - d ≠ 0`, slope `n / m²`): `v₃ P ≡ 3 (mod 4)` exactly when the slope is
3-integral, and `v₃ P ≡ 2` or `0` when the slope has a pole at 3 of odd or even order; never `1`.

The ball-tree bridge to the finite enumeration is `EdgeProductThreeTree.lean`.
-/

namespace OMA.SemiMagicCubes

/-- The unit part `x / 3 ^ v₃ x`; its residue modulo `3` is the leading 3-adic digit. -/
def unitPart3 (x : ℤ) : ℤ := x / 3 ^ padicValInt 3 x

/-- `1` when `x, y` have the same 3-adic valuation and the same leading unit digit. -/
def sameLead (x y : ℤ) : ℕ :=
  if padicValInt 3 x = padicValInt 3 y ∧ unitPart3 x % 3 = unitPart3 y % 3 then 1 else 0

/-- `1` when the valuation of a difference exceeds the smaller valuation of its terms. -/
def excess (A B : ℤ) : ℕ :=
  if min (padicValInt 3 A) (padicValInt 3 B) < padicValInt 3 (A - B) then 1 else 0

lemma val_eq {z : ℤ} {n : ℕ} (h1 : (3 : ℤ) ^ n ∣ z) (h2 : ¬ (3 : ℤ) ^ (n + 1) ∣ z) :
    padicValInt 3 z = n := by
  have hz : z ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have hle := (padicValInt_dvd_iff (p := 3) n z).mp (by exact_mod_cast h1)
  have hlt : ¬ n + 1 ≤ padicValInt 3 z := fun h =>
    h2 (by exact_mod_cast (padicValInt_dvd_iff (p := 3) (n + 1) z).mpr (Or.inr h))
  omega

lemma pow_val_dvd (z : ℤ) : (3 : ℤ) ^ padicValInt 3 z ∣ z := by
  exact_mod_cast padicValInt_dvd (p := 3) z

lemma le_val_of_dvd {z : ℤ} {n : ℕ} (hz : z ≠ 0) (h : (3 : ℤ) ^ n ∣ z) :
    n ≤ padicValInt 3 z := by
  have := (padicValInt_dvd_iff (p := 3) n z).mp (by exact_mod_cast h)
  omega

lemma val_neg (z : ℤ) : padicValInt 3 (-z) = padicValInt 3 z := by
  simp [padicValInt]

/-- A nonzero integer is `3 ^ v₃ z` times its unit part, which is prime to `3`. -/
lemma unit_decomp {z : ℤ} (hz : z ≠ 0) :
    z = 3 ^ padicValInt 3 z * unitPart3 z ∧ ¬ (3 : ℤ) ∣ unitPart3 z := by
  obtain ⟨u, hu⟩ := pow_val_dvd z
  have hunit : unitPart3 z = u := Int.ediv_eq_of_eq_mul_right (pow_ne_zero _ (by norm_num)) hu
  rw [hunit]
  refine ⟨hu, fun ⟨t, ht⟩ => ?_⟩
  set n := padicValInt 3 z with hn
  have := le_val_of_dvd hz (n := n + 1) ⟨t, by rw [hu, ht]; ring⟩
  omega

lemma three_dvd_of_sq {u : ℤ} (h : (3 : ℤ) ∣ u ^ 2) : (3 : ℤ) ∣ u :=
  Int.prime_three.dvd_of_dvd_pow h

/-- The core computation for `x = 3^a u`, `y = 3^(a+e) w` with `u, w` prime to `3`. -/
lemma core (a e : ℕ) {u w : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hw : ¬ (3 : ℤ) ∣ w) :
    padicValInt 3 ((3 ^ a * u) ^ 2 + 3 ^ a * u * (3 ^ (a + e) * w) + (3 ^ (a + e) * w) ^ 2) =
        2 * a + (if e = 0 ∧ u % 3 = w % 3 then 1 else 0) ∧
      ((if e = 0 ∧ u % 3 = w % 3 then 1 else 0) = 0 →
        padicValInt 3 (3 ^ a * u - 3 ^ (a + e) * w) = a) ∧
      ((if e = 0 ∧ u % 3 = w % 3 then 1 else 0) = 1 →
        (3 : ℤ) ^ (a + 1) ∣ 3 ^ a * u - 3 ^ (a + e) * w) := by
  have h3 : (3 : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
  have h33 : (3 : ℤ) ^ (2 * a) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- cancel a power of three from a divisibility
  have cancel : ∀ {n : ℕ} {s : ℤ}, (3 : ℤ) ^ n ≠ 0 → (3 : ℤ) ^ (n + 1) ∣ 3 ^ n * s →
      (3 : ℤ) ∣ s := fun hn h => (mul_dvd_mul_iff_left hn).mp (by rwa [← pow_succ])
  rcases Nat.eq_zero_or_pos e with rfl | he
  · by_cases hres : u % 3 = w % 3
    · have hif : (if 0 = 0 ∧ u % 3 = w % 3 then 1 else 0) = 1 := if_pos ⟨rfl, hres⟩
      rw [hif]
      obtain ⟨t, ht⟩ : (3 : ℤ) ∣ w - u := Int.ModEq.dvd (show Int.ModEq 3 u w from hres)
      obtain rfl : w = u + 3 * t := by linarith
      refine ⟨val_eq ⟨u ^ 2 + 3 * u * t + 3 * t ^ 2, by ring⟩ fun h => ?_,
        fun h => absurd h one_ne_zero, fun _ => ⟨-t, by ring⟩⟩
      have h' : (3 : ℤ) ^ (2 * a + 1 + 1) ∣ 3 ^ (2 * a + 1) * (u ^ 2 + 3 * u * t + 3 * t ^ 2) := by
        convert h using 1; ring
      obtain ⟨s, hs⟩ := cancel (pow_ne_zero _ (by norm_num)) h'
      exact hu (three_dvd_of_sq ⟨s - u * t - t ^ 2, by linarith⟩)
    · have hif : (if 0 = 0 ∧ u % 3 = w % 3 then 1 else 0) = 0 := if_neg fun h => hres h.2
      rw [hif]
      have hd : ¬ (3 : ℤ) ∣ u - w := fun h => hres (Int.modEq_of_dvd h).symm
      refine ⟨val_eq ⟨(u - w) ^ 2 + 3 * u * w, by ring⟩ fun h => ?_,
        fun _ => val_eq ⟨u - w, by ring⟩ fun h => ?_, fun h => absurd h zero_ne_one⟩
      · have h' : (3 : ℤ) ^ (2 * a + 1) ∣ 3 ^ (2 * a) * ((u - w) ^ 2 + 3 * u * w) := by
          convert h using 1; ring
        obtain ⟨s, hs⟩ := cancel h33 h'
        exact hd (three_dvd_of_sq ⟨s - u * w, by linarith⟩)
      · have h' : (3 : ℤ) ^ (a + 1) ∣ 3 ^ a * (u - w) := by convert h using 1; ring
        exact hd (cancel h3 h')
  · have hif : (if e = 0 ∧ u % 3 = w % 3 then 1 else 0) = 0 := if_neg fun h => by omega
    rw [hif]
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    refine ⟨val_eq ⟨u ^ 2 + 3 * (3 ^ f * u * w + 3 ^ (2 * f + 1) * w ^ 2), by ring⟩ fun h => ?_,
      fun _ => val_eq ⟨u - 3 * (3 ^ f * w), by ring⟩ fun h => ?_, fun h => absurd h zero_ne_one⟩
    · have h' : (3 : ℤ) ^ (2 * a + 1) ∣
          3 ^ (2 * a) * (u ^ 2 + 3 * (3 ^ f * u * w + 3 ^ (2 * f + 1) * w ^ 2)) := by
        convert h using 1; ring
      obtain ⟨s, hs⟩ := cancel h33 h'
      exact hu (three_dvd_of_sq ⟨s - (3 ^ f * u * w + 3 ^ (2 * f + 1) * w ^ 2), by linarith⟩)
    · have h' : (3 : ℤ) ^ (a + 1) ∣ 3 ^ a * (u - 3 * (3 ^ f * w)) := by convert h using 1; ring
      obtain ⟨s, hs⟩ := cancel h3 h'
      exact hu ⟨s + 3 ^ f * w, by linarith⟩

lemma sameLead_comm (x y : ℤ) : sameLead x y = sameLead y x := by
  unfold sameLead; simp only [eq_comm]

/-- The norm factor `x² + xy + y²` and the root difference, for `v₃ x ≤ v₃ y`. -/
lemma key_le {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : padicValInt 3 x ≤ padicValInt 3 y) :
    padicValInt 3 (x ^ 2 + x * y + y ^ 2) = 2 * padicValInt 3 x + sameLead x y ∧
      (sameLead x y = 0 → padicValInt 3 (x - y) = padicValInt 3 x) ∧
      (sameLead x y = 1 → (3 : ℤ) ^ (padicValInt 3 x + 1) ∣ x - y) := by
  obtain ⟨hxd, hu⟩ := unit_decomp hx
  obtain ⟨hyd, hw⟩ := unit_decomp hy
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
  have hs : sameLead x y = if e = 0 ∧ unitPart3 x % 3 = unitPart3 y % 3 then 1 else 0 := by
    unfold sameLead; rw [he]; simp
  have c := core (padicValInt 3 x) e hu hw
  rw [← he, ← hxd, ← hyd, ← hs] at c
  exact c

/-- The norm factor `x² + xy + y²` and the root difference, in general. -/
lemma key {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt 3 (x ^ 2 + x * y + y ^ 2) =
        2 * min (padicValInt 3 x) (padicValInt 3 y) + sameLead x y ∧
      (sameLead x y = 0 → padicValInt 3 (x - y) = min (padicValInt 3 x) (padicValInt 3 y)) ∧
      (sameLead x y = 1 →
        (3 : ℤ) ^ (min (padicValInt 3 x) (padicValInt 3 y) + 1) ∣ x - y) := by
  rcases le_total (padicValInt 3 x) (padicValInt 3 y) with hle | hle
  · rw [min_eq_left hle]; exact key_le hx hy hle
  · rw [min_eq_right hle, sameLead_comm, show x ^ 2 + x * y + y ^ 2 = y ^ 2 + y * x + x ^ 2 by ring,
      show x - y = -(y - x) by ring, val_neg, dvd_neg]
    exact key_le hy hx hle

lemma val_pow {x : ℤ} (hx : x ≠ 0) : ∀ k : ℕ, padicValInt 3 (x ^ k) = k * padicValInt 3 x
  | 0 => by simp
  | k + 1 => by rw [pow_succ, padicValInt.mul (pow_ne_zero k hx) hx, val_pow hx k]; ring

lemma val_cube {x : ℤ} (hx : x ≠ 0) : padicValInt 3 (x ^ 3) = 3 * padicValInt 3 x := by
  rw [show x ^ 3 = x * x * x by ring, padicValInt.mul (mul_ne_zero hx hx) hx,
    padicValInt.mul hx hx]
  ring

/-- **Edge formula.** `v₃(x³ - y³) = v₃(x - y) + 2 min(v₃ x, v₃ y) + sameLead x y`. -/
theorem cube_sub_val {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    padicValInt 3 (x ^ 3 - y ^ 3) =
      padicValInt 3 (x - y) + 2 * min (padicValInt 3 x) (padicValInt 3 y) + sameLead x y := by
  have hq : x ^ 2 + x * y + y ^ 2 ≠ 0 := by
    intro h
    have : x ^ 2 + (x + y) ^ 2 + y ^ 2 = 0 := by linarith
    exact hx (by nlinarith [sq_nonneg (x + y), sq_nonneg y, sq_pos_of_ne_zero hx])
  rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring,
    padicValInt.mul (sub_ne_zero.mpr hxy) hq, (key hx hy).1]
  ring

/-- For an edge, the smaller mixed-mark valuation is three times the smaller root valuation. -/
theorem min_val_cubes {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    min (padicValInt 3 (x ^ 3)) (padicValInt 3 (y ^ 3)) =
      3 * min (padicValInt 3 x) (padicValInt 3 y) := by
  rw [val_cube hx, val_cube hy]; omega

lemma sameLead_le_one (x y : ℤ) : sameLead x y ≤ 1 := by unfold sameLead; split_ifs <;> simp

/-- The leading-digit indicator is the valuation jump `v₃(x³ - y³) > min(v₃ x³, v₃ y³)`. -/
theorem sameLead_eq_excess {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    sameLead x y = excess (x ^ 3) (y ^ 3) := by
  have hf := cube_sub_val hx hy hxy
  have hm := min_val_cubes hx hy
  obtain ⟨-, h0, h1⟩ := key hx hy
  have hb := sameLead_le_one x y
  have h1' : sameLead x y = 1 →
      min (padicValInt 3 x) (padicValInt 3 y) + 1 ≤ padicValInt 3 (x - y) :=
    fun h => le_val_of_dvd (sub_ne_zero.mpr hxy) (h1 h)
  unfold excess
  rw [hm, hf]
  split_ifs with h <;> omega

/-- Ultrametric inequality: `min(v₃ A, v₃ B) ≤ v₃(A - B)`. -/
theorem min_le_val_sub {A B : ℤ} (hAB : A ≠ B) :
    min (padicValInt 3 A) (padicValInt 3 B) ≤ padicValInt 3 (A - B) := by
  refine le_val_of_dvd (sub_ne_zero.mpr hAB) (dvd_sub ?_ ?_)
  · exact (pow_dvd_pow 3 (min_le_left _ _)).trans (pow_val_dvd A)
  · exact (pow_dvd_pow 3 (min_le_right _ _)).trans (pow_val_dvd B)

/-- **Edge formula in marks.** If the endpoint cubes are the mixed marks `A = x³`, `B = y³`, then
`3 v₃(x - y) + 2 min(v₃ A, v₃ B) + 3·excess A B = 3 v₃(A - B)`, and `v₃(A - B)` is the
valuation of the difference of the two unshared marks. -/
theorem edge_val {x y A B : ℤ} (hA : A = x ^ 3) (hB : B = y ^ 3) (hx : x ≠ 0) (hy : y ≠ 0)
    (hAB : A ≠ B) :
    padicValInt 3 (x - y) + 2 * min (padicValInt 3 x) (padicValInt 3 y) + excess A B =
        padicValInt 3 (A - B) ∧
      3 * padicValInt 3 (x - y) + 2 * min (padicValInt 3 A) (padicValInt 3 B) + 3 * excess A B =
        3 * padicValInt 3 (A - B) := by
  subst hA hB
  have hxy : x ≠ y := by rintro rfl; exact hAB rfl
  rw [← sameLead_eq_excess hx hy hxy, min_val_cubes hx hy, cube_sub_val hx hy hxy]
  constructor <;> ring

/-- Any integral additive grid of cubes has integral affine marks `r a - c b = x a b ^ 3`. -/
theorem additive_marks (x : Fin 3 → Fin 3 → ℤ)
    (h : ∀ a b, x a b ^ 3 + x 0 0 ^ 3 = x a 0 ^ 3 + x 0 b ^ 3) :
    ∀ a b, x a 0 ^ 3 - (x 0 0 ^ 3 - x 0 b ^ 3) = x a b ^ 3 := fun a b => by
  linarith [h a b]

/-- Number of the four edges of the rectangle on row marks `ri, rk` and column marks `cj, cl`
whose cube difference jumps above its smaller mixed mark. -/
def rectExcess (ri rk cj cl : ℤ) : ℕ :=
  excess (ri - cl) (ri - cj) + excess (rk - cj) (ri - cj) +
    excess (rk - cl) (ri - cl) + excess (rk - cl) (rk - cj)

/-- Sum over the four edges of the smaller mixed-mark valuation at their endpoints. -/
def rectMixedMin (ri rk cj cl : ℤ) : ℕ :=
  min (padicValInt 3 (ri - cl)) (padicValInt 3 (ri - cj)) +
    min (padicValInt 3 (rk - cj)) (padicValInt 3 (ri - cj)) +
    min (padicValInt 3 (rk - cl)) (padicValInt 3 (ri - cl)) +
    min (padicValInt 3 (rk - cl)) (padicValInt 3 (rk - cj))

/-- **Rectangle formula from affine marks.** Let the corner roots be `a, b` (row `ri`) and
`c, d` (row `rk`), in columns `cj, cl`: `ri - cj = a³`, `ri - cl = b³`, `rk - cj = c³`,
`rk - cl = d³`, all roots nonzero, `ri ≠ rk`, `cj ≠ cl`. The edge product
`P = (b - a)(c - a)(d - b)(d - c)` (as in `edge_product_identity`) satisfies
`3 v₃ P + 2·rectMixedMin + 3·rectExcess = 6 v₃(cj - cl) + 6 v₃(rk - ri)`,
and in root valuations
`v₃ P + rectExcess + 2 Σ min(v₃ endpoints) = 2 v₃(cj - cl) + 2 v₃(rk - ri)`.
For a grid `r a - c b = x a b ^ 3` take `a, b, c, d = x i j, x i l, x k j, x k l`. -/
theorem rectangle_val {ri rk cj cl a b c d : ℤ}
    (ha : ri - cj = a ^ 3) (hb : ri - cl = b ^ 3) (hc : rk - cj = c ^ 3) (hd : rk - cl = d ^ 3)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hr : ri ≠ rk) (hcc : cj ≠ cl) :
    3 * padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) + 2 * rectMixedMin ri rk cj cl +
        3 * rectExcess ri rk cj cl =
      6 * padicValInt 3 (cj - cl) + 6 * padicValInt 3 (rk - ri) ∧
    padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) + rectExcess ri rk cj cl +
        2 * (min (padicValInt 3 b) (padicValInt 3 a) + min (padicValInt 3 c) (padicValInt 3 a) +
          min (padicValInt 3 d) (padicValInt 3 b) + min (padicValInt 3 d) (padicValInt 3 c)) =
      2 * padicValInt 3 (cj - cl) + 2 * padicValInt 3 (rk - ri) := by
  have hcl : cj - cl ≠ 0 := sub_ne_zero.mpr hcc
  have hrr : rk - ri ≠ 0 := sub_ne_zero.mpr hr.symm
  have e1 := edge_val hb ha hb0 ha0 (by intro h; apply hcl; linarith)
  have e2 := edge_val hc ha hc0 ha0 (by intro h; apply hrr; linarith)
  have e3 := edge_val hd hb hd0 hb0 (by intro h; apply hrr; linarith)
  have e4 := edge_val hd hc hd0 hc0 (by intro h; apply hcl; linarith)
  rw [show ri - cl - (ri - cj) = cj - cl by ring] at e1
  rw [show rk - cj - (ri - cj) = rk - ri by ring] at e2
  rw [show rk - cl - (ri - cl) = rk - ri by ring] at e3
  rw [show rk - cl - (rk - cj) = cj - cl by ring] at e4
  -- the four edges are nonzero because their cube differences are
  have ne : ∀ {y z : ℤ}, y ^ 3 ≠ z ^ 3 → y - z ≠ 0 := fun h h0 => h (by rw [sub_eq_zero.mp h0])
  have n1 := ne (y := b) (z := a) (by rw [← ha, ← hb]; intro h; apply hcl; linarith)
  have n2 := ne (y := c) (z := a) (by rw [← ha, ← hc]; intro h; apply hrr; linarith)
  have n3 := ne (y := d) (z := b) (by rw [← hb, ← hd]; intro h; apply hrr; linarith)
  have n4 := ne (y := d) (z := c) (by rw [← hc, ← hd]; intro h; apply hcl; linarith)
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero n1 n2) n3) n4,
    padicValInt.mul (mul_ne_zero n1 n2) n3, padicValInt.mul n1 n2]
  unfold rectMixedMin rectExcess
  omega

/-- **Residue form of the rectangle formula.** Without any assumption on the class of `P`:
`v₃ P ≡ e (mod 2)` and the depth parity equation holds with `v₃ P mod 4` as its only
arithmetic input, `(v₃(cj - cl) + v₃(rk - ri) + rectMixedMin) mod 2 = ((v₃ P mod 4 + e) / 2) mod 2`,
where `e = rectExcess`. -/
theorem rectangle_residue {ri rk cj cl a b c d : ℤ}
    (ha : ri - cj = a ^ 3) (hb : ri - cl = b ^ 3) (hc : rk - cj = c ^ 3) (hd : rk - cl = d ^ 3)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hr : ri ≠ rk) (hcc : cj ≠ cl) :
    padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) % 2 = rectExcess ri rk cj cl % 2 ∧
      (padicValInt 3 (cj - cl) + padicValInt 3 (rk - ri) + rectMixedMin ri rk cj cl) % 2 =
        ((padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) % 4 +
          rectExcess ri rk cj cl) / 2) % 2 := by
  obtain ⟨h3, h1⟩ := rectangle_val ha hb hc hd ha0 hb0 hc0 hd0 hr hcc
  -- mixed-mark valuations are three times root valuations
  unfold rectMixedMin at h3 ⊢
  rw [ha, hb, hc, hd, val_cube ha0, val_cube hb0, val_cube hc0, val_cube hd0] at h3 ⊢
  omega

/-- **Class bit and parity equation.** If moreover the edge product is `D t⁴` with `t ≠ 0` and
`D = 9` or `D = 27`, then `D = 27` exactly when an odd number of edges jump (`e = rectExcess`),
and the depth parity equation of `edge_product_three_adic.py` holds:
`(v₃(cj - cl) + v₃(rk - ri) + rectMixedMin) mod 2 = ((2 + e mod 2 + e) / 2) mod 2`.
The class enters only through `v₃ P mod 4`, see `rectangle_residue`. -/
theorem rectangle_class {ri rk cj cl a b c d D t : ℤ}
    (ha : ri - cj = a ^ 3) (hb : ri - cl = b ^ 3) (hc : rk - cj = c ^ 3) (hd : rk - cl = d ^ 3)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hr : ri ≠ rk) (hcc : cj ≠ cl)
    (ht : t ≠ 0) (hD : D = 9 ∨ D = 27) (hP : (b - a) * (c - a) * (d - b) * (d - c) = D * t ^ 4) :
    (D = 27 ↔ rectExcess ri rk cj cl % 2 = 1) ∧
      (padicValInt 3 (cj - cl) + padicValInt 3 (rk - ri) + rectMixedMin ri rk cj cl) % 2 =
        ((2 + rectExcess ri rk cj cl % 2 + rectExcess ri rk cj cl) / 2) % 2 := by
  obtain ⟨h2, hpar⟩ := rectangle_residue ha hb hc hd ha0 hb0 hc0 hd0 hr hcc
  rw [hP] at h2 hpar
  have hD0 : D ≠ 0 := by rcases hD with rfl | rfl <;> norm_num
  rw [padicValInt.mul hD0 (pow_ne_zero 4 ht), val_pow ht] at h2 hpar
  rcases hD with rfl | rfl
  · have v9 : padicValInt 3 9 = 2 := val_eq (by norm_num) (by norm_num)
    rw [v9] at h2 hpar
    refine ⟨⟨fun h => by norm_num at h, fun h => ?_⟩, ?_⟩ <;> omega
  · have v27 : padicValInt 3 27 = 3 := val_eq (by norm_num) (by norm_num)
    rw [v27] at h2 hpar
    refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ?_⟩
    omega

/-! ### The residue of `v₃ P` modulo four from the slope -/

/-- If `3^(v₃ x + 1)` divides `y`, adding `y` does not change the valuation of `x ≠ 0`. -/
lemma val_add_of_dvd {x y : ℤ} (hx : x ≠ 0) (hy : (3 : ℤ) ^ (padicValInt 3 x + 1) ∣ y) :
    padicValInt 3 (x + y) = padicValInt 3 x := by
  apply val_eq
  · exact dvd_add (pow_val_dvd x) ((pow_dvd_pow 3 (Nat.le_succ _)).trans hy)
  · intro h
    have hx' : (3 : ℤ) ^ (padicValInt 3 x + 1) ∣ x := by simpa using dvd_sub h hy
    have := le_val_of_dvd hx hx'
    omega

/-- **Integral dichotomy.** For a rectangle of cubes `a³ + d³ = b³ + c³` with mixed difference
`m = b + c - a - d ≠ 0`, `n = b² + c² - a² - d²` and edge product `P ≠ 0`: if the slope
`n / m²` is 3-integral (`n = 0` or `2 v₃ m ≤ v₃ n`) then `v₃ P = 4 v₃ m - 1`; otherwise
`v₃ P = 2 v₃ n`. Only `12 P = m⁴ + 3 n²` is used. -/
theorem edge_product_val_three {a b c d : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    (hm : b + c - a - d ≠ 0) (hP : (b - a) * (c - a) * (d - b) * (d - c) ≠ 0) :
    (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 = 0 ∨
        2 * padicValInt 3 (b + c - a - d) ≤ padicValInt 3 (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2) →
      padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) + 1 =
        4 * padicValInt 3 (b + c - a - d)) ∧
    (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 ≠ 0 →
        padicValInt 3 (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2) < 2 * padicValInt 3 (b + c - a - d) →
      padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) =
        2 * padicValInt 3 (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2)) := by
  set m := b + c - a - d
  set n := b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2
  set P := (b - a) * (c - a) * (d - b) * (d - c)
  have key : 12 * P = m ^ 4 + 3 * n ^ 2 := by
    simp only [m, n, P]; linear_combination 4 * (b + c - a - d) * h
  have v12 : padicValInt 3 (12 * P) = 1 + padicValInt 3 P := by
    rw [padicValInt.mul (by norm_num) hP, val_eq (z := 12) (n := 1) (by norm_num) (by norm_num)]
  have v3 : padicValInt 3 3 = 1 := val_eq (z := 3) (n := 1) (by norm_num) (by norm_num)
  have hm4 : m ^ 4 ≠ 0 := pow_ne_zero 4 hm
  refine ⟨fun hcase => ?_, fun hn hlt => ?_⟩
  · have hdvd : (3 : ℤ) ^ (padicValInt 3 (m ^ 4) + 1) ∣ 3 * n ^ 2 := by
      rcases hcase with hn | hle
      · rw [hn]; simp
      · rw [val_pow hm, pow_succ']
        refine mul_dvd_mul_left 3 ((pow_dvd_pow 3 (by omega : 4 * padicValInt 3 m ≤
          2 * padicValInt 3 n)).trans ?_)
        rw [pow_mul']; exact pow_dvd_pow_of_dvd (pow_val_dvd n) 2
    have := val_add_of_dvd hm4 hdvd
    rw [← key, v12, val_pow hm] at this
    omega
  · have hn2 : 3 * n ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)
    have hv : padicValInt 3 (3 * n ^ 2) = 1 + 2 * padicValInt 3 n := by
      rw [padicValInt.mul (by norm_num) (pow_ne_zero 2 hn), v3, val_pow hn]
    have hdvd : (3 : ℤ) ^ (padicValInt 3 (3 * n ^ 2) + 1) ∣ m ^ 4 := by
      rw [hv]
      refine (pow_dvd_pow 3 (by omega : 1 + 2 * padicValInt 3 n + 1 ≤
        4 * padicValInt 3 m)).trans ?_
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (pow_val_dvd m) 4
    have := val_add_of_dvd hn2 hdvd
    rw [add_comm, ← key, v12, hv] at this
    omega

/-- **Slope trichotomy at 3.** With the slope `z = n / m²` of the rectangle:
`v₃ P ≡ 3 (mod 4)` exactly when `z` is 3-integral; otherwise `z` has a pole at 3 and
`v₃ P ≡ 2` or `0 (mod 4)` according as the pole order `-v₃ z` is odd or even.
In particular `v₃ P ≢ 1 (mod 4)` for every such rectangle. -/
theorem edge_product_slope_three {a b c d : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3)
    (hm : b + c - a - d ≠ 0) (hP : (b - a) * (c - a) * (d - b) * (d - c) ≠ 0) :
    let z : ℚ := ((b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 : ℤ) : ℚ) / ((b + c - a - d : ℤ) : ℚ) ^ 2
    (padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) % 4 = 3 ↔ 0 ≤ padicValRat 3 z) ∧
    (padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) % 4 = 2 ↔
      padicValRat 3 z < 0 ∧ Odd (padicValRat 3 z)) ∧
    (padicValInt 3 ((b - a) * (c - a) * (d - b) * (d - c)) % 4 = 0 ↔
      padicValRat 3 z < 0 ∧ Even (padicValRat 3 z)) := by
  intro z
  obtain ⟨hA, hB⟩ := edge_product_val_three h hm hP
  set m := b + c - a - d
  set n := b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2
  set P := (b - a) * (c - a) * (d - b) * (d - c)
  rw [Int.odd_iff, Int.even_iff]
  by_cases hn : n = 0
  · have hz : padicValRat 3 z = 0 := by
      have : z = 0 := by
        simp only [z]
        rw [show (b ^ 2 + c ^ 2 - a ^ 2 - d ^ 2 : ℤ) = n from rfl, hn]
        simp
      rw [this]; simp
    have := hA (Or.inl hn)
    rw [hz]; omega
  · have hz : padicValRat 3 z = (padicValInt 3 n : ℤ) - 2 * (padicValInt 3 m : ℤ) := by
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      simp only [z]
      rw [padicValRat.div hn' (pow_ne_zero 2 hm'), padicValRat.pow, padicValRat.of_int,
        padicValRat.of_int]
      push_cast; ring
    rw [hz]
    by_cases hc : 2 * padicValInt 3 m ≤ padicValInt 3 n
    · have := hA (Or.inr hc); omega
    · have := hB hn (by omega); omega

end OMA.SemiMagicCubes

#print axioms OMA.SemiMagicCubes.cube_sub_val
#print axioms OMA.SemiMagicCubes.min_val_cubes
#print axioms OMA.SemiMagicCubes.sameLead_eq_excess
#print axioms OMA.SemiMagicCubes.min_le_val_sub
#print axioms OMA.SemiMagicCubes.edge_val
#print axioms OMA.SemiMagicCubes.additive_marks
#print axioms OMA.SemiMagicCubes.rectangle_val
#print axioms OMA.SemiMagicCubes.rectangle_class
#print axioms OMA.SemiMagicCubes.rectangle_residue
#print axioms OMA.SemiMagicCubes.edge_product_val_three
#print axioms OMA.SemiMagicCubes.edge_product_slope_three
