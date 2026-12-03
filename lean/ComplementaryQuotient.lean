import NineQuotientControl
import RectangleCompatibility

/-!
# The complementary quotient of the rectangle curve

A marked rectangle with vertical gap `m`, horizontal gap `n` and product ratio `r ∈ (0, 1)` gives
a point of `n²w² = n²(r³−1)² + 4m²r³` ([RectangleQuotient.lean](RectangleQuotient.lean)).
The sextic is palindromic, so the curve has two involutions `r ↦ 1/r`, `w ↦ ±w/r³`; the quotient
used so far is `E(m,n) : Y² = X³ + (3nX + 4nm²)²`.  Writing `u = −r` turns the squared ratio
`(m/n)²` into `1 − (m/n)²`, and the same formula with `A = n² − m²` maps to the other quotient

    E'(m,n) : Y² = X³ + (3nX + 4nA)²,   X' = 4Au/(u−1)²,  Y' = 4nAw/(u−1)³   (`complementary_map`).

* `complementary_between`: a marked point lands strictly between `0` and `m² − n²`.
* `of_mark`, `grid_point`: every rectangle of a sorted rational grid gives such a point
  (`ComplementaryPoint`), on its gap ratio and at every scale (`scale`).
* `forced_point`: `E'(m,n)` always contains `(m² − n², ±m(n² − m²))`, the image of the trivial
  point `r = 1`, at the end of the interval.
* `nine_example`: at `m/n = 9` both tests pass on torsion points.
* `shape18_complementary`, `scaled18_points`: the eighteen-curve control of
  [NineQuotientControl.lean](NineQuotientControl.lean) also passes all eighteen complementary
  tests.  At scale `7·13·19` it passes all thirty-six while `7⁴·13²` divides the gap product and
  the split primes of the gaps are exactly `7, 13, 19`.

External (PARI, see `complementary_quotient.md`): `E'` is not isogenous to `E`, the forced point
has infinite order for all coprime `m, n ≤ 120` except `m/n = 3, 9`, and the ranks.
-/

namespace OMA.SemiMagicCubes.ComplementaryQuotient

open ResearchClaims RectangleQuotient RectangleCompatibility

/-- A point of `E'(m,n)` strictly between `0` and `m² − n²`. -/
def ComplementaryPoint (m n : ℚ) : Prop :=
  ∃ X Y : ℚ, Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * (n ^ 2 - m ^ 2)) ^ 2 ∧
    0 < X * (m ^ 2 - n ^ 2) ∧ X * (m ^ 2 - n ^ 2) < (m ^ 2 - n ^ 2) ^ 2

/-- The map `u = −r` from the genus-two curve to the complementary quotient. -/
theorem complementary_map {m n r w : ℚ} (hr : r + 1 ≠ 0)
    (hw : n ^ 2 * w ^ 2 = n ^ 2 * (r ^ 3 - 1) ^ 2 + 4 * m ^ 2 * r ^ 3) :
    (4 * n * (n ^ 2 - m ^ 2) * w / (-r - 1) ^ 3) ^ 2 =
      (4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2) ^ 3 +
      (3 * n * (4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2) + 4 * n * (n ^ 2 - m ^ 2)) ^ 2 := by
  have hu : -r - 1 ≠ 0 := by intro h; apply hr; linarith
  have key : (4 * n * (n ^ 2 - m ^ 2) * w / (-r - 1) ^ 3) ^ 2 -
      ((4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2) ^ 3 +
      (3 * n * (4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2) + 4 * n * (n ^ 2 - m ^ 2)) ^ 2) =
      16 * (n ^ 2 - m ^ 2) ^ 2 / (-r - 1) ^ 6 *
        (n ^ 2 * w ^ 2 - (n ^ 2 * (r ^ 3 - 1) ^ 2 + 4 * m ^ 2 * r ^ 3)) := by
    field_simp
    ring
  linear_combination key + 16 * (n ^ 2 - m ^ 2) ^ 2 / (-r - 1) ^ 6 * hw

/-- A marked product ratio `r ∈ (0, 1)` lands strictly between `0` and `m² − n²`. -/
theorem complementary_between {m n r : ℚ} (hr : 0 < r) (hr1 : r < 1) (hmn : m ^ 2 ≠ n ^ 2) :
    0 < 4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2 * (m ^ 2 - n ^ 2) ∧
      4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2 * (m ^ 2 - n ^ 2) < (m ^ 2 - n ^ 2) ^ 2 := by
  have hd : (0 : ℚ) < (r + 1) ^ 2 := by positivity
  have hA : 0 < (m ^ 2 - n ^ 2) ^ 2 := by
    have : m ^ 2 - n ^ 2 ≠ 0 := sub_ne_zero.mpr hmn
    positivity
  have e : 4 * (n ^ 2 - m ^ 2) * (-r) / (-r - 1) ^ 2 * (m ^ 2 - n ^ 2) =
      (m ^ 2 - n ^ 2) ^ 2 * (4 * r / (r + 1) ^ 2) := by
    rw [show (-r - 1) ^ 2 = (r + 1) ^ 2 by ring]
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  have : 4 * r / (r + 1) ^ 2 < 1 := by
    rw [div_lt_one hd]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  nlinarith

/-- Every marked point gives a complementary point. -/
theorem of_mark {m n r : ℚ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (h : IsMark m n r) :
    ComplementaryPoint m n := by
  obtain ⟨hr, hr1, Y, hY⟩ := h
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  set w := Y * (r - 1) ^ 3 / (4 * n * m ^ 2) with hwdef
  have key : n ^ 2 * w ^ 2 - (n ^ 2 * (r ^ 3 - 1) ^ 2 + 4 * m ^ 2 * r ^ 3) =
      (r - 1) ^ 6 / (16 * m ^ 4) * (Y ^ 2 - ((abscissa m r) ^ 3 +
        (3 * n * abscissa m r + 4 * n * m ^ 2) ^ 2)) := by
    rw [hwdef]
    unfold abscissa
    field_simp
    ring
  have hw : n ^ 2 * w ^ 2 = n ^ 2 * (r ^ 3 - 1) ^ 2 + 4 * m ^ 2 * r ^ 3 := by
    linear_combination key + (r - 1) ^ 6 / (16 * m ^ 4) * hY
  have hm2 : m ^ 2 ≠ n ^ 2 := by
    intro e
    exact hmn (by nlinarith [sq_nonneg (m - n), sq_nonneg (m + n)])
  obtain ⟨b1, b2⟩ := complementary_between hr hr1 hm2
  exact ⟨_, _, complementary_map (by linarith) hw, b1, b2⟩

theorem vgap_pos {g : Grid ℚ} (hg : SortedRootGrid g) {i k : Fin 3} (hik : i < k) :
    0 < vgap g i k :=
  sub_pos.mpr (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3) (hg.2.2.2.1 0 hik))

theorem hgap_pos {g : Grid ℚ} (hg : SortedRootGrid g) {j l : Fin 3} (hjl : j < l) :
    0 < hgap g j l :=
  sub_pos.mpr (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3) (hg.2.2.1 0 hjl))

/-- Perpendicular gaps of a sorted grid differ: equal gaps would repeat a root. -/
theorem vgap_ne_hgap {g : Grid ℚ} (hg : SortedRootGrid g) {i k j l : Fin 3} (hik : i < k) :
    vgap g i k ≠ hgap g j l := by
  intro e
  have hc : g k j ^ 3 = g i l ^ 3 := by
    unfold vgap hgap at e
    linarith only [e, hg.2.2.2.2 k j, hg.2.2.2.2 i j, hg.2.2.2.2 i l, hg.2.2.2.2 i 0,
      hg.2.2.2.2 k 0, hg.2.2.2.2 0 j, hg.2.2.2.2 0 l]
  have := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective hc
  exact hik.ne' (hg.1 this).1

/-- Every rectangle of a sorted rational grid gives a complementary point on its gap ratio. -/
theorem grid_point {g : Grid ℚ} (hg : SortedRootGrid g) {i k j l : Fin 3} (hik : i < k)
    (hjl : j < l) : ComplementaryPoint (vgap g i k) (hgap g j l) :=
  of_mark (vgap_pos hg hik) (hgap_pos hg hjl) (vgap_ne_hgap hg hik) (mark hg hik hjl)

/-- The complementary test only depends on the ratio. -/
theorem scale {m n g M N : ℚ} (hg : 0 < g) (hM : g * m = M) (hN : g * n = N)
    (h : ComplementaryPoint m n) : ComplementaryPoint M N := by
  obtain ⟨X, Y, hY, h1, h2⟩ := h
  subst hM hN
  refine ⟨g ^ 2 * X, g ^ 3 * Y, by linear_combination g ^ 6 * hY, ?_, ?_⟩
  · have : g ^ 2 * X * ((g * m) ^ 2 - (g * n) ^ 2) = g ^ 4 * (X * (m ^ 2 - n ^ 2)) := by ring
    rw [this]
    positivity
  · have e1 : g ^ 2 * X * ((g * m) ^ 2 - (g * n) ^ 2) = g ^ 4 * (X * (m ^ 2 - n ^ 2)) := by ring
    have e2 : ((g * m) ^ 2 - (g * n) ^ 2) ^ 2 = g ^ 4 * (m ^ 2 - n ^ 2) ^ 2 := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h2 (by positivity)

/-- The image of the trivial point `r = 1`: always on `E'(m,n)`, at the end of the interval. -/
theorem forced_point (m n : ℚ) :
    (m * (n ^ 2 - m ^ 2)) ^ 2 =
      (m ^ 2 - n ^ 2) ^ 3 + (3 * n * (m ^ 2 - n ^ 2) + 4 * n * (n ^ 2 - m ^ 2)) ^ 2 := by
  ring

/-- At `m/n = 9` both tests pass on torsion points: `(108, 1296)` on `E(9,1)` and `(32, 288)`
inside `(0, 80)` on `E'(9,1)` (PARI: both curves have rank 0). -/
theorem nine_example : PositivePoint 9 1 ∧ ComplementaryPoint 9 1 :=
  ⟨⟨108, 1296, by norm_num, by norm_num⟩, ⟨32, 288, by norm_num, by norm_num, by norm_num⟩⟩

/-- Points strictly inside the marked interval on all eighteen complementary curves of
`shape18` (faces `m = V, n = H`, then transposes). -/
theorem shape18_complementary :
    ComplementaryPoint 34 5 ∧
    ComplementaryPoint 34 53 ∧
    ComplementaryPoint 34 58 ∧
    ComplementaryPoint 47 5 ∧
    ComplementaryPoint 47 53 ∧
    ComplementaryPoint 47 58 ∧
    ComplementaryPoint 81 5 ∧
    ComplementaryPoint 81 53 ∧
    ComplementaryPoint 81 58 ∧
    ComplementaryPoint 5 34 ∧
    ComplementaryPoint 53 34 ∧
    ComplementaryPoint 58 34 ∧
    ComplementaryPoint 5 47 ∧
    ComplementaryPoint 53 47 ∧
    ComplementaryPoint 58 47 ∧
    ComplementaryPoint 5 81 ∧
    ComplementaryPoint 53 81 ∧
    ComplementaryPoint 58 81 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(240 : ℚ), (19380 : ℚ), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-6572 : ℚ) / 9), ((6304456 : ℚ) / 27), by norm_num, by norm_num, by norm_num⟩
  · exact scale (m := 17) (n := 29) (g := 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨(-168 : ℚ), (49368 : ℚ), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(840 : ℚ), (39480 : ℚ), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-254400 : ℚ) / 529), ((603818400 : ℚ) / 12167), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(-672 : ℚ), (150024 : ℚ), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨(1520 : ℚ), (123120 : ℚ), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((170984 : ℚ) / 49), ((108670248 : ℚ) / 343), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((3430381 : ℚ) / 2601), ((68242979771 : ℚ) / 132651), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-24531680 : ℚ) / 90601), ((3439383732856 : ℚ) / 27270901), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((47328 : ℚ) / 49), ((44523816 : ℚ) / 343), by norm_num, by norm_num, by norm_num⟩
  · exact scale (m := 29) (n := 17) (g := 2) (by norm_num) (by norm_num) (by norm_num)
      ⟨((5865 : ℚ) / 16), ((1286781 : ℚ) / 64), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-16897440 : ℚ) / 43681), ((3249736569408 : ℚ) / 9129329), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((45737149200 : ℚ) / 84842521), ((30368659472307600 : ℚ) / 781484460931), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((3509616342540 : ℚ) / 5846590369), ((59597588320827054960 : ℚ) / 447047839384847), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-22592520 : ℚ) / 32761), ((11563013601864 : ℚ) / 5929741), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-93999528 : ℚ) / 28561), ((1788622923528 : ℚ) / 4826809), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨((-345276 : ℚ) / 121), ((408116232 : ℚ) / 1331), by norm_num, by norm_num, by norm_num⟩

/-- The control at scale `7·13·19 = 1729`: both quotient tests pass on all eighteen orientations. -/
theorem scaled18_points :
    (PositivePoint 58786 8645 ∧ ComplementaryPoint 58786 8645) ∧
    (PositivePoint 58786 91637 ∧ ComplementaryPoint 58786 91637) ∧
    (PositivePoint 58786 100282 ∧ ComplementaryPoint 58786 100282) ∧
    (PositivePoint 81263 8645 ∧ ComplementaryPoint 81263 8645) ∧
    (PositivePoint 81263 91637 ∧ ComplementaryPoint 81263 91637) ∧
    (PositivePoint 81263 100282 ∧ ComplementaryPoint 81263 100282) ∧
    (PositivePoint 140049 8645 ∧ ComplementaryPoint 140049 8645) ∧
    (PositivePoint 140049 91637 ∧ ComplementaryPoint 140049 91637) ∧
    (PositivePoint 140049 100282 ∧ ComplementaryPoint 140049 100282) ∧
    (PositivePoint 8645 58786 ∧ ComplementaryPoint 8645 58786) ∧
    (PositivePoint 91637 58786 ∧ ComplementaryPoint 91637 58786) ∧
    (PositivePoint 100282 58786 ∧ ComplementaryPoint 100282 58786) ∧
    (PositivePoint 8645 81263 ∧ ComplementaryPoint 8645 81263) ∧
    (PositivePoint 91637 81263 ∧ ComplementaryPoint 91637 81263) ∧
    (PositivePoint 100282 81263 ∧ ComplementaryPoint 100282 81263) ∧
    (PositivePoint 8645 140049 ∧ ComplementaryPoint 8645 140049) ∧
    (PositivePoint 91637 140049 ∧ ComplementaryPoint 91637 140049) ∧
    (PositivePoint 100282 140049 ∧ ComplementaryPoint 100282 140049) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := NineQuotientControl.shape18_points
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := shape18_complementary
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e0
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c0
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e1
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c1
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e2
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c2
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e3
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c3
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e4
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c4
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e5
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c5
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e6
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c6
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e7
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c7
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e8
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c8
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e9
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c9
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e10
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c10
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e11
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c11
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e12
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c12
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e13
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c13
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e14
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c14
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e15
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c15
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e16
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c16
  · exact NineQuotientControl.scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) e17
  · exact scale (g := 1729) (by norm_num) (by norm_num) (by norm_num) c17

/-- At scale `7·13·19` the gaps carry the forced split divisors: `7⁴·13²` divides the gap
product, and its split primes are exactly `7, 13, 19`. -/
theorem scaled18_divisors :
    (7 ^ 4 * 13 ^ 2 : ℕ) ∣ (1729 * 5) * (1729 * 53) * (1729 * 58) * (1729 * 34) * (1729 * 47) *
      (1729 * 81) ∧
    ∀ p : ℕ, p.Prime → p % 3 = 1 →
      (p ∣ (1729 * 5) * (1729 * 53) * (1729 * 58) * (1729 * 34) * (1729 * 47) * (1729 * 81) ↔
        p = 7 ∨ p = 13 ∨ p = 19) := by
  refine ⟨by norm_num, fun p hp h1 => ⟨fun hd => ?_, ?_⟩⟩
  · have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩
    rw [show (1729 * 5) * (1729 * 53) * (1729 * 58) * (1729 * 34) * (1729 * 47) * (1729 * 81) =
      (1729 ^ 6 * 5 * 53 * 58 * 34 * 47 * 81 : ℕ) by norm_num] at hm
    rw [show (1729 ^ 6 * 5 * 53 * 58 * 34 * 47 * 81 : ℕ) = 53150287861384309633084489260 by
      norm_num] at hm
    simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · rintro (rfl | rfl | rfl) <;> norm_num

#print axioms complementary_map
#print axioms complementary_between
#print axioms of_mark
#print axioms grid_point
#print axioms forced_point
#print axioms nine_example
#print axioms shape18_complementary
#print axioms scaled18_points
#print axioms scaled18_divisors

end OMA.SemiMagicCubes.ComplementaryQuotient

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in import order
`ResearchClaims RectangleQuotient RectangleCompatibility NineQuotientControl
ComplementaryQuotient`: exit 0, no warnings; every axiom report lists only `propext`,
`Classical.choice` and `Quot.sound`; no `sorry`, `native_decide` or new axioms.  Ranks, torsion,
the order of the forced point and non-isogeny are PARI computations (`complementary_quotient.md`).
-/
