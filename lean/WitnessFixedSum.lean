import Mathlib
import FormalConjectures.Wikipedia.MagicSquares

/-!
# Fixed common sums in the original square: the crossing completion

Statements behind `witness_fixed_sum.py` (`witness_search.md` §17).  Build from the publication repository with `lake build +WitnessFixedSum`.

Write a 3 × 3 square in cube values as `[C U V; W F G; Z H K]`.

Proved here.

1. `square_iff`: the six line sums are all equal to `S` exactly when `U + V = W + Z`,
   `G − H = U − W`, `F − K = V − W`, `C = F + G − Z` and `S = C + U + V`.  So the corner's row
   partners and column partners form a taxicab equality (the *crossing*), and the rest of the square
   is a solution of two fixed cube-difference equations.
2. `diff_cube_divisor`: if `g > h > 0` then `a = g − h` divides `g³ − h³`, `a³ < g³ − h³`, and
   `12 (g³ − h³)/a − 3a² = (6h + 3a)²`.  So every representation of `d` as a difference of two
   positive cubes comes from a divisor `a < d^(1/3)` of `d`.
3. `diff_mem`: a certificate check (`checkDiff`, decided by the kernel) that a finite list contains
   every positive solution of `g³ = h³ + n`.  For each `a ≤ A` dividing `n` it needs only the floor
   root `hc` of `3h² + 3ah + a² = n/a` and two inequalities, since that function is increasing in `h`.
4. `no_square_74_592`: no square of nine distinct positive integer cubes, in any size, has the
   crossing `333³ + 555³ = 74³ + 592³` (the rectangle of `WitnessEightCubeCertificate.lean`) at its
   corner.  The corner and the other four cells are unbounded.
   - `checkDiff` lists the three solutions of each difference equation.
   - Eight of the nine completions repeat a cell.
   - The ninth has corner `1844553808`, which is `6 mod 13` and so not a cube.
5. `fresh_eight_cube`, `no_square_16904`: an eight-cube square with `S ≈ 1.006 · 10¹⁸` from the
   search, and the exclusion of its crossing `24273³ + 31727³ = 16904³ + 34596³` (all sizes).
6. Placements.
   - `isCubeSquare_swap_cols`, `isCubeSquare_swap_rows`, `isCubeSquare_transpose`: the symmetries fixing
     the corner.
   - `recorded_order`: they move any placement to the search's recorded order, `u < v`, `w < z` and
     `u < w`, keeping the two pairs.
   - `official_cells`: for any square as in `MagicSquares.exists_semi_magic_square_cubes`, every cell is
     the corner of a placement whose pairs are its row partners and column partners.
   - `official_recorded` and `official_to_recorded`: so every cell of an official square appears in
     recorded order.
   - `to_placement`: any placement reaches any other placement of the same two pairs.
   - `official_no_74_592`, `official_no_16904`: the two exclusions hold for official squares, at any cell
     and in either role or order.
7. `c2_square`, `c2_residues`, `c2_not_cube`: the eight-cube square
   `[[C, 512, 34336], [12720, 33783, 5328], [33744, 13024, 5111]]`, `C = 284626012455`,
   `S = 40765561555239`.  Its corner is a cube residue modulo every prime below 139, so in particular
   modulo every prime `p ≡ 1 (mod 3)` below 100, which refutes conjecture C2 of `witness_search.md` §17.
   It is not a cube residue modulo 139, so it is not a cube.
8. Round 12.
   - `round12_example_1` to `round12_example_5`: the five new primitive eight-cube squares of the
     `λ³T` run, with `S` up to `3.1 · 10²⁸`.  Each has equal sums, distinct positive roots and a
     non-cube corner.
   - `no_square_2233`, `official_no_2233`: the crossing `70238³ + 86884³ = 2233³ + 100079³` is beyond
     the census box (largest root `100079`).  All four of its integral completions repeat a cell, so
     no square, official or not, has it at any cell.
   - `diff_mem'` is the per-`a` form of `diff_mem`.

Not proved here: the completeness of the census of taxicab equalities with roots ≤ 100,000 and of
the other enumerations of `witness_fixed_sum.py`.  They rest on PARI factorizations and on numpy sorting,
and are listed as pending propositions in `witness_search.md` §17–§18.
-/

namespace OMA.WitnessFixedSum

/- ## 1. The crossing identity -/

theorem square_iff {R : Type*} [CommRing R] (C U V W F G Z H K S : R) :
    (C + U + V = S ∧ W + F + G = S ∧ Z + H + K = S ∧ C + W + Z = S ∧ U + F + H = S ∧
        V + G + K = S) ↔
      (U + V = W + Z ∧ G - H = U - W ∧ F - K = V - W ∧ C = F + G - Z ∧ S = C + U + V) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linear_combination h1 - h4, by linear_combination h2 - h5,
      by linear_combination (h5 - h3) - (h1 - h4), by linear_combination h4 - h2,
      by linear_combination -h1⟩
  · rintro ⟨e1, e2, e3, e4, e5⟩
    exact ⟨by linear_combination -e5, by linear_combination -e5 - e4 - e1,
      by linear_combination -e5 - e4 - 2 * e1 - e2 - e3, by linear_combination -e5 - e1,
      by linear_combination -e5 - e4 - e1 - e2, by linear_combination -e5 - e4 - e1 - e3⟩

/- ## 2. Differences of two cubes -/

theorem diff_cube_divisor {g h : ℤ} (hh : 0 < h) (hg : h < g) :
    (g - h) ∣ g ^ 3 - h ^ 3 ∧ (g - h) ^ 3 < g ^ 3 - h ^ 3 ∧
      12 * ((g ^ 3 - h ^ 3) / (g - h)) - 3 * (g - h) ^ 2 = (6 * h + 3 * (g - h)) ^ 2 := by
  have ha : 0 < g - h := sub_pos.mpr hg
  have hfac : g ^ 3 - h ^ 3 = (g - h) * (g ^ 2 + g * h + h ^ 2) := by ring
  refine ⟨⟨_, hfac⟩, ?_, ?_⟩
  · rw [hfac]
    have hlt : (g - h) ^ 2 < g ^ 2 + g * h + h ^ 2 := by nlinarith
    calc (g - h) ^ 3 = (g - h) * (g - h) ^ 2 := by ring
      _ < (g - h) * (g ^ 2 + g * h + h ^ 2) := mul_lt_mul_of_pos_left hlt ha
  · rw [hfac, Int.mul_ediv_cancel_left _ ha.ne']
    ring

/-- `phi a h = 3h² + 3ah + a²`, so `(h + a)³ = h³ + a · phi a h`. -/
def phi (a h : ℕ) : ℕ := 3 * h ^ 2 + 3 * a * h + a ^ 2

theorem phi_strictMono (a : ℕ) {x y : ℕ} (hxy : x < y) : phi a x < phi a y := by
  unfold phi
  have h1 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hxy (by norm_num)
  have h2 : a * x ≤ a * y := Nat.mul_le_mul_left a hxy.le
  nlinarith

theorem phi_mono (a : ℕ) {x y : ℕ} (hxy : x ≤ y) : phi a x ≤ phi a y := by
  rcases hxy.lt_or_eq with h | h
  · exact (phi_strictMono a h).le
  · rw [h]

/-- The test for one `a`: `a = 0`, or `a ∤ n`, or the certificate gives `hc` with
`phi a hc ≤ n / a < phi a (hc + 1)`, and if `phi a hc = n / a` and `hc > 0` then `(hc + a, hc) ∈ L`. -/
def checkOne (n : ℕ) (cert L : List (ℕ × ℕ)) (a : ℕ) : Bool :=
  a == 0 || n % a != 0 ||
    cert.any fun e => e.1 == a && phi a e.2 ≤ n / a && n / a < phi a (e.2 + 1) &&
      (phi a e.2 != n / a || e.2 == 0 || L.contains (e.2 + a, e.2))

/-- The test for every `a ≤ A`. -/
def checkDiff (n A : ℕ) (cert L : List (ℕ × ℕ)) : Bool :=
  (List.range (A + 1)).all (checkOne n cert L)

theorem diff_mem' {n A : ℕ} {cert L : List (ℕ × ℕ)} (hA : n < (A + 1) ^ 3)
    (hc : ∀ a ≤ A, checkOne n cert L a = true) {g h : ℕ} (hh : 0 < h) (hg : h < g)
    (heq : g ^ 3 = h ^ 3 + n) : (g, h) ∈ L := by
  obtain ⟨a, rfl⟩ : ∃ a, g = h + a := ⟨g - h, by omega⟩
  have ha : 0 < a := by omega
  have hn : n = a * phi a h := by
    unfold phi
    have : (h + a) ^ 3 = h ^ 3 + a * (3 * h ^ 2 + 3 * a * h + a ^ 2) := by ring
    linarith
  have hphi : a ^ 2 < phi a h := by unfold phi; nlinarith
  have hcube : a ^ 3 < (A + 1) ^ 3 := by
    have : a ^ 3 < n := by rw [hn]; nlinarith
    omega
  have haA : a ≤ A := by
    by_contra hcon
    have : (A + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hdiv : n / a = phi a h := by rw [hn, Nat.mul_div_cancel_left _ ha]
  have hmod : n % a = 0 := by rw [hn]; simp
  have hrow := hc a haA
  simp only [checkOne, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrow
  rcases hrow with (h0 | h1) | hany
  · omega
  · exact absurd hmod h1
  · obtain ⟨e, -, he⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem] at he
    obtain ⟨⟨⟨hea, hle⟩, hlt⟩, hfin⟩ := he
    rw [hdiv] at hle hlt
    have h_ge : e.2 ≤ h := by
      by_contra hcon
      exact absurd hle (not_le.mpr (phi_strictMono a (by omega)))
    have h_le : h ≤ e.2 := by
      by_contra hcon
      exact absurd hlt (not_lt.mpr (phi_mono a (by omega)))
    have hhe : e.2 = h := le_antisymm h_ge h_le
    rw [hhe, hdiv] at hfin
    rcases hfin with (hne | h0) | hmem
    · exact absurd rfl hne
    · omega
    · exact hmem

theorem diff_mem {n A : ℕ} {cert L : List (ℕ × ℕ)} (hA : n < (A + 1) ^ 3)
    (hc : checkDiff n A cert L = true) {g h : ℕ} (hh : 0 < h) (hg : h < g)
    (heq : g ^ 3 = h ^ 3 + n) : (g, h) ∈ L :=
  diff_mem' hA (fun a ha => List.all_eq_true.mp hc a (List.mem_range.mpr (by omega))) hh hg heq

/- ## 3. A real crossing, excluded with the corner unbounded -/

/-- Nine distinct positive roots whose cubes have equal row and column sums, with the crossing
`(u, v)` (row of the corner) and `(w, z)` (column of the corner). -/
def IsCubeSquare (c u v w f g z h k : ℕ) : Prop :=
  [c, u, v, w, f, g, z, h, k].Nodup ∧ (∀ x ∈ [c, u, v, w, f, g, z, h, k], 0 < x) ∧
    w ^ 3 + f ^ 3 + g ^ 3 = c ^ 3 + u ^ 3 + v ^ 3 ∧ z ^ 3 + h ^ 3 + k ^ 3 = c ^ 3 + u ^ 3 + v ^ 3 ∧
    c ^ 3 + w ^ 3 + z ^ 3 = c ^ 3 + u ^ 3 + v ^ 3 ∧ u ^ 3 + f ^ 3 + h ^ 3 = c ^ 3 + u ^ 3 + v ^ 3 ∧
    v ^ 3 + g ^ 3 + k ^ 3 = c ^ 3 + u ^ 3 + v ^ 3

/-- In a square, `g³ = h³ + (u³ − w³)`, `f³ = k³ + (v³ − w³)` and `c³ + z³ = f³ + g³`. -/
theorem square_relations {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k)
    (huw : w ≤ u) (hvw : w ≤ v) :
    g ^ 3 = h ^ 3 + (u ^ 3 - w ^ 3) ∧ f ^ 3 = k ^ 3 + (v ^ 3 - w ^ 3) ∧ c ^ 3 + z ^ 3 = f ^ 3 + g ^ 3 := by
  obtain ⟨-, -, r2, r3, c1, c2, c3⟩ := hs
  have hu : w ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left huw 3
  have hv : w ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left hvw 3
  refine ⟨by omega, by omega, by omega⟩

def L1 : List (ℕ × ℕ) := [(333, 74), (394, 291), (592, 555)]
def L2 : List (ℕ × ℕ) := [(555, 74), (592, 333), (1258, 1221)]
def cert1 : List (ℕ × ℕ) := [(1, 3488), (7, 1315), (37, 555), (103, 291), (259, 74)]
def cert2 : List (ℕ × ℕ) := [(1, 7539), (7, 2846), (13, 2084), (37, 1221), (91, 744), (259, 333), (481, 74)]

theorem check1 : checkDiff (333 ^ 3 - 74 ^ 3) 331 cert1 L1 = true := by decide +kernel
theorem check2 : checkDiff (555 ^ 3 - 74 ^ 3) 554 cert2 L2 = true := by decide +kernel

/-- A residue that no cube takes modulo `p`. -/
theorem cube_mod_ne {p r : ℕ} (hp : 0 < p) (h : ∀ x < p, x ^ 3 % p ≠ r) (c : ℕ) : c ^ 3 % p ≠ r := by
  rw [Nat.pow_mod]
  exact h _ (Nat.mod_lt _ hp)

theorem cube_mod13 (c : ℕ) : c ^ 3 % 13 ≠ 6 := cube_mod_ne (by norm_num) (by decide) c

/-- **No square has the crossing `333³ + 555³ = 74³ + 592³` at a cell** (the five other cells,
including the corner, unbounded). -/
theorem no_square_74_592 (c f g h k : ℕ) : ¬ IsCubeSquare c 333 555 74 f g 592 h k := by
  intro hs
  obtain ⟨hg3, hf3, hc3⟩ := square_relations hs (by norm_num) (by norm_num)
  have hpos := hs.2.1
  have hh : 0 < h := hpos h (by simp)
  have hk : 0 < k := hpos k (by simp)
  have hgh : h < g := by
    by_contra hcon
    have : g ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hg3
    omega
  have hfk : k < f := by
    by_contra hcon
    have : f ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hf3
    omega
  have m1 := diff_mem (by norm_num) check1 hh hgh hg3
  have m2 := diff_mem (by norm_num) check2 hk hfk hf3
  have hnd := hs.1
  simp only [L1, L2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact absurd (List.Nodup.of_cons hnd) (by decide)
    | (have hc : c ^ 3 = 1844553808 := by norm_num at hc3; omega
       have := cube_mod13 c
       rw [hc] at this
       exact this (by norm_num))

/- ## 4. A fresh crossing beyond the literature box (`S ≈ 1.006 · 10¹⁸`, roots up to `1001970`) -/

/-- The eight-cube square found by `witness_fixed_sum.py --crossings 100000` (transposed so that `w` is the
smallest root of the crossing), with its non-cube corner value. -/
theorem fresh_eight_cube :
    let C : ℕ := 1005895039320007264
    let S : ℕ := 1005941276928879264
    C + 24273 ^ 3 + 31727 ^ 3 = S ∧ 16904 ^ 3 + 1001970 ^ 3 + 24550 ^ 3 = S ∧
      34596 ^ 3 + 17463 ^ 3 + 1001961 ^ 3 = S ∧ C + 16904 ^ 3 + 34596 ^ 3 = S ∧
      24273 ^ 3 + 1001970 ^ 3 + 17463 ^ 3 = S ∧ 31727 ^ 3 + 24550 ^ 3 + 1001961 ^ 3 = S ∧
      10 ^ 18 ≤ S ∧ ([24273, 31727, 16904, 1001970, 24550, 34596, 17463, 1001961] : List ℕ).Nodup ∧
      ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, fun c hc => cube_mod_ne (p := 61) (r := 47) (by norm_num) (by decide) c ?_⟩
  rw [hc]

def L3 : List (ℕ × ℕ) := [(24273, 16904), (24550, 17463), (34596, 31727)]
def L4 : List (ℕ × ℕ) := [(31727, 16904), (34596, 24273), (1001970, 1001961)]
def cert3 : List (ℕ × ℕ) := [(1, 1776784), (19, 407612), (151, 144517), (373, 91811), (1201, 50668), (2869, 31727), (7087, 17463), (7369, 16904)]
def cert4 : List (ℕ × ℕ) := [(1, 3005896), (3, 1735453), (7, 1136118), (9, 1001961), (21, 655929), (27, 578471), (31, 539859), (37, 494147), (61, 384835), (63, 378675), (79, 338150), (81, 333947), (93, 311650), (111, 285251), (183, 222110), (189, 218552), (217, 203945), (237, 195135), (243, 192706), (259, 186647), (279, 179818), (333, 164555), (427, 145251), (549, 128013), (553, 127547), (567, 125952), (651, 117484), (711, 112374), (729, 110964), (777, 107447), (837, 103480), (961, 96483), (999, 94602), (1147, 88180), (1281, 83343), (1647, 73242), (1659, 72968), (1701, 72030), (1891, 68176), (1953, 67039), (2133, 64015), (2257, 62139), (2331, 61089), (2449, 59512), (2511, 58726), (2883, 54534), (2923, 54130), (2997, 53402), (3441, 49512), (3843, 46554), (4819, 40868), (4941, 40268), (4977, 40095), (5103, 39501), (5673, 37038), (5859, 36304), (6399, 34331), (6727, 33234), (6771, 33091), (6993, 32392), (7347, 31330), (7533, 30798), (8029, 29451), (8649, 27900), (8769, 27615), (8991, 27098), (10323, 24273), (11529, 22031), (13237, 19226), (14457, 17420), (14823, 16904), (14931, 16753), (15799, 15575), (17019, 14001), (17143, 13846), (17577, 13309), (19197, 11376), (20181, 10251), (20313, 10102), (20461, 9936), (20979, 9360), (22041, 8200), (22599, 7601), (24087, 6033), (25947, 4118), (26307, 3751), (26973, 3077), (29791, 248)]

theorem check3 : checkDiff (24273 ^ 3 - 16904 ^ 3) 21157 cert3 L3 = true := by decide +kernel
theorem check4 : checkDiff (31727 ^ 3 - 16904 ^ 3) 30039 cert4 L4 = true := by decide +kernel

/-- **No square has the crossing `24273³ + 31727³ = 16904³ + 34596³` at a cell**, in any size: its only
non-degenerate integral completion is `fresh_eight_cube`, whose corner is not a cube. -/
theorem no_square_16904 (c f g h k : ℕ) : ¬ IsCubeSquare c 24273 31727 16904 f g 34596 h k := by
  intro hs
  obtain ⟨hg3, hf3, hc3⟩ := square_relations hs (by norm_num) (by norm_num)
  have hpos := hs.2.1
  have hh : 0 < h := hpos h (by simp)
  have hk : 0 < k := hpos k (by simp)
  have hgh : h < g := by
    by_contra hcon
    have : g ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hg3
    omega
  have hfk : k < f := by
    by_contra hcon
    have : f ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hf3
    omega
  have m1 := diff_mem (by norm_num) check3 hh hgh hg3
  have m2 := diff_mem (by norm_num) check4 hk hfk hf3
  have hnd := hs.1
  simp only [L3, L4, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact absurd (List.Nodup.of_cons hnd) (by decide)
    | (have hc : c ^ 3 = 1005895039320007264 := by norm_num at hc3; omega
       exact cube_mod_ne (p := 61) (r := 47) (by norm_num) (by decide) c (by rw [hc]))

/- ## 5. Placements: the symmetries fixing the corner, and the bridge from the official statement -/

/-- Swapping columns 2 and 3. -/
theorem isCubeSquare_swap_cols {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k) :
    IsCubeSquare c v u w g f z k h := by
  unfold IsCubeSquare at hs ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, forall_eq_or_imp, forall_eq] at hs ⊢
  casesm* _ ∧ _
  constructorm* _ ∧ _
  all_goals first | assumption | exact Ne.symm (by assumption) | linarith

/-- Swapping rows 2 and 3. -/
theorem isCubeSquare_swap_rows {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k) :
    IsCubeSquare c u v z h k w f g := by
  unfold IsCubeSquare at hs ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, forall_eq_or_imp, forall_eq] at hs ⊢
  casesm* _ ∧ _
  constructorm* _ ∧ _
  all_goals first | assumption | exact Ne.symm (by assumption) | linarith

/-- Transposing: the row pair and the column pair of the corner change roles. -/
theorem isCubeSquare_transpose {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k) :
    IsCubeSquare c w z u f h v g k := by
  unfold IsCubeSquare at hs ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, forall_eq_or_imp, forall_eq] at hs ⊢
  casesm* _ ∧ _
  constructorm* _ ∧ _
  all_goals first | assumption | exact Ne.symm (by assumption) | linarith

theorem isCubeSquare_ne {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k) :
    u ≠ v ∧ w ≠ z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z := by
  have hd := hs.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  casesm* _ ∧ _
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

/-- **The recorded order.**  Every placement can be moved, by the symmetries fixing the corner, to the
order used by `witness_fixed_sum.py`: `u < v`, `w < z` and `u < w` (the row pair is the representation
with the smaller root).  The two pairs are kept, possibly with their roles exchanged. -/
theorem recorded_order {c u v w f g z h k : ℕ} (hs : IsCubeSquare c u v w f g z h k) :
    ∃ u' v' w' f' g' z' h' k', IsCubeSquare c u' v' w' f' g' z' h' k' ∧ u' < v' ∧ w' < z' ∧ u' < w' ∧
      ((({u', v'} : Finset ℕ) = {u, v} ∧ ({w', z'} : Finset ℕ) = {w, z}) ∨
        (({u', v'} : Finset ℕ) = {w, z} ∧ ({w', z'} : Finset ℕ) = {u, v})) := by
  obtain ⟨huv, hwz, huw, huz, hvw, hvz⟩ := isCubeSquare_ne hs
  obtain ⟨a, b, f1, g1, h1, k1, hs1, hab, hset1⟩ : ∃ a b f1 g1 h1 k1,
      IsCubeSquare c a b w f1 g1 z h1 k1 ∧ a < b ∧ ({a, b} : Finset ℕ) = {u, v} := by
    rcases lt_or_gt_of_ne huv with hl | hl
    · exact ⟨u, v, f, g, h, k, hs, hl, rfl⟩
    · exact ⟨v, u, g, f, k, h, isCubeSquare_swap_cols hs, hl, Finset.pair_comm _ _⟩
  obtain ⟨x, y, f2, g2, h2, k2, hs2, hxy, hset2⟩ : ∃ x y f2 g2 h2 k2,
      IsCubeSquare c a b x f2 g2 y h2 k2 ∧ x < y ∧ ({x, y} : Finset ℕ) = {w, z} := by
    rcases lt_or_gt_of_ne hwz with hl | hl
    · exact ⟨w, z, f1, g1, h1, k1, hs1, hl, rfl⟩
    · exact ⟨z, w, h1, k1, f1, g1, isCubeSquare_swap_rows hs1, hl, Finset.pair_comm _ _⟩
  have hax : a ≠ x := (isCubeSquare_ne hs2).2.2.1
  rcases lt_or_gt_of_ne hax with hl | hl
  · exact ⟨a, b, x, f2, g2, y, h2, k2, hs2, hab, hxy, hl, Or.inl ⟨hset1, hset2⟩⟩
  · exact ⟨x, y, a, f2, h2, b, g2, k2, isCubeSquare_transpose hs2, hxy, hab, hl, Or.inr ⟨hset2, hset1⟩⟩

/-- The other two indices of `Fin 3`, in increasing order. -/
def o1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

def o2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

theorem positions_nodup (i j : Fin 3) :
    ([(i, j), (i, o1 j), (i, o2 j), (o1 i, j), (o1 i, o1 j), (o1 i, o2 j), (o2 i, j), (o2 i, o1 j),
      (o2 i, o2 j)] : List (Fin 3 × Fin 3)).Nodup := by
  revert i j
  decide

/-- **From the official statement to a placement at every cell.**  If `m` is a square as in
`MagicSquares.exists_semi_magic_square_cubes`, its roots `r` give, for every cell `(i, j)`, an
`IsCubeSquare` with that cell as the corner, its row partners as the row pair and its column partners
as the column pair. -/
theorem official_cells {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ∃ r : Fin 3 → Fin 3 → ℕ, (∀ i j, m i j = r i j ^ 3) ∧ ∀ i j : Fin 3,
      IsCubeSquare (r i j) (r i (o1 j)) (r i (o2 j)) (r (o1 i) j) (r (o1 i) (o1 j)) (r (o1 i) (o2 j))
        (r (o2 i) j) (r (o2 i) (o1 j)) (r (o2 i) (o2 j)) := by
  choose r hpos hr using hcube
  refine ⟨r, hr, ?_⟩
  have hfinj : Function.Injective (fun p : Fin 3 × Fin 3 => r p.1 p.2) := by
    intro p q hpq
    have hm : m p.1 p.2 = m q.1 q.2 := by rw [hr, hr]; exact congrArg (· ^ 3) hpq
    obtain ⟨h1, h2⟩ := hinj hm
    exact Prod.ext h1 h2
  have hR : ∀ i j, r i j ^ 3 + r i (o1 j) ^ 3 + r i (o2 j) ^ 3 = t := by
    intro i j
    have h0 := hrow i
    simp only [Fin.sum_univ_three, hr] at h0
    fin_cases j <;> simp [o1, o2] <;> omega
  have hC : ∀ i j, r i j ^ 3 + r (o1 i) j ^ 3 + r (o2 i) j ^ 3 = t := by
    intro i j
    have h0 := hcol j
    simp only [Fin.sum_univ_three, hr] at h0
    fin_cases i <;> simp [o1, o2] <;> omega
  intro i j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (positions_nodup i j).map hfinj
  · simp only [List.forall_mem_cons]
    exact ⟨hpos _ _, hpos _ _, hpos _ _, hpos _ _, hpos _ _, hpos _ _, hpos _ _, hpos _ _, hpos _ _,
      fun _ hx => absurd hx List.not_mem_nil⟩
  · have := hR (o1 i) j; have := hR i j; omega
  · have := hR (o2 i) j; have := hR i j; omega
  · have := hC i j; have := hR i j; omega
  · have := hC i (o1 j); have := hR i j; omega
  · have := hC i (o2 j); have := hR i j; omega

/-- **The search's recorded order covers every official square.**  For every cell of an official square,
some placement in the recorded order (`u < v`, `w < z`, `u < w`) has that cell as its corner and the cell's
row partners and column partners as its two pairs. -/
theorem official_recorded {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ∃ r : Fin 3 → Fin 3 → ℕ, (∀ i j, m i j = r i j ^ 3) ∧ ∀ i j : Fin 3,
      ∃ u v w f g z h k, IsCubeSquare (r i j) u v w f g z h k ∧ u < v ∧ w < z ∧ u < w ∧
        ((({u, v} : Finset ℕ) = {r i (o1 j), r i (o2 j)} ∧
            ({w, z} : Finset ℕ) = {r (o1 i) j, r (o2 i) j}) ∨
          (({u, v} : Finset ℕ) = {r (o1 i) j, r (o2 i) j} ∧
            ({w, z} : Finset ℕ) = {r i (o1 j), r i (o2 j)})) := by
  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol
  exact ⟨r, hr, fun i j => recorded_order (hcells i j)⟩

/-- The statement itself: an official square has, at its cell `(0, 0)`, a crossing in recorded order. -/
theorem official_to_recorded (hex : type_of% @MagicSquares.exists_semi_magic_square_cubes) :
    ∃ c u v w f g z h k : ℕ, IsCubeSquare c u v w f g z h k ∧ u < v ∧ w < z ∧ u < w := by
  obtain ⟨m, t, hinj, hcube, hrow, hcol⟩ := hex
  obtain ⟨r, -, hcells⟩ := official_recorded hinj hcube hrow hcol
  obtain ⟨u, v, w, f, g, z, h, k, hs, h1, h2, h3, -⟩ := hcells 0 0
  exact ⟨r 0 0, u, v, w, f, g, z, h, k, hs, h1, h2, h3⟩

theorem pair_cases {a b x y : ℕ} (h : ({a, b} : Finset ℕ) = {x, y}) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a ∈ ({x, y} : Finset ℕ) := h ▸ by simp
  have hb : b ∈ ({x, y} : Finset ℕ) := h ▸ by simp
  have hx : x ∈ ({a, b} : Finset ℕ) := h.symm ▸ by simp
  have hy : y ∈ ({a, b} : Finset ℕ) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx hy
  omega

/-- Any placement whose pairs are `{p, q}` and `{s, t}` (either role, either order) gives the placement
`IsCubeSquare c p q s _ _ t _ _`. -/
theorem to_placement {c u v w f g z h k p q s t : ℕ} (hs : IsCubeSquare c u v w f g z h k)
    (hpair : (({u, v} : Finset ℕ) = {p, q} ∧ ({w, z} : Finset ℕ) = {s, t}) ∨
      (({u, v} : Finset ℕ) = {s, t} ∧ ({w, z} : Finset ℕ) = {p, q})) :
    ∃ f' g' h' k', IsCubeSquare c p q s f' g' t h' k' := by
  have step : ∀ {u v w f g z h k : ℕ}, IsCubeSquare c u v w f g z h k →
      ({u, v} : Finset ℕ) = {p, q} → ({w, z} : Finset ℕ) = {s, t} →
      ∃ f' g' h' k', IsCubeSquare c p q s f' g' t h' k' := by
    intro u v w f g z h k hs h1 h2
    rcases pair_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pair_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f, g, h, k, hs⟩
    · exact ⟨h, k, f, g, isCubeSquare_swap_rows hs⟩
    · exact ⟨g, f, k, h, isCubeSquare_swap_cols hs⟩
    · exact ⟨k, h, g, f, isCubeSquare_swap_rows (isCubeSquare_swap_cols hs)⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact step hs h1 h2
  · exact step (isCubeSquare_transpose hs) h2 h1

/-- **No official square has the crossing `333³ + 555³ = 74³ + 592³` at any cell**, in any role or order. -/
theorem official_no_74_592 {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ¬ ∃ (r : Fin 3 → Fin 3 → ℕ) (i j : Fin 3), (∀ a b, m a b = r a b ^ 3) ∧
      ((({r i (o1 j), r i (o2 j)} : Finset ℕ) = {333, 555} ∧ ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {74, 592}) ∨
        (({r i (o1 j), r i (o2 j)} : Finset ℕ) = {74, 592} ∧ ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {333, 555})) := by
  rintro ⟨r', i, j, hr', hpair⟩
  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol
  have hrr : r = r' := by
    funext a b
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) ((hr a b).symm.trans (hr' a b))
  subst hrr
  obtain ⟨f', g', h', k', hs⟩ := to_placement (hcells i j) hpair
  exact no_square_74_592 _ _ _ _ _ hs

/-- **No official square has the crossing `24273³ + 31727³ = 16904³ + 34596³` at any cell.** -/
theorem official_no_16904 {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ¬ ∃ (r : Fin 3 → Fin 3 → ℕ) (i j : Fin 3), (∀ a b, m a b = r a b ^ 3) ∧
      ((({r i (o1 j), r i (o2 j)} : Finset ℕ) = {24273, 31727} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {16904, 34596}) ∨
        (({r i (o1 j), r i (o2 j)} : Finset ℕ) = {16904, 34596} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {24273, 31727})) := by
  rintro ⟨r', i, j, hr', hpair⟩
  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol
  have hrr : r = r' := by
    funext a b
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) ((hr a b).symm.trans (hr' a b))
  subst hrr
  obtain ⟨f', g', h', k', hs⟩ := to_placement (hcells i j) hpair
  exact no_square_16904 _ _ _ _ _ hs

/- ## 6. A certified counterexample to conjecture C2 -/

/-- Corner of the eight-cube square `[[C, 512, 34336], [12720, 33783, 5328], [33744, 13024, 5111]]`. -/
def c2Corner : ℕ := 284626012455

theorem c2_square :
    let S : ℕ := 40765561555239
    c2Corner + 512 ^ 3 + 34336 ^ 3 = S ∧ 12720 ^ 3 + 33783 ^ 3 + 5328 ^ 3 = S ∧
      33744 ^ 3 + 13024 ^ 3 + 5111 ^ 3 = S ∧ c2Corner + 12720 ^ 3 + 33744 ^ 3 = S ∧
      512 ^ 3 + 33783 ^ 3 + 13024 ^ 3 = S ∧ 34336 ^ 3 + 5328 ^ 3 + 5111 ^ 3 = S ∧
      ([512, 34336, 12720, 33783, 5328, 33744, 13024, 5111] : List ℕ).Nodup := by
  refine ⟨by norm_num [c2Corner], by norm_num, by norm_num, by norm_num [c2Corner], by norm_num, by norm_num,
    by decide⟩

/-- **Conjecture C2 fails**: the corner is a cube residue modulo every prime below 139 (in particular
modulo every prime `p ≡ 1 (mod 3)` below 100), and 139 is the first prime where it is not. -/
theorem c2_residues :
    (∀ p < 139, Nat.Prime p → ∃ x < p, x ^ 3 % p = c2Corner % p) ∧ Nat.Prime 139 ∧
      ∀ x < 139, x ^ 3 % 139 ≠ c2Corner % 139 := by
  refine ⟨by decide +kernel, by norm_num, by decide +kernel⟩

theorem c2_not_cube (c : ℕ) : c ^ 3 ≠ c2Corner := by
  intro hc
  exact cube_mod_ne (p := 139) (r := c2Corner % 139) (by norm_num) c2_residues.2.2 c (by rw [hc])

/- ## 7. Round 12: the five new eight-cube squares, and a crossing beyond the census box -/

/-- New primitive eight-cube square 1 of round 12 (`witness_fixed_sum.fresh2.jsonl`, `λ = 790`, `T = 906001336828224`): equal line sums, eight distinct positive roots, and a corner that is not a cube (`133707803870846206728 ≡ 50 (mod 67)`). -/
theorem round12_example_1 :
    let C : ℕ := 133707803870846206728
    let S : ℕ := 136119849645300158728
    C + 74655 ^ 3 + 1341025 ^ 3 = S ∧ 420280 ^ 3 + 5143137 ^ 3 + 43575 ^ 3 = S ∧ 1327200 ^ 3 + 419650 ^ 3 + 5113512 ^ 3 = S ∧
      C + 420280 ^ 3 + 1327200 ^ 3 = S ∧ 74655 ^ 3 + 5143137 ^ 3 + 419650 ^ 3 = S ∧ 1341025 ^ 3 + 43575 ^ 3 + 5113512 ^ 3 = S ∧
      ([74655, 1341025, 420280, 5143137, 43575, 1327200, 419650, 5113512] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun c hc => cube_mod_ne (p := 67) (r := 50) (by norm_num) (by decide) c ?_⟩
  rw [hc]

/-- New primitive eight-cube square 2 of round 12 (`witness_fixed_sum.fresh2.jsonl`, `λ = 483`, `T = 746637672248000`): equal line sums, eight distinct positive roots, and a corner that is not a cube (`3309799704739816645657 ≡ 5 (mod 73)`). -/
theorem round12_example_2 :
    let C : ℕ := 3309799704739816645657
    let S : ℕ := 3348092867193104653657
    C + 497007 ^ 3 + 3366993 ^ 3 = S ∧ 1987860 ^ 3 + 14937993 ^ 3 + 1905580 ^ 3 = S ∧ 3122280 ^ 3 + 2446993 ^ 3 + 14892570 ^ 3 = S ∧
      C + 1987860 ^ 3 + 3122280 ^ 3 = S ∧ 497007 ^ 3 + 14937993 ^ 3 + 2446993 ^ 3 = S ∧ 3366993 ^ 3 + 1905580 ^ 3 + 14892570 ^ 3 = S ∧
      ([497007, 3366993, 1987860, 14937993, 1905580, 3122280, 2446993, 14892570] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun c hc => cube_mod_ne (p := 73) (r := 5) (by norm_num) (by decide) c ?_⟩
  rw [hc]

/-- New primitive eight-cube square 3 of round 12 (`witness_fixed_sum.fresh2.jsonl`, `λ = 483`, `T = 746637672248000`): equal line sums, eight distinct positive roots, and a corner that is not a cube (`18345756048306278054429 ≡ 13 (mod 31)`). -/
theorem round12_example_3 :
    let C : ℕ := 18345756048306278054429
    let S : ℕ := 102475833958180031630429
    C + 6461091 ^ 3 + 43770909 ^ 3 = S ∧ 25842180 ^ 3 + 41215909 ^ 3 + 24772540 ^ 3 = S ∧ 40589640 ^ 3 + 31810909 ^ 3 + 15056230 ^ 3 = S ∧
      C + 25842180 ^ 3 + 40589640 ^ 3 = S ∧ 6461091 ^ 3 + 41215909 ^ 3 + 31810909 ^ 3 = S ∧ 43770909 ^ 3 + 24772540 ^ 3 + 15056230 ^ 3 = S ∧
      ([6461091, 43770909, 25842180, 41215909, 24772540, 40589640, 31810909, 15056230] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun c hc => cube_mod_ne (p := 31) (r := 13) (by norm_num) (by decide) c ?_⟩
  rw [hc]

/-- New primitive eight-cube square 4 of round 12 (`witness_fixed_sum.fresh2.jsonl`, `λ = 999`, `T = 110491366648383`): equal line sums, eight distinct positive roots, and a corner that is not a cube (`25260941610993771253074743 ≡ 20 (mod 31)`). -/
theorem round12_example_4 :
    let C : ℕ := 25260941610993771253074743
    let S : ℕ := 25371101834905817682575360
    C + 9056601 ^ 3 + 47829456 ^ 3 = S ∧ 16735248 ^ 3 + 293823216 ^ 3 + 3550688 ^ 3 = S ∧ 47247705 ^ 3 + 15859367 ^ 3 + 293418288 ^ 3 = S ∧
      C + 16735248 ^ 3 + 47247705 ^ 3 = S ∧ 9056601 ^ 3 + 293823216 ^ 3 + 15859367 ^ 3 = S ∧ 47829456 ^ 3 + 3550688 ^ 3 + 293418288 ^ 3 = S ∧
      ([9056601, 47829456, 16735248, 293823216, 3550688, 47247705, 15859367, 293418288] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun c hc => cube_mod_ne (p := 31) (r := 20) (by norm_num) (by decide) c ?_⟩
  rw [hc]

/-- New primitive eight-cube square 5 of round 12 (`witness_fixed_sum.fresh2.jsonl`, `λ = 453`, `T = 655192456295104`): equal line sums, eight distinct positive roots, and a corner that is not a cube (`31195863101093464321561350784 ≡ 29 (mod 79)`). -/
theorem round12_example_5 :
    let C : ℕ := 31195863101093464321561350784
    let S : ℕ := 31195924007572574351045872192
    C + 10592348 ^ 3 + 39087256 ^ 3 = S ∧ 11077209 ^ 3 + 3147984580 ^ 3 + 14867367 ^ 3 = S ∧ 39049959 ^ 3 + 15120580 ^ 3 + 3147982617 ^ 3 = S ∧
      C + 11077209 ^ 3 + 39049959 ^ 3 = S ∧ 10592348 ^ 3 + 3147984580 ^ 3 + 15120580 ^ 3 = S ∧ 39087256 ^ 3 + 14867367 ^ 3 + 3147982617 ^ 3 = S ∧
      ([10592348, 39087256, 11077209, 3147984580, 14867367, 39049959, 15120580, 3147982617] : List ℕ).Nodup ∧ ∀ c : ℕ, c ^ 3 ≠ C := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    fun c hc => cube_mod_ne (p := 79) (r := 29) (by norm_num) (by decide) c ?_⟩
  rw [hc]

def L5 : List (ℕ × ℕ) := [(70238, 2233), (100079, 86884)]
def L6 : List (ℕ × ℕ) := [(86884, 2233), (100079, 70238)]
def cert5 : List (ℕ × ℕ) := [(1, 10747082), (5, 4806239), (7, 4062012), (13, 2980698), (29, 1995668), (35, 1816571), (49, 1535273), (65, 1332979), (67, 1312931), (91, 1126554), (145, 892424), (203, 754195), (245, 686483), (335, 587008), (343, 580116), (377, 553314), (455, 503603), (469, 496019), (637, 425496), (841, 370168), (871, 363715), (1015, 336824), (1421, 284386), (1715, 258654), (1885, 246590), (1943, 242839), (2345, 220758), (2639, 207883), (3185, 188835), (3283, 185922), (4205, 163625), (4355, 160670), (4459, 158708), (5887, 137115), (6097, 134576), (7105, 123930), (9511, 105409), (9715, 104142), (9947, 102744), (10933, 97267), (13195, 86884), (13601, 85267), (16415, 75540), (18473, 69655), (22295, 60540), (22981, 59091), (24389, 56261), (25259, 54597), (29435, 47344), (30485, 45677), (41209, 30982), (42679, 29202), (47555, 23554), (49735, 21134), (54665, 15839), (56347, 14078), (66577, 3663), (68005, 2233)]
def cert6 : List (ℕ × ℕ) := [(1, 14785818), (3, 8536595), (7, 5588510), (9, 4928601), (21, 3226519), (29, 2745643), (49, 2112235), (63, 1862806), (87, 1585162), (139, 1254047), (147, 1219440), (203, 1037659), (261, 915088), (343, 798187), (417, 723856), (441, 703866), (609, 598847), (841, 509435), (973, 473525), (1029, 460418), (1251, 417413), (1279, 412798), (1421, 391526), (1827, 345006), (2401, 300550), (2523, 293103), (2919, 272209), (3087, 264574), (3837, 236777), (4031, 230865), (4263, 224323), (5887, 189756), (6811, 175743), (7203, 170602), (7569, 166153), (8757, 153605), (8953, 151766), (9947, 143250), (11511, 132017), (12093, 128363), (12789, 124298), (16807, 105544), (17661, 102312), (20433, 93052), (21609, 89585), (24389, 82221), (26859, 76456), (28217, 73535), (29841, 70238), (36279, 58778), (37091, 57477), (41209, 51254), (47677, 42464), (50421, 39008), (52983, 35896), (61299, 26388), (62671, 24887), (69629, 17490), (73167, 13833), (80577, 6317), (84651, 2233)]

theorem check5 : checkDiff (70238 ^ 3 - 2233 ^ 3) 70237 cert5 L5 = true := by decide +kernel
theorem check6 : checkDiff (86884 ^ 3 - 2233 ^ 3) 86883 cert6 L6 = true := by decide +kernel

/-- **No square has the crossing `70238³ + 86884³ = 2233³ + 100079³` at a cell** (all sizes).  This is a round-12
crossing beyond the census box (largest root 100079 > 100000).  Both differences have only their two trivial
representations, so all four integral completions repeat a cell. -/
theorem no_square_2233 (c f g h k : ℕ) : ¬ IsCubeSquare c 70238 86884 2233 f g 100079 h k := by
  intro hs
  obtain ⟨hg3, hf3, -⟩ := square_relations hs (by norm_num) (by norm_num)
  have hpos := hs.2.1
  have hh : 0 < h := hpos h (by simp)
  have hk : 0 < k := hpos k (by simp)
  have hgh : h < g := by
    by_contra hcon
    have : g ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hg3
    omega
  have hfk : k < f := by
    by_contra hcon
    have : f ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at hf3
    omega
  have m1 := diff_mem (by norm_num) check5 hh hgh hg3
  have m2 := diff_mem (by norm_num) check6 hk hfk hf3
  have hnd := hs.1
  simp only [L5, L6, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m1 m2
  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact absurd (List.Nodup.of_cons hnd) (by decide)

/-- **No official square has the crossing `70238³ + 86884³ = 2233³ + 100079³` at any cell.** -/
theorem official_no_2233 {m : Fin 3 → Fin 3 → ℕ} {t : ℕ} (hinj : m.Injective2)
    (hcube : ∀ i j, ∃ n : ℕ, 0 < n ∧ m i j = n ^ 3) (hrow : ∀ i, ∑ j, m i j = t)
    (hcol : ∀ j, ∑ i, m i j = t) :
    ¬ ∃ (r : Fin 3 → Fin 3 → ℕ) (i j : Fin 3), (∀ a b, m a b = r a b ^ 3) ∧
      ((({r i (o1 j), r i (o2 j)} : Finset ℕ) = {70238, 86884} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {2233, 100079}) ∨
        (({r i (o1 j), r i (o2 j)} : Finset ℕ) = {2233, 100079} ∧
          ({r (o1 i) j, r (o2 i) j} : Finset ℕ) = {70238, 86884})) := by
  rintro ⟨r', i, j, hr', hpair⟩
  obtain ⟨r, hr, hcells⟩ := official_cells hinj hcube hrow hcol
  have hrr : r = r' := by
    funext a b
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) ((hr a b).symm.trans (hr' a b))
  subst hrr
  obtain ⟨f', g', h', k', hs⟩ := to_placement (hcells i j) hpair
  exact no_square_2233 _ _ _ _ _ hs

end OMA.WitnessFixedSum

#print axioms OMA.WitnessFixedSum.square_iff
#print axioms OMA.WitnessFixedSum.diff_cube_divisor
#print axioms OMA.WitnessFixedSum.diff_mem
#print axioms OMA.WitnessFixedSum.diff_mem'
#print axioms OMA.WitnessFixedSum.check1
#print axioms OMA.WitnessFixedSum.check2
#print axioms OMA.WitnessFixedSum.no_square_74_592
#print axioms OMA.WitnessFixedSum.fresh_eight_cube
#print axioms OMA.WitnessFixedSum.check3
#print axioms OMA.WitnessFixedSum.check4
#print axioms OMA.WitnessFixedSum.no_square_16904
#print axioms OMA.WitnessFixedSum.isCubeSquare_swap_cols
#print axioms OMA.WitnessFixedSum.isCubeSquare_swap_rows
#print axioms OMA.WitnessFixedSum.isCubeSquare_transpose
#print axioms OMA.WitnessFixedSum.recorded_order
#print axioms OMA.WitnessFixedSum.official_cells
#print axioms OMA.WitnessFixedSum.official_recorded
#print axioms OMA.WitnessFixedSum.official_to_recorded
#print axioms OMA.WitnessFixedSum.to_placement
#print axioms OMA.WitnessFixedSum.official_no_74_592
#print axioms OMA.WitnessFixedSum.official_no_16904
#print axioms OMA.WitnessFixedSum.c2_square
#print axioms OMA.WitnessFixedSum.c2_residues
#print axioms OMA.WitnessFixedSum.c2_not_cube
#print axioms OMA.WitnessFixedSum.round12_example_1
#print axioms OMA.WitnessFixedSum.round12_example_2
#print axioms OMA.WitnessFixedSum.round12_example_3
#print axioms OMA.WitnessFixedSum.round12_example_4
#print axioms OMA.WitnessFixedSum.round12_example_5
#print axioms OMA.WitnessFixedSum.check5
#print axioms OMA.WitnessFixedSum.check6
#print axioms OMA.WitnessFixedSum.no_square_2233
#print axioms OMA.WitnessFixedSum.official_no_2233
