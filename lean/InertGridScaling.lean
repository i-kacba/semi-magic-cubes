import InertGridParity
import PrimitiveRootGrid
import SparseGapCompletion

/-! Whole-grid descent from two perpendicular cube gaps at an inert prime. -/

namespace OMA.SemiMagicCubes.InertGridScaling

open ResearchClaims ThreeAdicTree InertGridParity

private theorem horizontal_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i q : Fin 3) :
    g i (indexPair q).2 ^ 3 - g i (indexPair q).1 ^ 3 = H g q := by
  change _ = g 0 _ ^ 3 - g 0 _ ^ 3
  linarith only [AxialSearch.rectangle hg i 0 (indexPair q).1 (indexPair q).2]

/-- One bounded horizontal gap gives two entire columns of divisible roots. -/
theorem scaled_gap_columns {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (k : ℕ)
    {h : ℤ} (bound : h ≤ (p : ℤ)^6) {g : Grid ℤ} (hg : SortedRootGrid g)
    (q : Fin 3) (gap : H g q = h * ((p : ℤ)^k)^3) (i : Fin 3) :
    (p : ℤ)^k ∣ g i (indexPair q).1 ∧ (p : ℤ)^k ∣ g i (indexPair q).2 := by
  obtain ⟨a,b,_,_,_,ha,hb⟩ := inert_scale_pair hp bound k (hg.2.1 i (indexPair q).1)
    (hg.2.2.1 i (pair_lt q)) ((horizontal_gap hg i q).trans gap)
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

/-- A column of multiples of a fixed integer forces every vertical cube difference
in every column to be divisible by its cube. -/
theorem column_cube_differences {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ} {c : Fin 3}
    (col : ∀ i, d ∣ g i c) (i t j : Fin 3) : d^3 ∣ g i j^3 - g t j^3 := by
  rw [show g i j^3 - g t j^3 = g i c^3 - g t c^3 by
    linarith only [AxialSearch.rectangle hg i t j c]]
  exact dvd_sub (pow_dvd_pow_of_dvd (col i) 3) (pow_dvd_pow_of_dvd (col t) 3)

/-- Divisibility of the roots in one full row and one full column propagates
through all nine cells. -/
theorem row_column_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ} {r c : Fin 3}
    (row : ∀ j, d ∣ g r j) (col : ∀ i, d ∣ g i c) (i j : Fin 3) : d ∣ g i j := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp
  have add := dvd_add (column_cube_differences hg col i r j) (pow_dvd_pow_of_dvd (row j) 3)
  simpa only [sub_add_cancel] using add

/-- The two indexed axial gaps have their specified values in this grid. -/
def HasGaps (g : Grid ℤ) (r q : Fin 3) (h v : ℤ) : Prop :=
  H g q = h ∧ V g r = v

theorem perpendicular_dvd {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (k : ℕ)
    {h v : ℤ} (hb : h ≤ (p : ℤ)^6) (vb : v ≤ (p : ℤ)^6)
    {g : Grid ℤ} (hg : SortedRootGrid g) {r q : Fin 3}
    (gaps : HasGaps g r q (h * ((p : ℤ)^k)^3) (v * ((p : ℤ)^k)^3)) (i j : Fin 3) :
    (p : ℤ)^k ∣ g i j :=
  row_column_dvd hg
    (fun l => (scaled_gap_columns hp k vb (AxialSearch.transpose_grid hg) r gaps.2 l).1)
    (fun t => (scaled_gap_columns hp k hb hg q gaps.1 t).1) i j

#print axioms scaled_gap_columns
#print axioms column_cube_differences
#print axioms row_column_dvd
#print axioms perpendicular_dvd

/-- Scaling the roots by a nonzero integer multiplies both cube gaps by its cube. -/
theorem scale_gaps_iff {d : ℤ} (hd : d ≠ 0) (u : Grid ℤ) (r q : Fin 3) (h v : ℤ) :
    HasGaps (fun i j => d * u i j) r q (h * d^3) (v * d^3) ↔ HasGaps u r q h v := by
  simp [HasGaps, H, V, SixGaps.gap, SixGaps.transpose, mul_pow, ← mul_sub,
    mul_comm h (d^3), mul_comm v (d^3), hd]

/-- Every realizing grid descends to a unique integer grid with the original
gaps at the same row and column pairs. -/
theorem grid_descent {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2) (k : ℕ)
    {h v : ℤ} (hb : h ≤ (p : ℤ)^6) (vb : v ≤ (p : ℤ)^6)
    {g : Grid ℤ} (hg : SortedRootGrid g) {r q : Fin 3}
    (gaps : HasGaps g r q (h * ((p : ℤ)^k)^3) (v * ((p : ℤ)^k)^3)) :
    ∃! u : Grid ℤ, SortedRootGrid u ∧ HasGaps u r q h v ∧
      g = fun i j => (p : ℤ)^k * u i j := by
  let d := (p : ℤ)^k
  have hd : 0 < d := pow_pos (by exact_mod_cast prime.out.pos) k
  let u : Grid ℤ := fun i j => g i j / d
  have divs := perpendicular_dvd hp k hb vb hg gaps
  have hu : SortedRootGrid u := PrimitiveRoots.divide_grid hg hd divs
  have eq : g = fun i j => d * u i j := by
    funext i j
    exact (Int.mul_ediv_cancel' (divs i j)).symm
  have ugaps : HasGaps u r q h v := (scale_gaps_iff hd.ne' u r q h v).mp (eq ▸ gaps)
  refine ⟨u, ⟨hu, ugaps, eq⟩, ?_⟩
  intro z hz
  funext i j
  apply mul_left_cancel₀ hd.ne'
  exact (congrFun (congrFun hz.2.2 i) j).symm.trans (congrFun (congrFun eq i) j)

theorem simultaneous_gaps_iff {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    (k : ℕ) (r q : Fin 3) {h v : ℤ} (hb : h ≤ (p : ℤ)^6) (vb : v ≤ (p : ℤ)^6) :
    (∃ g : Grid ℤ, SortedRootGrid g ∧ HasGaps g r q (h * ((p : ℤ)^k)^3) (v * ((p : ℤ)^k)^3)) ↔
      ∃ u : Grid ℤ, SortedRootGrid u ∧ HasGaps u r q h v := by
  constructor
  · rintro ⟨g, hg, gaps⟩
    obtain ⟨u, ⟨hu, uv, _⟩, _⟩ := grid_descent hp k hb vb hg gaps
    exact ⟨u, hu, uv⟩
  · rintro ⟨u, hu, uv⟩
    have hd : 0 < (p : ℤ)^k := pow_pos (by exact_mod_cast prime.out.pos) k
    exact ⟨_, (PrimitiveRoots.sorted_scale_iff hd).mpr hu, (scale_gaps_iff hd.ne' u r q h v).mpr uv⟩

/-- A primitive grid excludes two such perpendicular gaps even when their
positive exponents are different. -/
theorem primitive_perpendicular_exclusion {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {h v : ℤ} (hb : h ≤ (p : ℤ)^6) (vb : v ≤ (p : ℤ)^6)
    {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (r q : Fin 3) :
    ¬ HasGaps g r q (h * ((p : ℤ)^k)^3) (v * ((p : ℤ)^l)^3) := by
  intro gaps
  apply prim p prime.out
  apply row_column_dvd hg
  · exact fun j => (dvd_pow_self (p : ℤ) hl.ne').trans
      (scaled_gap_columns hp l vb (AxialSearch.transpose_grid hg) r gaps.2 j).1
  · exact fun i => (dvd_pow_self (p : ℤ) hk.ne').trans (scaled_gap_columns hp k hb hg q gaps.1 i).1

#print axioms scale_gaps_iff
#print axioms grid_descent
#print axioms simultaneous_gaps_iff
#print axioms primitive_perpendicular_exclusion

/-- If one column consists of multiples of an integer, a single nonmultiple
forces its entire column to consist of nonmultiples. -/
theorem unit_column {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    (someUnit : ¬ ∀ i j, (p : ℤ) ∣ g i j) {c : Fin 3} (col : ∀ i, (p : ℤ) ∣ g i c) :
    ∃ b, ∀ i, ¬ (p : ℤ) ∣ g i b := by
  push Not at someUnit
  obtain ⟨a, b, unit⟩ := someUnit
  refine ⟨b, fun i div => unit ?_⟩
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp
  simpa only [sub_add_cancel] using
    dvd_add (column_cube_differences hg col a i b) (pow_dvd_pow_of_dvd div 3)

/-- With one small scaled horizontal gap, precisely the two selected columns
are divisible by the inert prime throughout the primitive grid. -/
theorem primitive_column_pattern {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    {k : ℕ} (hk : 0 < k) {h : ℤ} (hb : h ≤ (p : ℤ)^6) {g : Grid ℤ}
    (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (q : Fin 3)
    (gap : H g q = h * ((p : ℤ)^k)^3) (i j : Fin 3) :
    (p : ℤ) ∣ g i j ↔ j = (indexPair q).1 ∨ j = (indexPair q).2 := by
  have cols (a : Fin 3) := scaled_gap_columns hp k hb hg q gap a
  have factor := dvd_pow_self (p : ℤ) hk.ne'
  obtain ⟨b, unit⟩ := unit_column hg (prim p prime.out) (fun a => factor.trans (cols a).1)
  have b1 : b ≠ (indexPair q).1 := fun eq => unit i (eq ▸ factor.trans (cols i).1)
  have b2 : b ≠ (indexPair q).2 := fun eq => unit i (eq ▸ factor.trans (cols i).2)
  constructor
  · intro div
    have jb : j ≠ b := fun eq => unit i (eq ▸ div)
    have := pair_lt q
    omega
  · rintro (rfl | rfl)
    · exact factor.trans (cols i).1
    · exact factor.trans (cols i).2

/-- One small scaled horizontal gap and a single unit anywhere force every
perpendicular gap above the ninth power of the scaling factor. -/
theorem perpendicular_growth {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    {k : ℕ} (hk : 0 < k) {h : ℤ} (hb : h ≤ (p : ℤ)^6) {g : Grid ℤ}
    (hg : SortedRootGrid g) (someUnit : ¬ ∀ i j, (p : ℤ) ∣ g i j) (q : Fin 3)
    (gap : H g q = h * ((p : ℤ)^k)^3) (r : Fin 3) :
    (p : ℤ)^(9*k) < V g r := by
  have col (a : Fin 3) := (scaled_gap_columns hp k hb hg q gap a).1
  obtain ⟨b, unit⟩ := unit_column hg someUnit (fun a => (dvd_pow_self (p : ℤ) hk.ne').trans (col a))
  let x := g (indexPair r).1 b
  let y := g (indexPair r).2 b
  have hx : 0 < x := hg.2.1 _ _
  have hxy : x < y := hg.2.2.2.1 b (pair_lt r)
  have gapEq : y^3-x^3 = V g r := horizontal_gap (AxialSearch.transpose_grid hg) b r
  have nz : y^3-x^3 ≠ 0 := sub_ne_zero.mpr ((Odd.pow_lt_pow (by decide : Odd 3)).mpr hxy).ne'
  have cubeDiv : (p : ℤ)^(3*k) ∣ y^3-x^3 := by
    rw [Nat.mul_comm 3 k, pow_mul]
    exact column_cube_differences hg col (indexPair r).2 (indexPair r).1 b
  have eqVal := gap_edge_exact hp hxy (Or.inl (unit (indexPair r).1))
  have rootDiv : (p : ℤ)^(3*k) ∣ y-x := (padicValInt_dvd_iff (p := p) _ _).mpr
    (Or.inr (eqVal ▸ ((padicValInt_dvd_iff (p := p) _ _).mp cubeDiv).resolve_left nz))
  calc (p : ℤ)^(9*k) = ((p : ℤ)^(3*k))^3 := by rw [← pow_mul]; congr 1; omega
       _ ≤ (y-x)^3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr (Int.le_of_dvd (sub_pos.mpr hxy) rootDiv)
       _ < y^3-x^3 := by nlinarith only [mul_pos (mul_pos hx (hx.trans hxy)) (sub_pos.mpr hxy)]
       _ = V g r := gapEq

#print axioms unit_column
#print axioms primitive_column_pattern
#print axioms perpendicular_growth

/-- If the cofactor also fits below the fourth power of the scale, one
horizontal gap alone forces a common prime divisor of the entire root grid. -/
theorem single_gap_prime_dvd {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    {k : ℕ} (hk : 0 < k) {h : ℤ} (hb : h ≤ (p : ℤ)^6) (small : h ≤ (p : ℤ)^(4*k))
    {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3)
    (gap : H g q = h * ((p : ℤ)^k)^3) : ∀ i j, (p : ℤ) ∣ g i j := by
  by_contra someUnit
  have growth := perpendicular_growth hp hk hb hg someUnit q gap 0
  let i := (indexPair 0).2
  let c := (indexPair q).2
  let d := (p : ℤ)^k
  have hd : 0 < d := pow_pos (by exact_mod_cast prime.out.pos) k
  obtain ⟨a, b, ha, hab, diff, _, scaled⟩ := inert_scale_pair hp hb k (hg.2.1 i (indexPair q).1)
    (hg.2.2.1 i (pair_lt q)) ((horizontal_gap hg i q).trans gap)
  have top : g i c = d * b := scaled
  have square := AxialSearch.square_lt_cube_gap ha hab
  rw [diff] at square
  have small' : h ≤ (d^2)^2 := by
    dsimp [d]; rw [← pow_mul, ← pow_mul]
    simpa only [show k * (2 * 2) = 4 * k by omega] using small
  have blt : b < d^2 := by
    by_contra! lower
    exact (not_lt_of_ge (pow_le_pow_left₀ (sq_nonneg d) lower 2)) (square.trans_le small')
  have topLt : g i c < d^3 := by
    rw [top, pow_succ, mul_comm (d^2)]
    exact mul_lt_mul_of_pos_left blt hd
  have axis : g i c^3 - g (indexPair 0).1 c^3 = V g 0 :=
    horizontal_gap (AxialSearch.transpose_grid hg) c 0
  have zpos := pow_pos (hg.2.1 (indexPair 0).1 c) 3
  have upper : V g 0 < (d^3)^3 := by
    rw [← axis]
    exact (sub_lt_self _ zpos).trans ((Odd.pow_lt_pow (by decide : Odd 3)).mpr topLt)
  have scale : (d^3)^3 = (p : ℤ)^(9*k) := by
    dsimp [d]; rw [← pow_mul, ← pow_mul]; congr 1; omega
  rw [scale] at upper
  exact (lt_asymm growth) upper

private theorem horizontal_scale (d : ℤ) (u : Grid ℤ) (q : Fin 3) :
    H (fun i j => d * u i j) q = H u q * d^3 := by
  simp only [H, SixGaps.gap, SixGaps.transpose]
  ring

/-- A single indexed gap suffices for descent through every level above s
provided the cofactor fits both uniform bounds at the first step above s. -/
theorem single_gap_descent {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    (s k : ℕ) {h : ℤ} (hb : h ≤ (p : ℤ)^6) (small : h ≤ (p : ℤ)^(4*(s+1)))
    {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3)
    (gap : H g q = h * ((p : ℤ)^(s+k))^3) :
    ∃ u : Grid ℤ, SortedRootGrid u ∧ H u q = h * ((p : ℤ)^s)^3 ∧
      ∀ i j, g i j = (p : ℤ)^k * u i j := by
  have positive : 0 < (p : ℤ) := by exact_mod_cast prime.out.pos
  have one : 1 ≤ (p : ℤ) := by omega
  induction k generalizing g with
  | zero => exact ⟨g, hg, by simpa using gap, by simp⟩
  | succ k ih =>
    have enough : h ≤ (p : ℤ)^(4*(s+(k+1))) :=
      small.trans (pow_le_pow_right₀ one (by omega))
    have div := single_gap_prime_dvd hp (by omega : 0 < s+(k+1)) hb enough hg q gap
    let z : Grid ℤ := fun i j => g i j / (p : ℤ)
    have hz : SortedRootGrid z := PrimitiveRoots.divide_grid hg positive div
    have eq : g = fun i j => (p : ℤ) * z i j := by
      funext i j
      exact (Int.mul_ediv_cancel' (div i j)).symm
    have zgap : H z q = h * ((p : ℤ)^(s+k))^3 := by
      have e : H g q = (h * ((p : ℤ)^(s+k))^3) * (p : ℤ)^3 := by
        rw [gap, Nat.add_succ, pow_succ (p : ℤ) (s+k), mul_pow, mul_assoc]
      rw [eq, horizontal_scale] at e
      exact mul_right_cancel₀ (pow_ne_zero 3 positive.ne') e
    obtain ⟨u, hu, ugap, uz⟩ := ih hz zgap
    refine ⟨u, hu, ugap, fun i j => ?_⟩
    calc g i j = (p : ℤ) * z i j := congrFun (congrFun eq i) j
         _ = (p : ℤ)^(k+1) * u i j := by rw [uz, pow_succ]; ring

#print axioms single_gap_prime_dvd
#print axioms single_gap_descent

/-- Unrestricted realizability for one indexed gap stabilizes above level s. -/
theorem single_gap_iff {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    (s k : ℕ) {h : ℤ} (hb : h ≤ (p : ℤ)^6) (small : h ≤ (p : ℤ)^(4*(s+1))) (q : Fin 3) :
    (∃ g : Grid ℤ, SortedRootGrid g ∧ H g q = h * ((p : ℤ)^(s+k))^3) ↔
      ∃ u : Grid ℤ, SortedRootGrid u ∧ H u q = h * ((p : ℤ)^s)^3 := by
  constructor
  · rintro ⟨g, hg, gap⟩
    obtain ⟨u, hu, ugap, _⟩ := single_gap_descent hp s k hb small hg q gap
    exact ⟨u, hu, ugap⟩
  · rintro ⟨u, hu, ugap⟩
    have positive : 0 < (p : ℤ)^k := pow_pos (by exact_mod_cast prime.out.pos) k
    refine ⟨_, (PrimitiveRoots.sorted_scale_iff positive).mpr hu, ?_⟩
    rw [horizontal_scale, ugap, pow_add, mul_pow, mul_assoc]

/-- At a primitive grid, either orientation of a single bounded scaled gap
is impossible at level two and above, or already at level one for h ≤ p^4. -/
theorem primitive_single_gap_exclusion {p : ℕ} [prime : Fact p.Prime] (hp : p % 3 = 2)
    {k : ℕ} (hk : 0 < k) {h : ℤ} (hb : h ≤ (p : ℤ)^6) (level : 2 ≤ k ∨ h ≤ (p : ℤ)^4)
    {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) (q : Fin 3) :
    H g q ≠ h * ((p : ℤ)^k)^3 ∧ V g q ≠ h * ((p : ℤ)^k)^3 := by
  have one : (1 : ℤ) ≤ p := by exact_mod_cast prime.out.one_le
  have small : h ≤ (p : ℤ)^(4*k) := by
    rcases level with big | low
    · exact hb.trans (pow_le_pow_right₀ one (by omega))
    · exact low.trans (pow_le_pow_right₀ one (by omega))
  constructor
  · exact fun gap => prim p prime.out (single_gap_prime_dvd hp hk hb small hg q gap)
  · intro gap
    have div := single_gap_prime_dvd hp hk hb small (AxialSearch.transpose_grid hg) q gap
    exact prim p prime.out (fun i j => div j i)

#print axioms single_gap_iff
#print axioms primitive_single_gap_exclusion

/-- Lift the verified bound of ten million on axial gaps to single-gap
families of unbounded height, with the five other gaps free. -/
theorem lifted_small_gap_exclusion {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    (s k : ℕ) {h : ℤ} (hb : h ≤ (p : ℤ)^6) (small : h ≤ (p : ℤ)^(4*(s+1)))
    (base : h * ((p : ℤ)^s)^3 < 10000000) {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3) :
    H g q ≠ h * ((p : ℤ)^(s+k))^3 ∧ V g q ≠ h * ((p : ℤ)^(s+k))^3 := by
  have horizontal {G : Grid ℤ} (hG : SortedRootGrid G) : H G q ≠ h * ((p : ℤ)^(s+k))^3 := by
    intro gap
    obtain ⟨u, hu, ugap, _⟩ := single_gap_descent hp s k hb small hG q gap
    have lower : 10000000 ≤ H u q :=
      (SparseGapCompletion.axial_gap_ge hu 0 _ _ (pair_lt q)).1
    rw [ugap] at lower
    exact (not_lt_of_ge lower) base
  exact ⟨horizontal hg, horizontal (AxialSearch.transpose_grid hg)⟩

/-- The published six-cube seed has three pairs at every scale in this
family, while no full grid realizes even the single specified gap. -/
theorem control_1147627 (k : ℕ) :
    AxialSearch.ThreeStarts (1147627 * (41^k)^3) ∧
    ∀ (g : Grid ℤ), SortedRootGrid g → ∀ q : Fin 3,
      H g q ≠ 1147627 * ((41 : ℤ)^k)^3 ∧ V g q ≠ 1147627 * ((41 : ℤ)^k)^3 := by
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hi : 41 % 3 = 2 := by decide
  constructor
  · apply (three_starts_inert_scale (p := 41) hi (by decide) k).mpr
    exact (SparseGapCompletion.threeStarts_below_iff (by decide : 1147627 < 10000000)).mpr (by decide)
  · intro g hg q
    simpa using lifted_small_gap_exclusion (p := 41) hi 0 k (h := 1147627)
      (by decide) (by decide) (by decide) hg q

#print axioms lifted_small_gap_exclusion
#print axioms control_1147627

end OMA.SemiMagicCubes.InertGridScaling
