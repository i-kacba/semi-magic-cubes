import ResearchClaims

namespace OMA.SemiMagicCubes.AxialSearch

open ResearchClaims

/-- The starts are distinct and sorted. There is no bound on the upper roots. -/
def ThreeStarts (D : ℕ) : Prop :=
  ∃ x y : Fin 3 → ℕ, StrictMono x ∧
    ∀ i, 0 < x i ∧ x i < y i ∧ (y i)^3 = (x i)^3 + D

theorem rectangle {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    g i j ^ 3 + g k l ^ 3 = g k j ^ 3 + g i l ^ 3 := by
  obtain ⟨_, _, _, _, h⟩ := hg
  have h1 := h i j
  have h2 := h k l
  have h3 := h i l
  have h4 := h k j
  omega

theorem transpose_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => g j i) := by
  obtain ⟨inj, pos, row, col, add⟩ := hg
  refine ⟨fun _ _ _ _ he => ⟨(inj he).2,(inj he).1⟩, fun i j => pos j i, col, row, ?_⟩
  intro i j
  simpa only [add_comm (g 0 i ^ 3) (g j 0 ^ 3)] using add j i

theorem square_lt_cube_gap {x y : ℤ} (hx : 0 < x) (hxy : x < y) :
    y^2 < y^3 - x^3 := by
  have hy : 0 < y := by omega
  have h : 1 ≤ y-x := by omega
  calc
    y^2 < y^2 + y*x + x^2 := by nlinarith [mul_pos hy hx, sq_nonneg x]
    _ ≤ (y-x)*(y^2 + y*x + x^2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h
        (show 0 ≤ y^2 + y*x + x^2 by positivity)
    _ = y^3-x^3 := by ring

/-- A divisor and a square give an exact test for each integral pair.
This is the identity used by the divisor-based completion search. -/
theorem divisor_square_iff {x h D : ℕ} (hh : 0 < h) :
    (x+h)^3 = x^3+D ↔ h ∣ D ∧ 3*(2*x+h)^2 + h^2 = 4*(D/h) := by
  constructor
  · intro he
    have hd : D = h * (3*x^2+3*x*h+h^2) := by nlinarith only [he]
    constructor
    · exact ⟨_, hd⟩
    · rw [hd, Nat.mul_div_cancel_left _ hh]
      ring
  · rintro ⟨hdiv, he⟩
    have hz := Nat.div_mul_cancel hdiv
    have eq := congrArg (fun v : ℕ => v*h) he
    nlinarith only [hz, eq]

/-- The chosen two columns give the three representations explicitly. -/
theorem column_pairs {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) :
    StrictMono (fun t => (g t j).toNat) ∧ ∀ t, 0 < (g t j).toNat ∧
      (g t j).toNat < (g t k).toNat ∧
      (g t k).toNat^3 = (g t j).toNat^3 + ((g i k)^3 - (g i j)^3).toNat := by
  have ⟨_, pos, row, col, _⟩ := hg
  have hi := square_lt_cube_gap (pos i j) (row i hjk)
  have hd : 0 ≤ (g i k)^3 - (g i j)^3 := by linarith [sq_nonneg (g i k)]
  constructor
  · intro t u htu
    have hh : g t j < g u j := col j htu
    have ht := pos t j
    change (g t j).toNat < (g u j).toNat
    omega
  · intro t
    have ht := pos t j
    have hu := pos t k
    have hs := row t hjk
    refine ⟨by omega, by omega, ?_⟩
    have he := rectangle hg t i k j
    apply Int.ofNat_inj.mp
    push_cast
    simp only [Int.toNat_of_nonneg ht.le, Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hd]
    omega

/-- Every horizontal gap has three representations, one per row. -/
theorem three_starts_of_grid {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) : ThreeStarts ((g i k)^3 - (g i j)^3).toNat :=
  ⟨_, _, column_pairs hg i j k hjk⟩

/-- Perpendicular cube differences between the starts also need three starts. -/
theorem perpendicular_starts_of_grid {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) :
    ∃ x y : Fin 3 → ℕ, StrictMono x ∧
      (∀ t, 0 < x t ∧ x t < y t ∧ (y t)^3 = (x t)^3 + ((g i k)^3 - (g i j)^3).toNat) ∧
      ∀ r s, r < s → ThreeStarts ((x s)^3 - (x r)^3) := by
  obtain ⟨mono, pairs⟩ := column_pairs hg i j k hjk
  refine ⟨_, _, mono, pairs, ?_⟩
  intro r s hrs
  have h := three_starts_of_grid (transpose_grid hg) j r s hrs
  change ThreeStarts ((g s j)^3 - (g r j)^3).toNat at h
  have he (t : Fin 3) : ((g t j).toNat : ℤ) = g t j := Int.toNat_of_nonneg (hg.2.1 t j).le
  rw [← he s, ← he r] at h
  simpa only [← Nat.cast_pow, Int.toNat_sub', Int.toNat_natCast] using h

/-- A horizontal cube gap controls the largest root, including entries in the
third column. The rows and columns of g are strictly increasing. -/
theorem max_root_fourth_lt_gap_cube {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) : (g 2 2)^4 < ((g i k)^3 - (g i j)^3)^3 := by
  have ⟨_, pos, row, col, _⟩ := hg
  have htop := square_lt_cube_gap (x := g 0 2) (y := g 2 2) (pos 0 2)
    (col 2 (show (0 : Fin 3) < 2 by decide))
  have hright := square_lt_cube_gap (pos 2 j) (row 2 hjk)
  have r1 := rectangle hg 2 0 2 k
  have r2 := rectangle hg 2 i k j
  have hpos : 0 < (g 0 k)^3 := by exact pow_pos (pos 0 k) 3
  have h1 : (g 2 2)^2 < (g 2 k)^3 := by linarith only [htop, r1, hpos]
  have h2 : (g 2 k)^2 < (g i k)^3 - (g i j)^3 := by linarith only [hright, r2]
  calc
    (g 2 2)^4 = ((g 2 2)^2)^2 := by ring
    _ < ((g 2 k)^3)^2 := by gcongr
    _ = ((g 2 k)^2)^3 := by ring
    _ < ((g i k)^3 - (g i j)^3)^3 := by gcongr

/-- A verified bound for positive three-start differences applies on either axis. -/
theorem axial_gap_lower_bound {L : ℕ} (bound : ∀ D, ThreeStarts D → L ≤ D)
    {g : Grid ℤ} (hg : SortedRootGrid g) (i j k : Fin 3) (hjk : j < k) :
    (L : ℤ) ≤ (g i k)^3 - (g i j)^3 ∧ (L : ℤ) ≤ (g k i)^3 - (g j i)^3 := by
  have oneAxis {f : Grid ℤ} (hf : SortedRootGrid f) : (L : ℤ) ≤ (f i k)^3 - (f i j)^3 := by
    have h := bound _ (three_starts_of_grid hf i j k hjk)
    have hpos := square_lt_cube_gap (hf.2.1 i j) (hf.2.2.1 i hjk)
    have hsq := sq_nonneg (f i k)
    omega
  exact ⟨oneAxis hg, oneAxis (transpose_grid hg)⟩

#print axioms axial_gap_lower_bound
#print axioms three_starts_of_grid
#print axioms perpendicular_starts_of_grid
#print axioms max_root_fourth_lt_gap_cube
#print axioms transpose_grid
#print axioms divisor_square_iff

end OMA.SemiMagicCubes.AxialSearch
