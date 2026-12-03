import ResidualGapProduct
import WholeSquareRowProduct

/-! Exact positive factors of the three vertical gaps. -/
namespace OMA.SemiMagicCubes.WholeSquarePhasePartition

open ResearchClaims WholeSquareRowProduct
open SixGapSharpness (indexPair)
open scoped BigOperators

def gcdThree (a b c : ℕ) : ℕ := Nat.gcd (Nat.gcd a b) c
def lcmThree (a b c : ℕ) : ℕ := Nat.lcm (Nat.lcm a b) c

def d (g : Grid ℤ) (i j : Fin 3) : ℕ :=
  (g (indexPair i).2 j - g (indexPair i).1 j).natAbs

def q (g : Grid ℤ) (i j : Fin 3) : ℕ :=
  let x := g (indexPair i).1 j
  let y := g (indexPair i).2 j
  (x^2 + x*y + y^2).natAbs

def l (g : Grid ℤ) (i : Fin 3) : ℕ := lcmThree (d g i 0) (d g i 1) (d g i 2)

def c (g : Grid ℤ) (i : Fin 3) : ℕ :=
  lcmThree (Nat.gcd (d g i 0) (d g i 1)) (Nat.gcd (d g i 0) (d g i 2))
    (Nat.gcd (d g i 1) (d g i 2))

def n (g : Grid ℤ) (i : Fin 3) : ℕ := gcdThree (q g i 0) (q g i 1) (q g i 2)

def s (g : Grid ℤ) (i : Fin 3) : ℕ := l g i / c g i

def A (g : Grid ℤ) (i : Fin 3) : ℕ :=
  Int.gcd (s g i : ℤ) (r g (indexPair i).2 - r g (indexPair i).1)

def B (g : Grid ℤ) (i : Fin 3) : ℕ := s g i / A g i

def N0 (g : Grid ℤ) : ℕ := ∏ i, n g i
def N2 (g : Grid ℤ) : ℕ := ∏ i, c g i
def Aall (g : Grid ℤ) : ℕ := ∏ i, A g i
def Ball (g : Grid ℤ) : ℕ := ∏ i, B g i

private theorem indexPair_lt (i : Fin 3) : (indexPair i).1 < (indexPair i).2 := by
  fin_cases i <;> decide

theorem d_cast {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (d g i j : ℤ) = g (indexPair i).2 j - g (indexPair i).1 j :=
  Int.natAbs_of_nonneg (sub_pos.mpr (hg.2.2.2.1 j (indexPair_lt i))).le

theorem q_cast {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (q g i j : ℤ) = g (indexPair i).1 j ^ 2 +
      g (indexPair i).1 j * g (indexPair i).2 j + g (indexPair i).2 j ^ 2 := by
  unfold q
  exact Int.natAbs_of_nonneg (by positivity [hg.2.1 (indexPair i).1 j, hg.2.1 (indexPair i).2 j])

theorem gap_eq_cubes {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    SixGaps.gap g i = g (indexPair i).2 j ^ 3 - g (indexPair i).1 j ^ 3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair i).1 (indexPair i).2 j 0]

theorem gap_eq_mul {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (SixGaps.gap g i).natAbs = d g i j * q g i j := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, d_cast hg, q_cast hg,
    Int.natAbs_of_nonneg (ResidualGapProduct.gap_pos hg i).1.le, gap_eq_cubes hg i j]
  ring

theorem pair_nz {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    d g i j ≠ 0 ∧ q g i j ≠ 0 := by
  have nz := Int.natAbs_ne_zero.mpr (ResidualGapProduct.gap_pos hg i).1.ne'
  rwa [gap_eq_mul hg i j, mul_ne_zero_iff] at nz

theorem gcdThree_ne_zero {a b c : ℕ} (ha : a ≠ 0) : gcdThree a b c ≠ 0 := by
  simp [gcdThree, Nat.gcd_eq_zero_iff, ha]

theorem lcmThree_ne_zero {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    lcmThree a b c ≠ 0 :=
  Nat.lcm_ne_zero (Nat.lcm_ne_zero ha hb) hc

theorem factorization_gcdThree {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) :
    (gcdThree a b c).factorization p = min (min (a.factorization p) (b.factorization p))
      (c.factorization p) := by
  have hab : Nat.gcd a b ≠ 0 := by simp [Nat.gcd_eq_zero_iff, ha]
  simp [gcdThree, Nat.factorization_gcd hab hc, Nat.factorization_gcd ha hb]

theorem factorization_lcmThree {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) :
    (lcmThree a b c).factorization p = max (max (a.factorization p) (b.factorization p))
      (c.factorization p) := by
  simp [lcmThree, Nat.factorization_lcm (Nat.lcm_ne_zero ha hb) hc, Nat.factorization_lcm ha hb]

theorem c_dvd_l (g : Grid ℤ) (i : Fin 3) : c g i ∣ l g i := by
  unfold c l lcmThree
  have h0 := (Nat.dvd_lcm_left (d g i 0) (d g i 1)).trans
    (Nat.dvd_lcm_left (Nat.lcm (d g i 0) (d g i 1)) (d g i 2))
  have h1 := (Nat.dvd_lcm_right (d g i 0) (d g i 1)).trans
    (Nat.dvd_lcm_left (Nat.lcm (d g i 0) (d g i 1)) (d g i 2))
  exact Nat.lcm_dvd (Nat.lcm_dvd ((Nat.gcd_dvd_left _ _).trans h0)
    ((Nat.gcd_dvd_left _ _).trans h0)) ((Nat.gcd_dvd_left _ _).trans h1)

theorem l_eq_sc (g : Grid ℤ) (i : Fin 3) : l g i = s g i * c g i :=
  (Nat.div_mul_cancel (c_dvd_l g i)).symm

theorem Int_gcd_eq (a : ℕ) (b : ℤ) : Int.gcd (a : ℤ) b = Nat.gcd a b.natAbs := by
  simp [Int.gcd]

theorem s_eq_AB (g : Grid ℤ) (i : Fin 3) : s g i = A g i * B g i := by
  unfold B A
  rw [Int_gcd_eq]
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

/-- Among three factorizations of a common positive gap, the gcd of their
quadratic factors is the complement of the lcm of their ordinary differences. -/
theorem gap_eq_nl {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i).natAbs = n g i * l g i := by
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have qn (j : Fin 3) := (pair_nz hg i j).2
  have ln := lcmThree_ne_zero (dn 0) (dn 1) (dn 2)
  have nn : n g i ≠ 0 := gcdThree_ne_zero (qn 0)
  apply Nat.factorization_inj (Int.natAbs_ne_zero.mpr (ResidualGapProduct.gap_pos hg i).1.ne')
    (mul_ne_zero nn ln)
  ext p
  have h (j : Fin 3) := congrArg (fun m : ℕ => m.factorization p) (gap_eq_mul hg i j)
  simp only [Nat.factorization_mul (dn _) (qn _), Finsupp.add_apply] at h
  rw [Nat.factorization_mul nn ln, Finsupp.add_apply]
  simp only [n]
  rw [factorization_gcdThree (qn 0) (qn 1) (qn 2),
    factorization_lcmThree (dn 0) (dn 1) (dn 2)]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  omega

theorem n_eq_gap_div_l {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    n g i = (SixGaps.gap g i).natAbs / l g i := by
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have hl : 0 < l g i := Nat.pos_of_ne_zero (lcmThree_ne_zero (dn 0) (dn 1) (dn 2))
  rw [gap_eq_nl hg i, Nat.mul_div_cancel _ hl]

theorem gap_eq_nsc {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i).natAbs = n g i * s g i * c g i := by
  rw [gap_eq_nl hg i, l_eq_sc, mul_assoc]

theorem gap_eq_factors {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i).natAbs = n g i * c g i * A g i * B g i := by
  rw [gap_eq_nsc hg i, s_eq_AB]
  ac_rfl

theorem vertical_eq_factors {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i, SixGaps.gap g i).natAbs = N0 g * N2 g * Aall g * Ball g := by
  rw [Fin.prod_univ_three, Int.natAbs_mul, Int.natAbs_mul,
    gap_eq_factors hg 0, gap_eq_factors hg 1, gap_eq_factors hg 2]
  unfold N0 N2 Aall Ball
  simp only [Fin.prod_univ_three]
  ac_rfl

theorem vertical_eq_factors_int {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i, SixGaps.gap g i) = (N0 g : ℤ) * N2 g * Aall g * Ball g := by
  have nonneg : 0 ≤ ∏ i, SixGaps.gap g i :=
    Finset.prod_nonneg fun i _ => (ResidualGapProduct.gap_pos hg i).1.le
  simpa only [Nat.cast_mul, Int.natAbs_of_nonneg nonneg] using
    congrArg (fun m : ℕ => (m : ℤ)) (vertical_eq_factors hg)

#print axioms gap_eq_nl
#print axioms n_eq_gap_div_l
#print axioms gap_eq_nsc
#print axioms gap_eq_factors
#print axioms vertical_eq_factors
#print axioms vertical_eq_factors_int

end OMA.SemiMagicCubes.WholeSquarePhasePartition
