import WholeSquareQuarticReadingDenominators
import WholeSquareQuarticNumeratorCenters
import WholeSquareRamifiedNumerator
import Mathlib.Data.Nat.Factorization.Root

/-! Exact prime-by-prime accounting after removing the unused parts of
the product of the nine positive centered readings. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticOverlap

open ResearchClaims WholeSquareQuarticNumerator
open WholeSquareBlackboard (padicValInt_pow)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

abbrev N (g : Grid ℤ) := numerator g 1

def readingProduct (g : Grid ℤ) (T : Finset Cell) : ℤ := ∏ c ∈ T, centerValue g c

def inside (g : Grid ℤ) (T : Finset Cell) : ℤ :=
  Int.gcd (N g) ((readingProduct g T)^2)

def outside (g : Grid ℤ) : ℤ := remainder (N g) ((readingProduct g Finset.univ)^2)

def loss (g : Grid ℤ) (T : Finset Cell) : ℤ :=
  (inside g Finset.univ) / (inside g T)

private theorem num_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<N g := by
  have f := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at f
  exact (sq_nonneg _).trans_lt f

theorem readingProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) :
    0<readingProduct g T :=
  Finset.prod_pos fun c _ => (center_value_bounds hg c).1

theorem readingProduct_dvd {g : Grid ℤ} {S T : Finset Cell} (st : S⊆T) :
    readingProduct g S ∣ readingProduct g T :=
  Finset.prod_dvd_prod_of_subset _ _ _ st

theorem readingProduct_height {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) :
    readingProduct g T≤(3*g 2 2)^T.card := by
  unfold readingProduct
  calc
    _ ≤ ∏ _c ∈ T, 3*g 2 2 := Finset.prod_le_prod
      (fun c _ => (center_value_bounds hg c).1.le)
      (fun c _ => (center_value_bounds hg c).2.le)
    _ = _ := Finset.prod_const _

private theorem inside_pos {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) :
    0 < inside g T := by
  unfold inside
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (num_pos hg).ne'

private theorem inside_dvd_inside {g : Grid ℤ} {S T : Finset Cell} (st : S⊆T) :
    inside g S ∣ inside g T :=
  by
    unfold inside
    exact Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
      ((Int.gcd_dvd_right _ _).trans (pow_dvd_pow_of_dvd (readingProduct_dvd (g:=g) st) 2))

theorem exact_factorization (g : Grid ℤ) (T : Finset Cell) :
    N g = inside g T * loss g T * outside g := by
  have left : loss g T * inside g T = inside g Finset.univ :=
    Int.ediv_mul_cancel (inside_dvd_inside (Finset.subset_univ T))
  have right : outside g * inside g Finset.univ = N g :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  calc
    _ = outside g * inside g Finset.univ := right.symm
    _ = _ := by rw [←left]; ring

theorem outside_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<outside g := by
  have fact : outside g * inside g Finset.univ = N g :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (fact ▸ num_pos hg) (inside_pos hg _).le

theorem loss_pos {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) :
    0<loss g T := by
  have fact : loss g T * inside g T = inside g Finset.univ :=
    Int.ediv_mul_cancel (inside_dvd_inside (Finset.subset_univ T))
  exact pos_of_mul_pos_left (fact ▸ inside_pos hg Finset.univ) (inside_pos hg _).le

theorem reading_depth {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) (p : ℕ) [Fact p.Prime] :
    padicValInt p (readingProduct g T)=∑ c ∈ T,padicValInt p (centerValue g c) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [readingProduct]
  | insert c T hc ih =>
    rw [show readingProduct g (insert c T)=centerValue g c*readingProduct g T by
        unfold readingProduct; rw [Finset.prod_insert hc],
      padicValInt.mul (center_value_bounds hg c).1.ne' (readingProduct_pos hg T).ne',
      ih,Finset.sum_insert hc]

theorem inside_depth {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) (p : ℕ) [Fact p.Prime] :
    padicValInt p (inside g T)=
      min (padicValInt p (N g)) (2*∑ c ∈ T,padicValInt p (centerValue g c)) := by
  have np := (num_pos hg).ne'
  have pp := (readingProduct_pos hg T).ne'
  let a := (N g).natAbs
  let b := ((readingProduct g T)^2).natAbs
  have h : (inside g T).natAbs=a.gcd b := Int.natAbs_natCast _
  rw [←factorization_natAbs,h,Nat.factorization_gcd (Int.natAbs_ne_zero.mpr np)
      (Int.natAbs_ne_zero.mpr (pow_ne_zero _ pp)),Finsupp.inf_apply]
  change min (Nat.factorization ((N g).natAbs) p)
    (Nat.factorization ((readingProduct g T)^2).natAbs p) = _
  rw [factorization_natAbs,factorization_natAbs,padicValInt_pow pp,reading_depth hg]

theorem outside_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    padicValInt p (outside g) =
      padicValInt p (N g) - 2*∑ c : Cell, padicValInt p (centerValue g c) := by
  unfold outside
  rw [WholeSquareQuarticReadingDenominators.residual_depth (num_pos hg)
    (pow_ne_zero _ (readingProduct_pos hg _).ne'),padicValInt_pow (readingProduct_pos hg _).ne',
    reading_depth hg]

theorem loss_depth {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) (p : ℕ) [Fact p.Prime] :
    padicValInt p (loss g T) =
      min (padicValInt p (N g)) (2*∑ c : Cell, padicValInt p (centerValue g c)) -
      min (padicValInt p (N g)) (2*∑ c ∈ T,padicValInt p (centerValue g c)) := by
  have fact : loss g T * inside g T = inside g Finset.univ :=
    Int.ediv_mul_cancel (inside_dvd_inside (Finset.subset_univ T))
  have e := congrArg (padicValInt p) fact
  rw [padicValInt.mul (loss_pos hg T).ne' (inside_pos hg T).ne',
    inside_depth hg,inside_depth hg] at e
  omega

def kept (g : Grid ℤ) (T : Finset Cell) : ℕ := Nat.ceilRoot 2 (inside g T).natAbs

/-- At odd depth one last copy is needed in the unsquared retained product. -/
theorem kept_exact (g : Grid ℤ) (T : Finset Cell) (v : ℕ) :
    (inside g T).natAbs ∣ v^2 ↔ kept g T ∣ v :=
  Nat.dvd_pow_iff_ceilRoot_dvd (by decide)

theorem kept_dvd (g : Grid ℤ) (T : Finset Cell) : kept g T ∣ (readingProduct g T).natAbs := by
  apply (kept_exact g T _).mp
  rw [←Int.natAbs_pow]
  exact Int.natAbs_dvd_natAbs.mpr (show inside g T ∣ (readingProduct g T)^2 from
    Int.gcd_dvd_right (N g) ((readingProduct g T)^2))

theorem kept_depth {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell)
    (p : ℕ) [Fact p.Prime] :
    (kept g T).factorization p =
      (min (padicValInt p (N g)) (2*∑ c ∈ T,padicValInt p (centerValue g c))+1)/2 := by
  unfold kept
  rw [Nat.factorization_ceilRoot,Finsupp.ceilDiv_apply,Nat.ceilDiv_eq_add_pred_div,
    factorization_natAbs,inside_depth hg]
  congr 1

/-- At any split prime missed by a subset the exact lost-depth formula
determines whether its deficit is inside or outside the full product. -/
theorem outside_split {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (d : (p:ℤ) ∣ outside g) : p%3=1 := by
  apply WholeSquareRamifiedNumerator.numerator_split_support hg prim hp
  change (p:ℤ) ∣ N g
  rw [exact_factorization g Finset.univ]
  exact d.mul_left _

/-- Smaller products may depend on the grid, but their missing overlap
times the outside factor still has an unconditional lower bound. -/
theorem subset_floor {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) :
    (4*g 2 2^4)^2 < (3*g 2 2)^(2*T.card)*loss g T*outside g := by
  have read := readingProduct_pos hg T
  have size := readingProduct_height hg T
  have cap : inside g T≤(3*g 2 2)^(2*T.card) := by
    have d := Int.le_of_dvd (pow_pos read 2) (Int.gcd_dvd_right (N g) ((readingProduct g T)^2))
    have h := d.trans (pow_le_pow_left₀ read.le size 2)
    rw [←pow_mul,Nat.mul_comm] at h
    exact h
  have h := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at h
  change (4*g 2 2^4)^2 < N g at h
  rw [exact_factorization g T] at h
  exact h.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right cap (loss_pos hg T).le) (outside_pos hg).le)

theorem triple_floor {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset Cell) (small : T.card≤3) :
    16*g 2 2^2 < 729*loss g T*outside g := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have a : (3*Z)^(2*T.card)≤(3*Z)^6 :=
    pow_le_pow_right₀ (by omega : 1≤3*Z) (by omega)
  have f := subset_floor hg T
  change (4*Z^4)^2 < (3*Z)^(2*T.card)*loss g T*outside g at f
  have b := f.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (loss_pos hg T).le) (outside_pos hg).le)
  apply lt_of_mul_lt_mul_right (a:=Z^6) _ (pow_nonneg zp.le _)
  calc
    _ = (4*Z^4)^2 := by ring
    _ < (3*Z)^6*loss g T*outside g := b
    _ = _ := by ring

#print axioms exact_factorization
#print axioms inside_depth
#print axioms outside_depth
#print axioms loss_depth
#print axioms kept_exact
#print axioms kept_dvd
#print axioms kept_depth
#print axioms outside_split
#print axioms subset_floor
#print axioms triple_floor

end OMA.SemiMagicCubes.WholeSquareQuarticOverlap
