import WholeSquareQuarticNumerator
import WholeSquareQuarticCarrier
import WholeSquareCofactorCenterCRT

/-! A split prime missing from any proposed small integer carrier. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)

private theorem depth_div_gcd {p : ℕ} [pr : Fact p.Prime] {a b : ℤ} (ha : 0<a) (hb : b≠0) :
    padicValInt p (WholeSquareGapRemainder.remainder a b) = padicValInt p a - padicValInt p b := by
  have lift : a / (Int.gcd a b : ℤ) = ((a.natAbs / a.natAbs.gcd b.natAbs : ℕ) : ℤ) := by
    change a / (a.natAbs.gcd b.natAbs : ℤ) = _
    rw [← Int.natAbs_of_nonneg ha.le]
    norm_cast
  unfold WholeSquareGapRemainder.remainder
  rw [lift,padicValInt.of_nat,←Nat.factorization_def _ pr.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb),
    Finsupp.inf_apply,factorization_natAbs,factorization_natAbs]
  omega

theorem numerator_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    {b : ℤ} (bp : 0<b) :
    padicValInt p (numerator g b) = 2*padicValInt p (SixGaps.gapProduct g) -
      (padicValInt p b + 2*(padicValInt p (minor g)+padicValInt p (Matrix.of g).det)
        +padicValInt p (rootSteps g)) := by
  have kp := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have jp := WholeSquareRamifiedCofactor.steps_pos hg
  have wp := mul_pos (pow_pos kp 2) jp
  unfold numerator weight
  rw [depth_div_gcd (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2) (mul_pos bp wp).ne',
    padicValInt_pow (ResidualGapProduct.gapProduct_pos hg).ne',padicValInt.mul bp.ne' wp.ne',
    padicValInt.mul (pow_pos kp 2).ne' jp.ne',padicValInt_pow kp.ne',
    padicValInt.mul (minor_pos_int hg).ne' (RootDeterminant.det_pos_int hg).ne',Nat.add_assoc]

/-- At this prime the two determinants, all eighteen ordinary differences, and
two copies of the proposed carrier still leave part of the six gaps uncovered. -/
def Misses (g : Grid ℤ) (V : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p%3=1 ∧
    2*(padicValInt p (minor g)+padicValInt p (Matrix.of g).det) +
      padicValInt p (rootSteps g)+2*padicValInt p V < 2*padicValInt p (SixGaps.gapProduct g)

theorem missed_split {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {V : ℤ} (vp : 0<V) (small : 3^9*V ≤ 4*g 2 2^4) : Misses g V := by
  let n := numerator g (3^18)
  have f : (4*g 2 2^4)^2 < 3^18*n := numerator_floor hg (by decide)
  have const : (0:ℤ)<3^18 := by decide
  have np : 0<n := pos_of_mul_pos_right ((sq_nonneg _).trans_lt f) const.le
  have smallSq := pow_le_pow_left₀ (mul_nonneg (by decide : (0:ℤ)≤3^9) vp.le) small 2
  have lower : V^2<n := by
    apply lt_of_mul_lt_mul_left (a:=(3:ℤ)^18) _ const.le
    calc
      _ = (3^9*V)^2 := by ring
      _ < _ := smallSq.trans_lt f
  by_contra absent
  have dvd : n∣V^2 := by
    apply Int.natAbs_dvd_natAbs.mp
    apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr np.ne')
      (Int.natAbs_ne_zero.mpr (pow_pos vp 2).ne')).mp
    intro p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      rw [factorization_natAbs,factorization_natAbs,padicValInt_pow vp.ne']
      by_cases d : (p:ℤ) ∣ n
      · have sp := split_primes hg hp pp d
        have h : ¬ (2*(padicValInt p (minor g)+padicValInt p (Matrix.of g).det)+
          padicValInt p (rootSteps g)+2*padicValInt p V < 2*padicValInt p (SixGaps.gapProduct g)) :=
          fun lt => absent ⟨p,pp,sp,lt⟩
        dsimp only [n]
        rw [numerator_depth hg p const]
        omega
      · rw [padicValInt.eq_zero_of_not_dvd d]
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  exact lower.not_ge (Int.le_of_dvd (pow_pos vp 2) dvd)

abbrev Cell := Fin 3 × Fin 3

def centerValue (g : Grid ℤ) (c : Cell) :=
  WholeSquareCofactorCenterCRT.total g/3 - g c.1 c.2

theorem center_value_bounds {g : Grid ℤ} (hg : SortedRootGrid g) (c : Cell) :
    0 < centerValue g c ∧ centerValue g c < 3*g 2 2 := by
  obtain ⟨r,h,lo,hi⟩ := WholeSquareCofactorCenterCRT.zero_representative hg
  have le : g c.1 c.2≤g 2 2 :=
    ((hg.2.2.1 c.1).monotone (show c.2≤2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show c.1≤2 by omega))
  unfold centerValue
  rw [h]
  have pos := hg.2.1 c.1 c.2
  constructor <;> omega

theorem two_centers {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (c d : Cell) : Misses g (centerValue g c*centerValue g d) := by
  obtain ⟨cp,cl⟩ := center_value_bounds hg c
  obtain ⟨dp,dl⟩ := center_value_bounds hg d
  have small := mul_lt_mul'' cl dl cp.le dp.le
  have h := WholeSquareQuarticCarrier.height_at_least hg
  have z2 := pow_le_pow_left₀ (by decide : (0:ℤ)≤342) h 2
  have base : (3:ℤ)^9*9≤4*g 2 2^2 := by linarith only [z2]
  apply missed_split hg hp (mul_pos cp dp)
  calc
    _ ≤ 3^9*((3*g 2 2)*(3*g 2 2)) := mul_le_mul_of_nonneg_left small.le (by decide)
    _ = (3^9*9)*g 2 2^2 := by ring
    _ ≤ (4*g 2 2^2)*g 2 2^2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
    _ = _ := by ring

theorem three_centers {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    (high : 132861 ≤ g 2 2) (c d e : Cell) :
    Misses g (centerValue g c*centerValue g d*centerValue g e) := by
  obtain ⟨cp,cl⟩ := center_value_bounds hg c
  obtain ⟨dp,dl⟩ := center_value_bounds hg d
  obtain ⟨ep,el⟩ := center_value_bounds hg e
  have sm := mul_lt_mul'' (mul_lt_mul'' cl dl cp.le dp.le) el (mul_pos cp dp).le ep.le
  have base : (3:ℤ)^9*27≤4*g 2 2 := by linarith only [high]
  apply missed_split hg hp (mul_pos (mul_pos cp dp) ep)
  calc
    _ ≤ 3^9*((3*g 2 2)*(3*g 2 2)*(3*g 2 2)) := mul_le_mul_of_nonneg_left sm.le (by decide)
    _ = (3^9*27)*g 2 2^3 := by ring
    _ ≤ (4*g 2 2)*g 2 2^3 := mul_le_mul_of_nonneg_right base (pow_nonneg (hg.2.1 2 2).le 3)
    _ = _ := by ring

/-- A candidate carrier may depend on the grid. A single uniform size bound and
coverage at split primes put the whole primitive locus in an explicit box. -/
theorem height_of_cover {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {V C : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) (covered : ¬ Misses g V) :
    4*g 2 2 < 3^9*C := by
  have large : 4*g 2 2^4 < 3^9*V := lt_of_not_ge (fun h => covered (missed_split hg hp vp h))
  have b := large.trans_le (mul_le_mul_of_nonneg_left size (by decide : (0:ℤ)≤3^9))
  apply lt_of_mul_lt_mul_right (a:=g 2 2^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [b]

theorem finite_of_cover (C : ℤ)
    (cover : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      ∃ V : ℤ, 0<V ∧ V≤C*g 2 2^3 ∧ ¬ Misses g V) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  let B : ℤ := (3^9*C-1)/4
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) B}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  rintro g ⟨hg,hp⟩ i j
  obtain ⟨V,vp,size,covered⟩ := cover g ⟨hg,hp⟩
  have bound := height_of_cover hg hp vp size covered
  have le : g i j ≤ g 2 2 := ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
    ((hg.2.2.2.1 2).monotone (show i≤2 by omega))
  refine ⟨hg.2.1 i j,?_⟩
  dsimp [B]
  omega

#print axioms height_of_cover
#print axioms finite_of_cover

#print axioms numerator_depth
#print axioms missed_split
#print axioms center_value_bounds
#print axioms two_centers
#print axioms three_centers

end OMA.SemiMagicCubes.WholeSquareQuarticNumerator
