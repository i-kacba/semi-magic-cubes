import WholeSquareRelativeContentIncidence
import WholeSquareDeterminantLattices
import WholeSquareQuarticCofactor

/-! Exact common cancellation between the opposite core rectangles and the
non-inert cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareCoreCofactorJoint

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquarePhysicalScale
open WholeSquareMixedCubicBand (transpose)
open WholeSquareRelativeContentIncidence
open WholeSquareProfileContentInverse (lcm3 rowLCM colLCM)
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareFaceNormCofactor (cof diag anti)
open WholeSquareMixedMinor (minor minor_pos_int)
open WholeSquareSplitPhase (selectedPart)
open WholeSquarePhasePartition (determinantProduct factorization_natAbs)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

local notation "E" => afterInert

def low (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
def high (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

private theorem ordered (i : Fin 3) : low i < high i := by decide +revert

def opposite (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  coreDefect g (low i) (high i) (low j) (high j)

def diagonalProduct (g : Grid ℤ) : ℤ := opposite g 0 0 * opposite g 1 1 * opposite g 2 2

def axisFactor (g : Grid ℤ) (i : Fin 3) : ℤ :=
  (rowExcess g (low i) (high i) : ℤ)^3 * rowGapQuotient g (low i) (high i)

theorem opposite_rank_one {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    opposite g i j = axisFactor g i * axisFactor (transpose g) j := by
  unfold opposite axisFactor
  rw [opposite_core_defect hg (ordered i) (ordered j)]
  ring

theorem opposite_product {g : Grid ℤ} (hg : g ∈ candidates) (i j k l : Fin 3) :
    opposite g i j * opposite g k l = opposite g i l * opposite g k j := by
  simp only [opposite_rank_one hg]
  ring

def core (g : Grid ℤ) : Grid ℤ := fun i j => crossGcd g i j
def contentLCM (g : Grid ℤ) : ℤ := (rowLCM g : ℤ) * colLCM g
def triple (a : Fin 3 → ℕ) := a 0 * a 1 * a 2
def repeated (g : Grid ℤ) : ℤ :=
  (triple (rowScale g) / rowLCM g : ℕ) * (triple (colScale g) / colLCM g : ℕ)
def weight (a : Fin 3 → ℕ) (i : Fin 3) : ℤ := (lcm3 a / a i : ℕ)
def weightedMinor (g : Grid ℤ) : ℤ :=
  ∑ i, ∑ j, weight (rowScale g) i * weight (colScale g) j * cof (core g) i j
def remainingDeterminants (g : Grid ℤ) : ℤ := (Matrix.of (core g)).det * weightedMinor g
def cornerContent (g : Grid ℤ) : ℤ := (rowScale g 2 : ℤ) * colScale g 2
def shared (g : Grid ℤ) : ℤ := (sharedEndpoint g : ℤ) * sharedEndpoint (transpose g)
def cornerQuotients (g : Grid ℤ) : ℤ :=
  (rowGapQuotient g 0 1 : ℤ) * rowGapQuotient (transpose g) 0 1
def cornerCarrier (g : Grid ℤ) : ℤ := cornerContent g ^ 3 * cornerQuotients g

private theorem line_pos {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    0 < rowScale g i ∧ 0 < colScale g j ∧ 0 < crossGcd g i j := by
  have h := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  rw [cell_factors hg.1 hg.2] at h
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at h ⊢
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem cell {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    g i j = (rowScale g i : ℤ) * colScale g j * core g i j := by
  have e := congrArg (fun n : ℕ => (n : ℤ)) (cell_factors hg.1 hg.2 i j)
  simpa only [core,Int.natCast_mul,Int.natAbs_of_nonneg (hg.1.2.1 i j).le] using e

private theorem dvd_lcm (a : Fin 3 → ℕ) (i : Fin 3) : a i ∣ lcm3 a := by
  unfold lcm3
  fin_cases i
  · exact Nat.dvd_lcm_left ..
  · exact (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..)
  · exact (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..)

private theorem lcm_dvd_triple (a : Fin 3 → ℕ) : lcm3 a ∣ triple a := by
  unfold lcm3 triple
  exact Nat.lcm_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    (Nat.lcm_dvd ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) (dvd_mul_left _ _))

private theorem triple_eq (a : Fin 3 → ℕ) :
    (lcm3 a : ℤ) * (↑(triple a / lcm3 a) : ℤ) = triple a := by
  exact_mod_cast Nat.mul_div_cancel' (lcm_dvd_triple a)

private theorem primitive_axis {g : Grid ℤ} (hg : g ∈ candidates) :
    (rowScale g 0).gcd ((rowScale g 1).gcd (rowScale g 2)) = 1 := by
  by_contra hn
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
  have ds (i : Fin 3) : p ∣ rowScale g i := by
    have d := Nat.dvd_gcd_iff.mp pd
    have d' := Nat.dvd_gcd_iff.mp d.2
    fin_cases i <;> first | exact d.1 | exact d'.1 | exact d'.2
  apply hg.2 p hp
  intro i j
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [cell_factors hg.1 hg.2]
  exact ((ds i).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

private theorem repeated_axis (a : Fin 3 → ℕ) (ap : ∀ i, 0 < a i)
    (prim : (a 0).gcd ((a 1).gcd (a 2)) = 1) :
    triple a / lcm3 a = (a 0).gcd (a 1) * (a 0).gcd (a 2) * (a 1).gcd (a 2) := by
  have pa := (ap 0).ne'
  have pb := (ap 1).ne'
  have pc := (ap 2).ne'
  have ga := (Nat.gcd_pos_of_pos_left (a 1) (ap 0)).ne'
  have gb := (Nat.gcd_pos_of_pos_left (a 2) (ap 0)).ne'
  have gc := (Nat.gcd_pos_of_pos_left (a 2) (ap 1)).ne'
  apply Nat.eq_of_factorization_eq
    (Nat.div_pos (Nat.le_of_dvd (mul_pos (mul_pos (ap 0) (ap 1)) (ap 2)) (lcm_dvd_triple a))
      (Nat.lcm_pos (ap 0) (Nat.lcm_pos (ap 1) (ap 2)))).ne'
    (mul_ne_zero (mul_ne_zero ga gb) gc)
  intro p
  have h := congrArg (fun n : ℕ => n.factorization p) prim
  rw [Nat.factorization_gcd pa gc,Nat.factorization_gcd pb pc,
      Finsupp.inf_apply,Finsupp.inf_apply,Nat.factorization_one,Finsupp.zero_apply] at h
  change (triple a / lcm3 a).factorization p = _
  rw [Nat.factorization_div (lcm_dvd_triple a),Finsupp.tsub_apply]
  unfold triple lcm3
  rw [Nat.factorization_mul (mul_ne_zero pa pb) pc,Nat.factorization_mul pa pb,
      Nat.factorization_lcm pa (Nat.lcm_ne_zero pb pc),Nat.factorization_lcm pb pc,
      Nat.factorization_mul (mul_ne_zero ga gb) gc,Nat.factorization_mul ga gb,
      Nat.factorization_gcd pa pb,Nat.factorization_gcd pa pc,Nat.factorization_gcd pb pc]
  simp only [Finsupp.add_apply,Finsupp.sup_apply,Finsupp.inf_apply] at *
  change min _ (min _ _) = 0 at h
  omega

theorem repeated_pair_contents {g : Grid ℤ} (hg : g ∈ candidates) :
    repeated g =
      ((rowPairGcd g 0 1 : ℤ) * rowPairGcd g 0 2 * rowPairGcd g 1 2) *
      ((rowPairGcd (transpose g) 0 1 : ℤ) * rowPairGcd (transpose g) 0 2 *
        rowPairGcd (transpose g) 1 2) := by
  unfold repeated rowLCM colLCM
  change (↑(triple (rowScale g) / lcm3 (rowScale g)) : ℤ) *
    (↑(triple (rowScale (transpose g)) / lcm3 (rowScale (transpose g))) : ℤ) = _
  rw [repeated_axis _ (fun i => (line_pos hg i 0).1) (primitive_axis hg),
    repeated_axis (rowScale (transpose g)) (fun i => (line_pos hg 0 i).2.1)
      (primitive_axis (WholeSquareSixShiftShared.transposed hg))]
  simp only [rowPairGcd,Int.natCast_mul]

private theorem other_contents (a : Fin 3 → ℕ) (hp : ∀ i, 0 < a i) (i : Fin 3) :
    (a (next i) : ℤ) * a (prev i) = (↑(triple a / lcm3 a) : ℤ) * weight a i := by
  have eq : weight a i * (a i : ℤ) = lcm3 a := by
    unfold weight
    exact_mod_cast Nat.div_mul_cancel (dvd_lcm a i)
  apply mul_right_cancel₀ (show (a i : ℤ) ≠ 0 by exact_mod_cast (hp i).ne')
  rw [mul_assoc (↑(triple a / lcm3 a) : ℤ),eq,mul_comm _ (↑(lcm3 a) : ℤ),triple_eq]
  fin_cases i <;> simp [triple,next_zero,next_one,next_two,prev_zero,prev_one,prev_two] <;> ring

private theorem total_factor (g : Grid ℤ) :
    contentLCM g * repeated g = (triple (rowScale g) : ℤ) * triple (colScale g) := by
  unfold contentLCM repeated rowLCM colLCM
  rw [mul_mul_mul_comm,triple_eq,triple_eq]

private theorem determinant_factor {g : Grid ℤ} (hg : g ∈ candidates) :
    (Matrix.of g).det = contentLCM g * repeated g * (Matrix.of (core g)).det := by
  rw [total_factor,Matrix.det_fin_three,Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rw [cell hg 0 0,cell hg 0 1,cell hg 0 2,cell hg 1 0,cell hg 1 1,cell hg 1 2,
    cell hg 2 0,cell hg 2 1,cell hg 2 2]
  push_cast [triple]
  ring

private theorem minor_factor {g : Grid ℤ} (hg : g ∈ candidates) :
    minor g = repeated g * weightedMinor g := by
  have fact (i j : Fin 3) : cof g i j =
      repeated g * (weight (rowScale g) i * weight (colScale g) j * cof (core g) i j) := by
    have rr := other_contents (rowScale g) (fun k => (line_pos hg k 0).1) i
    have cc := other_contents (colScale g) (fun k => (line_pos hg 0 k).2.1) j
    calc
      _ = ((rowScale g (next i) : ℤ) * rowScale g (prev i)) *
          ((colScale g (next j) : ℤ) * colScale g (prev j)) * cof (core g) i j := by
        simp only [cof,diag,anti,cell hg]
        ring
      _ = _ := by rw [rr,cc]; dsimp [repeated,rowLCM,colLCM]; ring
  rw [← (WholeSquareDeterminantLattices.normal_determinants g).1]
  simp only [WholeSquareDeterminantLattices.normal_cofactors,fact,weightedMinor,Fin.sum_univ_three]
  ring

theorem determinant_product {g : Grid ℤ} (hg : g ∈ candidates) :
    determinantProduct g = contentLCM g * repeated g^2 * remainingDeterminants g := by
  rw [determinantProduct,determinant_factor hg,minor_factor hg,remainingDeterminants]
  ring

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3} (ik : i < k)
    (j : Fin 3) : (rowGap g i k : ℤ) = g k j^3 - g i j^3 := by
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  unfold rowGap
  rw [Int.natAbs_of_nonneg (sub_nonneg.mpr (mono (hg.2.2.2.1 0 ik)).le)]
  linarith only [AxialSearch.rectangle hg i k 0 j]

private theorem raw_opposite {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    ((rowScale g (low i) : ℤ) * rowScale g (high i) *
      colScale g (low j) * colScale g (high j))^3 * opposite g i j =
      (rowGap g (low i) (high i) : ℤ) * rowGap (transpose g) (low j) (high j) := by
  rw [gap_at hg.1 (ordered i) (low j),
    gap_at (WholeSquareSixShiftShared.transposed hg).1 (ordered j) (low i)]
  change _ = (g (high i) (low j)^3 - g (low i) (low j)^3) *
    (g (low i) (high j)^3 - g (low i) (low j)^3)
  calc
    _ = (g (low i) (high j) * g (high i) (low j))^3 -
        (g (low i) (low j) * g (high i) (high j))^3 := by
      conv_rhs => rw [cell hg (low i) (high j),cell hg (high i) (low j),
        cell hg (low i) (low j),cell hg (high i) (high j)]
      unfold opposite coreDefect core
      ring
    _ = _ := by
      rw [mul_pow,mul_pow]
      linear_combination -(g (low i) (low j)^3) * AxialSearch.rectangle hg.1
        (low i) (high i) (low j) (high j)

theorem gap_product {g : Grid ℤ} (hg : g ∈ candidates) :
    SixGaps.gapProduct g = (contentLCM g * repeated g)^6 * diagonalProduct g := by
  rw [total_factor]
  have h := congrArg₂ (· * ·) (congrArg₂ (· * ·) (raw_opposite hg 0 0)
    (raw_opposite hg 1 1)) (raw_opposite hg 2 2)
  simp only [show low 0 = 1 by decide,show low 1 = 0 by decide,show low 2 = 0 by decide,
    show high 0 = 2 by decide,show high 1 = 2 by decide,show high 2 = 1 by decide,
    gap_at hg.1 (by decide : (0 : Fin 3) < 1) 0,
    gap_at hg.1 (by decide : (0 : Fin 3) < 2) 0,
    gap_at hg.1 (by decide : (1 : Fin 3) < 2) 0,
    gap_at (WholeSquareSixShiftShared.transposed hg).1 (by decide : (0 : Fin 3) < 1) 0,
    gap_at (WholeSquareSixShiftShared.transposed hg).1 (by decide : (0 : Fin 3) < 2) 0,
    gap_at (WholeSquareSixShiftShared.transposed hg).1 (by decide : (1 : Fin 3) < 2) 0,
    transpose] at h
  simp only [SixGaps.gapProduct,Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose,
    show indexPair 0 = (0,1) by decide,show indexPair 1 = (0,2) by decide,
    show indexPair 2 = (1,2) by decide,triple,Int.natCast_mul,diagonalProduct]
  linear_combination -h

private theorem shared_excess {g : Grid ℤ} (hg : g ∈ candidates) :
    (sharedEndpoint g : ℤ) * rowExcess g 0 1 = rowScale g 2 := by
  let a := rowScale g 0
  let b := rowScale g 1
  let d := rowScale g 2
  have p := Nat.lcm_pos (line_pos hg 0 0).1 (line_pos hg 1 0).1
  have hn : d.gcd (a.lcm b) * ((a.lcm b).lcm d / (a.lcm b)) = d := by
    apply Nat.eq_of_mul_eq_mul_right p
    rw [mul_assoc,Nat.div_mul_cancel (Nat.dvd_lcm_left ..),
      Nat.lcm_comm (a.lcm b) d,Nat.gcd_mul_lcm]
  unfold sharedEndpoint rowExcess rowPairLcm rowLCM lcm3
  rw [← Nat.lcm_assoc]
  exact_mod_cast hn

theorem corner_carrier {g : Grid ℤ} (hg : g ∈ candidates) :
    cornerCarrier g = shared g ^ 3 * opposite g 2 2 := by
  have r := shared_excess hg
  have c := shared_excess (WholeSquareSixShiftShared.transposed hg)
  change (sharedEndpoint (transpose g) : ℤ) * rowExcess (transpose g) 0 1 = colScale g 2 at c
  rw [cornerCarrier,cornerContent,←r,←c,opposite,show low 2 = 0 by decide,
    show high 2 = 1 by decide,opposite_core_defect hg (by decide) (by decide)]
  unfold shared cornerQuotients
  ring

def projection (g : Grid ℤ) (S : Finset ℕ) (n : ℤ) : ℤ :=
  selectedPart n (WholeSquareUncreditedGap.primes g S)

def gapInput (g : Grid ℤ) := contentLCM g^5 * repeated g^4 * diagonalProduct g

private theorem projected_pos (g : Grid ℤ) (S : Finset ℕ) (n : ℤ) : 0 < projection g S n := by
  unfold projection selectedPart
  apply Finset.prod_pos
  intro p h
  exact pow_pos (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _

private theorem projection_depth (g : Grid ℤ) (S : Finset ℕ) (n : ℤ)
    {p : ℕ} [Fact p.Prime] :
    padicValInt p (projection g S n) =
      if p ∈ WholeSquareUncreditedGap.primes g S then padicValInt p n else 0 :=
  WholeSquareUncreditedGap.selectedPart_depth n _ fun _ h =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1

private theorem remainder_pos {a : ℤ} (ha : 0 < a) (b : ℤ) : 0 < remainder a b := by
  have eq : remainder a b * (Int.gcd a b : ℤ) = a :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (eq.symm ▸ ha) (by positivity)

private theorem remainder_depth {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    {p : ℕ} [hp : Fact p.Prime] :
    padicValInt p (remainder a b) = padicValInt p a - padicValInt p b := by
  change padicValInt p (a / (Int.gcd a b : ℤ)) = _
  have g : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
  have lift : a / (Int.gcd a b : ℤ) = ((a.natAbs / a.natAbs.gcd b.natAbs : ℕ) : ℤ) := by
    rw [g, ← Int.natAbs_of_nonneg ha.le]
    norm_cast
  rw [lift, padicValInt.of_nat, ← Nat.factorization_def _ hp.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb),
    Finsupp.inf_apply, factorization_natAbs, factorization_natAbs]
  omega

private theorem eq_of_depth {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ (p : ℕ) [Fact p.Prime], padicValInt p a = padicValInt p b) : a = b := by
  have absEq : a.natAbs = b.natAbs := by
    apply Nat.factorization_inj (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb.ne')
    ext p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [factorization_natAbs,factorization_natAbs,h p]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Int.natAbs_of_nonneg ha.le).symm.trans
    ((congrArg (fun n : ℕ => (n : ℤ)) absEq).trans (Int.natAbs_of_nonneg hb.le))

private theorem common_factor (g : Grid ℤ) :
    (contentLCM g * repeated g)^6 * diagonalProduct g =
      (contentLCM g * repeated g^2) * gapInput g := by
  unfold gapInput
  ring

theorem after_content {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ} (hs : Eligible g S) :
    E g S = remainder (projection g S (gapInput g)) (remainingDeterminants g) := by
  let C := contentLCM g * repeated g^2
  let A := remainingDeterminants g
  let Y := gapInput g
  have d : determinantProduct g = C * A := determinant_product hg
  have h : SixGaps.gapProduct g = C * Y := (gap_product hg).trans (common_factor g)
  have dn : determinantProduct g ≠ 0 :=
    mul_ne_zero (RootDeterminant.det_pos_int hg.1).ne' (minor_pos_int hg.1).ne'
  have cn : C ≠ 0 := (mul_ne_zero_iff.mp (d ▸ dn)).1
  have an : A ≠ 0 := (mul_ne_zero_iff.mp (d ▸ dn)).2
  have yn : Y ≠ 0 := (mul_ne_zero_iff.mp (h ▸ (ResidualGapProduct.gapProduct_pos hg.1).ne')).2
  apply eq_of_depth (WholeSquareUncreditedGap.Q_pos hg.1 S) (remainder_pos (projected_pos g S Y) A)
  intro p hp
  rw [WholeSquareUncreditedGap.Q_eq hg.1 hs]
  change padicValInt p (remainder (projection g S (SixGaps.gapProduct g)) (determinantProduct g)) =
    padicValInt p (remainder (projection g S Y) A)
  rw [remainder_depth (projected_pos g S _) dn,remainder_depth (projected_pos g S Y) an,
    projection_depth,projection_depth,d,h,padicValInt.mul cn an,padicValInt.mul cn yn]
  split_ifs <;> omega

private theorem trim {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ} (hs : Eligible g S)
    {X Y : ℤ} (xn : X ≠ 0) (fac : gapInput g = X * Y) :
    remainder (E g S) X = remainder (projection g S Y) (remainingDeterminants g) := by
  let A := remainingDeterminants g
  have an : A ≠ 0 := by
    have d := mul_ne_zero (RootDeterminant.det_pos_int hg.1).ne' (minor_pos_int hg.1).ne'
    change determinantProduct g ≠ 0 at d
    rw [determinant_product hg] at d
    exact (mul_ne_zero_iff.mp d).2
  have yn : Y ≠ 0 := by
    have h := (ResidualGapProduct.gapProduct_pos hg.1).ne'
    rw [gap_product hg,common_factor,fac] at h
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).2
  apply eq_of_depth (remainder_pos (WholeSquareUncreditedGap.Q_pos hg.1 S) X)
    (remainder_pos (projected_pos g S Y) A)
  intro p hp
  rw [remainder_depth (WholeSquareUncreditedGap.Q_pos hg.1 S) xn,after_content hg hs,
    remainder_depth (projected_pos g S _) an,remainder_depth (projected_pos g S Y) an,
    projection_depth,projection_depth,fac,padicValInt.mul xn yn]
  split_ifs <;> omega

private theorem shared_dvd_content (g : Grid ℤ) : shared g ∣ cornerContent g := by
  unfold shared cornerContent sharedEndpoint
  apply mul_dvd_mul
  · exact_mod_cast Nat.gcd_dvd_left (rowScale g 2) (rowPairLcm g 0 1)
  · change ((rowScale (transpose g) 2).gcd (rowPairLcm (transpose g) 0 1) : ℤ) ∣
      (rowScale (transpose g) 2 : ℤ)
    exact_mod_cast Nat.gcd_dvd_left (rowScale (transpose g) 2) (rowPairLcm (transpose g) 0 1)

private theorem content_dvd_lcm (g : Grid ℤ) : cornerContent g ∣ contentLCM g := by
  unfold cornerContent contentLCM rowLCM colLCM
  apply mul_dvd_mul <;> exact_mod_cast dvd_lcm _ 2

/-- After charging the opposite carrier, the two remaining opposite minors
can be taken on either diagonal of their two-by-two subtable. -/
theorem after_opposite {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ} (hs : Eligible g S) :
    remainder (E g S) (cornerCarrier g) =
      remainder (projection g S
        (contentLCM g^2 * repeated g^4 * (contentLCM g / shared g)^3 *
          opposite g 0 0 * opposite g 1 1)) (remainingDeterminants g) := by
  have ap : 0 < (rowScale g 2 : ℤ) := by exact_mod_cast (line_pos hg 2 2).1
  have bp : 0 < (colScale g 2 : ℤ) := by exact_mod_cast (line_pos hg 2 2).2.1
  have rp : 0 < (rowGapQuotient g 0 1 : ℤ) := by
    exact_mod_cast (normalized_gap_eq hg (by decide : (0 : Fin 3) < 1)).1
  have cp : 0 < (rowGapQuotient (transpose g) 0 1 : ℤ) := by
    exact_mod_cast (normalized_gap_eq (WholeSquareSixShiftShared.transposed hg)
      (by decide : (0 : Fin 3) < 1)).1
  have xp : 0 < cornerCarrier g := by unfold cornerCarrier cornerContent cornerQuotients; positivity
  apply trim hg hs xp.ne'
  have eq : contentLCM g / shared g * shared g = contentLCM g :=
    Int.ediv_mul_cancel ((shared_dvd_content g).trans (content_dvd_lcm g))
  calc
    gapInput g = contentLCM g^2 * repeated g^4 *
        (contentLCM g / shared g * shared g)^3 * diagonalProduct g := by
      rw [eq,gapInput]; ring
    _ = _ := by rw [corner_carrier hg,diagonalProduct]; ring

/-- The companion charge uses just the actual corner line contents. -/
theorem after_corner_content {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ} (hs : Eligible g S) :
    remainder (E g S) (cornerContent g^3) =
      remainder (projection g S
        (contentLCM g^2 * repeated g^4 * (contentLCM g / cornerContent g)^3 *
          diagonalProduct g)) (remainingDeterminants g) := by
  have ap : 0 < (rowScale g 2 : ℤ) := by exact_mod_cast (line_pos hg 2 2).1
  have bp : 0 < (colScale g 2 : ℤ) := by exact_mod_cast (line_pos hg 2 2).2.1
  have up : 0 < cornerContent g := mul_pos ap bp
  apply trim hg hs (pow_ne_zero _ up.ne')
  have eq : contentLCM g / cornerContent g * cornerContent g = contentLCM g :=
    Int.ediv_mul_cancel (content_dvd_lcm g)
  calc
    gapInput g = contentLCM g^2 * repeated g^4 *
        (contentLCM g / cornerContent g * cornerContent g)^3 * diagonalProduct g := by
      rw [eq,gapInput]; ring
    _ = _ := by ring

/-- A cubic bound on the uncharged cofactor has to control this remaining
quotient, which still grows at least linearly with the largest root. -/
theorem corner_remainder_floor {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ} (hs : Eligible g S) :
    4 * g 2 2 * core g 2 2 ^ 3 < remainder (E g S) (cornerContent g^3) := by
  let U := cornerContent g
  let R := remainder (E g S) (U^3)
  have up : 0 < U := mul_pos (by exact_mod_cast (line_pos hg 2 2).1)
    (by exact_mod_cast (line_pos hg 2 2).2.1)
  have ru := remainder_pos (WholeSquareUncreditedGap.Q_pos hg.1 S) (U^3)
  have ez : E g S ≤ R * U^3 := by
    calc
      _ = R * (Int.gcd (E g S) (U^3) : ℤ) :=
        (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Int.le_of_dvd (pow_pos up _) (Int.gcd_dvd_right _ _)) ru.le
  apply lt_of_mul_lt_mul_right (a := U^3) _ (pow_nonneg up.le _)
  calc
    (4 * g 2 2 * core g 2 2^3) * U^3 = 4 * (g 2 2)^4 := by
      nth_rw 1 [cell hg 2 2]
      rw [cell hg 2 2]
      unfold U cornerContent
      ring
    _ < _ := (WholeSquareQuarticCofactor.quartic_floor hg.1 hg.2 hs).trans_le ez

/-- The factor omitted when the entire opposite carrier is provisionally
charged is exactly its own remainder against the cofactor. -/
theorem corner_cap_iff {g : Grid ℤ} (hg : g ∈ candidates) (S : Finset ℕ) (K : ℤ) :
    E g S ≤ K * g 2 2^3 ↔
      cornerQuotients g * remainder (E g S) (cornerCarrier g) ≤
        K * core g 2 2^3 * remainder (cornerCarrier g) (E g S) := by
  let X := cornerCarrier g
  let U := cornerContent g
  let Q := remainder X (E g S)
  let R := remainder (E g S) X
  have up : 0 < U := mul_pos (by exact_mod_cast (line_pos hg 2 2).1)
    (by exact_mod_cast (line_pos hg 2 2).2.1)
  have ap : 0 < (rowGapQuotient g 0 1 : ℤ) := by
    exact_mod_cast (normalized_gap_eq hg (by decide : (0 : Fin 3) < 1)).1
  have bp : 0 < (rowGapQuotient (transpose g) 0 1 : ℤ) := by
    exact_mod_cast (normalized_gap_eq (WholeSquareSixShiftShared.transposed hg)
      (by decide : (0 : Fin 3) < 1)).1
  have xp : 0 < X := mul_pos (pow_pos up 3) (mul_pos ap bp)
  have qpos : 0 < Q := remainder_pos xp _
  have fact₁ : R * (Int.gcd (E g S) X : ℤ) = E g S :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have fact₂ : Q * (Int.gcd (E g S) X : ℤ) = X := by
    rw [Int.gcd_comm]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h : E g S * Q = R * X := by
    calc
      _ = (R * (Int.gcd (E g S) X : ℤ)) * Q := congrArg (· * Q) fact₁.symm
      _ = R * (Q * (Int.gcd (E g S) X : ℤ)) := by ring
      _ = _ := congrArg (R * ·) fact₂
  change _ ↔ cornerQuotients g * R ≤ K * core g 2 2^3 * Q
  rw [← mul_le_mul_iff_left₀ qpos,h]
  have z : g 2 2 = U * core g 2 2 := cell hg 2 2
  rw [z,show X = U^3 * cornerQuotients g from rfl]
  rw [show R * (U^3 * cornerQuotients g) = (cornerQuotients g * R) * U^3 by ring,
    show K * (U * core g 2 2)^3 * Q = (K * core g 2 2^3 * Q) * U^3 by ring,
    mul_le_mul_iff_left₀ (pow_pos up 3)]

theorem opposite_remainder_floor {g : Grid ℤ} (hg : g ∈ candidates) {S : Finset ℕ}
    (hs : Eligible g S) :
    4 * g 2 2 * core g 2 2^3 * remainder (cornerCarrier g) (E g S) <
      cornerQuotients g * remainder (E g S) (cornerCarrier g) := by
  apply lt_of_not_ge
  intro h
  have cap := (corner_cap_iff hg S (4 * g 2 2)).mpr h
  have e := WholeSquareQuarticCofactor.quartic_floor hg.1 hg.2 hs
  exact e.not_ge (cap.trans_eq (by ring))

-- A fourth-order truncation of (1+27t)^(1/3) gives an integral
-- certificate of the 7-adic example at a precision beyond the six-gap depth.
private def approximation (t : ℤ) := 1 + 9*t - 81*t^2 + 1215*t^3 - 21870*t^4

private def bottom (j : Fin 3) : ℤ := if j = 0 then 1 else if j = 1 then 7 else -8

def localRoots (i j : Fin 3) : ℤ :=
  (if i = 0 then 7 * approximation (7^6 * (bottom j^3 - 1))
   else if i = 1 then approximation (7^9 * (bottom j^3 - 1))
   else 3 * 7^3 * bottom j) % 7^31

theorem local_additive (i j : Fin 3) :
    (7:ℤ)^31 ∣ localRoots i j^3 + localRoots 0 0^3 - localRoots i 0^3 - localRoots 0 j^3 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem local_content :
    ((7:ℤ) ∣ shared localRoots ∧ ¬ (7:ℤ)^2 ∣ shared localRoots) ∧
      (7^2 ∣ rowExcess localRoots 0 1 ∧ ¬ 7^3 ∣ rowExcess localRoots 0 1) ∧
      (∀ j, (7:ℤ)^6 ∣ opposite localRoots 2 j ∧ ¬ (7:ℤ)^7 ∣ opposite localRoots 2 j) ∧
      (∀ j, ¬ (7:ℤ) ∣ opposite localRoots 0 j ∧ ¬ (7:ℤ) ∣ opposite localRoots 1 j) := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro j
    fin_cases j <;> decide +kernel
  · intro j
    fin_cases j <;> decide +kernel

theorem local_credits :
    (7:ℤ)^30 ∣ SixGaps.gapProduct localRoots ∧ ¬ (7:ℤ)^31 ∣ SixGaps.gapProduct localRoots ∧
      (7:ℤ)^16 ∣ (Matrix.of localRoots).det ∧ (7:ℤ)^16 ∣ minor localRoots := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · have eq := Matrix.det_fin_three (Matrix.of localRoots)
    rw [eq]
    decide +kernel
  · decide +kernel

#print axioms opposite_rank_one
#print axioms opposite_product
#print axioms repeated_pair_contents
#print axioms determinant_product
#print axioms gap_product
#print axioms corner_carrier
#print axioms after_content
#print axioms after_opposite
#print axioms after_corner_content
#print axioms corner_remainder_floor
#print axioms corner_cap_iff
#print axioms opposite_remainder_floor

#print axioms ordered
#print axioms line_pos
#print axioms cell
#print axioms dvd_lcm
#print axioms lcm_dvd_triple
#print axioms triple_eq
#print axioms primitive_axis
#print axioms repeated_axis
#print axioms other_contents
#print axioms total_factor
#print axioms determinant_factor
#print axioms minor_factor
#print axioms gap_at
#print axioms raw_opposite
#print axioms shared_excess
#print axioms projected_pos
#print axioms projection_depth
#print axioms remainder_pos
#print axioms remainder_depth
#print axioms eq_of_depth
#print axioms common_factor
#print axioms trim
#print axioms shared_dvd_content
#print axioms content_dvd_lcm
#print axioms local_additive
#print axioms local_content
#print axioms local_credits

end OMA.SemiMagicCubes.WholeSquareCoreCofactorJoint
