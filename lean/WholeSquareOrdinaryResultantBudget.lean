import WholeSquareBinaryReadouts
import WholeSquareSparseNumerator
import WholeSquareOrdinaryTransversalsLocal
import WholeSquareOmittedGapLocal

/-! The ordinary parity resultant and its exact relation to the numerator budget. -/
namespace OMA.SemiMagicCubes.WholeSquareOrdinaryResultantBudget

open ResearchClaims WholeSquareMixedMinor WholeSquareOrdinaryTransversals
open WholeSquarePairContentHeight (rootSteps)
open WholeSquareQuarticNumerator (numerator numerator_floor)
open WholeSquareQuarticNumeratorWidth (uncovered)
open WholeSquareMomentNumerator (uncovered_depth)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)
open scoped BigOperators

/-- Sign convention: each factor is an odd sum minus an even sum. -/
def crossResultant (g : Grid ℤ) := ∏ i : Fin 3, ∏ j : Fin 3, (odd g j-even g i)

def linearEvaluation (g : Grid ℤ) (i : Fin 3) :=
  minor g*(odd g 2-even g i)+constant g

theorem resultant_linear (g : Grid ℤ) :
    crossResultant g = ∏ i : Fin 3, linearEvaluation g i := by
  apply Finset.prod_congr rfl
  intro i _
  exact cross_product_at g i

/-- The centered parity cubics eliminate to a binary cubic expression
in the two coefficients of their difference. -/
theorem centered_resultant {g : Grid ℤ} {r : ℤ}
    (hr : WholeSquareCofactorCenterCRT.total g=3*r) :
    let x := fun i => even g i-r
    let K := minor g
    let A := K*(odd g 2-r)+constant g
    crossResultant g = A^3+A*K^2*(x 0*x 1+x 0*x 2+x 1*x 2)-K^3*(x 0*x 1*x 2) := by
  dsimp only
  let x := fun i => even g i-r
  let K := minor g
  let A := K*(odd g 2-r)+constant g
  have t : x 0+x 1+x 2=0 := by
    have e := (WholeSquareParityNumerator.parity_sum true g).trans hr
    change even g 0+even g 1+even g 2=3*r at e
    dsimp [x]
    linarith only [e]
  have at_i (i : Fin 3) : linearEvaluation g i=A-K*x i := by
    dsimp [linearEvaluation,A,K,x]
    ring
  change _ = A^3+A*K^2*(x 0*x 1+x 0*x 2+x 1*x 2)-K^3*(x 0*x 1*x 2)
  rw [resultant_linear,Fin.prod_univ_three,at_i,at_i,at_i]
  linear_combination -(A^2*K)*t

/-- Removing the common pencil content removes its cube all at once.
At a prime of the reduced slope the remaining resultant is a unit. -/
theorem primitive_resultant {g : Grid ℤ} {h k b : ℤ}
    (hk : minor g=h*k) (hb : constant g=h*b) (cop : IsCoprime k b) :
    let R₀ := ∏ i : Fin 3, (k*(odd g 2-even g i)+b)
    crossResultant g=h^3*R₀ ∧ ∀ p : ℕ, p.Prime → (p:ℤ)∣k → ¬ (p:ℤ)∣R₀ := by
  dsimp only
  constructor
  · rw [resultant_linear,Fin.prod_univ_three,Fin.prod_univ_three]
    simp only [linearEvaluation,hk,hb]
    ring
  · intro p pp pk pd
    have prime := Nat.prime_iff_prime_int.mp pp
    rw [Fin.prod_univ_three] at pd
    have unit (i : Fin 3) : ¬ (p:ℤ)∣k*(odd g 2-even g i)+b := by
      intro h
      have pb : (p:ℤ)∣b := by
        have d := dvd_sub h (pk.mul_right (odd g 2-even g i))
        rwa [show k*(odd g 2-even g i)+b-k*(odd g 2-even g i)=b by ring] at d
      obtain ⟨x,y,bez⟩ := cop
      have pone : (p:ℤ)∣1 := bez ▸ dvd_add (pk.mul_left x) (pb.mul_left y)
      exact prime.not_isUnit (isUnit_iff_dvd_one.mpr pone)
    rcases (prime.dvd_mul.mp pd) with h|h
    · rcases (prime.dvd_mul.mp h) with h|h
      · exact unit 0 h
      · exact unit 1 h
    · exact unit 2 h

/-- The three evaluations of the linear difference of the cubics factor
as the nine physical mixed root differences. -/
theorem linear_factors (g : Grid ℤ) :
    let a := m g 0 0
    let b := m g 0 1
    let c := m g 1 0
    let d := m g 1 1
    linearEvaluation g 0 = a*d*(a+b+c+d) ∧
    linearEvaluation g 1 = b*(a+c)*(c+d) ∧
    linearEvaluation g 2 = c*(a+b)*(b+d) := by
  dsimp only
  constructor
  · simp [linearEvaluation,minor,constant,mixedSpan,even,odd,ordinary,m,Matrix.cons_val_two]
    ring
  constructor
  · simp [linearEvaluation,minor,constant,mixedSpan,even,odd,ordinary,m,Matrix.cons_val_two]
    ring
  · simp [linearEvaluation,minor,constant,mixedSpan,even,odd,ordinary,m,Matrix.cons_val_two]
    ring

theorem resultant_factors (g : Grid ℤ) :
    let a := m g 0 0
    let b := m g 0 1
    let c := m g 1 0
    let d := m g 1 1
    crossResultant g =
      (a*d*(a+b+c+d))*(b*(a+c)*(c+d))*(c*(a+b)*(b+d)) := by
  obtain ⟨e0,e1,e2⟩ := linear_factors g
  rw [resultant_linear,Fin.prod_univ_three,e0,e1,e2]

/-- The factor arrangement identifies the exact common linear content. -/
theorem cross_table (g : Grid ℤ) (i j : Fin 3) :
    let a := m g 0 0
    let b := m g 0 1
    let c := m g 1 0
    let d := m g 1 1
    odd g j-even g i =
      (![![d,a,a+b+c+d],![-(a+c),-(c+d),b],![-(a+b),-(b+d),c]] : Grid ℤ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [even,odd,ordinary,m,Matrix.cons_val_two] <;> ring

theorem common_content_iff (g : Grid ℤ) (q : ℤ) :
    (∀ i j, q∣odd g j-even g i) ↔
      q∣m g 0 0 ∧ q∣m g 0 1 ∧ q∣m g 1 0 ∧ q∣m g 1 1 := by
  have t (i j : Fin 3) := cross_table g i j
  constructor
  · intro h
    exact ⟨by simpa [t 0 1] using h 0 1,by simpa [t 1 2] using h 1 2,
      by simpa [t 2 2] using h 2 2,by simpa [t 0 0] using h 0 0⟩
  · rintro ⟨a,b,c,d⟩ i j
    rw [t i j]
    fin_cases i <;> fin_cases j
    · exact d
    · exact a
    · exact dvd_add (dvd_add (dvd_add a b) c) d
    · exact dvd_neg.mpr (dvd_add a c)
    · exact dvd_neg.mpr (dvd_add c d)
    · exact b
    · exact dvd_neg.mpr (dvd_add a b)
    · exact dvd_neg.mpr (dvd_add b d)
    · exact c

private theorem adjacent_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    0 < m g i j := by
  exact mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
    (hg.2.2.1 i.castSucc j.castSucc_lt_succ) (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])

/-- The factors are bounded by the outer mixed root difference. -/
theorem resultant_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < crossResultant g ∧ crossResultant g < (g 2 2)^9 := by
  let a := m g 0 0
  let b := m g 0 1
  let c := m g 1 0
  let d := m g 1 1
  let S := a+b+c+d
  have ap : 0<a := adjacent_pos hg 0 0
  have bp : 0<b := adjacent_pos hg 0 1
  have cp : 0<c := adjacent_pos hg 1 0
  have dp : 0<d := adjacent_pos hg 1 1
  have Spos : 0<S := by dsimp [S]; omega
  have identity : S=g 0 2+g 2 0-g 0 0-g 2 2 := by dsimp [S,a,b,c,d,m]; ring
  have SZ : S<g 2 2 := by
    rw [identity]
    linarith only [hg.2.1 0 0,hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide),
      hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  rw [resultant_factors]
  change 0<(a*d*S)*(b*(a+c)*(c+d))*(c*(a+b)*(b+d)) ∧ _ 
  constructor
  · positivity
  · calc
      _ ≤ (S*S*S)*(S*S*S)*(S*S*S) := by
        have as : a≤S := by dsimp [S]; omega
        have bs : b≤S := by dsimp [S]; omega
        have cs : c≤S := by dsimp [S]; omega
        have ds : d≤S := by dsimp [S]; omega
        have ac : a+c≤S := by dsimp [S]; omega
        have cd : c+d≤S := by dsimp [S]; omega
        have ab : a+b≤S := by dsimp [S]; omega
        have bd : b+d≤S := by dsimp [S]; omega
        gcongr
      _ = S^9 := by ring
      _ < _ := pow_lt_pow_left₀ SZ Spos.le (by decide : 9≠0)

/-- Every common divisor of the coefficients of the linear pencil
already occurs cubed in the resultant. -/
theorem pencil_content {g : Grid ℤ} {h : ℤ}
    (hk : h∣minor g) (hc : h∣constant g) : h^3∣crossResultant g := by
  have hL (i : Fin 3) : h∣linearEvaluation g i :=
    dvd_add (hk.mul_right _) hc
  rw [resultant_linear,Fin.prod_univ_three,pow_succ,pow_two]
  exact mul_dvd_mul (mul_dvd_mul (hL 0) (hL 1)) (hL 2)

private theorem num_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < numerator g 1 := by
  have h := numerator_floor hg (by decide : (0:ℤ)<1)
  simpa only [one_mul] using (sq_nonneg _).trans_lt h

/-- At each prime the least exponent in a squared carrier is the deficiency
after removing both determinants and rounding the step credit down. -/
theorem squared_cover_iff {g : Grid ℤ} (hg : SortedRootGrid g) {V : ℤ} (hv : V ≠ 0) :
    numerator g 1 ∣ V^2 ↔ ∀ (p : ℕ) [Fact p.Prime],
      padicValInt p (SixGaps.gapProduct g) -
        (padicValInt p (minor g)+padicValInt p (Matrix.of g).det+padicValInt p (rootSteps g)/2)
        ≤ padicValInt p V := by
  have np := num_pos hg
  rw [← Int.natAbs_dvd_natAbs,
    ← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr np.ne')
      (Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hv))]
  have prime_case (p : ℕ) [Fact p.Prime] :
    (numerator g 1).natAbs.factorization p ≤ (V^2).natAbs.factorization p ↔
      padicValInt p (SixGaps.gapProduct g) -
        (padicValInt p (minor g)+padicValInt p (Matrix.of g).det+padicValInt p (rootSteps g)/2)
          ≤ padicValInt p V := by
    rw [factorization_natAbs,factorization_natAbs,padicValInt_pow hv,
      WholeSquareQuarticNumerator.numerator_depth hg p (by decide : (0:ℤ)<1)]
    simp only [padicValInt.one,zero_add]
    omega
  constructor
  · intro h p f
    exact (prime_case p).mp (h p)
  · intro h p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      exact (prime_case p).mpr (h p)
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

private noncomputable def carrierExponents (g : Grid ℤ) : ℕ →₀ ℕ :=
  (numerator g 1).natAbs.factorization.mapRange (fun e => (e+1)/2) (by decide)

private theorem exponents_le (g : Grid ℤ) :
    carrierExponents g ≤ (numerator g 1).natAbs.factorization := by
  intro p
  simp only [carrierExponents,Finsupp.mapRange_apply]
  omega

/-- The least positive integer whose square is divisible by the numerator. -/
noncomputable def leastCarrier (g : Grid ℤ) : ℕ :=
  (carrierExponents g).prod (· ^ ·)

theorem least_carrier_pos (g : Grid ℤ) : 0 < leastCarrier g := by
  apply Nat.pos_of_ne_zero
  unfold leastCarrier
  exact Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono (exponents_le g) hp)).ne_zero

theorem least_carrier_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    (leastCarrier g).factorization p =
      padicValInt p (SixGaps.gapProduct g) -
        (padicValInt p (minor g)+padicValInt p (Matrix.of g).det+padicValInt p (rootSteps g)/2) := by
  rw [leastCarrier,Nat.factorization_prod_pow_eq_self_of_le_factorization (exponents_le g)]
  simp only [carrierExponents,Finsupp.mapRange_apply,factorization_natAbs]
  rw [WholeSquareQuarticNumerator.numerator_depth hg p (by decide : (0:ℤ)<1)]
  simp only [padicValInt.one,zero_add]
  omega

theorem least_carrier_iff {g : Grid ℤ} (hg : SortedRootGrid g) {V : ℤ} (hv : V≠0) :
    numerator g 1∣V^2 ↔ (leastCarrier g:ℤ)∣V := by
  rw [squared_cover_iff hg hv,←Int.natAbs_dvd_natAbs]
  change _ ↔ leastCarrier g ∣ V.natAbs
  rw [←Nat.factorization_le_iff_dvd (least_carrier_pos g).ne' (Int.natAbs_ne_zero.mpr hv)]
  constructor
  · intro h p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      rw [least_carrier_depth hg p,factorization_natAbs]
      exact h p
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  · intro h p hp
    have e := h p
    rw [least_carrier_depth hg p,factorization_natAbs] at e
    exact e

theorem least_carrier_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(g 2 2)^4 < (leastCarrier g:ℤ) := by
  have pos : 0<(leastCarrier g:ℤ) := by exact_mod_cast least_carrier_pos g
  have d := (least_carrier_iff hg pos.ne').mpr (dvd_refl _)
  have f := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at f
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (f.trans_le (Int.le_of_dvd (pow_pos pos 2) d))

/-- The cheapest supplementary integer for an existing reading is its
exact missing part in the least carrier. -/
theorem supplement_iff {g : Grid ℤ} (hg : SortedRootGrid g) {V W : ℤ}
    (hv : V≠0) (hw : W≠0) :
    numerator g 1 ∣ (V*W)^2 ↔
      WholeSquareGapRemainder.remainder (leastCarrier g:ℤ) V ∣ W := by
  let H : ℤ := leastCarrier g
  have hp : 0<H := by dsimp [H]; exact_mod_cast least_carrier_pos g
  rw [least_carrier_iff hg (mul_ne_zero hv hw)]
  change H∣V*W ↔ WholeSquareGapRemainder.remainder H V∣W
  constructor
  · exact WholeSquareGapRemainder.complementary_dvd hp
  · intro w
    have d := Int.gcd_dvd_right H V
    have eq : WholeSquareGapRemainder.remainder H V*(Int.gcd H V:ℤ)=H :=
      Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    rw [←eq,mul_comm (WholeSquareGapRemainder.remainder H V)]
    exact mul_dvd_mul d w

/-- An arithmetic power formulation of any rational saving below degree four. -/
theorem cutoff_of_least_power {g : Grid ℤ} (hg : SortedRootGrid g)
    {n e : ℕ} (hn : 0<n) (he : e≤4*n) {B : ℤ}
    (h : (leastCarrier g:ℤ)^n≤B*(g 2 2)^e) :
    4^n*(g 2 2)^(4*n-e)<B := by
  let Z := g 2 2
  have p := pow_lt_pow_left₀ (least_carrier_floor hg) (by positivity : 0≤4*Z^4) hn.ne'
  have large := p.trans_le h
  change (4*Z^4)^n<B*Z^e at large
  rw [mul_pow,←pow_mul,←Nat.sub_add_cancel he,pow_add,←mul_assoc] at large
  exact lt_of_mul_lt_mul_right large (pow_nonneg (hg.2.1 2 2).le _)

/-- When all six readings coincide, the linear content pays two
copies of the depth in the mixed minor and one in the root determinant. -/
theorem common_determinant_credit {n : ℕ} {g : Grid ℤ}
    (h : ∀ i j, (n:ℤ)∣odd g j-even g i) :
    (n:ℤ)^2∣minor g ∧ (n:ℤ)∣(Matrix.of g).det := by
  obtain ⟨a,b,c,d⟩ := (common_content_iff g (n:ℤ)).mp h
  constructor
  · unfold minor
    rw [pow_two]
    exact dvd_sub (mul_dvd_mul a d) (mul_dvd_mul b c)
  · let f : Grid (ZMod n) := fun i j => g i j
    have read (i j : Fin 2) (e : (n:ℤ)∣m g i j) : m f i j=0 := by
      simpa only [m,Int.cast_add,Int.cast_sub,f] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (m g i j) n).mpr e
    have h00 := read 0 0 a
    have h01 := read 0 1 b
    have h10 := read 1 0 c
    have h11 := read 1 1 d
    change f 0 1+f 1 0-f 0 0-f 1 1=0 at h00
    change f 0 2+f 1 1-f 0 1-f 1 2=0 at h01
    change f 1 1+f 2 0-f 1 0-f 2 1=0 at h10
    change f 1 2+f 2 1-f 1 1-f 2 2=0 at h11
    have a11 : f 1 1=f 0 1+f 1 0-f 0 0 := by linear_combination -h00
    have a12 : f 1 2=f 0 2+f 1 0-f 0 0 := by linear_combination -h00-h01
    have a21 : f 2 1=f 0 1+f 2 0-f 0 0 := by linear_combination -h00-h10
    have a22 : f 2 2=f 0 2+f 2 0-f 0 0 := by linear_combination -h00-h01-h10-h11
    have det : (Matrix.of f).det=0 := by
      simp only [Matrix.det_fin_three,Matrix.of_apply]
      rw [a11,a12,a21,a22]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp (by
      simpa only [Matrix.det_fin_three,Matrix.of_apply,Int.cast_mul,Int.cast_add,Int.cast_sub,f] using det)

theorem fully_balanced_cover {p s : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (h : ∀ i j, (p:ℤ)^s∣odd g j-even g i)
    (hΔ : padicValInt p (SixGaps.gapProduct g)≤6*s)
    (hJ : 6*s≤padicValInt p (rootSteps g)) :
    ¬ (p:ℤ)∣numerator g 1 := by
  have hh (i j : Fin 3) : ((p^s:ℕ):ℤ)∣odd g j-even g i := by
    simpa only [Nat.cast_pow] using h i j
  obtain ⟨K,D⟩ := common_determinant_credit hh
  have kd : (p:ℤ)^(2*s)∣minor g := by
    rw [Nat.mul_comm,pow_mul]
    simpa only [Nat.cast_pow] using K
  have dd : (p:ℤ)^s∣(Matrix.of g).det := by simpa only [Nat.cast_pow] using D
  have k := ((padicValInt_dvd_iff (p:=p) _ _).mp kd).resolve_left (minor_pos_int hg).ne'
  have d := ((padicValInt_dvd_iff (p:=p) _ _).mp dd).resolve_left (RootDeterminant.det_pos_int hg).ne'
  have v := WholeSquareQuarticNumerator.numerator_depth hg p (by decide : (0:ℤ)<1)
  simp only [padicValInt.one,zero_add] at v
  intro pd
  have dep := ((padicValInt_dvd_iff (p:=p) 1 _).mp (by simpa using pd)).resolve_left (num_pos hg).ne'
  omega

/-- A joint carrier and residual estimate of total exponent below eight
gives an explicit height cutoff. -/
theorem cutoff_of_joint_budget {g : Grid ℤ} (hg : SortedRootGrid g) {V B : ℤ}
    (vd : V≠0) {e : ℕ} (he : e≤8) (upper : V^2*uncovered g V≤B*(g 2 2)^e) :
    16*(g 2 2)^(8-e)<B := by
  let Z := g 2 2
  let N := numerator g 1
  let R := uncovered g V
  let d : ℤ := Int.gcd N (V^2)
  have f := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at f
  have eq : R*d=N := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have rp : 0 < R := (WholeSquareQuarticNumeratorWidth.uncovered_dvd hg V).1
  have le : N≤V^2*R := calc
    _ = R*d := eq.symm
    _ ≤ R*(V^2) := mul_le_mul_of_nonneg_left
      (Int.le_of_dvd (sq_pos_of_ne_zero vd) (Int.gcd_dvd_right _ _)) rp.le
    _ = _ := mul_comm _ _
  have showPow : (4*Z^4)^2 = (16*Z^(8-e))*Z^e := by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel he]
    ring
  have gt := f.trans_le (le.trans upper)
  change (4*Z^4)^2 < B*Z^e at gt
  rw [showPow] at gt
  exact lt_of_mul_lt_mul_right gt (pow_nonneg (hg.2.1 2 2).le _)

section Local

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "P" => ℤ_[13]
local notation "F" => ZMod 13
local notation "read" => WholeSquareOrdinaryTransversalsLocal.total
local notation "step" => WholeSquareOmittedGapLocal.step
local notation "red" => PadicInt.toZMod

/-- False selects a binary permutation, true the three-phase frame. -/
def phaseSeed (frame : Bool) : Grid F :=
  if frame then WholeSquareCofactorStepPhase.phase 3
  else fun i j => if i=j then 3 else 1

def localValues (s : ℕ) : Grid ℤ :=
  fun i j => 1+(13:ℤ)^s*WholeSquareSparseNumerator.index i j

def centeredProduct {A : Type} [CommRing A] (g : Grid A) (b : Bool) :=
  ∏ i : Fin 3, (3*read g b i-∑ j, ∑ k, g j k)

private theorem red_unit {x : P} (h : red x≠0) : IsUnit x := by
  by_contra hu
  have dv := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hu)
  apply h
  rwa [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

private theorem unit_val {x : P} (u : IsUnit x) : x.valuation=0 := by
  by_contra h
  have e := (PadicInt.mem_span_pow_iff_le_valuation x u.ne_zero 1).2 (by omega)
  rw [pow_one,←PadicInt.maximalIdeal_eq_span_p,←PadicInt.ker_toZMod,RingHom.mem_ker] at e
  exact (u.map red).ne_zero e

private theorem product_val {ι : Type*} (S : Finset ι) (f : ι → P)
    (fn : ∀ i∈S, f i≠0) :
    (∏ i ∈ S, f i)≠0 ∧ (∏ i ∈ S, f i).valuation=∑ i ∈ S, (f i).valuation := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have an := fn a (Finset.mem_insert_self _ _)
    obtain ⟨sn,sv⟩ := ih (fun i pi => fn i (Finset.mem_insert_of_mem pi))
    rw [Finset.prod_insert ha,Finset.sum_insert ha,PadicInt.valuation_mul an sn,sv]
    exact ⟨mul_ne_zero an sn,rfl⟩

private theorem cube_gap_depth (s : ℕ) {i j k l : Fin 3} (ne : (i,j)≠(k,l)) :
    let v : P := (localValues s i j : P)-(localValues s k l : P)
    v≠0 ∧ v.valuation=s := by
  let c : ℤ := WholeSquareSparseNumerator.index i j-WholeSquareSparseNumerator.index k l
  have check : ∀ i j k l : Fin 3, (i,j)≠(k,l) →
      ((WholeSquareSparseNumerator.index i j-WholeSquareSparseNumerator.index k l : ℤ) : F)≠0 := by
    decide +kernel
  have u : IsUnit (c:P) := red_unit (by rw [map_intCast]; exact check i j k l ne)
  have ex : (localValues s i j : P)-(localValues s k l : P)=(13:P)^s*(c:P) := by
    simp only [localValues,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_pow,Int.cast_ofNat,c,Int.cast_sub]
    ring
  have p0 : (13:P)≠0 := by exact_mod_cast (by decide : (13:ℤ)≠0)
  rw [ex]
  refine ⟨mul_ne_zero (pow_ne_zero _ p0) u.ne_zero,?_⟩
  have pv : (13:P).valuation=1 := PadicInt.valuation_p (p:=13)
  rw [PadicInt.valuation_mul (pow_ne_zero _ p0) u.ne_zero,PadicInt.valuation_pow,
    pv,unit_val u,mul_one,add_zero]

private theorem phase_pair {s : ℕ} {frame : Bool} {g : Grid P}
    (cube : ∀ i j, g i j^3=(localValues s i j:P))
    (res : ∀ i j, red (g i j)=phaseSeed frame i j)
    {i j k l : Fin 3} (ne : (i,j)≠(k,l)) :
    g i j-g k l≠0 ∧ (g i j-g k l).valuation=
      if phaseSeed frame i j=phaseSeed frame k l then s else 0 := by
  let a := g i j
  let b := g k l
  let c := a^2+a*b+b^2
  have q : (a-b)*c=(localValues s i j:P)-(localValues s k l:P) := by
    rw [←cube,←cube]
    dsimp [a,b,c]
    ring
  obtain ⟨nz,v⟩ := cube_gap_depth s ne
  have an := left_ne_zero_of_mul (q ▸ nz)
  by_cases same : phaseSeed frame i j=phaseSeed frame k l
  · have cert : ∀ t i j, (3:F)*phaseSeed t i j^2 ≠ 0 := by decide +kernel
    have rd : red c=(3:F)*phaseSeed frame i j^2 := by
      simp only [c,a,b,map_add,map_mul,map_pow,res,←same]
      ring
    have u := red_unit (rd ▸ cert frame i j)
    have e := congrArg PadicInt.valuation q
    rw [PadicInt.valuation_mul an u.ne_zero,unit_val u,add_zero,v] at e
    exact ⟨an,by simpa only [if_pos same] using e⟩
  · have u : IsUnit (a-b) := red_unit (by simpa only [a,b,map_sub,res,sub_ne_zero] using same)
    exact ⟨an,by simpa only [if_neg same] using unit_val u⟩

/-- Local exact cubed values with either a permutation phase or a full
three-phase frame. The raw resultant and both determinants are units,
while the six gaps give 6s of depth and the entire weight pays only 6s. -/
theorem unit_resultant_models (frame : Bool) {s : ℕ} (hs : 0<s) :
    ∃ g : Grid P,
      (∀ i j, g i j^3=(localValues s i j:P)) ∧
      (∀ i j, red (g i j)=phaseSeed frame i j) ∧
      IsUnit (minor g) ∧ IsUnit (Matrix.of g).det ∧
      IsUnit (∏ i : Fin 3, ∏ j : Fin 3, (read g false j-read g true i)) ∧
      (frame=true → ∀ b, IsUnit (centeredProduct g b)) ∧
      WholeSquareOmittedGapLocal.depth (fun i j => g i j^3)=6*s ∧
      (WholeSquareOmittedGapLocal.localWeight g).valuation=6*s := by
  have z : (13:F)^s=0 := by rw [show (13:F)=0 by decide,zero_pow hs.ne']
  have v (i j : Fin 3) : (localValues s i j:F)=1 := by simp [localValues,z]
  have c : ∀ i j, phaseSeed frame i j^3=1 :=
    (by decide +kernel : ∀ t i j, phaseSeed t i j^3=1) frame
  obtain ⟨g,data⟩ := WholeSquareBiaxialLinearIndex.lift_phase_grid
    (by decide : (3:F)≠0) (localValues s) (phaseSeed frame) v c
  have cube (i j : Fin 3) := (data i j).1
  have res (i j : Fin 3) := (data i j).2
  have certK : ∀ b, minor (phaseSeed b)≠0 := by decide +kernel
  have certD : ∀ b, (Matrix.of (phaseSeed b)).det≠0 := by
    simp only [Matrix.det_fin_three,Matrix.of_apply]
    decide +kernel
  have K : IsUnit (minor g) := red_unit (by
    simpa only [minor,m,map_add,map_mul,map_sub,res] using certK frame)
  have D : IsUnit (Matrix.of g).det := red_unit (by
    simpa only [Matrix.det_fin_three,Matrix.of_apply,map_add,map_mul,map_sub,res] using certD frame)
  have R (i j : Fin 3) : IsUnit (read g false j-read g true i) := by
    apply red_unit
    have cert : ∀ b i j, read (phaseSeed b) false j-read (phaseSeed b) true i≠0 := by decide +kernel
    simpa only [WholeSquareOrdinaryTransversalsLocal.total,map_sub,map_sum,res] using cert frame i j
  have C (b : Bool) (h : frame=true) : IsUnit (centeredProduct g b) := by
    apply red_unit
    have cert : ∀ b, centeredProduct (phaseSeed true) b≠0 := by decide +kernel
    simpa only [centeredProduct,WholeSquareOrdinaryTransversalsLocal.total,map_prod,map_sum,map_ofNat,
      map_mul,map_sub,res,h] using cert b
  have neq (i : Fin 3) : (indexPair i).2 ≠ (indexPair i).1 :=
    (by decide : ∀ i : Fin 3, (indexPair i).2 ≠ (indexPair i).1) i
  have cubeA (i : Fin 3) : (step (fun i j => g i j^3) i 0).valuation=s := by
    simpa only [WholeSquareOmittedGapLocal.step,cube] using (cube_gap_depth s (i:=(indexPair i).2)
      (j:=0) (k:=(indexPair i).1) (l:=0) (fun h => neq i (Prod.mk.inj h).1)).2
  have cubeB (i : Fin 3) :
      (step (SixGaps.transpose (fun i j => g i j^3)) i 0).valuation=s := by
    simpa only [WholeSquareOmittedGapLocal.step,SixGaps.transpose,cube] using (cube_gap_depth s (i:=0)
      (j:=(indexPair i).2) (k:=0) (l:=(indexPair i).1) (fun h => neq i (Prod.mk.inj h).2)).2
  have phaseLine {x : Grid P} (label : Grid F)
      (h : ∀ i j, step x i j≠0 ∧ (step x i j).valuation=
        if label (indexPair i).2 j=label (indexPair i).1 j then s else 0)
      (cnt : ∀ i, (∑ j : Fin 3, if label (indexPair i).2 j=label (indexPair i).1 j then (1:ℕ) else 0)=1) :
      (∏ i : Fin 3, ∏ j : Fin 3, step x i j)≠0 ∧
      (∏ i : Fin 3, ∏ j : Fin 3, step x i j).valuation=3*s := by
    have one (i : Fin 3) :
        (∏ j : Fin 3, step x i j)≠0 ∧ (∏ j : Fin 3, step x i j).valuation=s := by
      obtain ⟨n,v⟩ := product_val Finset.univ (step x i) fun j _ => (h i j).1
      refine ⟨n,?_⟩
      rw [v]
      simp only [fun j => (h i j).2]
      have eq := congrArg (fun z : ℕ => z*s) (cnt i)
      simpa only [Finset.sum_mul,ite_mul,one_mul,zero_mul] using eq
    obtain ⟨n,v⟩ := product_val Finset.univ (fun i => ∏ j : Fin 3, step x i j)
      (fun i _ => (one i).1)
    exact ⟨n,by rw [v]; simp [fun i => (one i).2]⟩
  have A := phaseLine (phaseSeed frame)
    (fun i j => phase_pair cube res (fun h => neq i (Prod.mk.inj h).1))
    ((by decide +kernel : ∀ b i, (∑ j : Fin 3, if phaseSeed b (indexPair i).2 j=
      phaseSeed b (indexPair i).1 j then (1:ℕ) else 0)=1) frame)
  have B := phaseLine (x := SixGaps.transpose g) (SixGaps.transpose (phaseSeed frame))
    (fun i j => by
      change g j (indexPair i).2-g j (indexPair i).1≠0 ∧
        (g j (indexPair i).2-g j (indexPair i).1).valuation=
          if phaseSeed frame j (indexPair i).2=phaseSeed frame j (indexPair i).1 then s else 0
      exact phase_pair cube res (i:=j) (j:=(indexPair i).2) (k:=j)
        (l:=(indexPair i).1) (fun h => neq i (Prod.mk.inj h).2))
    ((by decide +kernel : ∀ b i, (∑ j : Fin 3, if phaseSeed b j (indexPair i).2=
      phaseSeed b j (indexPair i).1 then (1:ℕ) else 0)=1) frame)
  have rowU (i : Fin 3) : IsUnit (∏ j : Fin 3, (read g false j-read g true i)) := by
    rw [Fin.prod_univ_three]
    exact ((R i 0).mul (R i 1)).mul (R i 2)
  have RU : IsUnit (∏ i : Fin 3, ∏ j : Fin 3, (read g false j-read g true i)) := by
    rw [Fin.prod_univ_three]
    exact ((rowU 0).mul (rowU 1)).mul (rowU 2)
  refine ⟨g,cube,res,K,D,RU,(fun h b => C b h),?_,?_⟩
  · simp only [WholeSquareOmittedGapLocal.depth,cubeA,cubeB,Fin.sum_univ_three]
    omega
  · unfold WholeSquareOmittedGapLocal.localWeight
    rw [PadicInt.valuation_mul (pow_ne_zero _ (K.mul D).ne_zero) (mul_ne_zero A.1 B.1),
      PadicInt.valuation_pow,unit_val (K.mul D),PadicInt.valuation_mul A.1 B.1,A.2,B.2]
    omega

end Local

#print axioms resultant_linear
#print axioms centered_resultant
#print axioms primitive_resultant
#print axioms linear_factors
#print axioms resultant_factors
#print axioms cross_table
#print axioms common_content_iff
#print axioms resultant_height
#print axioms pencil_content
#print axioms squared_cover_iff
#print axioms least_carrier_pos
#print axioms least_carrier_depth
#print axioms least_carrier_iff
#print axioms least_carrier_floor
#print axioms supplement_iff
#print axioms cutoff_of_least_power
#print axioms common_determinant_credit
#print axioms fully_balanced_cover
#print axioms cutoff_of_joint_budget
#print axioms unit_resultant_models

end OMA.SemiMagicCubes.WholeSquareOrdinaryResultantBudget
