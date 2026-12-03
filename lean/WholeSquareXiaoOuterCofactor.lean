import WholeSquareXiaoLineGap
import WholeSquareDeterminantLattices
import WholeSquareFaceNormChartLocal
import WholeSquarePivotDenominatorEscape
import WholeSquareFibreHeightControl

/-! Outer line residues, the exact remaining cofactor, and an eight-root obstruction. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoOuterCofactor

open ResearchClaims WholeSquareXiaoHeight WholeSquareXiaoMatching WholeSquareXiaoLineGap
open WholeSquareXiaoMarkedBudget (deficit)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareDoubleLineCofactorAspect (afterInert after_inert_factor aspect_lower_after_inert)
open WholeSquareDoubleLineCofactorBudget (inertPart)
open WholeSquareTwoAgreementResidual (multiplier Eligible)
open scoped BigOperators

def lineDifferences (g : Grid ℤ) :=
  min ((∏ j, g 1 j)-(∏ j, g 0 j)) ((∏ i, g i 1)-(∏ i, g i 0))

private theorem scale_pos (X : Data) : 0<(X.P:ℤ) := by
  have p : 0<X.P := mul_pos (Finset.prod_pos fun i _ => X.up i) (Finset.prod_pos fun i _ => X.vp i)
  exact_mod_cast p

theorem lineDifferences_eq {g : Grid ℤ} (hg : g∈candidates) :
    lineDifferences g=((gridData hg).P:ℤ)*gapScore (gridData hg) := by
  unfold lineDifferences gapScore
  rw [row_product hg 1, row_product hg 0, col_product hg 1, col_product hg 0, ←mul_sub, ←mul_sub]
  rcases le_total (rowScore (gridData hg) 1-rowScore (gridData hg) 0)
      (colScore (gridData hg) 1-colScore (gridData hg) 0) with h|h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (scale_pos _).le)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (scale_pos _).le)]

/-- The gap budget is the cubed physical product increment divided by the
scale credit in the common sum. -/
theorem axialBudget_exact {g : Grid ℤ} (hg : g∈candidates) :
    axialBudget (gridData hg)*(((gridData hg).P^3).gcd (gridData hg).S:ℤ) = lineDifferences g^3 := by
  let X := gridData hg
  have h : (deficit X:ℤ)*((X.P^3).gcd X.S:ℤ)=(X.P:ℤ)^3 := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (X.P^3) X.S)
  rw [lineDifferences_eq hg, mul_pow]
  change (deficit X:ℤ)*gapScore X^3*((X.P^3).gcd X.S:ℤ)=(X.P:ℤ)^3*gapScore X^3
  rw [mul_right_comm, h]

theorem cubic_budget_iff {g : Grid ℤ} (hg : g∈candidates) (C : ℤ) :
    axialBudget (gridData hg)≤C*g 2 2^3 ↔
      lineDifferences g^3 ≤ C*g 2 2^3*(((gridData hg).P^3).gcd (gridData hg).S:ℤ) := by
  rw [←axialBudget_exact hg]
  exact (mul_le_mul_iff_of_pos_right (by
    exact_mod_cast Nat.gcd_pos_of_pos_right ((gridData hg).P^3) (gridData hg).sp)).symm

def cubeDifferences (f : I → ℤ) :=
  (f 1^3-f 0^3)*(f 2^3-f 0^3)*(f 2^3-f 1^3)

def scaledResidue (X : Data) (i j : I) := (X.u (j-i):ℤ)*physicalResidue X i j*X.v (j+i)

private theorem scaledResidue_eq {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    scaledResidue (gridData hg) i j=g i j := by
  have h := (gridData hg).factor (j-i) (j+i)
  change cross g (j-i) (j+i)=scaledResidue (gridData hg) i j at h
  rw [cross_back] at h
  exact h.symm

def outerProduct (X : Data) :=
  cubeDifferences (scaledResidue X 2) * cubeDifferences (fun i => scaledResidue X i 2)

theorem outerProduct_eq {g : Grid ℤ} (hg : g∈candidates) :
    outerProduct (gridData hg)=SixGaps.gapProduct g := by
  have axis (f : Grid ℤ) : (∏ i, SixGaps.gap f i)=cubeDifferences (fun i => f i 0) := by
    rw [Fin.prod_univ_three]
    rfl
  rw [SixGaps.gapProduct,axis,axis]
  simp only [outerProduct,cubeDifferences,scaledResidue_eq,SixGaps.transpose]
  have swap (i j : I) : g 2 j^3-g 2 i^3=g 0 j^3-g 0 i^3 := by
    linarith only [AxialSearch.rectangle hg.1 2 0 j i]
  have swap' (i j : I) : g j 2^3-g i 2^3=g j 0^3-g i 0^3 := by
    linarith only [AxialSearch.rectangle hg.1 j i 2 0]
  rw [swap 0 1,swap 0 2,swap 1 2,swap' 0 1,swap' 0 2,swap' 1 2]
  exact mul_comm _ _

noncomputable def gapCredit (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  (Int.gcd (SixGaps.gapProduct g) (WholeSquareMixedMinor.minor g*multiplier g S):ℤ)

theorem outer_cofactor_exact {g : Grid ℤ} (hg : g∈candidates) (S : Finset ℕ) :
    afterInert g S*(inertPart g S*gapCredit g S)=outerProduct (gridData hg) := by
  rw [outerProduct_eq hg,←mul_assoc,after_inert_factor]
  exact WholeSquareDeterminantLattices.gap_factor hg.1 S

/-- The two marked line triples give exactly the numerator of the cubic cap. -/
theorem cofactor_cap_iff {g : Grid ℤ} (hg : g∈candidates) {S : Finset ℕ} (hs : Eligible g S) (C : ℤ) :
    afterInert g S ≤ C*g 2 2^3 ↔
      outerProduct (gridData hg) ≤ C*g 2 2^3*(inertPart g S*gapCredit g S) := by
  have low := WholeSquareDoubleLineCofactorAspect.height_lower_after_inert hg.1 hg.2 hs
  have ep : 0<afterInert g S := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 27)).lt_iff_lt.mp
    (by simpa using (pow_pos (hg.1.2.1 2 2) 88).trans low)
  have d : 0<outerProduct (gridData hg) := by rw [outerProduct_eq hg]; exact ResidualGapProduct.gapProduct_pos hg.1
  rw [←outer_cofactor_exact hg S] at d ⊢
  exact (mul_le_mul_iff_of_pos_right (pos_of_mul_pos_right d ep.le)).symm

/-- In a separated outer shape the cubic cofactor cap gives an explicit
absolute height cutoff. -/
theorem separated_cutoff {g : Grid ℤ} (hg : g∈candidates) {S : Finset ℕ} (hs : Eligible g S)
    {C D : ℤ} (cp : 0≤C)
    (sep : g 2 2^18 ≤ C*outerProduct (gridData hg))
    (cap : afterInert g S≤D*g 2 2^3) : 4096*g 2 2^18 < C^4*D^18 := by
  let Z := g 2 2
  let E := afterInert g S
  let Δ := SixGaps.gapProduct g
  let m := WholeSquareOuterSpanFloor.minSpan g
  let M := WholeSquareOuterSpanFloor.maxSpan g
  have zp : 0<Z := hg.1.2.1 2 2
  have mp : 0 < m := WholeSquareOuterSpanFloor.minSpan_pos hg.1
  have dpos : 0<Δ := ResidualGapProduct.gapProduct_pos hg.1
  have hl := aspect_lower_after_inert hg.1 hg.2 hs
  have low : 4096*Δ^4 < E^18 := by
    have hm : m^18 ≤ M^18 := pow_le_pow_left₀ mp.le (WholeSquareOuterSpanFloor.minSpan_le_maxSpan g) _
    apply lt_of_mul_lt_mul_right _ (pow_nonneg mp.le 18)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_lt hl
  rw [outerProduct_eq hg] at sep
  have cpos : 0<C := pos_of_mul_pos_left ((pow_pos zp 18).trans_le sep) dpos.le
  have ep : 0<E := by
    have h := WholeSquareDoubleLineCofactorAspect.height_lower_after_inert hg.1 hg.2 hs
    exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 27)).lt_iff_lt.mp
      (by simpa using (pow_pos zp 88).trans h)
  have h := pow_le_pow_left₀ (pow_nonneg zp.le 18) sep 4
  have e := pow_le_pow_left₀ ep.le cap 18
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 54)
  calc
    (4096*Z^18)*Z^54 = 4096*(Z^18)^4 := by ring
    _ ≤ 4096*(C*Δ)^4 := mul_le_mul_of_nonneg_left h (by decide)
    _ = C^4*(4096*Δ^4) := by ring
    _ < C^4*E^18 := mul_lt_mul_of_pos_left low (pow_pos cpos 4)
    _ ≤ C^4*(D*Z^3)^18 := mul_le_mul_of_nonneg_left e (pow_nonneg cp 4)
    _ = _ := by ring

open WholeSquareFaceNormChartLocal (values)

theorem local_marked_minor (L : ℤ) :
    values L 2 0*values L 2 1-values L 0 2*values L 1 2=2*L*(3+16*L) := by
  simp [values]
  ring

theorem local_marked_minor_depth {p : ℕ} [hp : Fact p.Prime] (hsplit : p%3=1)
    {L : ℤ} (hn : L≠0) (hd : (p:ℤ)∣L) :
    padicValInt p (values L 2 0*values L 2 1-values L 0 2*values L 1 2)=padicValInt p L := by
  have p2 : ¬ (p:ℤ)∣2 := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast d)
    omega
  have p3 : ¬ (p:ℤ)∣3 := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (by exact_mod_cast d)
    omega
  have unit : ¬ (p:ℤ)∣3+16*L := fun d => p3 (by simpa using dvd_sub d (dvd_mul_of_dvd_right hd 16))
  have ne : 3+16*L≠0 := fun h => unit (h ▸ dvd_zero _)
  rw [local_marked_minor,padicValInt.mul (mul_ne_zero (by decide) hn) ne,
    padicValInt.mul (by decide : (2:ℤ)≠0) hn,padicValInt.eq_zero_of_not_dvd p2,
    padicValInt.eq_zero_of_not_dvd unit,zero_add,add_zero]

#print axioms axialBudget_exact
#print axioms cubic_budget_iff
#print axioms outerProduct_eq
#print axioms outer_cofactor_exact
#print axioms cofactor_cap_iff
#print axioms separated_cutoff
#print axioms local_marked_minor_depth

end OMA.SemiMagicCubes.WholeSquareXiaoOuterCofactor
