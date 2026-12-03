import WholeSquareLocalGapContent
import WholeSquareMixedMinor

/-! In pair order 01, 02, 12, all two-by-two minors of the nine rectangle differences agree. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedDivisors

open ResearchClaims WholeSquareMixedMinor WholeSquareLocalGapContent

def rect (g : Grid ℤ) (i j : Fin 3) : Corners :=
  box g (indexPair i).1 (indexPair i).2 (indexPair j).1 (indexPair j).2

def localDivisor (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  let x := rect g i j
  x.content * lcm 6 x.reduced.inertProduct

theorem local_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    localDivisor g i j ∣ (rect g i j).mixed := by
  have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
  exact (grid_rectangle hg (ord i) (ord j)).2.2.2.2.1

def subdet (f : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  let (r,s) := indexPair i
  let (u,v) := indexPair j
  f r u*f s v - f r v*f s u

theorem all_minors_eq (g : Grid ℤ) (i j : Fin 3) :
    subdet (fun r s => (rect g r s).mixed) i j = minor g := by
  fin_cases i <;> fin_cases j <;>
    dsimp [subdet,rect,indexPair,box,Corners.mixed,minor,m] <;> ring

/-- Each pair of rows and columns in the nine-divisor table contributes a gcd. -/
def minorDivisor (w : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : ℤ :=
  let (r,s) := indexPair i
  let (u,v) := indexPair j
  Int.gcd (w r u*w s v) (w r v*w s u)

def combined (w : Fin 3 → Fin 3 → ℤ) : ℤ :=
  Finset.univ.lcm fun i : Fin 3 => Finset.univ.lcm fun j : Fin 3 => minorDivisor w i j

theorem combined_dvd {g : Grid ℤ} {w : Fin 3 → Fin 3 → ℤ}
    (hw : ∀ i j, w i j ∣ (rect g i j).mixed) : combined w ∣ minor g := by
  apply Finset.lcm_dvd
  intro i _
  apply Finset.lcm_dvd
  intro j _
  rw [← all_minors_eq g i j]
  exact dvd_sub ((Int.gcd_dvd_left _ _).trans (mul_dvd_mul (hw _ _) (hw _ _)))
    ((Int.gcd_dvd_right _ _).trans (mul_dvd_mul (hw _ _) (hw _ _)))

/-- A necessary full-grid inequality involving all nine local arithmetic divisors. -/
theorem nine_divisor_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    combined (localDivisor g) ∣ minor g ∧
    243*(g 0 0)^16*combined (localDivisor g) < 5*SixGaps.gapProduct g := by
  have dv := combined_dvd (local_dvd hg)
  refine ⟨dv,?_⟩
  exact (mul_le_mul_of_nonneg_left (Int.le_of_dvd (minor_pos_int hg) dv)
    (by positivity)).trans_lt (magnitude_int hg).1

theorem normalized_minor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (36 : ℤ) ∣ minor g ∧ 36 ≤ minor g := by
  have six (i j : Fin 2) : (6 : ℤ) ∣ m g i j :=
    six_dvd_mixed_difference _ _ _ _ (by
      linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  have dv : (36 : ℤ) ∣ minor g := dvd_sub
    (mul_dvd_mul (six 0 0) (six 1 1)) (mul_dvd_mul (six 0 1) (six 1 0))
  exact ⟨dv,Int.le_of_dvd (minor_pos_int hg) dv⟩

#print axioms all_minors_eq
#print axioms combined_dvd
#print axioms nine_divisor_bound
#print axioms normalized_minor

end OMA.SemiMagicCubes.WholeSquareMixedDivisors
