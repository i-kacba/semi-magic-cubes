import WholeSquareMixedMinor
import AxialGapSearch

/-! The two cubics whose roots are ordinary transversal-sum deficits. -/
namespace OMA.SemiMagicCubes.WholeSquareOrdinaryTransversals

open ResearchClaims WholeSquareMixedMinor
open scoped BigOperators

def ordinary (g : Grid ℤ) (σ : Fin 3 → Fin 3) : ℤ :=
  g 0 (σ 0) + g 1 (σ 1) + g 2 (σ 2)

def even (g : Grid ℤ) : Fin 3 → ℤ :=
  ![ordinary g ![0,1,2], ordinary g ![1,2,0], ordinary g ![2,0,1]]

def odd (g : Grid ℤ) : Fin 3 → ℤ :=
  ![ordinary g ![0,2,1], ordinary g ![1,0,2], ordinary g ![2,1,0]]

def deficit (top : ℤ) (L : Fin 3 → ℤ) (i : Fin 3) : ℤ := top-L i

def mixedSpan (g : Grid ℤ) : ℤ := m g 0 0 + m g 0 1 + m g 1 0 + m g 1 1

def constant (g : Grid ℤ) : ℤ := mixedSpan g * m g 0 1 * m g 1 0

def cubic (L : Fin 3 → ℤ) (t : ℤ) : ℤ := (t-L 0)*(t-L 1)*(t-L 2)

private theorem even_deficits (g : Grid ℤ) :
    deficit (odd g 2) (even g) = ![mixedSpan g,m g 0 1,m g 1 0] := by
  funext i
  fin_cases i <;> simp [deficit,even,odd,ordinary,mixedSpan,m,Matrix.cons_val_two] <;> ring

private theorem odd_deficits (g : Grid ℤ) :
    deficit (odd g 2) (odd g) =
      ![m g 0 0+m g 0 1+m g 1 0,m g 0 1+m g 1 0+m g 1 1,0] := by
  funext i
  fin_cases i <;> simp [deficit,odd,ordinary,m,Matrix.cons_val_two] <;> ring

/-- All six transversals have the same cube sum in an additive layout. -/
theorem cubes_same {g : Grid ℤ} (hg : SortedRootGrid g) (σ : Equiv.Perm (Fin 3)) :
    ordinary (fun i j => g i j^3) σ = g 0 0^3 + g 1 1^3 + g 2 2^3 := by
  have E (i j : Fin 3) := hg.2.2.2.2 i j
  have cp : g 0 (σ 0)^3+g 0 (σ 1)^3+g 0 (σ 2)^3 =
      g 0 0^3+g 0 1^3+g 0 2^3 := by
    have eq := Equiv.sum_comp σ (fun j => g 0 j ^ 3)
    simpa only [Fin.sum_univ_three,add_assoc] using eq
  unfold ordinary
  linarith only [E 0 (σ 0), E 1 (σ 1), E 2 (σ 2), E 1 1, E 2 2, cp]

theorem pair_factor (a b c : ℤ) :
    (a+b+c)^3-(a^3+b^3+c^3) = 3*(a+b)*(b+c)*(c+a) := by ring

/-- The quadratic coefficients cancel, and the linear coefficient is
the negative determinant of the adjacent mixed root differences. -/
theorem parity_pencil (g : Grid ℤ) (t : ℤ) :
    cubic (deficit (odd g 2) (even g)) t - cubic (deficit (odd g 2) (odd g)) t =
      -minor g*t-constant g := by
  rw [even_deficits,odd_deficits]
  simp [cubic,constant,mixedSpan,minor,Matrix.cons_val_two]
  ring

private theorem cubic_at (L : Fin 3 → ℤ) (i : Fin 3) : cubic L (L i) = 0 := by
  fin_cases i <;> simp [cubic]

/-- The product of the three differences at one even sum is a linear
function of that sum. Multiplication over the even sums gives the resultant. -/
theorem cross_product_at (g : Grid ℤ) (i : Fin 3) :
    (∏ j : Fin 3, (odd g j-even g i)) =
      minor g * (odd g 2-even g i) + constant g := by
  let E := deficit (odd g 2) (even g)
  let O := deficit (odd g 2) (odd g)
  have diff (j : Fin 3) : E i-O j = odd g j-even g i := by simp [E,O,deficit]
  have p := parity_pencil g (E i)
  change cubic E (E i)-cubic O (E i) = -minor g*E i-constant g at p
  rw [cubic_at] at p
  have eq : cubic O (E i) = minor g * E i + constant g := by linarith only [p]
  calc
    _ = cubic O (E i) := by rw [Fin.prod_univ_three,cubic,diff 0,diff 1,diff 2]
    _ = _ := eq

/-- An opposite-parity agreement of ordinary sums modulo any modulus
forces the same linear congruence on the even deficit. -/
theorem agreement_dvd {g : Grid ℤ} {n : ℤ} {i j : Fin 3}
    (h : n ∣ odd g j-even g i) :
    n ∣ minor g * (odd g 2-even g i) + constant g := by
  rw [← cross_product_at]
  exact h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

/-- A modulus coprime to the mixed minor allows at most one ordinary-sum
residue class shared by both parities. It may still occur more than once. -/
theorem one_common_residue {g : Grid ℤ} {n : ℤ} (cop : IsCoprime n (minor g))
    {i j k l : Fin 3} (a : n ∣ odd g j-even g i) (b : n ∣ odd g l-even g k) :
    n ∣ even g k-even g i := by
  have v := dvd_sub (agreement_dvd a) (agreement_dvd b)
  rw [show (minor g * (odd g 2-even g i) + constant g) -
    (minor g * (odd g 2-even g k) + constant g) =
      (even g k-even g i)*minor g by ring] at v
  exact cop.dvd_of_dvd_mul_right v

private theorem m_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) : 0 < m g i j := by
  exact mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
    (hg.2.2.1 i.castSucc j.castSucc_lt_succ) (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])

/-- The reversing transversal is the maximum. All even sums lie below it,
and their differences to each odd sum are nonzero. -/
theorem strict_cross_order {g : Grid ℤ} (hg : SortedRootGrid g) :
    even g 0 < odd g 0 ∧ even g 0 < odd g 1 ∧
    odd g 0 < even g 1 ∧ odd g 0 < even g 2 ∧
    odd g 1 < even g 1 ∧ odd g 1 < even g 2 ∧
    (∀ i, even g i < odd g 2) ∧ odd g 0 < odd g 2 ∧ odd g 1 < odd g 2 := by
  have E (i : Fin 3) := congrFun (even_deficits g) i
  have O (i : Fin 3) := congrFun (odd_deficits g) i
  have e0 := E 0
  have e1 := E 1
  have e2 := E 2
  have o0 := O 0
  have o1 := O 1
  simp [deficit,mixedSpan,Matrix.cons_val_two] at e0 e1 e2 o0 o1
  have a := m_pos hg 0 0
  have b := m_pos hg 0 1
  have c := m_pos hg 1 0
  have d := m_pos hg 1 1
  have t0 : even g 0 < odd g 2 := by omega
  have t1 : even g 1 < odd g 2 := by omega
  have t2 : even g 2 < odd g 2 := by omega
  have top (i : Fin 3) : even g i < odd g 2 := by
    fin_cases i
    · exact t0
    · exact t1
    · exact t2
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,top,by omega,by omega⟩

#print axioms cubes_same
#print axioms pair_factor
#print axioms parity_pencil
#print axioms cross_product_at
#print axioms agreement_dvd
#print axioms one_common_residue
#print axioms strict_cross_order

end OMA.SemiMagicCubes.WholeSquareOrdinaryTransversals
