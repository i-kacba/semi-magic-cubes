import WholeSquareLocalGapContent
import PrimitiveRootGrid

/-! Supports of the nine four-root gcds of a primitive additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleCoprime

open ResearchClaims WholeSquareLocalGapContent

def corners (g : Grid ℤ) (i j : Fin 3) : Corners :=
  box g (indexPair i).1 (indexPair i).2 (indexPair j).1 (indexPair j).2

private def OnPair (i x : Fin 3) : Prop := x = (indexPair i).1 ∨ x = (indexPair i).2
private instance (i x : Fin 3) : Decidable (OnPair i x) := inferInstanceAs (Decidable (_ ∨ _))

private theorem pairs : ∀ i k : Fin 3, i ≠ k →
    (∃ x, OnPair i x ∧ OnPair k x) ∧ (∀ x, OnPair i x ∨ OnPair k x) := by decide

private theorem entry {g : Grid ℤ} {n : ℤ} {i j r s : Fin 3}
    (h : n ∣ (corners g i j).content) (hr : OnPair i r) (hs : OnPair j s) : n ∣ g r s := by
  let x := corners g i j
  have ab := h.trans (Int.gcd_dvd_left (Int.gcd x.a x.b : ℤ) (Int.gcd x.c x.d : ℤ))
  have cd := h.trans (Int.gcd_dvd_right (Int.gcd x.a x.b : ℤ) (Int.gcd x.c x.d : ℤ))
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact ab.trans (Int.gcd_dvd_left _ _)
  · exact ab.trans (Int.gcd_dvd_right _ _)
  · exact cd.trans (Int.gcd_dvd_left _ _)
  · exact cd.trans (Int.gcd_dvd_right _ _)

/-- Distinct pairs on both axes have coprime four-root contents. -/
theorem crossing_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {i k j l : Fin 3} (ik : i ≠ k) (jl : j ≠ l) :
    IsCoprime (corners g i j).content (corners g k l).content := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp h₁ h₂
  obtain ⟨⟨r,ir,kr⟩,rows⟩ := pairs i k ik
  obtain ⟨⟨s,js,ls⟩,cols⟩ := pairs j l jl
  have row (v : Fin 3) : (p : ℤ) ∣ g r v :=
    (cols v).elim (entry h₁ ir) (entry h₂ kr)
  have col (u : Fin 3) : (p : ℤ) ∣ g u s :=
    (rows u).elim (fun h => entry h₁ h js) (fun h => entry h₂ h ls)
  apply prim p hp
  intro u v
  apply RationalGapDenominator.prime_dvd_of_dvd_cube hp
  have eq : g u v^3 = g u s^3 + g r v^3 - g r s^3 := by
    linarith only [AxialSearch.rectangle hg u r v s]
  rw [eq]
  exact dvd_sub (dvd_add (dvd_pow (col u) (by decide)) (dvd_pow (row v) (by decide)))
    (dvd_pow (row s) (by decide))

/-- The nonempty support of any prime among the nine contents lies in one row or column. -/
theorem prime_support {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) :
    (∃ r, ∀ i j, (p : ℤ) ∣ (corners g i j).content → i = r) ∨
    (∃ s, ∀ i j, (p : ℤ) ∣ (corners g i j).content → j = s) := by
  classical
  by_cases two : ∃ i j k l, (p : ℤ) ∣ (corners g i j).content ∧
      (p : ℤ) ∣ (corners g k l).content ∧ i ≠ k
  · obtain ⟨i,j,k,l,a,b,ik⟩ := two
    have same {r s u v : Fin 3} (h : r ≠ u) (x : (p : ℤ) ∣ (corners g r s).content)
        (y : (p : ℤ) ∣ (corners g u v).content) : s = v := by
      by_contra sv
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((crossing_coprime hg prim h sv).isUnit_of_dvd' x y)
    obtain rfl := same ik a b
    refine Or.inr ⟨j, fun r s z => ?_⟩
    by_cases h : r = i
    · exact same (h ▸ ik) z b
    · exact same h z a
  · left
    by_cases has : ∃ i j, (p : ℤ) ∣ (corners g i j).content
    · obtain ⟨i,j,h⟩ := has
      exact ⟨i, fun r s z => by by_contra ne; exact two ⟨r,s,i,j,z,h,ne⟩⟩
    · exact ⟨0,fun r s z => (has ⟨r,s,z⟩).elim⟩

#print axioms crossing_coprime
#print axioms prime_support

end OMA.SemiMagicCubes.WholeSquareRectangleCoprime
