import ThirdRowOnePart
import ThirdRowOnePart97Certificate
import ThirdRowSevenLabel

/-! All three exclusive cube factors in a third scale-133 row exceed 97. -/

namespace OMA.SemiMagicCubes.ThirdRowOnePart

open RowLabelDenominators ThirdRowDenominator

/-- The number of second-root candidates across the three sweeps for each class
and first root. Each sweep uses the larger remaining coefficient. -/
def candidateCount (limit : ℕ) : ℕ :=
  let size (cap d : ℕ) := (Nat.nthRoot 3 (cap/d)-1)/6
  (ExclusiveDiagonalSieve.classes.map fun (a,b,c) =>
    ((roots limit).map fun p => size (58*(a*p^3)) (max b c) +
      size (2*(b*p^3)) (max a c) + size (c*p^3) (max a b)).sum).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem count97 : candidateCount 97 = 103915 := by decide +kernel

theorem three_large (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (lo : ∀ i, 1 < r.rootDen i) :
    97 < r.rootDen 0 ∧ 97 < r.rootDen 1 ∧ 97 < r.rootDen 2 :=
  row_large_of_check clear97 r hH hK lo

private theorem next (r : Row) (i : Fin 4) (h : 97 < r.rootDen i) :
    ∃ n : ℕ, (n=103 ∨ n=109 ∨ n=127) ∧ n ≤ r.rootDen i ∧ (n=127 ∨ n=r.rootDen i) := by
  by_cases upper : r.rootDen i < 127
  · have check : ∀ n : Fin 127, 97 < n.val → (∀ p ∈ n.val.primeFactors, p%3=1) →
        n.val=103 ∨ n.val=109 := by decide +kernel
    have supp (p : ℕ) (hp : p ∈ (r.rootDen i).primeFactors) : p%3=1 := by
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
      exact ((r.prime_dvd_rootDen_iff pp i).mp pd).2.1
    obtain hh|hh := check ⟨_,upper⟩ h supp
    · exact ⟨_,Or.inl hh,le_rfl,Or.inr rfl⟩
    · exact ⟨_,Or.inr (Or.inl hh),le_rfl,Or.inr rfl⟩
  · exact ⟨127,Or.inr (Or.inr rfl),by omega,Or.inl rfl⟩

theorem three_product_lower (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (lo : ∀ i, 1<r.rootDen i) :
    103*109*127 ≤ r.rootDen 0*r.rootDen 1*r.rootDen 2 := by
  have ⟨h0,h1,h2⟩ := three_large r hH hK lo
  obtain ⟨a,ma,ba,ea⟩ := next r 0 h0
  obtain ⟨b,mb,bb,eb⟩ := next r 1 h1
  obtain ⟨c,mc,bc,ec⟩ := next r 2 h2
  have distinct (i j : Fin 4) (hne : i≠j) : r.rootDen i ≠ r.rootDen j := by
    intro eq
    have cp := r.rootDen_coprime hne
    rw [←eq,Nat.coprime_self] at cp
    exact (lo i).ne' cp
  have d01 := distinct 0 1 (by decide)
  have d02 := distinct 0 2 (by decide)
  have d12 := distinct 1 2 (by decide)
  have prod : 103*109*127 ≤ a*b*c := by
    rcases ma with rfl|rfl|rfl <;> rcases mb with rfl|rfl|rfl <;>
      rcases mc with rfl|rfl|rfl <;> first | decide | omega
  exact prod.trans (Nat.mul_le_mul (Nat.mul_le_mul ba bb) bc)

theorem height (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (lo : ∀ i, 1<r.rootDen i) :
    18535777 ≤ r.w := by
  have d3 := ExclusiveDiagonalSieveRow.rootDen_mod r 3
  have l3 := lo 3
  have ne7 := ThirdRowSevenLabel.rootDen_ne_seven r hH hK 3
  have thirteen : 13 ≤ r.rootDen 3 := by omega
  have w := Nat.le_of_dvd r.hw r.product_dvd
  rw [Fin.prod_univ_four] at w
  exact le_trans (Nat.mul_le_mul (three_product_lower r hH hK lo) thirteen) w

theorem third_base_height {T : ℚ} (h : Compatible T) (h₁ : T≠13824/133) (h₂ : T≠1520875/3591) :
    ∃ w : ℕ, T.den=133*w^3 ∧ 18535777 ≤ w := by
  obtain ⟨r,hH,hK,_,hd,fr,_⟩ := ThirdRowExclusivePatterns.third_row_patterns h h₁ h₂
  refine ⟨r.w,hd,height r hH hK fun i => ?_⟩
  have pos := r.rootDen_pos i
  by_contra! hsmall
  have one : r.rootDen i=1 := by omega
  apply fr i
  rw [r.label_den,one,one_pow]

#print axioms count97
#print axioms clear97
#print axioms three_large
#print axioms three_product_lower
#print axioms height
#print axioms third_base_height

end OMA.SemiMagicCubes.ThirdRowOnePart
