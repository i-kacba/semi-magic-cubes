import WholeSquareXiaoLineGap
import WholeSquarePhysicalScale
import WholeSquareTwistMenuDescentStripHeight

/-! Physical line contents inside the transversal residual matrix. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialXiaoCredit

open ResearchClaims WholeSquareXiaoHeight WholeSquareXiaoMatching
open WholeSquareXiaoLineGap (physicalResidue rowScore colScore row_product col_product score_products)
open WholeSquareXiaoMarkedBudget (markedProduct rowPair colPair linear_marked)
open WholeSquarePhysicalScale (rowScale colScale cell_factors)
open WholeSquareTwistMenuDescent (commonRow commonCol)
open WholeSquareTwistMenuDescentStrip (StripIndex retains stripContent strip_contents_coprime)
open WholeSquarePrimitiveFiniteness (candidates)
open scoped BigOperators

private theorem meets : ∀ s : StripIndex, ∀ k : I,
    (∃ j, ¬ retains s (commonRow k j) (commonCol k j)) ∧
    (∃ i, ¬ retains s (commonRow i k) (commonCol i k)) := by decide +kernel

private theorem physical_factor {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    let X := gridData hg
    g i j = (X.u (j-i):ℤ)*physicalResidue X i j*X.v (j+i) := by
  let X := gridData hg
  change g i j = (X.u (j-i):ℤ)*X.r (j-i) (j+i)*X.v (j+i)
  rw [←cross_back g i j]
  exact X.factor _ _

private theorem line_transversal_coprime {g : Grid ℤ} (hg : g∈candidates)
    {d t : ℤ} (s : StripIndex)
    (line : ∀ i j, ¬ retains s i j → d∣g i j)
    (hit : ∀ b : StripIndex, ∃ i j, ¬ retains b i j ∧ t∣g i j) :
    IsCoprime d t := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pd pt
  apply hg.2 p hp
  have pp := Nat.prime_iff_prime_int.mp hp
  intro i j
  apply pp.dvd_of_dvd_pow (n:=3)
  cases s with
  | inl r =>
    obtain ⟨i',k,hi,hk⟩ := hit (.inl i)
    have ei : i'=i := by simpa [retains] using hi
    subst i'
    rw [show (g i j)^3=(g i k)^3+(g r j)^3-(g r k)^3 by
      linarith only [AxialSearch.rectangle hg.1 i r j k]]
    exact dvd_sub (dvd_add (dvd_pow (pt.trans hk) (by decide))
      (dvd_pow (pd.trans (line r j (by simp [retains]))) (by decide)))
      (dvd_pow (pd.trans (line r k (by simp [retains]))) (by decide))
  | inr c =>
    obtain ⟨k,j',hj,hk⟩ := hit (.inr j)
    have ej : j'=j := by simpa [retains] using hj
    subst j'
    rw [show (g i j)^3=(g k j)^3+(g i c)^3-(g k c)^3 by
      linarith only [AxialSearch.rectangle hg.1 i k j c]]
    exact dvd_sub (dvd_add (dvd_pow (pt.trans hk) (by decide))
      (dvd_pow (pd.trans (line i c (by simp [retains]))) (by decide)))
      (dvd_pow (pd.trans (line k c (by simp [retains]))) (by decide))

/-- A full physical line cannot share a prime with the product of the
six transversal contents. This holds for a divisor of the full line. -/
theorem line_coprime_scale {g : Grid ℤ} (hg : g∈candidates) {d : ℤ} (s : StripIndex)
    (line : ∀ i j, ¬ retains s i j → d∣g i j) : IsCoprime d ((gridData hg).P:ℤ) := by
  let X := gridData hg
  simp only [Data.P,Nat.cast_mul,Nat.cast_prod]
  apply IsCoprime.mul_right <;> apply IsCoprime.prod_right
  · intro k _
    apply line_transversal_coprime hg s line
    intro b
    obtain ⟨l,hl⟩ := (meets b k).1
    refine ⟨_,_,hl,?_⟩
    change (X.u k:ℤ)∣X.root k l
    rw [X.factor,mul_assoc]
    exact dvd_mul_right _ _
  · intro k _
    apply line_transversal_coprime hg s line
    intro b
    obtain ⟨l,hl⟩ := (meets b k).2
    refine ⟨_,_,hl,?_⟩
    change (X.v k:ℤ)∣X.root l k
    rw [X.factor]
    exact dvd_mul_left _ _

private theorem cast_line_dvd {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (rowScale g i:ℤ)*(colScale g j:ℤ)∣g i j := by
  have e := congrArg (fun n : ℕ => (n:ℤ)) (cell_factors hg.1 hg.2 i j)
  rw [Int.natCast_natAbs,abs_of_pos (hg.1.2.1 i j)] at e
  push_cast at e
  exact ⟨_,e⟩

private theorem row_dvd {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (rowScale g i:ℤ)∣g i j := (dvd_mul_right _ _).trans (cast_line_dvd hg i j)

private theorem col_dvd {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (colScale g j:ℤ)∣g i j := (dvd_mul_left _ _).trans (cast_line_dvd hg i j)

private theorem coprime_remove {g : Grid ℤ} (hg : g∈candidates) {d : ℤ}
    (cop : IsCoprime d ((gridData hg).P:ℤ)) {i j : I} (div : d∣g i j) :
    d∣physicalResidue (gridData hg) i j := by
  let X := gridData hg
  have u : (X.u (j-i):ℤ)∣(X.P:ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem X.u (Finset.mem_univ (j-i))).trans
      (dvd_mul_right (∏ k, X.u k) (∏ k, X.v k))
  have v : (X.v (j+i):ℤ)∣(X.P:ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem X.v (Finset.mem_univ (j+i))).trans
      (dvd_mul_left (∏ k, X.v k) (∏ k, X.u k))
  rw [physical_factor hg i j] at div
  exact (cop.of_isCoprime_of_dvd_right u).dvd_of_dvd_mul_left
    ((cop.of_isCoprime_of_dvd_right v).dvd_of_dvd_mul_right div)

theorem physical_factor_dvd_residue {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (rowScale g i:ℤ)*(colScale g j:ℤ) ∣ physicalResidue (gridData hg) i j := by
  have cr := line_coprime_scale hg (.inl i) (d:=(rowScale g i:ℤ)) (fun k l h => by
    have e : k=i := by simpa [retains] using h
    subst k
    exact row_dvd hg i l)
  have cc := line_coprime_scale hg (.inr j) (d:=(colScale g j:ℤ)) (fun k l h => by
    have e : l=j := by simpa [retains] using h
    subst l
    exact col_dvd hg k j)
  exact coprime_remove hg (cr.mul_left cc) (cast_line_dvd hg i j)

theorem strip_coprime_scale {g : Grid ℤ} (hg : g∈candidates) {w : ℕ} (s : StripIndex)
    (hd : stripContent g s w) : w.Coprime (gridData hg).P := by
  suffices h : IsCoprime (w:ℤ) ((gridData hg).P:ℤ) from
    by simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp h
  cases s with
  | inl r =>
    apply line_coprime_scale hg (.inl (r+1))
    intro i j hi
    have e : i=r+1 := by simpa [retains] using hi
    subst i
    exact hd (r+1) j (by change r+1≠r; fin_cases r <;> decide)
  | inr c =>
    apply line_coprime_scale hg (.inr (c+1))
    intro i j hj
    have e : j=c+1 := by simpa [retains] using hj
    subst j
    exact hd i (c+1) (by change c+1≠c; fin_cases c <;> decide)

theorem strip_dvd_residue {g : Grid ℤ} (hg : g∈candidates) {w : ℕ} (s : StripIndex)
    (hd : stripContent g s w) {i j : I} (h : retains s i j) :
    (w:ℤ)∣physicalResidue (gridData hg) i j :=
  coprime_remove hg (strip_coprime_scale hg s hd).isCoprime (hd i j h)

def rowWeight (g : Grid ℤ) : ℤ :=
  ((rowScale g 0:ℤ)*(rowScale g 1:ℤ))^3*(∏ j, (colScale g j:ℤ))^2

def colWeight (g : Grid ℤ) : ℤ :=
  (∏ i, (rowScale g i:ℤ))^2*((colScale g 0:ℤ)*(colScale g 1:ℤ))^3

private theorem row_weight_dvd {g : Grid ℤ} (hg : g∈candidates) :
    rowWeight g ∣ rowScore (gridData hg) 0*rowScore (gridData hg) 1 := by
  have h (i : I) : (rowScale g i:ℤ)^3*(∏ j, (colScale g j:ℤ)) ∣ rowScore (gridData hg) i := by
    rw [rowScore,show (rowScale g i:ℤ)^3 = ∏ _j : I, (rowScale g i:ℤ) by
      rw [Fin.prod_univ_three]; ring,←Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    exact physical_factor_dvd_residue hg i j
  have e := mul_dvd_mul (h 0) (h 1)
  rwa [show ((rowScale g 0:ℤ)^3*∏ j, (colScale g j:ℤ))*
    ((rowScale g 1:ℤ)^3*∏ j, (colScale g j:ℤ))=rowWeight g by unfold rowWeight; ring] at e

private theorem col_weight_dvd {g : Grid ℤ} (hg : g∈candidates) :
    colWeight g ∣ colScore (gridData hg) 0*colScore (gridData hg) 1 := by
  have h (j : I) : (∏ i, (rowScale g i:ℤ))*(colScale g j:ℤ)^3 ∣ colScore (gridData hg) j := by
    rw [colScore,show (colScale g j:ℤ)^3 = ∏ _i : I, (colScale g j:ℤ) by
      rw [Fin.prod_univ_three]; ring,←Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact physical_factor_dvd_residue hg i j
  have e := mul_dvd_mul (h 0) (h 1)
  rwa [show ((∏ i, (rowScale g i:ℤ))*(colScale g 0:ℤ)^3)*
    ((∏ i, (rowScale g i:ℤ))*(colScale g 1:ℤ)^3)=colWeight g by unfold colWeight; ring] at e

theorem content_retention {g : Grid ℤ} (hg : g∈candidates) :
    min (rowWeight g) (colWeight g)*markedProduct (gridData hg) ≤ (budget g:ℤ) := by
  let X := gridData hg
  let m := min (rowWeight g) (colWeight g)
  have rp (i : I) : 0<rowScore X i := Finset.prod_pos fun _ _ => X.rpos _ _
  have cp (j : I) : 0<colScore X j := Finset.prod_pos fun _ _ => X.rpos _ _
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have hr : rowScore X 2=X.r 0 1*rowPair X := by
    simp only [rowScore,physicalResidue,Fin.prod_univ_three,rowPair]
    change X.r 1 2*X.r 2 0*X.r 0 1=X.r 0 1*(X.r 1 2*X.r 2 0)
    ring
  have hc : colScore X 2=X.r 0 1*colPair X := by
    simp only [colScore,physicalResidue,Fin.prod_univ_three,colPair]
    change X.r 2 2*X.r 1 0*X.r 0 1=X.r 0 1*(X.r 1 0*X.r 2 2)
    ring
  change m*markedProduct X ≤ _
  unfold markedProduct
  rcases le_total (rowPair X) (colPair X) with h|h
  · rw [max_eq_right h,←hc,←B,←(score_products X).2]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (Int.le_of_dvd (mul_pos (cp 0) (cp 1)) (col_weight_dvd hg))) (cp 2).le
  · rw [max_eq_left h,←hr,←B,←(score_products X).1]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (Int.le_of_dvd (mul_pos (rp 0) (rp 1)) (row_weight_dvd hg))) (rp 2).le

theorem weighted_height {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2*min (rowWeight g) (colWeight g))^3 < 36*(budget g:ℤ)^3 := by
  have rd (i : I) : 0<(rowScale g i:ℤ) := by
    have e := Nat.pos_of_dvd_of_pos (show rowScale g i ∣ (g i 0).natAbs from
      (dvd_mul_right _ _).trans ⟨_,cell_factors hg.1 hg.2 i 0⟩)
      (Int.natAbs_pos.mpr (hg.1.2.1 i 0).ne')
    exact_mod_cast e
  have cd (j : I) : 0<(colScale g j:ℤ) := by
    have e := Nat.pos_of_dvd_of_pos (show colScale g j ∣ (g 0 j).natAbs from
      (dvd_mul_left _ _).trans ⟨_,cell_factors hg.1 hg.2 0 j⟩)
      (Int.natAbs_pos.mpr (hg.1.2.1 0 j).ne')
    exact_mod_cast e
  have w : 0 < min (rowWeight g) (colWeight g) := lt_min
    (mul_pos (pow_pos (mul_pos (rd _) (rd _)) _) (pow_pos (Finset.prod_pos fun j _ => cd j) _))
    (mul_pos (pow_pos (Finset.prod_pos fun i _ => rd i) _) (pow_pos (mul_pos (cd _) (cd _)) _))
  have m := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone (content_retention hg)
  rw [mul_pow,mul_comm (min (rowWeight g) (colWeight g)^3)] at m
  rw [mul_pow]
  calc
    _ < (36*markedProduct (gridData hg)^3)*min (rowWeight g) (colWeight g)^3 :=
      mul_lt_mul_of_pos_right (linear_marked hg) (pow_pos w 3)
    _ = 36*(markedProduct (gridData hg)^3*min (rowWeight g) (colWeight g)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m (by decide)

#print axioms line_coprime_scale
#print axioms physical_factor_dvd_residue
#print axioms strip_dvd_residue
#print axioms content_retention
#print axioms weighted_height

end OMA.SemiMagicCubes.WholeSquareAxialXiaoCredit
