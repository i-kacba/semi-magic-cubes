import WholeSquareJointRectangleResidual

/-! Full powers at a single axial collision with two ordinary root agreements. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoAgreements

open ResearchClaims WholeSquareLineContentHeight WholeSquarePairContentHeight
open WholeSquareRectangleContent WholeSquareJointRectangleResidual
open scoped BigOperators

/-- Every gap outside one row pair is a unit. At least two of that pair's
three root differences vanish modulo the prime. Transposition handles columns. -/
def RowPattern (g : Grid ℤ) (p : ℕ) : Prop :=
  ∃ r : Fin 3, (∀ s, s ≠ r → ¬ (p:ℤ) ∣ SixGaps.gap g s) ∧
    (∀ s, ¬ (p:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) s) ∧
    ∃ j k : Fin 3, j ≠ k ∧ ∀ l, l = j ∨ l = k →
      ¬ (p:ℤ) ∣ g (indexPair r).1 l ∧
      (p:ℤ) ∣ g (indexPair r).2 l - g (indexPair r).1 l

private theorem lift_step {p : ℕ} (hp : p.Prime) (hs : p ≠ 3)
    {x y : ℤ} (ux : ¬ (p:ℤ) ∣ x) (agrees : (p:ℤ) ∣ y-x) {n : ℕ}
    (power : (p:ℤ)^n ∣ y^3-x^3) : (p:ℤ)^n ∣ y-x := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have three : ¬ (p:ℤ) ∣ 3 := by
    intro d
    exact hs ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (by exact_mod_cast d))
  have unit : ¬ (p:ℤ) ∣ y^2+x*y+x^2 := by
    intro d
    have t : (p:ℤ) ∣ (y-x)*(y+2*x) := dvd_mul_of_dvd_left agrees _
    have s := dvd_sub d t
    have eq : y^2+x*y+x^2-(y-x)*(y+2*x) = 3*x^2 := by ring
    rw [eq] at s
    exact (pp.dvd_mul.mp s).elim three (fun q => ux (pp.dvd_of_dvd_pow q))
  rw [show y^3-x^3=(y-x)*(y^2+x*y+x^2) by ring] at power
  exact (pp.coprime_iff_not_dvd.mpr unit).pow_left.dvd_of_dvd_mul_right power

private theorem axis_square_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) (hs : p ≠ 3) (pat : RowPattern g p) :
    ((p:ℤ)^padicValInt p (SixGaps.gapProduct g))^2 ∣ allRootSteps g := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr, hc, j, k, hk, ha⟩ := pat
  let N := padicValInt p (SixGaps.gapProduct g)
  let P := (p:ℤ)^N
  let F := (∏ s ∈ Finset.univ.erase r, SixGaps.gap g s) *
    ∏ s, SixGaps.gap (SixGaps.transpose g) s
  have d : SixGaps.gapProduct g = SixGaps.gap g r * F := by
    unfold SixGaps.gapProduct F
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  have pp := Nat.prime_iff_prime_int.mp hp
  have fu : ¬ (p:ℤ) ∣ F := by
    apply pp.not_dvd_mul
    · exact pp.not_dvd_finsetProd fun s h => hr s (Finset.mem_erase.mp h).1
    · exact pp.not_dvd_finsetProd fun s _ => hc s
  have power : P ∣ SixGaps.gap g r := by
    have all : P ∣ SixGaps.gapProduct g := padicValInt_dvd _
    rw [d] at all
    exact (pp.coprime_iff_not_dvd.mpr fu).pow_left.dvd_of_dvd_mul_right all
  let step (l : Fin 3) := g (indexPair r).2 l - g (indexPair r).1 l
  have take (l : Fin 3) (hl : l=j ∨ l=k) : P ∣ step l := by
    obtain ⟨u,a⟩ := ha l hl
    apply lift_step hp hs u a
    have eq : g (indexPair r).2 l^3 - g (indexPair r).1 l^3 = SixGaps.gap g r := by
      unfold SixGaps.gap
      linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 l 0]
    rwa [eq]
  have both : P^2 ∣ step j * step k := by
    rw [pow_two]
    exact mul_dvd_mul (take j (Or.inl rfl)) (take k (Or.inr rfl))
  have sub : ({j,k} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  have pair : P^2 ∣ pairRootSteps g r := by
    have h := Finset.prod_dvd_prod_of_subset _ _ step sub
    rw [Finset.prod_pair hk] at h
    exact both.trans h
  have h := Finset.dvd_prod_of_mem (pairRootSteps g) (Finset.mem_univ r)
  rw [Fin.prod_univ_three] at h
  exact pair.trans h

theorem square_dvd_steps {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ (RowPattern g p ∨ RowPattern (SixGaps.transpose g) p)) :
    (DeterminantCredit.credit S g)^2 ∣ rootSteps g := by
  unfold DeterminantCredit.credit
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul]
  apply DeterminantCredit.combine_primes _ (fun p h => (hs p h).1)
  intro p h
  obtain ⟨hp, hm, gr | gc⟩ := hs p h
  · rw [pow_mul]
    exact dvd_mul_of_dvd_left (axis_square_dvd hg hp (by omega) gr) _
  · have d := axis_square_dvd (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) hp (by omega) gc
    have eq : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g :=
      mul_comm _ _
    rw [eq] at d
    rw [pow_mul]
    exact dvd_mul_of_dvd_right d _

#print axioms square_dvd_steps

private theorem coprime_budgets {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 1) :
    IsCoprime (DeterminantCredit.credit S g) ((incidenceProduct g)^7 * (budget g)^4) := by
  unfold DeterminantCredit.credit
  apply IsCoprime.prod_left
  intro p hp
  obtain ⟨prime,split⟩ := hs p hp
  have different {q : ℕ} (hq : q.Prime) (hi : q % 3 = 2) (m n : ℕ) :
      IsCoprime ((p:ℤ)^m) ((q:ℤ)^n) := by
    have ne : p ≠ q := by rintro rfl; omega
    exact ((Nat.coprime_primes prime hq).mpr ne).isCoprime.pow
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      IsCoprime ((p:ℤ)^padicValInt p (SixGaps.gapProduct g)) (∏ r, pairContent f r) := by
    apply IsCoprime.prod_right
    intro r _
    unfold pairContent
    apply IsCoprime.prod_right
    intro j _
    apply IsCoprime.prod_right
    intro q hq
    have h := (mem_pairPrimes hf r j q).mp hq
    exact different h.1 h.2.1 _ _
  have rect : IsCoprime ((p:ℤ)^padicValInt p (SixGaps.gapProduct g)) (budget g) := by
    unfold budget blockProduct
    apply IsCoprime.prod_right
    intro r _
    apply IsCoprime.prod_right
    intro q hq
    have h := (mem_blockPrimes hg r q).mp hq
    exact different h.1 h.2.1 _ _
  exact (((axis hg).mul_right (axis (AxialSearch.transpose_grid hg))).pow_right).mul_right rect.pow_right

/-- Every power in this split class shares the root-step bound already used
for inert line, pair and rectangle primes, with no separate height factor. -/
theorem joint_steps {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ (RowPattern g p ∨ RowPattern (SixGaps.transpose g) p)) :
    (DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4) ∣ (rootSteps g)^2 := by
  have cp := coprime_budgets hg S (fun p h => ⟨(hs p h).1,(hs p h).2.1⟩)
  have dd := pow_dvd_pow_of_dvd (square_dvd_steps hg S hs) 2
  rw [← pow_mul] at dd
  exact cp.pow_left.mul_dvd dd (combined_dvd hg)

theorem joint_delta {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 1 ∧ (RowPattern g p ∨ RowPattern (SixGaps.transpose g) p)) :
    (DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4) <
      (SixGaps.gapProduct g)^2 := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    have step {i k : Fin 3} (hik : i < k) : 0 < rootStepProduct f i k :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hf.2.2.2.1 j hik)
    exact mul_pos (mul_pos (step (by decide)) (step (by decide))) (step (by decide))
  have pos : 0 < rootSteps g := mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))
  exact (Int.le_of_dvd (pow_pos pos 2) (joint_steps hg S hs)).trans_lt
    (pow_lt_pow_left₀ (rootSteps_lt_delta hg) pos.le (by decide))

#print axioms joint_steps
#print axioms joint_delta

end OMA.SemiMagicCubes.WholeSquareTwoAgreements
