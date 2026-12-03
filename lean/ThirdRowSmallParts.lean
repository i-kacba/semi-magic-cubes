import ThirdRowSmallPartsSieve
import ThirdRowExclusivePatterns

/-! If two of the three primitive root differences have small exclusive factors,
the scale-133 discriminant has no square value. -/

namespace OMA.SemiMagicCubes.ThirdRowSmallParts

open RowLabelDenominators Row.Differences RowSlopeSquare ThirdRowDenominator

private theorem not_both (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (lo : ∀ i, 1 < r.rootDen i) (m : Fin 3) :
    ¬ (r.rootDen (edges m).1.castSucc ≤ 97 ∧ r.rootDen (edges m).2.castSucc ≤ 97) := by
  rintro ⟨hl,hr⟩
  let s := r.differences
  have cert := check m (root_mem r _ (lo _) hl) (root_mem r _ (lo _) hr)
  have inner := List.all_eq_true.mp cert _ (twist_mem r s hH hK (edges m).1)
  have blocked := List.all_eq_true.mp inner _ (twist_mem r s hH hK (edges m).2)
  change (!viable (reconstruct m _ _).1 (reconstruct m _ _).2)=true at blocked
  rw [←s.step_eq_twist,←s.step_eq_twist] at blocked
  have recover : reconstruct m (s.step (edges m).1) (s.step (edges m).2) = (s.q,s.v) := by
    fin_cases m <;> simp [reconstruct,edges,step,v]
  rw [recover] at blocked
  have sz := integer_square r s
  rw [hH,hK] at sz
  have cop : s.q.Coprime s.v := by simpa [v] using s.cop
  have e := s.E_eq
  rw [hH,hK] at e
  have pos := s.E_pos
  have ord : s.q < s.v := by dsimp [v]; exact Nat.lt_add_of_pos_right s.tp
  have good : viable s.q s.v = true := by
    simp only [viable, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨s.qp,ord,by omega,cop⟩,sz⟩
  simp [good] at blocked

theorem two_large (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (lo : ∀ i, 1 < r.rootDen i) :
    (97 < r.rootDen 0 ∧ 97 < r.rootDen 1) ∨ (97 < r.rootDen 0 ∧ 97 < r.rootDen 2) ∨
      (97 < r.rootDen 1 ∧ 97 < r.rootDen 2) := by
  have a : ¬ (r.rootDen 0 ≤ 97 ∧ r.rootDen 1 ≤ 97) := not_both r hH hK lo 0
  have b : ¬ (r.rootDen 0 ≤ 97 ∧ r.rootDen 2 ≤ 97) := not_both r hH hK lo 1
  have c : ¬ (r.rootDen 1 ≤ 97 ∧ r.rootDen 2 ≤ 97) := not_both r hH hK lo 2
  omega

private theorem pair_bound (r : Row) {i j : Fin 4} (ij : i ≠ j) {B a b : ℕ} (ab : a ≤ b)
    (small : ∀ n : Fin b, B < n.val → (∀ p ∈ n.val.primeFactors, p%3=1) → n.val=a)
    (hi : B < r.rootDen i) (hj : B < r.rootDen j) (one : 1 < r.rootDen i) :
    a*b ≤ r.rootDen i*r.rootDen j := by
  have size (k : Fin 4) (hk : B < r.rootDen k) : r.rootDen k = a ∨ b ≤ r.rootDen k := by
    by_cases h : r.rootDen k < b
    · left; apply small ⟨r.rootDen k,h⟩ hk
      intro p hp
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
      exact ((r.prime_dvd_rootDen_iff pp k).mp pd).2.1
    · exact Or.inr (Nat.le_of_not_gt h)
  have different : r.rootDen i ≠ r.rootDen j := by
    intro h
    have cp := r.rootDen_coprime ij
    rw [←h,Nat.coprime_self] at cp
    omega
  rcases size i hi with x|x <;> rcases size j hj with y|y
  · exact (different (x.trans y.symm)).elim
  · exact Nat.mul_le_mul x.ge y
  · rw [Nat.mul_comm (r.rootDen i)]; exact Nat.mul_le_mul y.ge x
  · exact Nat.mul_le_mul (ab.trans x) y

theorem height (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (lo : ∀ i, 1 < r.rootDen i) :
    1021657 ≤ r.w := by
  have upper (i j : Fin 4) (ne : i≠j) (hi : 97<r.rootDen i) (hj : 97<r.rootDen j) :
      103*109 ≤ r.rootDen i*r.rootDen j :=
    pair_bound r ne (by decide) (by decide +kernel) hi hj (lo i)
  have lower (i j : Fin 4) (ne : i≠j) : 7*13 ≤ r.rootDen i*r.rootDen j :=
    pair_bound r ne (by decide) (by decide +kernel) (lo i) (lo j) (lo i)
  have dvd := Nat.le_of_dvd r.hw r.product_dvd
  rw [Fin.prod_univ_four] at dvd
  apply le_trans _ dvd
  rcases two_large r hH hK lo with ⟨h0,h1⟩ | ⟨h0,h2⟩ | ⟨h1,h2⟩
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul (upper 0 1 (by decide) h0 h1) (lower 2 3 (by decide))
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul (upper 0 2 (by decide) h0 h2) (lower 1 3 (by decide))
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul (upper 1 2 (by decide) h1 h2) (lower 0 3 (by decide))

theorem third_base_height {T : ℚ} (h : Compatible T) (h₁ : T≠13824/133) (h₂ : T≠1520875/3591) :
    ∃ w : ℕ, T.den=133*w^3 ∧ 1021657 ≤ w := by
  obtain ⟨r,hH,hK,_,hd,fr,_⟩ := ThirdRowExclusivePatterns.third_row_patterns h h₁ h₂
  refine ⟨r.w,hd,height r hH hK (fun i => ?_)⟩
  have pos := r.rootDen_pos i
  by_contra! hsmall
  have one : r.rootDen i=1 := by omega
  apply fr i
  rw [r.label_den,one,one_pow]

#print axioms two_large
#print axioms height
#print axioms third_base_height

end OMA.SemiMagicCubes.ThirdRowSmallParts

