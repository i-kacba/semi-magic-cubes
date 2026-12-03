import WholeSquarePairSecantGram
import CubeProgressions
import EdgeProductGluing

/-! Common denominators across both axes and the six signed-diagonal budgets.
The canonical height comparison and arithmetic Bézout applications are written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareAllAxisSecantBudget

open scoped BigOperators

section Rings
variable {R : Type*} [CommRing R]

theorem slope_numerators (a b c d : R) :
    (c+d)*(b-a)-(a+b)*(d-c) = 2*(b*c-a*d) ∧
    (b+d)*(c-a)-(a+c)*(d-b) = 2*(b*c-a*d) ∧
    (c+d)*(b-a)+(a+b)*(d-c) = (b+c)*(d-a)-(a+d)*(c-b) ∧
    (b+d)*(c-a)+(a+c)*(d-b) = (b+c)*(d-a)+(a+d)*(c-b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem step_shared (a b c d : R) : (b-a)-(d-c) = (c-a)-(d-b) := by ring

def plusCenter (s t q : R) : R := 2*s*t+4*q^2

def minusCenter (s t q : R) : R :=
  4*q*(s+t)*(s^2+s*t+t^2)-6*s^2*t^2-(4*(s^2+t^2)+6*s*t)*(t-s)^2

theorem plus_center {s t A B q : R}
    (hA : 3*A^2=4*q*t-s^2) (hB : 3*B^2=4*q*s-t^2) :
    4*(s+t+q)^2-6*(s^2+t^2+s*t+A^2+B^2)=plusCenter s t q := by
  unfold plusCenter
  linear_combination -2*hA-2*hB

theorem minus_center {s t A B q : R}
    (hA : 3*A^2=4*q*t-s^2) (hB : 3*B^2=4*q*s-t^2) :
    9*(t^2*A^2+s^2*B^2)-6*(s^2+t^2+s*t+A^2+B^2)*(t-s)^2 = minusCenter s t q := by
  unfold minusCenter
  linear_combination (3*t^2-2*(t-s)^2)*hA+(3*s^2-2*(t-s)^2)*hB

theorem minus_both (s t A B : R) :
    9*(t*A-s*B)^2-6*(s^2+t^2+s*t+A^2+B^2+A*B)*(t-s)^2 =
      9*(t^2*A^2+s^2*B^2)-6*(s^2+t^2+s*t+A^2+B^2)*(t-s)^2-6*A*B*(s^2+s*t+t^2) ∧
    9*(t*A+s*B)^2-6*(s^2+t^2+s*t+A^2+B^2-A*B)*(t-s)^2 =
      9*(t^2*A^2+s^2*B^2)-6*(s^2+t^2+s*t+A^2+B^2)*(t-s)^2+6*A*B*(s^2+s*t+t^2) := by
  constructor <;> ring

theorem arch_cross (s t A B q : R) :
    let C := plusCenter s t q
    let D := minusCenter s t q
    let M := s^2+s*t+t^2
    (C-6*A*B)*(D+6*A*B*M)-(C+6*A*B)*(D-6*A*B*M) =
      12*A*B*M*((2*q-s-t)^2+3*(t-s)^2) := by
  dsimp only [plusCenter, minusCenter]
  ring

theorem diagonal_steps (a b c d : R) :
    (a+d)*(3*(d-a)^2+(a+d)^2)=4*(a^3+d^3) ∧
    (b+c)*(3*(c-b)^2+(b+c)^2)=4*(b^3+c^3) := by constructor <;> ring

theorem denominator_coprime {m n : R} (h : IsCoprime m n) (k : R) :
    IsCoprime (m^2+k*n^2) (n^2) := by
  have hp : IsCoprime (m^2) (n^2) := h.pow_left.pow_right
  simpa [mul_comm] using hp.add_mul_right_left k

theorem shared_complement (x y z u v w : R) :
    (x+u)+(y+v)+(z+w) = (x+y+z)+(u+v+w) := by ring

end Rings

section Fields
variable {K : Type*} [Field K]

theorem slope_eliminates_step {a b c d : K} (ha : a+d ≠ 0) (hb : b+c ≠ 0)
    (h : a^3+d^3=b^3+c^3) :
    3*(b*c-a*d)=((b+c)-(a+d))*((a+d)+(b+c)+(a^3+d^3)/((a+d)*(b+c))) := by
  field_simp
  linear_combination (a+d)*h

theorem antipodes_at_shared_good_prime {a b c d : K}
    (h3 : (3 : K) ≠ 0) (hs : a+d=b+c) (hc : a^3+d^3=b^3+c^3)
    (hD : b^3 ≠ a^3) (hU : c^3 ≠ a^3) : d = -a ∧ c = -b := by
  by_cases z : a+d=0
  · have z' : b+c=0 := hs.symm.trans z
    exact ⟨by linear_combination z, by linear_combination z'⟩
  · have e : (a+d)^3-(b+c)^3=0 := by rw [hs,sub_self]
    have prod : 3*(a+d)*(a*d-b*c)=0 := by linear_combination e-hc-3*b*c*hs
    have x : a*d=b*c := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero h3 z))
    have r : (a-b)*(a-c)=0 := by linear_combination a*hs-x
    rcases mul_eq_zero.mp r with rb | rc
    · exact (hD (by rw [←sub_eq_zero.mp rb])).elim
    · exact (hU (by rw [←sub_eq_zero.mp rc])).elim

end Fields

theorem adjacent_gaps_unequal {a b c : ℚ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    b^3-a^3 ≠ c^3-b^3 := by
  intro h
  apply OMA.SemiMagicCubes.CubeProgressions.no_positive_rational_cube_progression ha hab hbc
  linear_combination -h

theorem cubefree_square_budget (M n : ℕ) (h : n^2 ≤ M) : (M*n)^2 ≤ M^3 := by
  rw [mul_pow, pow_succ]
  exact Nat.mul_le_mul_left _ h

/-- The twist factor in the reduced denominator is a square. -/
theorem square_twist_loss {D q u M N : ℕ} (hq : q ≠ 0)
    (hu : u.Coprime q) (hMN : M.Coprime N)
    (h : M*(D^2*q^6)=u^3*N^2) :
    ∃ t : ℕ, N=q^3*t ∧ D^2=(u^3).gcd (D^2)*t^2 ∧ M*t*D^2=(u*t)^3 := by
  have hdiv : q^3 ∣ N := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    have hqd : (q^3)^2 ∣ u^3*N^2 := by
      rw [← h]
      exact ⟨M*D^2, by ring⟩
    exact ((hu.symm.pow_left 3).pow 2 3).dvd_of_dvd_mul_left hqd
  obtain ⟨t, hN⟩ := hdiv
  have htN : t ∣ N := ⟨q^3, by simpa [mul_comm] using hN⟩
  have hMt := hMN.coprime_dvd_right htN
  have hc : M*D^2=u^3*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hq) 6)
    calc
      q^6*(M*D^2) = M*(D^2*q^6) := by ring
      _ = u^3*N^2 := h
      _ = q^6*(u^3*t^2) := by rw [hN]; ring
  have hleft : (M*D^2).gcd (t^2*D^2) = D^2 := by
    rw [Nat.gcd_mul_right,(hMt.pow_right 2).gcd_eq_one,one_mul]
  have hright : (u^3*t^2).gcd (t^2*D^2) = (u^3).gcd (D^2)*t^2 := by
    rw [mul_comm (t^2) (D^2),Nat.gcd_mul_right]
  refine ⟨t,hN,hleft.symm.trans ((congrArg (fun x => x.gcd (t^2*D^2)) hc).trans hright),?_⟩
  calc
    M*t*D^2 = (M*D^2)*t := by ring
    _ = (u*t)^3 := by rw [hc]; ring

theorem inert_ordinate_norm {p : ℕ} [Fact p.Prime] (hp : p%3=2)
    (h24 : (24 : ZMod p) ≠ 0) {m n : ZMod p} (h : m^2+432*n^2=0) :
    m=0 ∧ n=0 := by
  have hnorm : (m-12*n)^2+(m-12*n)*(24*n)+(24*n)^2=0 := by linear_combination h
  obtain ⟨hm, hn⟩ := EdgeGluing.inert_quadratic_residue hp hnorm
  have hn0 := (mul_eq_zero.mp hn).resolve_left h24
  exact ⟨by simpa [hn0] using hm, hn0⟩

theorem twist_digit_floor {M t D u p : ℕ} (hM : M ≠ 0) (ht : t ≠ 0)
    (hD : D ≠ 0) (hu : u ≠ 0) (h : M*t*D^2=(u*t)^3) :
    D.factorization p % 3 ≤ M.factorization p + t.factorization p := by
  have e := congrArg (fun a : ℕ => a.factorization p) h
  rw [Nat.factorization_mul (mul_ne_zero hM ht) (pow_ne_zero _ hD),
    Nat.factorization_mul hM ht, Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_mul hu ht] at e
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
  omega

theorem inert_twist_digit_floor {M t D u p : ℕ} (hM : M ≠ 0) (ht : t ≠ 0)
    (hD : D ≠ 0) (hu : u ≠ 0) (h : M*t*D^2=(u*t)^3) (hp : ¬ p ∣ M) :
    D.factorization p % 3 ≤ t.factorization p := by
  simpa [Nat.factorization_eq_zero_of_not_dvd hp] using
    (twist_digit_floor (p:=p) hM ht hD hu h)

theorem height_floors {c i l t m h C : ℝ} (hc : c ≤ m+t) (hi : i ≤ t)
    (hm : 6*l+2*t ≤ m) (hh : m ≤ 6*(h+C)) :
    c/9+l/3 ≤ h+C ∧ l+i/3 ≤ h+C := by constructor <;> linarith

theorem three_layouts (h a b c : ℝ) :
    (h-a)+(h-b)+(h-c)=3*h-(a+b+c) := by ring

theorem layout_from_weighted_total {I : Type*} [Fintype I] [Nonempty I]
    (H W : I → ℝ) (rho : ℝ) (h : (∑ i, W i) ≤ rho*(∑ i, H i)) :
    ∃ i, W i ≤ rho*H i := by
  classical
  by_contra hn
  let i : I := Classical.choice inferInstance
  have point (j : I) : rho*H j < W j := lt_of_not_ge (fun le => hn ⟨j,le⟩)
  have strict : (∑ j, rho*H j) < ∑ j, W j :=
    Finset.sum_lt_sum (fun j _ => (point j).le) ⟨i,Finset.mem_univ _,point i⟩
  rw [← Finset.mul_sum] at strict
  exact (not_lt_of_ge h) strict

theorem weighted_parallelogram {a b c s₀ s₁ s₂ d₀ d₁ d₂ : ℝ}
    (h₀ : s₀+d₀=2*(a+b)) (h₁ : s₁+d₁=2*(a+c)) (h₂ : s₂+d₂=2*(b+c)) :
    15*d₀+15*d₁+13*d₂ = 56*(a+b+c)+4*a-(15*s₀+15*s₁+13*s₂) := by
  linear_combination 15*h₀+15*h₁+13*h₂

/-- The edges on which point signs switch the chosen secant form an even subset. -/
theorem packet_switch_credit (a b c A B C : ℝ) :
    min (min (a+b+c) (A+B+c)) (min (A+b+C) (a+B+C)) =
      a+b+c-max (max 0 ((a-A)+(b-B))) (max ((a-A)+(c-C)) ((b-B)+(c-C))) := by
  simp only [← min_sub_sub_left, sub_zero]
  congr 2 <;> ring

theorem layout_credit (H ha hb hc a b c k rho : ℝ) :
    max (max (rho*(H-ha)-k*(b+c)) (rho*(H-hb)-k*(a+c))) (rho*(H-hc)-k*(a+b)) =
      rho*H-k*(a+b+c)+max (max (k*a-rho*ha) (k*b-rho*hb)) (k*c-rho*hc) := by
  simp only [← max_add_add_left]
  congr 2 <;> ring

theorem additive_absorption_cutoff {H B z C R f : ℝ}
    (h : H ≤ B+C) (hz : z ≤ 18*H+R) (hf : B ≤ H-f) :
    f ≤ C ∧ z ≤ 18*B+18*C+R := by constructor <;> linarith

theorem relative_margin_upper {H B z C R rho : ℝ} (hr : rho ≤ 1)
    (h : H ≤ B+C) (hz : z ≤ 18*H+R) :
    rho*H-B ≤ C-(1-rho)*(z-R)/18 := by
  have hd : 0 ≤ (1-rho)*(18*H+R-z) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h, hd]

theorem class_budget {b H z L C₁ C₂ rho : ℝ} (hr : 0 ≤ rho)
    (h₁ : 387*L ≤ b+C₁) (h₂ : b ≤ rho*H) (h₃ : H ≤ (8/3)*z+C₂) :
    L ≤ (8*rho/1161)*z+(C₁+rho*C₂)/387 := by
  have h := mul_le_mul_of_nonneg_left h₃ hr
  linarith

theorem inert_class_budget {B H z I N C₁ C₂ rho : ℝ} (hr : 0 ≤ rho)
    (h₁ : 1161*I+81*N ≤ B+C₁) (h₂ : B ≤ rho*H) (h₃ : H ≤ (8/3)*z+C₂) :
    I+(3/43)*N ≤ (8*rho/3483)*z+(C₁+rho*C₂)/1161 := by
  have h := mul_le_mul_of_nonneg_left h₃ hr
  linarith

theorem spectral_class_budget {D H z L C₁ C₂ : ℝ}
    (h₁ : L/3 ≤ D+C₁) (h₂ : D ≤ H/108) (h₃ : H ≤ (8/3)*z+C₂) :
    L ≤ (2/27)*z+3*C₁+C₂/36 := by linarith

#print axioms slope_numerators
#print axioms step_shared
#print axioms plus_center
#print axioms minus_center
#print axioms minus_both
#print axioms arch_cross
#print axioms diagonal_steps
#print axioms denominator_coprime
#print axioms shared_complement
#print axioms slope_eliminates_step
#print axioms antipodes_at_shared_good_prime
#print axioms adjacent_gaps_unequal
#print axioms cubefree_square_budget
#print axioms square_twist_loss
#print axioms inert_ordinate_norm
#print axioms twist_digit_floor
#print axioms inert_twist_digit_floor
#print axioms height_floors
#print axioms three_layouts
#print axioms layout_from_weighted_total
#print axioms weighted_parallelogram
#print axioms packet_switch_credit
#print axioms layout_credit
#print axioms additive_absorption_cutoff
#print axioms relative_margin_upper
#print axioms class_budget
#print axioms inert_class_budget
#print axioms spectral_class_budget

end OMA.SemiMagicCubes.WholeSquareAllAxisSecantBudget
