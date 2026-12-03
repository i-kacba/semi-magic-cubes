import WholeSquareMarkedUniformAmplification
import WholeSquareMatchedDirectionHeight

/-! Effective enumeration of the two axial supports and an explicit
conditional height transfer. -/
namespace OMA.SemiMagicCubes.WholeSquareMatchedSupportBudget

open WholeSquareMarkedUniformAmplification (prime_weight_cutoff)
open scoped BigOperators

abbrev Digits := Fin 3 × Fin 3

def relative (d : Digits) : Fin 3 := d.2-d.1

def active : Finset Digits := Finset.univ.filter (· ≠ (0,0))

def pairs (r : Fin 3) : Finset Digits :=
  active.filter (fun d => relative d=r)

theorem local_counts :
    active.card=8 ∧ (pairs 0).card=2 ∧ (pairs 1).card=3 ∧ (pairs 2).card=3 := by
  decide

/-- Count active digit assignments on the actual union of the supports.
A prime on the diagonal has two choices. Each prescribed relative
nonzero digit leaves three choices. -/
theorem specified_relative_count {S : Finset ℕ} (r : ℕ → Fin 3) :
    (∏ p ∈ S, (pairs (r p)).card) =
      2^(S.filter (fun p => r p=0)).card * 3^(S.filter (fun p => r p≠0)).card := by
  classical
  have count (x : Fin 3) : (pairs x).card=if x=0 then 2 else 3 := by
    fin_cases x <;> decide
  simp only [count]
  rw [←Finset.prod_filter_mul_prod_filter_not S (fun p => r p=0) (fun p => if r p=0 then 2 else 3)]
  congr 1
  · rw [←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    simp [ (Finset.mem_filter.mp hp).2 ]
  · rw [←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    simp [ (Finset.mem_filter.mp hp).2 ]

/-- The diagonal and relative supports may both vary. Over a fixed
union T, all choices are accounted for by eight possibilities per prime. -/
theorem union_count_power {T : ℕ} (tn : 0<T) (m : ℕ) :
    (8^T.primeFactors.card)^m ≤ ((8:ℕ)^m)^((8:ℕ)^m)*T := by
  rw [←pow_mul,Nat.mul_comm T.primeFactors.card m,pow_mul]
  exact prime_weight_cutoff (Nat.one_le_pow _ _ (by decide)) tn

/-- Summing over every possible union at most B is effective even when
the number and sizes of its prime factors vary. -/
theorem union_menu_bound (m B X : ℕ) (cap : ((8:ℕ)^m)^((8:ℕ)^m)*B≤X^m)
    (hm : 0 < m) :
    (∑ T ∈ Finset.Icc 1 B, 8^T.primeFactors.card)≤B*X := by
  calc
    _ ≤ ∑ _T ∈ Finset.Icc 1 B, X := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hT
      have h := (union_count_power hl m).trans ((Nat.mul_le_mul_left _ hu).trans cap)
      by_contra! e
      exact (not_lt_of_ge h) (pow_lt_pow_left₀ e (Nat.zero_le _) hm.ne')
    _ = B*X := by simp

/-- The added height inequality is an input. An upper bound for
each support, with combined exponent smaller than r, gives a
computable height ceiling if the input is effective. -/
theorem conditional_height {Z C P Q A B k u v r : ℕ} (hz : 0<Z) (room : u+v<r)
    (height : Z^r≤C*(P*Q)^k) (diagonal : P^k≤A*Z^u)
    (relativeBound : Q^k≤B*Z^v) : Z^(r-(u+v))≤C*A*B := by
  have h : Z^r≤(C*A*B)*Z^(u+v) := calc
    _ ≤ C*(P*Q)^k := height
    _ = C*(P^k*Q^k) := by rw [mul_pow]
    _ ≤ C*((A*Z^u)*(B*Z^v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul diagonal relativeBound)
    _ = _ := by rw [pow_add]; ac_rfl
  have eq : r=r-(u+v)+(u+v) := by omega
  rw [eq,pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hz _)

/-- The projective T-reading is a product of the gap ratio and a
quotient of cell values. Unit cells preserve the depth of the gap ratio. -/
theorem unit_read_order {p : ℕ} [Fact p.Prime] {θ A B : ℚ}
    (hn : θ ≠ 0) (an : A ≠ 0) (bn : B ≠ 0)
    (ua : padicValRat p A=0) (ub : padicValRat p B=0) :
    padicValRat p (θ*(A/B))=padicValRat p θ := by
  rw [padicValRat.mul hn (div_ne_zero an bn),padicValRat.div an bn,ua,ub,sub_self,add_zero]

/-- One-sided directional contacts pay an extra third of the prime log
in the two-packet budget. The geometric contact input is explicit. -/
theorem extra_direction_budget {S : Finset ℕ} {d e : ℕ → Fin 3} {w : ℕ → ℝ}
    {exc disc ample eps Clocal Cdisc Cvojta extra : ℝ}
    (contact : (2/3)*(WholeSquareMatchedDiscriminantHeight.axisMass S d w+
        WholeSquareMatchedDiscriminantHeight.axisMass S e w)+
        (2/3)*WholeSquareMatchedDiscriminantHeight.shared S d e w+extra/3≤exc+Clocal)
    (discriminant : disc≤(2/3)*(WholeSquareMatchedDiscriminantHeight.covered S d (fun _=>0) w+
      WholeSquareMatchedDiscriminantHeight.covered S e (fun _=>0) w)+Cdisc)
    (vojta : exc≤disc+eps*ample+Cvojta) :
    (2/3)*(WholeSquareMatchedDiscriminantHeight.shared S d e w+
      WholeSquareMatchedDiscriminantHeight.second S d w+
      WholeSquareMatchedDiscriminantHeight.second S e w)+extra/3 ≤
      eps*ample+(Clocal+Cdisc+Cvojta) := by
  have h := WholeSquareMatchedDirectionHeight.two_model_budget
    (exc:=exc-extra/3) (eps:=eps) (ample:=ample) (Clocal:=Clocal) (Cvojta:=Cvojta-extra/3)
    (by linarith only [contact]) discriminant (by linarith only [vojta])
  linarith only [h]

/-- The fixed Fermat twist retains both individual cubic classes along
the entire positive rational locus. -/
theorem fixed_twist_classes {X Y : ℚ} (xn : X ≠ 0) (eq : X^3-Y^3=7) :
    let T := Y^3/X^3
    T=(Y/X)^3 ∧ 1-T=7*(1/X)^3 ∧ T*(1-T)=7*(Y/X^2)^3 := by
  dsimp only
  constructor
  · rw [div_pow]
  constructor
  · field_simp [xn]
    linear_combination eq
  · field_simp [xn]
    linear_combination Y^3 * eq

/-- Among active primes, only the one-sided digit-one cases carry
neither a common nor a digit-two contribution. -/
theorem remaining_digits (a b : Fin 3) (active : a≠0 ∨ b≠0)
    (oneAxis : a=0 ∨ b=0) (ha : a≠2) (hb : b≠2) :
    (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by
  revert active oneAxis ha hb
  fin_cases a <;> fin_cases b <;> decide

#print axioms local_counts
#print axioms specified_relative_count
#print axioms union_count_power
#print axioms union_menu_bound
#print axioms conditional_height
#print axioms unit_read_order
#print axioms extra_direction_budget
#print axioms fixed_twist_classes
#print axioms remaining_digits

end OMA.SemiMagicCubes.WholeSquareMatchedSupportBudget
