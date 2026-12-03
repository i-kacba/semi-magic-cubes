import SlopeInertGapDirections

/-! Outside the split primes, the reduced height of each root-step ratio is controlled
by the corresponding height of the cube-gap ratio, independently of the common scale. -/

namespace OMA.SemiMagicCubes.SlopeNonsplitDenominators

open RowSlopeSquare SlopeQuarticLocalClasses SlopeInertGapValuation

private theorem ternary_norm (t : ℚ) :
    padicValRat 3 (normStep t)=min (1+2*padicValRat 3 t) 0 := by
  by_cases tn : t=0
  · subst t; decide +kernel
  by_cases sn : t+1=0
  · have eq : t = -1 := by linarith
    subst t; decide +kernel
  have one : padicValRat 3 1=0 := by decide +kernel
  have three : padicValRat 3 3=1 := by decide +kernel
  have eq : normStep t=1+(3*t)*(t+1) := by unfold normStep; ring
  have zn : 1+(3*t)*(t+1)≠0 := by nlinarith only [sq_nonneg (2*t+1)]
  have pn : (3*t)*(t+1)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) tn) sn
  have pv : padicValRat 3 ((3*t)*(t+1))=1+padicValRat 3 t+padicValRat 3 (t+1) := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) tn) sn,padicValRat.mul (by norm_num) tn,three]
  rw [eq]
  by_cases small : padicValRat 3 t<0
  · have s := padicValRat.add_eq_of_lt (p:=3) sn tn (by norm_num) (one ▸ small)
    rw [s] at pv
    rw [padicValRat.add_eq_min zn (by norm_num) pn (by omega),one,pv]
    omega
  · have s := padicValRat.min_le_padicValRat_add (p:=3) sn
    rw [one] at s
    rw [padicValRat.add_eq_of_lt zn (by norm_num) pn (by omega),one]
    omega

theorem ternary_gap {x d : ℚ} (xn : x≠0) (dn : d≠0) :
    padicValRat 3 (gap x d)=padicValRat 3 d+min (2*padicValRat 3 d) (1+2*padicValRat 3 x) := by
  have ne : normStep (x/d)≠0 := by unfold normStep; nlinarith only [sq_nonneg (2*(x/d)+1)]
  have e : gap x d=d^3*normStep (x/d) := by unfold gap normStep; field_simp [dn]; ring
  rw [e,padicValRat.mul (pow_ne_zero _ dn) ne,padicValRat.pow,ternary_norm,padicValRat.div xn dn]
  omega

def Bounds (a b : ℤ) := (0≤a → a≤b ∧ b≤3*a) ∧ (a≤0 → 3*a≤b ∧ b≤a)

private theorem relative {p : ℕ} [hp : Fact p.Prime] (ns : p%3≠1) {x s t : ℚ}
    (xn : x≠0) (sn : s≠0) (tn : t≠0) :
    Bounds (padicValRat p (s/t)) (padicValRat p (gap x s/gap x t)) := by
  by_cases three : p=3
  · subst p
    have ne (d : ℚ) (hd : d≠0) : gap x d≠0 := by
      intro z
      have e := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (sub_eq_zero.mp z)
      exact hd (by linarith only [e])
    rw [padicValRat.div (ne s sn) (ne t tn),ternary_gap xn sn,ternary_gap xn tn,padicValRat.div sn tn]
    constructor <;> intro h <;> constructor <;> omega
  · have hnot : ¬3 ∣ p := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp d).symm
    rw [Nat.dvd_iff_mod_eq_zero] at hnot
    rw [gap_ratio (by omega : p%3=2) xn sn tn]
    constructor <;> intro h <;> constructor <;> omega

/-- Uniform two-sided bounds for H/K and (K−H)/K, including the ramified prime 3. -/
theorem row_bounds {p : ℕ} [Fact p.Prime] (ns : p%3≠1) {H K q : ℚ}
    (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1) :
    Bounds (padicValRat p q) (padicValRat p (H/K)) ∧
    Bounds (padicValRat p (1-q)) (padicValRat p ((K-H)/K)) := by
  obtain ⟨x,d,hx,hd,hs,ht⟩ := row
  rw [one_mul] at ht
  have a := relative ns hx.ne' (mul_ne_zero qp.ne' hd.ne') hd.ne'
  rw [show gap x (q*d)=H by unfold gap; linarith only [hs],
    show gap x d=K by unfold gap; linarith only [ht],mul_div_cancel_right₀ _ hd.ne'] at a
  refine ⟨a,?_⟩
  have b := relative ns (add_pos hx hd).ne' (neg_ne_zero.mpr (mul_ne_zero (sub_pos.mpr q1).ne' hd.ne'))
    (neg_ne_zero.mpr hd.ne')
  have e : gap (x+d) (-((1-q)*d))=H-K := by
    unfold gap
    rw [show x+d+-((1-q)*d)=x+q*d by ring]
    linarith only [hs,ht]
  rw [e,show gap (x+d) (-d)=-K by unfold gap; rw [add_neg_cancel_right]; linarith only [ht],
    neg_div_neg_eq,mul_div_cancel_right₀ _ hd.ne',show (H-K)/(-K)=(K-H)/K by ring] at b
  exact b

/-- Integer factors seen by all nonsplit primes, including their full exponents. -/
noncomputable def nonsplitPart (n : ℕ) :=
  (n.factorization.filter (fun p => p%3≠1)).prod (· ^ ·)

private theorem part_dvd {a b : ℕ} (h : ∀ p : ℕ, Nat.Prime p → p%3≠1 → a.factorization p≤b.factorization p) :
    nonsplitPart a ∣ b := by
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  simp only [Finsupp.filter_apply]
  split_ifs with ns
  · by_cases pr : p.Prime
    · exact h p pr ns
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  · exact Nat.zero_le _

private theorem denominator_order (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (padicValNat p q.den:ℤ)=max (-padicValRat p q) 0 := by
  rw [padicValRat_def]
  rcases rat_primitive p q with au|bu
  · rw [padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).not.mp au)]
    omega
  · have h := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (q.den:ℤ) p).not.mp bu)
    rw [padicValInt.of_nat] at h
    rw [h]; omega

private theorem numerator_order (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (padicValNat p q.num.natAbs:ℤ)=max (padicValRat p q) 0 := by
  have h := denominator_order p q
  rw [padicValRat_def] at h ⊢
  change (padicValInt p q.num:ℤ)=_
  omega

private theorem parts {s b : ℚ}
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], p%3≠1 → Bounds (padicValRat p s) (padicValRat p b)) :
    (nonsplitPart s.num.natAbs ∣ b.num.natAbs ∧ nonsplitPart b.num.natAbs ∣ s.num.natAbs^3) ∧
    (nonsplitPart s.den ∣ b.den ∧ nonsplitPart b.den ∣ s.den^3) := by
  constructor <;> constructor <;> apply part_dvd <;> intro p pr ns <;>
    let _ : Fact p.Prime := ⟨pr⟩
  all_goals
    obtain ⟨pos,neg⟩ := h p ns
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_def _ pr]
    have hn₁ := numerator_order p s
    have hn₂ := numerator_order p b
    have hd₁ := denominator_order p s
    have hd₂ := denominator_order p b
    by_cases z : 0≤padicValRat p s
    · have a := pos z
      omega
    · have a := neg (by omega)
      omega

/-- For every actual slope and each of its two root steps, the entire nonsplit part
of the reduced numerator divides the gap numerator; conversely the gap's nonsplit
part divides the cube of the root numerator. The same holds for the denominators. -/
theorem row_parts {H K q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1) :
    let b := H/K
    (nonsplitPart q.den ∣ b.den ∧ nonsplitPart b.den ∣ q.den^3) ∧
    (nonsplitPart q.num.natAbs ∣ b.num.natAbs ∧ nonsplitPart b.num.natAbs ∣ q.num.natAbs^3) ∧
    (nonsplitPart (1-q).num.natAbs ∣ ((K-H)/K).num.natAbs ∧
      nonsplitPart ((K-H)/K).num.natAbs ∣ (1-q).num.natAbs^3) := by
  have a := parts (s:=q) (b:=H/K) fun p _ ns => (row_bounds (p:=p) ns qp q1 row).1
  have c := parts (s:=1-q) (b:=(K-H)/K) fun p _ ns => (row_bounds (p:=p) ns qp q1 row).2
  exact ⟨a.2,a.1,c.1⟩

#print axioms ternary_gap
#print axioms row_bounds
#print axioms row_parts

end OMA.SemiMagicCubes.SlopeNonsplitDenominators
