import SlopeNonsplitWindow

/-! Prime exponents in the reduced complementary gap and in the root-slope denominator. -/

namespace OMA.SemiMagicCubes.SlopeComplementFactors

open RowSlopeSquare SlopeQuarticLocalClasses SlopeInertGapValuation SlopeNonsplitDenominators

private theorem orders (p : ℕ) [hp : Fact p.Prime] (s : ℚ) :
    (s.num.natAbs.factorization p : ℤ) = max (padicValRat p s) 0 ∧
    (s.den.factorization p : ℤ) = max (-padicValRat p s) 0 := by
  simp only [Nat.factorization_def _ hp.out, padicValRat_def]
  change ((padicValInt p s.num : ℤ) = _ ∧ _)
  rcases rat_primitive p s with hn|hd
  · rw [padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hn)]
    constructor <;> omega
  · have z := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hd)
    rw [padicValInt.of_nat] at z
    rw [z]
    constructor <;> omega

private theorem higher_prime {m n : ℕ} (hm : m≠0) (hn : n≠0) (nd : ¬ m ∣ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n.factorization p < m.factorization p := by
  rw [←Nat.factorization_prime_le_iff_dvd hm hn] at nd
  push Not at nd
  exact nd

/-- For every positive multiple N of the reduced gap denominator, failure of q.den ∣ N
requires a split prime to a strictly higher exponent in q.den than in N. -/
theorem excess_multiple {H K q : ℚ} (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1)
    {N : ℕ} (hn : N≠0) (multiple : (H/K).den ∣ N) (nd : ¬ q.den ∣ N) :
    ∃ p : ℕ, Nat.Prime p ∧ p%3=1 ∧ N.factorization p < q.den.factorization p := by
  obtain ⟨p,pr,e⟩ := higher_prime q.den_ne_zero hn nd
  have le := (Nat.factorization_prime_le_iff_dvd (H/K).den_ne_zero hn).mpr multiple p pr
  refine ⟨p,pr,?_,e⟩
  let _ : Fact p.Prime := ⟨pr⟩
  by_contra ns
  have a := (orders p q).2
  have b := (orders p (H/K)).2
  obtain ⟨pos,neg⟩ := (row_bounds ns qp q1 row).1
  by_cases z : 0≤padicValRat p q
  · have h := pos z; omega
  · have h := neg (by omega); omega

theorem excess_denominator {H K q : ℚ} (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1)
    (nd : ¬ q.den ∣ (H/K).den) :
    ∃ p : ℕ, Nat.Prime p ∧ p%3=1 ∧ (H/K).den.factorization p < q.den.factorization p :=
  excess_multiple qp q1 row (H/K).den_ne_zero dvd_rfl nd

private theorem abs_mul_den {r : ℚ} (hr : 0<r) : (r.num.natAbs:ℚ)=r*r.den := by
  have h := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le)
  exact (by simpa only [Int.cast_natCast] using h : (r.num.natAbs:ℚ)=(r.num:ℚ)).trans
    r.mul_den_eq_num.symm

/-- D is the numerator of the reduced fraction 1−H/K (hence D=B−A for H/K=A/B).
If the slope stays on the grid of denominator B, a prime in D loses exponent in
the numerator of 1−q. At 3 this costs at least a square in D, and at an inert
prime it costs at least a cube. -/
theorem complement_deficit {H K q : ℚ} (kp : 0<K) (qp : 0<q) (q1 : q<1)
    (row : HasRow H K q 1) (grid : q.den ∣ (H/K).den) :
    let D := (1-H/K).num.natAbs
    ∃ p : ℕ, p.Prime ∧ (1-q).num.natAbs.factorization p < D.factorization p ∧
      (p%3=1 ∨ (p=3 ∧ 9 ∣ D) ∨ (p%3=2 ∧ p^3 ∣ D)) := by
  let b := H/K
  have bq : b<q := by
    obtain ⟨x,d,hx,hd,h₁,h₂⟩ := row
    exact (div_lt_iff₀ kp).mpr (by simpa [mul_comm] using (slope_window qp q1 hx hd h₁ h₂).1)
  have cq := sub_pos.mpr q1
  have cb := sub_pos.mpr (bq.trans q1)
  have den : (q.den:ℚ) ≤ b.den := by exact_mod_cast Nat.le_of_dvd b.den_pos grid
  have small : (1-q).num.natAbs < (1-b).num.natAbs := by
    have h₁ := abs_mul_den cq
    have h₂ := abs_mul_den cb
    simp only [Rat.ofNat_sub_den] at h₁ h₂
    exact_mod_cast (show ((1-q).num.natAbs:ℚ) < (1-b).num.natAbs by
      rw [h₁,h₂]
      exact (mul_le_mul_of_nonneg_left den cq.le).trans_lt
        (mul_lt_mul_of_pos_right (sub_lt_sub_left bq 1) (by exact_mod_cast b.den_pos)))
  have pn : 0<(1-q).num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr cq).ne'
  have pb := pn.trans small
  obtain ⟨p,pr,e⟩ := higher_prime pb.ne' pn.ne' (fun d => small.not_ge (Nat.le_of_dvd pn d))
  refine ⟨p,pr,e,?_⟩
  let _ : Fact p.Prime := ⟨pr⟩
  by_cases sp : p%3=1
  · exact Or.inl sp
  have ae := (orders p (1-q)).1
  have be := (orders p (1-b)).1
  have eq : (K-H)/K=1-b := by dsimp [b]; field_simp
  have bd := (row_bounds sp qp q1 row).2
  rw [eq] at bd
  obtain ⟨pos,neg⟩ := bd
  have ap : 0<padicValRat p (1-q) := by
    by_contra! h; have := neg h; omega
  have ab := pos ap.le
  by_cases three : p=3
  · right; left
    refine ⟨three,?_⟩
    subst p
    have h : 2 ≤ (1-b).num.natAbs.factorization 3 := by omega
    exact (Nat.prime_three.pow_dvd_iff_le_factorization pb.ne').mpr h
  · right; right
    have nz : ¬ 3 ∣ p := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
    rw [Nat.dvd_iff_mod_eq_zero] at nz
    have inert : p%3=2 := by omega
    have ord := (row_orders inert qp q1 row).2
    rw [eq] at ord
    obtain ⟨k,hk⟩ := ord.2.2
    exact ⟨inert,(pr.pow_dvd_iff_le_factorization pb.ne').mpr (by omega)⟩

/-- A whole family of shapes forces excess of a split prime in the slope denominator.
The complementary numerator may contain inert primes to exponent two, and 3 once. -/
theorem forces_excess {H K q : ℚ} (kp : 0<K) (qp : 0<q) (q1 : q<1)
    (row : HasRow H K q 1) (ns : SlopeNonsplitGrid.NoSplit (1-H/K).num.natAbs)
    (ram : ¬ 9 ∣ (1-H/K).num.natAbs)
    (cub : ∀ p : ℕ, p.Prime → p%3=2 → ¬ p^3 ∣ (1-H/K).num.natAbs) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (H/K).den.factorization p < q.den.factorization p := by
  apply excess_denominator qp q1 row
  intro grid
  obtain ⟨p,pr,e,sp|⟨_,d⟩|⟨i,d⟩⟩ := complement_deficit kp qp q1 row grid
  · have d : p ∣ (1-H/K).num.natAbs := by
      by_contra nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd] at e; omega
    exact ns p pr d sp
  · exact ram d
  · exact cub p pr i d

#print axioms excess_multiple
#print axioms excess_denominator
#print axioms complement_deficit
#print axioms forces_excess

end OMA.SemiMagicCubes.SlopeComplementFactors
