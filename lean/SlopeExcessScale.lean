import SlopeNonsplitDenominators

/-! Excess denominator orders of a root-step slope determine the common scale modulo cubes. -/

namespace OMA.SemiMagicCubes.SlopeExcessScale

open RowSlopeSquare SlopeInertGapValuation

variable {p : ℕ} [hp : Fact p.Prime]

private theorem norm_profile (hp3 : p≠3) {t : ℚ} (ht : 0<t) :
    2*min (padicValRat p t) 0 ≤ padicValRat p (normStep t) ∧
      (padicValRat p t≠0 → padicValRat p (normStep t)=2*min (padicValRat p t) 0) := by
  let a := 3*t*(t+1)
  have ap : 0<a := by dsimp [a]; positivity
  have sp : 0<t+1 := by positivity
  have repr : normStep t=a+1 := by unfold normStep a; ring
  have three : padicValRat p 3=0 := by
    rw [show (3:ℚ)=((3:ℕ):ℚ) by norm_num,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
      (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h))]; rfl
  have va : padicValRat p a=padicValRat p t+padicValRat p (t+1) := by
    rw [show a=3*t*(t+1) by rfl,padicValRat.mul (by positivity) sp.ne',
      padicValRat.mul (by norm_num) ht.ne',three,zero_add]
  have one := padicValRat.one (p:=p)
  rw [repr]
  by_cases neg : padicValRat p t<0
  · have vt := padicValRat.add_eq_of_lt (p:=p) sp.ne' ht.ne' one_ne_zero (one ▸ neg)
    have h := padicValRat.add_eq_of_lt (p:=p) (show a+1≠0 by positivity) ap.ne' one_ne_zero
      (show padicValRat p a < padicValRat p 1 by omega)
    rw [h,va,vt,min_eq_left neg.le]
    omega
  · have vt := padicValRat.min_le_padicValRat_add (p:=p) sp.ne'
    have h := padicValRat.min_le_padicValRat_add (p:=p) (show a+1≠0 by positivity)
    rw [min_eq_right (by omega : 0≤padicValRat p t)]
    constructor
    · omega
    · intro nz
      rw [add_comm a,padicValRat.add_eq_of_lt (show 1+a≠0 by positivity) one_ne_zero ap.ne'
        (show padicValRat p 1 < padicValRat p a by omega),one]
      decide

theorem gap_profile (hp3 : p≠3) {x d : ℚ} (hx : 0<x) (hd : 0<d) :
    let a := padicValRat p x
    let b := padicValRat p d
    b+2*min a b ≤ padicValRat p (gap x d) ∧
      (a≠b → padicValRat p (gap x d)=b+2*min a b) := by
  dsimp only
  have repr : gap x d=d^3*normStep (x/d) := by unfold gap normStep; field_simp [hd.ne']; ring
  have prof := norm_profile hp3 (div_pos hx hd)
  rw [padicValRat.div hx.ne' hd.ne'] at prof
  have nz : normStep (x/d)≠0 := by unfold normStep; positivity
  rw [repr,padicValRat.mul (pow_ne_zero _ hd.ne') nz,padicValRat.pow]
  constructor
  · omega
  · intro neq
    have := prof.2 (by omega)
    omega

/-- If v(q) is negative and strictly below v(H/K), then the first step qd and
the first root have the same order, and v(K)=3v(qd)−v(q). -/
theorem excess_order {H K q x d : ℚ} (hq : 0<q) (hx : 0<x) (hd : 0<d)
    (b : (x+q*d)^3=x^3+H) (c : (x+d)^3=x^3+K)
    (hp3 : p≠3) (neg : padicValRat p q<0) (excess : padicValRat p q<padicValRat p (H/K)) :
    padicValRat p x=padicValRat p (q*d) ∧
      padicValRat p K=3*padicValRat p (q*d)-padicValRat p q := by
  have sp := mul_pos hq hd
  have hs : gap x (q*d)=H := by unfold gap; linarith only [b]
  have ht : gap x d=K := by unfold gap; linarith only [c]
  have pos (s : ℚ) (h : 0<s) : 0<gap x s := by
    unfold gap; exact sub_pos.mpr ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (lt_add_of_pos_right x h))
  have hpH : H≠0 := hs ▸ (pos _ sp).ne'
  have hpK : K≠0 := ht ▸ (pos _ hd).ne'
  rw [padicValRat.div hpH hpK] at excess
  have a := gap_profile hp3 hx sp
  have z := gap_profile hp3 hx hd
  dsimp only at a z
  rw [hs] at a
  rw [ht] at z
  have step := padicValRat.mul (p:=p) hq.ne' hd.ne'
  have eq : padicValRat p x=padicValRat p (q*d) := by
    by_contra ne
    have hh := a.2 ne
    by_cases small : padicValRat p x < padicValRat p (q*d)
    · have kk := z.2 (by omega)
      omega
    · omega
  have result := z.2 (by omega)
  exact ⟨eq,by omega⟩

/-- An excess denominator prime is split, and its exponent equals v(K) modulo three. -/
theorem row_congruence {H K q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1)
    (neg : padicValRat p q<0) (excess : padicValRat p q<padicValRat p (H/K)) :
    p%3=1 ∧ (-padicValRat p q)%3=padicValRat p K%3 := by
  have split : p%3=1 := by
    by_contra ns
    have h := ((SlopeNonsplitDenominators.row_bounds ns hq hq1 row).1.2 neg.le).2
    omega
  obtain ⟨x,d,hx,hd,b,c⟩ := row
  rw [one_mul] at c
  have h := (excess_order hq hx hd b c (by omega) neg excess).2
  exact ⟨split,by omega⟩

/-- At fixed gaps the exponents of every pair of such slope denominators agree modulo three. -/
theorem pair_congruence {H K q r : ℚ} (hq : 0<q) (hq1 : q<1) (a : HasRow H K q 1)
    (hr : 0<r) (hr1 : r<1) (b : HasRow H K r 1)
    (nq : padicValRat p q<0) (eq : padicValRat p q<padicValRat p (H/K))
    (nr : padicValRat p r<0) (er : padicValRat p r<padicValRat p (H/K)) :
    (-padicValRat p q)%3=(-padicValRat p r)%3 :=
  (row_congruence hq hq1 a nq eq).2.trans (row_congruence hr hr1 b nr er).2.symm

/-- The order of the reduced denominator agrees with the negative part of the rational valuation. -/
theorem den_order (z : ℚ) :
    (z.den.factorization p : ℤ)=max (-padicValRat p z) 0 := by
  simp only [Nat.factorization_def _ hp.out,padicValRat_def]
  rcases SlopeQuarticLocalClasses.rat_primitive p z with hn|hd
  · have h := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hn)
    rw [h]; omega
  · have h := padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hd)
    rw [padicValInt.of_nat] at h
    omega

/-- The excess test in terms of ordinary factorizations of the two reduced denominators. -/
theorem denominator_congruence {H K q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1)
    (excess : (H/K).den.factorization p < q.den.factorization p) :
    p%3=1 ∧ (q.den.factorization p : ℤ)%3=padicValRat p K%3 := by
  have a := den_order (p:=p) q
  have b := den_order (p:=p) (H/K)
  have neg : padicValRat p q<0 := by omega
  have le : padicValRat p q<padicValRat p (H/K) := by omega
  rw [max_eq_left (by omega)] at a
  rw [a]
  exact row_congruence hq hq1 row neg le

#print axioms den_order
#print axioms denominator_congruence
#print axioms norm_profile
#print axioms gap_profile
#print axioms excess_order
#print axioms row_congruence
#print axioms pair_congruence

end OMA.SemiMagicCubes.SlopeExcessScale
