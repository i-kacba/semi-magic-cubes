import WholeSquareSixShiftParameter
import WholeSquareSixShiftLocal

/-! Prime multiplication in the subgroup at infinity on y² = x³ + 9. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftGrowth
open WholeSquareSixShiftArithmetic WholeSquareSixShiftSaturation WholeSquareSixShiftDenominators
open WholeSquareSixShiftInfinity WholeSquareSixShiftParameter WholeSquareSixShiftLocal
open ExclusiveDiagonalReduction

theorem multiple_param {p : ℕ} [hp : Fact p.Prime] {Q : E.Point} (out : AtInfinity p Q)
    (pos : 0<padicValRat p (param Q)) (k : ℕ) :
    ∃ h : ℚ, Intg p h ∧ param (k • Q)=(k:ℚ)*param Q+(param Q)^3*h := by
  let s := param Q
  obtain ⟨si,sz⟩ := zero_of_val pos
  obtain ⟨H,mem⟩ := subgroup p hp.out
  induction k with
  | zero => refine ⟨0,intg_zero,?_⟩; simp [param,X,Y]
  | succ k ih =>
    obtain ⟨u,ui,eq⟩ := ih
    let a := (k:ℚ)+s^2*u
    have ai : Intg p a := intg_add (intg_nat k) (intg_mul (intg_pow si 2) ui)
    have rep : param (k • Q)=s*a := by rw [eq]; dsimp [a,s]; ring
    obtain ⟨v,vi,add⟩ := param_add ((mem _).mp (H.nsmul_mem ((mem _).mpr out) k))
      out si sz ai intg_one rep (mul_one s).symm
    refine ⟨u+v,intg_add ui vi,?_⟩
    rw [succ_nsmul,add,eq,Nat.cast_succ]; ring

/-- At every prime, multiplication by a prime raises the depth by exactly
the valuation of the multiplier whenever the two points are affine. -/
theorem prime_depth {p l : ℕ} [hp : Fact p.Prime] (hl : l.Prime) {Q : E.Point}
    (d : p∣delta Q) (nz : (l:ℕ) • Q≠0) :
    padicValNat p (delta (l • Q))=padicValNat p l+padicValNat p (delta Q) := by
  have qnz : Q≠0 := by intro z; rw [z,nsmul_zero] at nz; contradiction
  obtain ⟨x,y,e,pt⟩ := affine_of_nonzero qnz
  have out : AtInfinity p Q := Or.inr d
  have base := affine_depth e (pt ▸ out)
  rw [←pt] at base
  obtain ⟨H,mem⟩ := subgroup p hp.out
  have out' := (mem _).mp (H.nsmul_mem ((mem _).mpr out) l)
  obtain ⟨a,b,f,total⟩ := affine_of_nonzero nz
  have ending := affine_depth f (total ▸ out')
  rw [←total] at ending
  obtain ⟨h,hi,exp⟩ := multiple_param out base.2.1 l
  let s := param Q
  have sp : 0<padicValRat p s := base.2.1
  have sn : s≠0 := by intro z; rw [z,padicValRat.zero] at sp; omega
  have ln : (l:ℚ)≠0 := by exact_mod_cast hl.ne_zero
  have lead : padicValRat p ((l:ℚ)*s)=(padicValNat p l:ℤ)+padicValRat p s := by
    rw [padicValRat.mul ln sn,padicValRat.of_nat]
  have low : (padicValNat p l:ℤ)≤1 := by
    by_cases h : p=l
    · subst l; rw [padicValNat.self hp.out.one_lt]; decide
    · rw [padicValNat.eq_zero_of_not_dvd (fun d => h ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp d))]; decide
  have depth : padicValRat p (param (l • Q))=padicValRat p ((l:ℚ)*s) := by
    change param (l • Q)=(l:ℚ)*s+s^3*h at exp
    by_cases hz : h=0
    · simp [exp,hz]
    · have large : padicValRat p ((l:ℚ)*s)<padicValRat p (s^3*h) := by
        rw [lead,padicValRat.mul (pow_ne_zero 3 sn) hz,padicValRat.pow]
        have := val_nonneg hi
        change (padicValNat p l:ℤ)+padicValRat p s<3*padicValRat p s+padicValRat p h
        omega
      have totalnz : (l:ℚ)*s+s^3*h≠0 := by
        rw [←exp]; intro z
        have pos := ending.2.1
        rw [z,padicValRat.zero] at pos; omega
      rw [exp,padicValRat.add_eq_min totalnz (mul_ne_zero ln sn) (mul_ne_zero (pow_ne_zero 3 sn) hz)
        large.ne,min_eq_left large.le]
  rw [lead,ending.1] at depth
  exact_mod_cast depth.trans (congrArg ((padicValNat p l:ℤ)+·) base.1)

theorem prime_growth : PrimeGrowth := by
  intro p l hp hl _ Q d k h
  let : Fact p.Prime := ⟨hp⟩
  change p^k∣delta (l • Q) at h
  by_cases nz : l • Q=0
  · rw [nz] at h; exact h.trans (one_dvd _)
  · apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero hl.ne_zero (delta_pos Q).ne')).mpr
    rw [padicValNat.mul hl.ne_zero (delta_pos Q).ne',←prime_depth hl d nz]
    exact (padicValNat_dvd_iff_le (delta_pos _).ne').mp h

#print axioms multiple_param
#print axioms prime_depth
#print axioms prime_growth
end OMA.SemiMagicCubes.WholeSquareSixShiftGrowth

