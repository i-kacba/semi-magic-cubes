import SlopeNonsplitDenominators

/-! A finite grid of root slopes, independent of the common scale, when
the reduced slope denominator has no prime divisor congruent to one modulo three. -/

namespace OMA.SemiMagicCubes.SlopeNonsplitGrid

open RowSlopeSquare SlopeInertGapValuation SlopeNonsplitDenominators

def NoSplit (n : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ n → p%3≠1

private theorem part_eq {n : ℕ} (hn : n≠0) (ns : NoSplit n) : nonsplitPart n=n := by
  have eq : n.factorization.filter (fun p => p%3≠1)=n.factorization := by
    ext p
    simp only [Finsupp.filter_apply]
    split_ifs with h
    · rfl
    · by_cases pr : p.Prime
      · exact (Nat.factorization_eq_zero_of_not_dvd (fun d => h (ns p pr d))).symm
      · exact (Nat.factorization_eq_zero_of_not_prime n pr).symm
  rw [nonsplitPart,eq,Nat.prod_factorization_pow_eq_self hn]

theorem denominator_dvd {H K q : ℚ} (qp : 0 < q) (q1 : q < 1)
    (row : HasRow H K q 1) (ns : NoSplit q.den) : q.den ∣ (H/K).den := by
  have h := (row_parts qp q1 row).1.1
  rwa [part_eq q.den_ne_zero ns] at h

private theorem grid_of_dvd {q : ℚ} {n : ℕ} (hn : 0 < n) (qp : 0 < q) (q1 : q < 1)
    (d : q.den ∣ n) : ∃ j : Fin n, 0 < j.val ∧ q=(j.val:ℚ)/n := by
  obtain ⟨z,hz⟩ := d
  let j := q.num.natAbs*z
  have num : (q.num.natAbs:ℚ)=(q.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (Int.natAbs_of_nonneg (Rat.num_pos.mpr qp).le)
  have eq : q*n=(j:ℚ) := by
    dsimp [j]
    rw [hz,Nat.cast_mul,Nat.cast_mul,num,←mul_assoc,q.mul_den_eq_num]
  have np : 0 < (n:ℚ) := by exact_mod_cast hn
  have pos : 0 < j := by exact_mod_cast (show 0<(j:ℚ) by rw [←eq]; positivity)
  have lt : j<n := by exact_mod_cast (show (j:ℚ)<n by rw [←eq]; simpa using mul_lt_mul_of_pos_right q1 np)
  exact ⟨⟨j,lt⟩,pos,(eq_div_iff np.ne').mpr eq⟩

/-- At every scale with reduced gap ratio β, every slope with split-free denominator
lies on the same finite grid of mesh 1/β.den. -/
theorem finite_grid {H K q : ℚ} (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1)
    (ns : NoSplit q.den) : ∃ j : Fin (H/K).den, 0 < j.val ∧ q=(j.val:ℚ)/(H/K).den :=
  grid_of_dvd (H/K).den_pos qp q1 (denominator_dvd qp q1 row ns)

/-- At the ratio shared by the two known scale-133 rows, the only possible slope
with split-free denominator at any positive scale is 1/8. This value is attained. -/
theorem only_eighth {H K q : ℚ} (kp : 0 < K) (ratio : H/K=1147/65624)
    (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1) :
    NoSplit q.den ↔ q=1/8 := by
  constructor
  · intro ns
    have d := denominator_dvd qp q1 row ns
    rw [ratio] at d
    rw [show (1147/65624:ℚ).den=8*(13*631) by decide +kernel] at d
    have c₁ := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr
      (fun h => ns 13 (by decide) h (by decide))
    have pr : Nat.Prime 631 := by norm_num
    have c₂ := pr.coprime_iff_not_dvd.mpr (fun h => ns 631 pr h (by decide))
    have small := (c₁.symm.mul_right c₂.symm).dvd_mul_right.mp d
    obtain ⟨j,jp,eq⟩ := grid_of_dvd (by decide : 0 < 8) qp q1 small
    have ord := (row_orders (p:=2) (by decide) qp q1 row).1
    rw [ratio,show padicValRat 2 (1147/65624) = -3 by decide +kernel] at ord
    obtain ⟨x,l,hx,hl,hb,hc⟩ := row
    have bound := (slope_window qp q1 hx hl hb hc).2
    have upper : q^3 < H/K := (lt_div_iff₀ kp).mpr (by simpa [mul_comm] using bound)
    rw [ratio] at upper
    have smallq := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
      (upper.trans (by norm_num : (1147/65624:ℚ)<(3/8)^3))
    have jl : j.val<3 := by exact_mod_cast (show (j.val:ℚ)<3 by rw [eq] at smallq; norm_num at smallq; linarith)
    rcases (show j.val=1 ∨ j.val=2 by omega) with j₁|j₂
    · simpa only [j₁,Nat.cast_one,Nat.cast_ofNat] using eq
    · have bad : q=1/4 := by rw [eq,j₂]; norm_num
      rw [bad,show padicValRat 2 (1/4) = -2 by decide +kernel] at ord
      obtain ⟨k,h⟩ := ord.2.2
      omega
  · rintro rfl
    intro p pr d
    rw [show (1/8:ℚ).den=2^3 by decide +kernel] at d
    have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)
    subst p
    decide

theorem attained : ∃ H K : ℚ, 0<K ∧ H/K=1147/65624 ∧ HasRow H K (1/8) 1 :=
  ⟨152551,8727992,by norm_num,by norm_num,SlopeInertGapDirections.scale133_dyadic.2.2.2.1⟩

#print axioms denominator_dvd
#print axioms finite_grid
#print axioms only_eighth
#print axioms attained

end OMA.SemiMagicCubes.SlopeNonsplitGrid
