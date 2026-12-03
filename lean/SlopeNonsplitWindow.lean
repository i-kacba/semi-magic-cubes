import SlopeNonsplitGrid

/-! Scale-free bounds on the finite root-slope grid for a prescribed rational gap ratio. -/

namespace OMA.SemiMagicCubes.SlopeNonsplitWindow

open RowSlopeSquare SlopeNonsplitGrid

/-- For β=A/B in lowest terms, every split-free slope is j/B with A<j<B and j³<AB². -/
theorem numerator_window {H K q : ℚ} (hp : 0 < H) (kp : 0 < K) (qp : 0 < q)
    (q1 : q < 1) (row : HasRow H K q 1) (ns : NoSplit q.den) :
    let b := H/K
    ∃ j : Fin b.den, b.num.natAbs < j.val ∧ j.val^3 < b.num.natAbs*b.den^2 ∧
      q=(j.val:ℚ)/b.den := by
  let b := H/K
  have bp : 0 < b := div_pos hp kp
  have dn : 0 < (b.den:ℚ) := by exact_mod_cast b.den_pos
  have num : (b.num.natAbs:ℚ)=(b.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
      (Int.natAbs_of_nonneg (Rat.num_pos.mpr bp).le)
  obtain ⟨j,_,eq⟩ := finite_grid qp q1 row ns
  obtain ⟨x,d,hx,hd,h₁,h₂⟩ := row
  obtain ⟨lo,hi⟩ := slope_window qp q1 hx hd h₁ h₂
  have l : b<q := (div_lt_iff₀ kp).mpr (by simpa [mul_comm] using lo)
  have h : q^3<b := (lt_div_iff₀ kp).mpr (by simpa [mul_comm] using hi)
  have jeq : q*(b.den:ℚ)=j.val := (eq_div_iff dn.ne').mp eq
  have numeq : b*b.den=(b.num.natAbs:ℚ) := b.mul_den_eq_num.trans num.symm
  have lower := mul_lt_mul_of_pos_right l dn
  rw [numeq,jeq] at lower
  have upper := mul_lt_mul_of_pos_right h (pow_pos dn 3)
  rw [←mul_pow,jeq,show b*(b.den:ℚ)^3=b*b.den*(b.den:ℚ)^2 by ring,numeq] at upper
  exact ⟨j,by exact_mod_cast lower,by exact_mod_cast upper,eq⟩

/-- If the two reduced gap coordinates A and B are consecutive, every row at every
positive scale has a split prime in its reduced slope denominator. -/
theorem consecutive_requires_split {H K q : ℚ} (hp : 0 < H) (kp : 0 < K)
    (adj : (H/K).num.natAbs+1=(H/K).den) (qp : 0 < q) (q1 : q < 1) (row : HasRow H K q 1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ q.den ∧ p%3=1 := by
  by_contra! h
  have ns : NoSplit q.den := fun p pr d => h p pr d
  obtain ⟨j,lower,_,_⟩ := numerator_window hp kp qp q1 row ns
  have := j.isLt
  omega

#print axioms numerator_window
#print axioms consecutive_requires_split

end OMA.SemiMagicCubes.SlopeNonsplitWindow
