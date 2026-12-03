import SlopeComplementFactors

/-! Complete grid containing both known slopes at reduced gap ratio 1147/65624. -/

namespace OMA.SemiMagicCubes.SlopeGapGrid133

open RowSlopeSquare SlopeQuarticFibers SlopeComplementFactors

/-- After setting q=j/459368 the scaled quartic discriminant is this integer. -/
def quartic (j : ℤ) := 12*1147*7*j*(459368-j)^2 - 3*(1147*49*65624-j^2)^2

private theorem grid_square {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1) {j : ℕ} (jq : q=(j:ℚ)/459368) :
    ∃ z : ℤ, quartic j=z*z := by
  have he : H=(1147/65624)*K := (div_eq_iff kp.ne').mp ratio
  have hp : 0<H := he ▸ mul_pos (by norm_num) kp
  have ke : K=H*(65624/1147) := by rw [he]; ring
  rw [ke] at row
  obtain ⟨y,d,pt,_,_⟩ := (row_iff_quartic hp qp q1).mp row
  have ys := pt.2.2.2.2.2.1
  rw [jq] at ys
  have sq : (1147*65624*49*y)^2 = ((quartic j:ℤ):ℚ) := by
    unfold quartic disc at *
    push_cast
    linear_combination (1147*65624*49)^2*ys
  exact Rat.isSquare_intCast_iff.mp ⟨_,by simpa only [pow_two] using sq.symm⟩

/-- Each mask has bit r set whenever r is a square modulo its modulus. -/
private def masks : List (ℕ × ℕ) := [
  (207,6542529963830505291107230393697584741712718953758267728536083),
  (221,1902691931378299041757545416576313148667104431336290058356702519827),
  (145,27266872713514405148132382317945327327445619),
  (209,209811146529127514956564413316475112471491885929986824330086963)]

private theorem masks_ok : masks.all (fun e => (List.range e.1).all
    fun i => e.2.testBit (i^2 % e.1)) = true := by decide +kernel

private def passes (t : ℤ) := masks.all fun e => e.2.testBit (t.natAbs % e.1)

private theorem passes_square (z : ℤ) : passes (z*z)=true := by
  apply List.all_eq_true.mpr
  intro e he
  have pos : 0<e.1 := by
    have h : masks.all (fun v => decide (0<v.1))=true := by decide +kernel
    simpa using List.all_eq_true.mp h e he
  have table := List.all_eq_true.mp masks_ok e he
  have ok := List.all_eq_true.mp table (z.natAbs%e.1) (List.mem_range.mpr (Nat.mod_lt _ pos))
  change e.2.testBit ((z*z).natAbs % e.1) = true
  rw [Int.natAbs_mul,←pow_two,Nat.pow_mod]
  exact ok

private def check (j : ℕ) :=
  let t := quartic j
  decide (119215 ≤ j) || j == 57421 || j == 78244 || !passes t || (Int.sqrt t)^2 != t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem table (part : Fin 7) : (List.range 128).all (fun block => (List.range 128).all
    fun k => check (8030+16384*part.val+128*block+k))=true := by
  fin_cases part <;> decide +kernel

/-- The strict archimedean window has exactly the integer range [8030,119215).
A square discriminant within it allows at most the two displayed numerators. -/
theorem square_on_grid {j : ℕ} (lo : 8029<j) (hi : j^3<1147*65624^2*7^3)
    (sqv : ∃ z : ℤ, quartic j=z*z) : j=57421 ∨ j=78244 := by
  have jhi : j<119215 := by
    by_contra! h
    have t := Nat.pow_le_pow_left h 3
    omega
  let k := j-8030
  have pa : k/16384 < 7 := by dsimp [k]; omega
  have bl : k%16384/128 < 128 := by omega
  have rem : k%128 < 128 := Nat.mod_lt _ (by decide)
  have c := List.all_eq_true.mp (List.all_eq_true.mp (table ⟨_,pa⟩) (k%16384/128)
    (List.mem_range.mpr bl)) (k%128) (List.mem_range.mpr rem)
  have jeq : 8030+16384*(k/16384)+128*(k%16384/128)+k%128=j := by dsimp [k]; omega
  change check (8030+16384*(k/16384)+128*(k%16384/128)+k%128)=true at c
  rw [jeq] at c
  obtain ⟨z,eq⟩ := sqv
  have root : (Int.sqrt (z*z))^2=z*z := by rw [Int.sqrt_eq,sq,←Int.natCast_mul,Int.natAbs_mul_self]
  simpa [check,eq,passes_square,root,Nat.not_le.mpr jhi] using c

/-- At every positive scale with this gap ratio, the combined grid for the two known
slopes contains exactly those two possible slopes. Both occur at the known scale. -/
theorem grid_iff_known {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1) :
    q.den ∣ 459368 ↔ q=1/8 ∨ q=31/182 := by
  constructor
  · intro dv
    obtain ⟨u,hu⟩ := dv
    let j := q.num.natAbs*u
    have num : (q.num.natAbs:ℚ)=(q.num:ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ))
        (Int.natAbs_of_nonneg (Rat.num_pos.mpr qp).le)
    have den : (459368:ℚ)=(q.den:ℚ)*u := by exact_mod_cast hu
    have w : q*459368=(j:ℚ) := by dsimp [j]; rw [den,←mul_assoc,q.mul_den_eq_num,Nat.cast_mul,num]
    have jq := (eq_div_iff (by norm_num : (459368:ℚ)≠0)).mpr w
    have cert := grid_square kp ratio qp q1 row jq
    obtain ⟨x,d,hx,hd,h₁,h₂⟩ := row
    obtain ⟨lo,hi⟩ := slope_window qp q1 hx hd h₁ h₂
    have l : H/K<q := (div_lt_iff₀ kp).mpr (by simpa [mul_comm] using lo)
    have h : q^3<H/K := (lt_div_iff₀ kp).mpr (by simpa [mul_comm] using hi)
    rw [ratio,jq] at l h
    have jl : (8029:ℚ)<j := by linarith
    have jh : (j:ℚ)^3<1147*65624^2*7^3 := by rw [div_pow] at h; linarith
    rcases square_on_grid (by exact_mod_cast jl) (by exact_mod_cast jh) cert with h|h
    · left; rw [jq,h]; norm_num
    · right; rw [jq,h]; norm_num
  · rintro (rfl|rfl) <;> decide +kernel

theorem grid_iff_eighth {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1) : q.den ∣ 65624 ↔ q=1/8 := by
  constructor
  · intro dvd
    rcases (grid_iff_known kp ratio qp q1 row).mp (dvd.trans (by decide)) with h|h
    · exact h
    · subst q; exact False.elim ((by decide +kernel : ¬ (31/182:ℚ).den ∣ 65624) dvd)
  · rintro rfl; decide +kernel

theorem third_excess {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1) (a : q≠1/8) (b : q≠31/182) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (459368:ℕ).factorization p < q.den.factorization p := by
  apply excess_multiple qp q1 row (by decide)
  · rw [ratio]; decide +kernel
  · intro d
    exact ((grid_iff_known kp ratio qp q1 row).mp d).elim a b

/-- Applies to the three distinct slopes in the normalized square criterion. -/
theorem triple_excess {H K : ℚ} (kp : 0<K) (ratio : H/K=1147/65624) (q : Fin 3 → ℚ)
    (inj : Function.Injective q) (rows : ∀ i, 0<q i ∧ q i<1 ∧ HasRow H K (q i) 1) :
    ∃ i p, Nat.Prime p ∧ p%3=1 ∧ (459368:ℕ).factorization p < (q i).den.factorization p := by
  suffices h : ∃ i, q i≠1/8 ∧ q i≠31/182 by
    obtain ⟨i,a,b⟩ := h
    exact ⟨i,third_excess kp ratio (rows i).1 (rows i).2.1 (rows i).2.2 a b⟩
  by_contra! h
  have choices (i) : q i=1/8 ∨ q i=31/182 := or_iff_not_imp_left.mpr (h i)
  have h01 : q 0≠q 1 := fun eq => (by decide : (0:Fin 3)≠1) (inj eq)
  have h02 : q 0≠q 2 := fun eq => (by decide : (0:Fin 3)≠2) (inj eq)
  have h12 : q 1≠q 2 := fun eq => (by decide : (1:Fin 3)≠2) (inj eq)
  rcases choices 0 with h|h <;> rcases choices 1 with h'|h' <;>
    rcases choices 2 with h''|h'' <;> first | exact h01 (h.trans h'.symm) | exact h02 (h.trans h''.symm) | exact h12 (h'.trans h''.symm)

#print axioms square_on_grid
#print axioms grid_iff_known
#print axioms grid_iff_eighth
#print axioms third_excess
#print axioms triple_excess

end OMA.SemiMagicCubes.SlopeGapGrid133
