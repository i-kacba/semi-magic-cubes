import WholeSquareFaceNormChartMinimum
import WholeSquareAllSplitLocal

/-! A split-prime lift with unit cofactors at all nine cells. -/
namespace OMA.SemiMagicCubes.WholeSquareFaceNormChartLocal

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareFaceNormCofactor
open WholeSquareMixedMinor (minor m)

private def phase {F : Type} [Field F] (w : F) : Grid F :=
  ![![1,1,1],![1,w,w^2],![1,w^2,w]]

private theorem phase_cubes {F : Type} [Field F] {w : F} (w3 : w^3=1)
    (i j : Fin 3) : (phase w i j)^3=1 := by
  have ww : (w^2)^3=1 := by
    rw [←pow_mul, show (2:ℕ)*3=3*2 by decide, pow_mul, w3, one_pow]
  fin_cases i <;> fin_cases j <;> simp [phase,w3,ww]

private theorem phase_units {F : Type} [Field F] {w : F} (w3 : w^3=1)
    (w1 : w≠1) (c3 : (3:F)≠0) :
    (Matrix.of (phase w)).det ≠ 0 ∧ minor (phase w) ≠ 0 ∧
      ∀ i j, cof (phase w) i j ≠ 0 := by
  have w0 : w≠0 := by rintro rfl; norm_num at w3
  have w4 : w^2*w^2=w := by rw [←pow_add, show (2:ℕ)+2=4 by decide, pow_succ, w3, one_mul]
  have w2 : w^2≠1 := by
    intro e
    have t : w^3=w := by rw [pow_succ, e, one_mul]
    exact w1 (t.symm.trans w3)
  have wn : w-1≠0 := sub_ne_zero.mpr w1
  have v : w^2-w≠0 := by rw [show w^2-w=w*(w-1) by ring]; exact mul_ne_zero w0 wn
  have det : (Matrix.of (phase w)).det=3*w*(w-1) := by
    simp [Matrix.det_fin_three,phase,w4]
    ring
  have km : minor (phase w)=(Matrix.of (phase w)).det := by
    simp [minor,m,Matrix.det_fin_three,phase]
    ring
  have dn : (Matrix.of (phase w)).det≠0 := det ▸ mul_ne_zero (mul_ne_zero c3 w0) wn
  refine ⟨dn, by rw [km]; exact dn, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cof,diag,anti,phase,next_zero,next_one,next_two,prev_zero,prev_one,prev_two,
      w4, ← pow_two, v, wn] <;> exact sub_ne_zero.mpr w2.symm

def values (L : ℤ) (i j : Fin 3) : ℤ :=
  1+L*(3*(i.val:ℤ)+(j.val:ℤ))

/-- All six gap depths are positive in this lift, while the ordinary
determinant, the mixed determinant, and all nine ordinary cofactors
are units at the same prime. -/
theorem balanced_lift {p : ℕ} [hp : Fact p.Prime] (hsplit : p % 3 = 1)
    {L : ℤ} (hL : (p : ℤ) ∣ L) :
    ∃ g : Grid ℤ_[p],
      (∀ i j, g i j^3=(values L i j : ℤ_[p])) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧
      PadicInt.toZMod (minor g) ≠ 0 ∧
      ∀ i j, PadicInt.toZMod (cof g i j) ≠ 0 := by
  obtain ⟨w,w3,w1⟩ := WholeSquareAllSplitLocal.exists_phase hsplit
  have c3 : (3 : ZMod p)≠0 := by
    intro h
    have d : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d
    omega
  have step (i j : Fin 3) :
      ∃ x : ℤ_[p], x^3=(values L i j : ℤ_[p]) ∧ PadicInt.toZMod x=phase w i j := by
    let B : ℤ := (phase w i j).val
    have b : (B : ZMod p)=phase w i j := by simp [B]
    have v : (values L i j : ZMod p)=1 := by
      have l : (L : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd L p).mpr hL
      unfold values
      push_cast
      rw [l,zero_mul,add_zero]
    have bp : phase w i j≠0 := by
      intro h
      simpa [h] using phase_cubes w3 i j
    obtain ⟨x,hx,hr⟩ := RowPrimePatternControl.root_near (p := p) (u := values L i j) (A := B)
      (by push_cast; rw [b]; exact mul_ne_zero c3 (pow_ne_zero 2 bp))
      (by push_cast; rw [b, v, phase_cubes w3 i j, sub_self])
    exact ⟨x,hx,b ▸ hr⟩
  choose g gc gr using step
  obtain ⟨dn,kn,cn⟩ := phase_units w3 w1 c3
  refine ⟨g,gc,?_,?_,?_,?_⟩
  · intro i j h
    simpa [← gr i j, h] using phase_cubes w3 i j
  · simpa only [Matrix.det_fin_three, Matrix.of_apply, map_add, map_sub, map_mul, gr] using dn
  · simpa only [minor,m,map_add,map_sub,map_mul,gr] using kn
  · intro i j
    simpa only [cof,diag,anti,map_add,map_sub,map_mul,gr] using cn i j

#print axioms balanced_lift

end OMA.SemiMagicCubes.WholeSquareFaceNormChartLocal
