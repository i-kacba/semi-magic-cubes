import Mathlib

/-! The three norm-one ratios of an ordered row give a nondegenerate six-term unit equation. -/
namespace OMA.SemiMagicCubes.RowUnitEquation

abbrev E := QuadraticAlgebra ℚ (-1) (-1)
private def zeta : E := ⟨0,1⟩
private def num (x y : ℚ) : E := ⟨x,-y⟩
private def den (x y : ℚ) : E := ⟨x+y,y⟩

/-- The six terms multiplied by the three conjugate denominators. -/
private def cleared (a b c : ℚ) : Fin 6 → E :=
  let A := num a b
  let B := num b c
  let C := num a c
  let A' := den a b
  let B' := den b c
  let C' := den a c
  ![A'*B'*C', A*B*C, zeta*A*B'*C, zeta*A'*B*C,
    (zeta*zeta)*A*B'*C', (zeta*zeta)*A'*B*C']

private theorem cleared_sum (a b c : ℚ) : ∑ i, cleared a b c i = 0 := by
  ext <;> simp [cleared, num, den, zeta, Fin.sum_univ_succ] <;> ring

private def mon (a u v : ℚ) : Fin 9 → ℚ :=
  ![a^3,a^2*u,a^2*v,a*u^2,a*u*v,a*v^2,u^3,u^2*v,u*v^2]

private def reCoeff : Fin 6 → Fin 9 → ℤ :=
  ![![3,3,0,-1,-3,-1,-1,-2,-1],
      ![-3,-9,-6,-8,-9,-2,-2,-3,-1],
      ![3,9,3,8,7,1,2,3,1],
      ![3,6,6,4,7,2,1,2,1],
      ![-3,-6,0,-4,-1,1,-1,-1,0],
      ![-3,-3,-3,1,-1,-1,1,1,0]]
private def imCoeff : Fin 6 → Fin 9 → ℤ :=
  ![![6,12,6,7,6,1,1,1,0],
      ![-6,-12,-6,-7,-6,-1,-1,-1,0],
      ![6,12,6,7,8,2,1,2,1],
      ![6,12,6,8,8,1,2,3,1],
      ![-6,-12,-6,-8,-8,-1,-2,-3,-1],
      ![-6,-12,-6,-7,-8,-2,-1,-2,-1]]

private def coeff (d : Fin 4) (i : Fin 6) (k : Fin 9) : ℤ :=
  ![reCoeff i k, -(reCoeff i k), imCoeff i k, -(imCoeff i k)] d

private def proj : Fin 4 → (E →ₗ[ℚ] ℚ) :=
  let r := QuadraticAlgebra.reₗ (R := ℚ) (-1) (-1)
  let s := QuadraticAlgebra.imₗ (R := ℚ) (-1) (-1)
  ![r,-r,s,-s]

/-- Coefficient check on the positive variables a, b−a, c−b. -/
private theorem expand (a u v : ℚ) (d : Fin 4) (i : Fin 6) :
    proj d (cleared a (a+u) (a+u+v) i) = ∑ k, (coeff d i k : ℚ) * mon a u v k := by
  fin_cases d <;> fin_cases i <;>
    simp [proj,cleared,zeta,num,den,coeff,reCoeff,imCoeff,mon,Fin.sum_univ_succ] <;> ring

private def weight (s : Finset (Fin 6)) (d : Fin 4) (k : Fin 9) : ℤ :=
  ∑ i ∈ s, coeff d i k

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem subsum_sign : ∀ s : Finset (Fin 6), s.Nonempty → s ≠ Finset.univ →
    ∃ d : Fin 4, (∀ k, 0 ≤ weight s d k) ∧ ∃ k, 0 < weight s d k := by decide +kernel

private theorem cleared_subsum {a b c : ℚ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    {s : Finset (Fin 6)} (hs : s.Nonempty) (hp : s ≠ Finset.univ) :
    ∑ i ∈ s, cleared a b c i ≠ 0 := by
  let u := b-a
  let v := c-b
  have hu : 0<u := sub_pos.mpr hab
  have hv : 0<v := sub_pos.mpr hbc
  have positive (k : Fin 9) : 0 < mon a u v k := by
    fin_cases k <;> simp [mon] <;> positivity
  obtain ⟨d, hn, k, hk⟩ := subsum_sign s hs hp
  have e : proj d (∑ i ∈ s, cleared a b c i) =
      ∑ j, (weight s d j : ℚ) * mon a u v j := by
    have eb : b=a+u := by dsimp [u]; ring
    have ec : c=a+u+v := by dsimp [u,v]; ring
    simp only [map_sum]
    conv_lhs => arg 2; ext i; rw [eb, ec, expand]
    rw [Finset.sum_comm]
    simp [weight, Finset.sum_mul]
  have pos : 0 < ∑ j, (weight s d j : ℚ) * mon a u v j :=
    Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast hn j) (positive j).le)
      ⟨k,Finset.mem_univ _,mul_pos (by exact_mod_cast hk) (positive k)⟩
  intro zero
  rw [zero,map_zero] at e
  exact pos.ne e

section Field
variable {K : Type*} [Field K] [CharZero K]

private def embed (z : K) (hz : z^2+z+1=0) : E →ₐ[ℚ] K :=
  QuadraticAlgebra.lift ⟨z, by simp; linear_combination hz⟩

private theorem embed_apply (z : K) (hz : z^2+z+1=0) (w : E) :
    embed z hz w = (w.re : K) + (w.im : K)*z := by
  simp [embed,QuadraticAlgebra.lift,Algebra.smul_def]

private theorem embed_ne (z : K) (hz : z^2+z+1=0) {w : E} (hw : w ≠ 0) : embed z hz w ≠ 0 := by
  rw [embed_apply]
  intro e
  have norm : (w.re : K)^2 - (w.re : K)*(w.im : K) + (w.im : K)^2 = 0 := by
    linear_combination ((w.re : K) - (w.im : K) - (w.im : K)*z) * e + (w.im : K)^2*hz
  have nq : w.re^2-w.re*w.im+w.im^2=0 := by exact_mod_cast norm
  have h₁ : w.re^2=0 := by nlinarith [sq_nonneg (w.re-w.im),sq_nonneg w.re,sq_nonneg w.im]
  have h₂ : w.im^2=0 := by nlinarith [sq_nonneg (w.re-w.im),sq_nonneg w.re,sq_nonneg w.im]
  apply hw
  ext <;> simp_all

/-- Since z²=−1−z, the denominator is x−z²y. -/
def phase (z : K) (x y : ℚ) : K := ((x : K) - (y : K)*z)/((x : K)+(y : K)+(y : K)*z)

def terms (z : K) (a b c : ℚ) : Fin 6 → K :=
  let U := phase z a b
  let V := phase z b c
  let W := phase z a c
  ![1,U*V*W,z*U*W,z*V*W,z^2*U,z^2*V]

omit [CharZero K] in
theorem phase_ratio (z : K) (hz : z^2+z+1=0) (x y : ℚ) :
    phase z x y = ((x : K)-z*(y : K))/((x : K)-z^2*(y : K)) := by
  unfold phase
  congr 1
  · ring
  · linear_combination (y:K)*hz

/-- No nonempty proper subsum vanishes, so the five nonconstant terms are a
nondegenerate solution of the unit equation with right hand side −1. -/
theorem nondegenerate (z : K) (hz : z^2+z+1=0) {a b c : ℚ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    (∑ i, terms z a b c i) = 0 ∧
    ∀ s : Finset (Fin 6), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, terms z a b c i ≠ 0 := by
  let L := embed z hz
  have mnum (x y : ℚ) : L (num x y) = (x : K) - (y : K)*z := by
    simp [L,embed_apply,num,sub_eq_add_neg]
  have mden (x y : ℚ) : L (den x y) = (x : K)+(y : K)+(y : K)*z := by
    simp [L,embed_apply,den]
  have mz : L zeta=z := by simp [L,embed_apply,zeta]
  have unit (x y : ℚ) (hy : 0<y) : (x : K)+(y : K)+(y : K)*z ≠ 0 := by
    rw [← mden]
    apply embed_ne
    intro h
    have e := congrArg QuadraticAlgebra.im h
    exact hy.ne' (show y=0 from e)
  have ab := unit a b (ha.trans hab)
  have bc := unit b c (ha.trans (hab.trans hbc))
  have ac := unit a c (ha.trans (hab.trans hbc))
  let D := L (den a b) * L (den b c) * L (den a c)
  have dn : D ≠ 0 := by dsimp only [D]; simp only [mden]; exact mul_ne_zero (mul_ne_zero ab bc) ac
  have link (x y : ℚ) (hy : 0<y) : L (num x y) = phase z x y * L (den x y) := by
    rw [mnum,mden,phase,div_mul_cancel₀ _ (unit x y hy)]
  have single (i : Fin 6) : L (cleared a b c i) = terms z a b c i * D := by
    fin_cases i <;> simp [cleared,terms,D,mz,link a b (ha.trans hab),
      link b c (ha.trans (hab.trans hbc)),link a c (ha.trans (hab.trans hbc))] <;> ring
  have sum (s : Finset (Fin 6)) : L (∑ i ∈ s, cleared a b c i) = (∑ i ∈ s, terms z a b c i)*D := by
    rw [map_sum,Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => single i
  constructor
  · have e := sum Finset.univ
    rw [cleared_sum,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right dn
  · intro s hs hp zero
    have e := sum s
    rw [zero,zero_mul] at e
    exact embed_ne z hz (cleared_subsum ha hab hbc hs hp) e

#print axioms phase_ratio
#print axioms nondegenerate
end Field

end OMA.SemiMagicCubes.RowUnitEquation
