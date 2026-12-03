import WholeSquareMixedMinor
import CompatibleGapDeterminant

/-! The two axis Vandermondes divide the mixed minor on a polynomial grid. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedVandermonde

open ResearchClaims WholeSquareMixedMinor CompatibleGap Polynomial Finset

private def cornerDiff {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) : R :=
  g i j - g i 0 - g 0 j + g 0 0

/-- Subtracting the first row and column leaves a two-by-two determinant. -/
theorem corner_minor {R : Type} [CommRing R] (g : Grid R) :
    minor g = cornerDiff g 1 1 * cornerDiff g 2 2 - cornerDiff g 1 2 * cornerDiff g 2 1 := by
  simp only [minor,m,cornerDiff,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  ring

private noncomputable def firstPoly (f : ℤ[X]) (A : Fin 3 → ℤ) : ℤ[X] :=
  ∑ n ∈ range (f.natDegree+1), C (f.coeff n) * dd₁ n (C (A 0)+X) (C (A 1)+X)

private noncomputable def secondPoly (f : ℤ[X]) (A : Fin 3 → ℤ) : ℤ[X] :=
  ∑ n ∈ range (f.natDegree+1), C (f.coeff n) * dd₂ n (C (A 0)+X) (C (A 1)+X) (C (A 2)+X)

private theorem first_eval (f : ℤ[X]) (A : Fin 3 → ℤ) (t : ℤ) :
    (firstPoly f A).eval t = pdd₁ f (A 0+t) (A 1+t) := by
  change (evalRingHom t) (∑ n ∈ range (f.natDegree+1),
    C (f.coeff n) * dd₁ n (C (A 0)+X) (C (A 1)+X)) = _
  rw [map_sum,pdd₁]
  apply sum_congr rfl
  intro n _
  rw [map_mul,map_dd₁]
  simp

private theorem second_eval (f : ℤ[X]) (A : Fin 3 → ℤ) (t : ℤ) :
    (secondPoly f A).eval t = pdd₂ f (A 0+t) (A 1+t) (A 2+t) := by
  change (evalRingHom t) (∑ n ∈ range (f.natDegree+1),
    C (f.coeff n) * dd₂ n (C (A 0)+X) (C (A 1)+X) (C (A 2)+X)) = _
  rw [map_sum,pdd₂]
  apply sum_congr rfl
  intro n _
  rw [map_mul,map_dd₂]
  simp

private def evalMinor (p q : ℤ[X]) (A : Fin 3 → ℤ) : ℤ :=
  (p.eval (A 1)-p.eval (A 0))*(q.eval (A 2)-q.eval (A 0)) -
  (q.eval (A 1)-q.eval (A 0))*(p.eval (A 2)-p.eval (A 0))

private theorem evalMinor_factor (p q : ℤ[X]) (A : Fin 3 → ℤ) :
    evalMinor p q A = delta A *
      (pdd₁ p (A 0) (A 1)*pdd₂ q (A 0) (A 1) (A 2) -
       pdd₁ q (A 0) (A 1)*pdd₂ p (A 0) (A 1) (A 2)) := by
  unfold evalMinor delta
  simp only [eval_sub_eval]
  have e (F : ℤ[X]) : pdd₁ F (A 0) (A 2) =
      pdd₁ F (A 0) (A 1) + (A 2-A 1)*pdd₂ F (A 0) (A 1) (A 2) := by
    linear_combination pdd₁_sub F (A 0) (A 1) (A 2)
  rw [e p,e q]
  ring

/-- The product divisibility includes specializations with coincident nodes.
It is obtained by dividing first in the rows and then in the columns. -/
theorem polynomial_minor_dvd (f : ℤ[X]) (A B : Fin 3 → ℤ) :
    delta A * delta B ∣ minor (fun i j => f.eval (A i+B j)) := by
  let g : Grid ℤ := fun i j => f.eval (A i+B j)
  let p := firstPoly f A
  let q := secondPoly f A
  have one (t : ℤ) : f.eval (A 1+t)-f.eval (A 0+t) = (A 1-A 0)*p.eval t := by
    rw [eval_sub_eval,show (A 1+t)-(A 0+t)=A 1-A 0 by ring, first_eval]
  have two (t : ℤ) : f.eval (A 2+t)-f.eval (A 0+t) =
      (A 2-A 0)*(p.eval t+(A 2-A 1)*q.eval t) := by
    simp only [p,q,first_eval,second_eval]
    rw [eval_sub_eval]
    linear_combination (A 2-A 0)*pdd₁_sub f (A 0+t) (A 1+t) (A 2+t)
  have r1 (j : Fin 3) : cornerDiff g 1 j = (A 1-A 0)*(p.eval (B j)-p.eval (B 0)) := by
    unfold cornerDiff g
    linear_combination one (B j)-one (B 0)
  have r2 (j : Fin 3) : cornerDiff g 2 j = (A 2-A 0)*
      (p.eval (B j)-p.eval (B 0)+(A 2-A 1)*(q.eval (B j)-q.eval (B 0))) := by
    unfold cornerDiff g
    linear_combination two (B j)-two (B 0)
  change delta A * delta B ∣ minor g
  have e : minor g = delta A * evalMinor p q B := by
    rw [corner_minor,r1,r2,r1,r2]
    unfold evalMinor delta
    ring
  rw [e,evalMinor_factor]
  exact ⟨pdd₁ p (B 0) (B 1)*pdd₂ q (B 0) (B 1) (B 2) -
    pdd₁ q (B 0) (B 1)*pdd₂ p (B 0) (B 1) (B 2),by ring⟩

#print axioms corner_minor
#print axioms polynomial_minor_dvd

end OMA.SemiMagicCubes.WholeSquareMixedVandermonde
