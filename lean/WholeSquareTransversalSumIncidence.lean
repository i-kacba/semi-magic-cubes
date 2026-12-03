import WholeSquareTransversalSum

/-! A relation among the two marked sections at all nine cells of the square. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

abbrev Cell := Fin 3 × Fin 3
abbrev Edge := Bool × Cell

def left (e : Edge) : Cell :=
  if e.1 then (e.2.1,e.2.2+1) else (e.2.1+1,e.2.2)
def right (e : Edge) : Cell :=
  if e.1 then (e.2.1,e.2.2+2) else (e.2.1+2,e.2.2)

def edgeX {K : Type*} [Field K] (z : Cell → K) (e : Edge) := tripX (z (left e)) (z (right e))

def Common {K : Type*} [AddCommMonoid K] (A : Cell → K) (S : K) :=
  (∀ i, ∑ j : Fin 3, A (i,j)=S) ∧ (∀ j, ∑ i : Fin 3, A (i,j)=S)

private theorem line {K : Type*} [Field K] (A : Fin 3 → K) (nz : ∀ i, A i≠0) :
    (∑ j : Fin 3, kernelValue (A (j+1)) (A (j+2)))=
      4*(∑ j : Fin 3, A j)*(∑ j : Fin 3, (A j)⁻¹) := by
  simp only [Fin.sum_univ_three]
  change kernelValue (A 1) (A 2)+kernelValue (A 2) (A 0)+kernelValue (A 0) (A 1)=_
  unfold kernelValue
  field_simp [nz]
  ring

/-- This relation already holds on the base of cube values over every field. -/
theorem sum_identity {K : Type*} [Field K] {A : Cell → K} {S : K}
    (nz : ∀ v, A v≠0) (h : Common A S) :
    (∑ v : Cell, kernelValue (A (left (true,v))) (A (right (true,v))))=
    ∑ v : Cell, kernelValue (A (left (false,v))) (A (right (false,v))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  change (∑ i : Fin 3, ∑ j : Fin 3, kernelValue (A (i,j+1)) (A (i,j+2)))=
    ∑ j : Fin 3, ∑ i : Fin 3, kernelValue (A (i+1,j)) (A (i+2,j))
  have row (i : Fin 3) : (∑ j : Fin 3, kernelValue (A (i,j+1)) (A (i,j+2)))=
      4*S*∑ j : Fin 3, (A (i,j))⁻¹ := (line (fun j => A (i,j)) (fun j => nz (i,j))).trans
        (by rw [h.1 i])
  have col (j : Fin 3) : (∑ i : Fin 3, kernelValue (A (i+1,j)) (A (i+2,j)))=
      4*S*∑ i : Fin 3, (A (i,j))⁻¹ := (line (fun i => A (i,j)) (fun i => nz (i,j))).trans
        (by rw [h.2 j])
  simp only [row,col,←Finset.mul_sum]
  rw [Finset.sum_comm]

theorem marked_sum {K : Type*} [Field K] {z : Cell → K} {S : K} (nz : ∀ v, z v≠0)
    (h : Common (fun v => z v^3) S) :
    (∑ v : Cell, edgeX z (true,v)/(z (left (true,v))*z (right (true,v))))=
    ∑ v : Cell, edgeX z (false,v)/(z (left (false,v))*z (right (false,v))) := by
  simp only [edgeX,weighted (nz _) (nz _)]
  exact sum_identity (fun v => pow_ne_zero 3 (nz v)) h

/-- The expected nine equalities of pair sums follow from the six surface points. -/
theorem pair_sums {K : Type*} [Field K] {A : Cell → K} {S : K}
    (h : Common A S) (v : Cell) :
    A (left (true,v))+A (right (true,v))=S-A v ∧
    A (left (false,v))+A (right (false,v))=S-A v := by
  have rot (F : Fin 3 → K) (k : Fin 3) : F k+F (k+1)+F (k+2)=∑ j : Fin 3, F j := by
    rw [Fin.sum_univ_three]
    fin_cases k
    · rfl
    · change F 1+F 2+F 0=_; ring
    · change F 2+F 0+F 1=_; ring
  obtain ⟨i,j⟩ := v
  have r := (rot (fun t => A (i,t)) j).trans (h.1 i)
  have c := (rot (fun t => A (t,j)) i).trans (h.2 j)
  constructor
  · change A (i,j+1)+A (i,j+2)=_; linear_combination r
  · change A (i+1,j)+A (i+2,j)=_; linear_combination c

/-- Distinct positive decompositions on the same section give different triple
abscissas and different weighted terms. All nine terms can therefore be nonzero. -/
theorem separation {a b c d : ℚ} (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d)
    (ac : a≠c) (ad : a≠d) (same : a^3+b^3=c^3+d^3) :
    tripX a b≠tripX c d ∧ kernelValue (a^3) (b^3)≠kernelValue (c^3) (d^3) := by
  have kl : a*b≠c*d := by
    intro eq
    have pr := congrArg (fun t : ℚ => t^3) eq
    have z : (a^3-c^3)*(a^3-d^3)=0 := by
      linear_combination a^3*same - pr
    have inj := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    rcases mul_eq_zero.mp z with u|u
    · exact ac (inj (sub_eq_zero.mp u))
    · exact ad (inj (sub_eq_zero.mp u))
  set k := a*b with hk
  set l := c*d with hl
  have kp : 0<k := mul_pos ap bp
  have lp : 0<l := mul_pos cp dp
  let S := c^3+d^3
  have S0 : 0<S := by dsimp [S]; positivity
  have kx : tripX a b*k^2=4*(S^2-k^3) := by rw [hk,numerator ap.ne' bp.ne',same]
  have lx : tripX c d*l^2=4*(S^2-l^3) := numerator cp.ne' dp.ne'
  constructor
  · intro eq
    have prod : (l-k)*(S^2*(k+l)+k^2*l^2)=0 := by
      linear_combination (k^2*l^2*eq-l^2*kx+k^2*lx)/4
    exact kl (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by positivity))).symm
  · intro eq
    unfold kernelValue at eq
    rw [same,←mul_pow,←mul_pow,←hk,←hl] at eq
    field_simp [kp.ne',lp.ne'] at eq
    have poweq : (l^3-k^3)*(c^3+d^3)^2=0 := by linear_combination eq
    have e := (mul_eq_zero.mp poweq).resolve_right (by positivity)
    exact kl ((Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (sub_eq_zero.mp e)).symm

#print axioms sum_identity
#print axioms marked_sum
#print axioms pair_sums
#print axioms separation

end OMA.SemiMagicCubes.WholeSquareTransversalSum
