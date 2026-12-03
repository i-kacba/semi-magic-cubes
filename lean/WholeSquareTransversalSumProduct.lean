import WholeSquareTransversalSumIncidence

/-! The product of the nine weighted comparisons in the additive layout. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum

namespace Product

abbrev shift (v : Cell) (r s : Fin 3) : Cell := (v.1+r,v.2+s)
def cellValue {K : Type*} [Add K] (a b : Fin 3 → K) (v : Cell) := a v.1+b v.2
def comparison {K : Type*} [Field K] (V : Cell → K) (v : Cell) :=
  kernelValue (V (shift v 1 1)) (V (shift v 2 2))-
    kernelValue (V (shift v 1 2)) (V (shift v 2 1))
def gap {K : Type*} [Sub K] (a : Fin 3 → K) (i : Fin 3) := a (i+1)-a (i+2)
def sixGaps {K : Type*} [CommRing K] (a b : Fin 3 → K) := (∏ i, gap a i)*(∏ j, gap b j)
def commonSum {K : Type*} [AddCommMonoid K] (a b : Fin 3 → K) := (∑ i, a i)+(∑ j, b j)

private theorem rotate {K : Type*} [CommRing K] (a : Fin 3 → K) (i : Fin 3) :
    (∑ k, a k)=a i+a (i+1)+a (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change _=a 1+a 2+a 0; ring
  · change _=a 2+a 0+a 1; ring

private theorem complementary {K : Type*} [Field K] {A B C D : K}
    (na : A≠0) (nb : B≠0) (nc : C≠0) (nd : D≠0) (eq : A+B=C+D) :
    (kernelValue A B-kernelValue C D)*(A*B*C*D)=4*(A+B)^2*(C*D-A*B) := by
  unfold kernelValue
  rw [←eq]; field_simp; ring

theorem single {K : Type*} [Field K] (a b : Fin 3 → K)
    (nz : ∀ v, cellValue a b v≠0) (v : Cell) :
    let V := cellValue a b
    comparison V v*(V (shift v 1 1)*V (shift v 2 2)*V (shift v 1 2)*V (shift v 2 1))=
      4*(commonSum a b-V v)^2*(gap a v.1*gap b v.2) := by
  let V := cellValue a b
  let A := V (shift v 1 1)
  let B := V (shift v 2 2)
  let C := V (shift v 1 2)
  let D := V (shift v 2 1)
  have eq : A+B=C+D := by dsimp [A,B,C,D,V,shift,cellValue]; ring
  have det : C*D-A*B=gap a v.1*gap b v.2 := by dsimp [A,B,C,D,V,shift,cellValue,gap]; ring
  have sum : A+B=commonSum a b-V v := by
    dsimp [A,B,V,shift,cellValue,commonSum]
    rw [rotate a v.1,rotate b v.2]; ring
  change (kernelValue A B-kernelValue C D)*(A*B*C*D)=_
  rw [complementary (nz _) (nz _) (nz _) (nz _) eq,det,sum]

private theorem shift_prod {K : Type*} [CommMonoid K] (V : Cell → K) (r s : Fin 3) :
    (∏ v, V (shift v r s))=∏ v, V v := by
  have bij : ∀ r s : Fin 3, Function.Bijective (fun w : Cell => shift w r s) := by
    unfold Function.Bijective Function.Surjective Function.Injective; decide
  exact (Equiv.ofBijective _ (bij r s)).prod_comp V

theorem product_identity {K : Type*} [Field K] (a b : Fin 3 → K)
    (nz : ∀ v, cellValue a b v≠0) :
    let V := cellValue a b
    (∏ v, V v)^4 * (∏ v, comparison V v)=
      4^9 * (∏ v : Cell, (commonSum a b - V v))^2 * sixGaps a b^3 := by
  let V := cellValue a b
  have h := Finset.prod_congr (s₁:=Finset.univ) rfl (fun v _ => single a b nz v)
  have ga : (∏ v : Cell, gap a v.1)=(∏ i, gap a i)^3 := by
    rw [Fintype.prod_prod_type]
    simp [Finset.prod_pow]
  have gb : (∏ v : Cell, gap b v.2)=(∏ j, gap b j)^3 := by
    rw [Fintype.prod_prod_type_right]
    simp [Finset.prod_pow]
  change ((∏ v, V v)^4)*(∏ v, comparison V v)=4^9*(∏ v : Cell, (commonSum a b - V v))^2*sixGaps a b^3
  change (∏ v, comparison V v*(V (shift v 1 1)*V (shift v 2 2)*V (shift v 1 2)*V (shift v 2 1)))=
    ∏ v, 4*(commonSum a b-V v)^2*(gap a v.1*gap b v.2) at h
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card Cell=9 by decide,Finset.prod_pow,shift_prod,ga,gb] at h
  unfold sixGaps
  linear_combination h

theorem root_product {K : Type*} [Field K] (a b : Fin 3 → K) (z : Cell → K)
    (cube : ∀ v, cellValue a b v=z v^3) (nz : ∀ v, z v≠0) :
    (∏ v, z v)^12 * (∏ v, comparison (fun w => z w^3) v)=
      4^9 * (∏ v : Cell, (commonSum a b - z v^3))^2 * sixGaps a b^3 := by
  have eq : cellValue a b=fun v => z v^3 := funext cube
  have h := product_identity a b (fun v => (cube v) ▸ pow_ne_zero 3 (nz v))
  dsimp only at h
  rw [eq] at h
  simpa only [Finset.prod_pow,←pow_mul] using h

#print axioms single
#print axioms product_identity
#print axioms root_product

end Product
end OMA.SemiMagicCubes.WholeSquareTransversalSum
