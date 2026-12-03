import WholeSquareTransversalSumProduct
import CubeRectangle

/-! Eisenstein norms of the two opposite root products in every omitted-cell face. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum.Product

def kprod (z : Cell → ℤ) (v : Cell) := z (shift v 1 1)*z (shift v 2 2)
def lprod (z : Cell → ℤ) (v : Cell) := z (shift v 1 2)*z (shift v 2 1)
def minor (z : Cell → ℤ) (v : Cell) := |lprod z v-kprod z v|

private theorem cell_norm (a b : Fin 3 → ℤ) (z : Cell → ℤ)
    (cube : ∀ v, cellValue a b v=z v^3) (v : Cell) :
    minor z v*(3*kprod z v*lprod z v+(minor z v)^2) = |gap a v.1| * |gap b v.2| := by
  let k := kprod z v
  let l := lprod z v
  have e : l^3-k^3=gap a v.1*gap b v.2 := by
    dsimp [l,k,lprod,kprod]
    simp only [mul_pow,←cube]
    unfold cellValue gap shift
    ring
  have n0 : 0≤3*k*l+(l-k)^2 := by nlinarith only [sq_nonneg (l+k),sq_nonneg (l-k)]
  have fac : (l-k)*(3*k*l+(l-k)^2)=l^3-k^3 := by ring
  have h := congrArg abs (fac.trans e)
  rw [abs_mul,abs_mul,abs_of_nonneg n0] at h
  change |l-k| * (3*k*l + |l-k|^2) = _
  rw [sq_abs]; exact h

theorem norm_product (a b : Fin 3 → ℤ) (z : Cell → ℤ) (cube : ∀ v, cellValue a b v=z v^3) :
    (∏ v, minor z v)*(∏ v, (3*kprod z v*lprod z v+(minor z v)^2))=|sixGaps a b|^3 := by
  have h := Finset.prod_congr (s₁:=Finset.univ) rfl (fun v _ => cell_norm a b z cube v)
  have gr : (∏ v : Cell, |gap a v.1|)=(∏ i, |gap a i|)^3 := by rw [Fintype.prod_prod_type]; simp [Finset.prod_pow]
  have gc : (∏ v : Cell, |gap b v.2|)=(∏ j, |gap b j|)^3 := by rw [Fintype.prod_prod_type_right]; simp [Finset.prod_pow]
  simpa only [Finset.prod_mul_distrib,gr,gc,sixGaps,abs_mul,Finset.abs_prod,mul_pow] using h

/-- All eighteen root products enter once, hence each of the nine roots enters four times. -/
theorem root_bound (a b : Fin 3 → ℤ) (z : Cell → ℤ) (cube : ∀ v, cellValue a b v=z v^3)
    (pos : ∀ v, 0<z v) :
    3^9*(∏ v,z v)^4*(∏ v, minor z v)≤|sixGaps a b|^3 := by
  have gp (r s : Fin 3) : (∏ v, z (shift v r s))=∏ v, z v := by
    have bij : ∀ r s : Fin 3, Function.Bijective (fun w : Cell => shift w r s) := by
      unfold Function.Bijective Function.Surjective Function.Injective; decide
    exact (Equiv.ofBijective _ (bij r s)).prod_comp z
  have h := Finset.prod_le_prod (s:=Finset.univ)
    (f:=fun v => 3*kprod z v*lprod z v) (g:=fun v => 3*kprod z v*lprod z v+(minor z v)^2)
    (fun v _ => mul_nonneg (mul_nonneg (by decide)
      (mul_nonneg (pos (shift v 1 1)).le (pos (shift v 2 2)).le))
      (mul_nonneg (pos (shift v 1 2)).le (pos (shift v 2 1)).le))
    (fun v _ => le_add_of_nonneg_right (sq_nonneg _))
  have p := mul_le_mul_of_nonneg_left h (show 0≤∏ v, minor z v from
    Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  rw [norm_product a b z cube] at p
  simp only [kprod,lprod,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card Cell=9 by decide,gp] at p
  linear_combination p

/-- In a sorted face the integer minor exceeds six times its least endpoint. -/
theorem sorted_minor (a b c d : ℤ) (pa : 0<a) (ab : a<b) (ac : a<c)
    (cube : a^3+d^3=b^3+c^3) : 6*a<b*c-a*d := by
  have h := mixed_difference_pos a b c d pa ab ac cube
  have six := six_dvd_mixed_difference a b c d cube
  have lo : 6≤b+c-a-d := by omega
  have m := mul_le_mul_of_nonneg_left lo pa.le
  have add := mul_pos (sub_pos.mpr ab) (sub_pos.mpr ac)
  nlinarith only [m,add]

#print axioms norm_product
#print axioms root_bound
#print axioms sorted_minor

end OMA.SemiMagicCubes.WholeSquareTransversalSum.Product
