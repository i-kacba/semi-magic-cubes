import WholeSquareXiaoHesseFermat
import Mathlib.NumberTheory.FLT.Three

/-! Two distinguished physical weights in the saturated Hesse branch. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseTopWeights
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareXiaoHesseWeights WholeSquareXiaoHesseFermat
open scoped BigOperators

def weightRoot {g : Grid ℤ} (hg : Full g) (x : Cell) : ℕ :=
  ((gridData hg).u (x.2-x.1)).gcd ((gridData hg).v (x.2+x.1))

def arms (x : Cell) : Finset Cell :=
  (Finset.univ.filter fun y => ¬nonattacking x y).erase x

def remaining {g : Grid ℤ} (hg : Full g) (x y : Cell) : ℕ :=
  ∏ z ∈ (Finset.univ.erase x).erase y, weightRoot hg z

private theorem weightRoot_pos {g : Grid ℤ} (hg : Full g) (x : Cell) :
    0<weightRoot hg x := Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)

theorem weight_cube {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (F : CoupledFermat (gridData hg) t k) (x : Cell) : weight hg x=(weightRoot hg x)^3 := by
  let X := gridData hg
  have du : X.u (x.2-x.1)∣t := by
    rw [←F.left_scale]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have d : weightRoot hg x∣t := (Nat.gcd_dvd_left _ _).trans du
  change (hesseExcess hg).gcd (((X.u (x.2-x.1))^3).gcd ((X.v (x.2+x.1))^3)) =
    (weightRoot hg x)^3
  rw [ht,Nat.pow_gcd_pow,Nat.pow_gcd_pow]
  change (t.gcd (weightRoot hg x))^3=(weightRoot hg x)^3
  rw [Nat.gcd_eq_right d]

theorem total_roots {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (F : CoupledFermat (gridData hg) t k) : (∏ x : Cell, weightRoot hg x)=t := by
  have e := product_weights hg
  unfold supportedProduct at e
  simp_rw [weight_cube hg ht F] at e
  rw [Finset.prod_pow,ht] at e
  exact Nat.pow_left_injective (by decide : (3:ℕ)≠0) e

private theorem pair_split {g : Grid ℤ} (hg : Full g) {x y : Cell} (ne : x≠y) :
    remaining hg x y * weightRoot hg x * weightRoot hg y =
      (∏ z : Cell, weightRoot hg z) := by
  unfold remaining
  rw [mul_right_comm,
    Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩),
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

/-- The factor left in a physical root after its incidence charge. -/
theorem arm_exact {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (F : CoupledFermat (gridData hg) t k) (x : Cell) :
    ∃ n : ℕ, 0<n ∧ t*weightRoot hg x*n=root g x*(∏ z ∈ arms x, weightRoot hg z) := by
  let d := weightRoot hg
  let C := ∏ z ∈ Finset.univ.filter (nonattacking x), d z
  let A := ∏ z ∈ arms x, d z
  have h := cell_charge_dvd hg x
  unfold cellCharge supportedProduct at h
  simp_rw [weight_cube hg ht F] at h
  rw [Finset.prod_pow,show ∀ n : ℕ, (n^3)^2=(n^2)^3 by intro n; ring,←mul_pow] at h
  change (d x^2*C)^3∣(root g x)^3 at h
  obtain ⟨n,hn⟩ := (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp h
  have zp : 0<root g x := Int.natAbs_pos.mpr (hg.1.2.1 _ _).ne'
  have np : 0<n := by
    by_contra! h
    have e : n=0 := by omega
    rw [e,mul_zero] at hn
    exact zp.ne' hn
  have spl : C*(A*d x)=t := by
    unfold A arms
    rw [Finset.prod_erase_mul _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [nonattacking]⟩)]
    unfold C
    rw [Finset.prod_filter_mul_prod_filter_not, total_roots hg ht F]
  refine ⟨n,np,?_⟩
  change t*d x*n=root g x*A
  rw [←spl,hn]
  ring

/-- The four arms pay the weight at each physical cell, with its own root as a factor. -/
theorem arm_credit {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (F : CoupledFermat (gridData hg) t k) (x : Cell) :
    t*weightRoot hg x≤root g x*(∏ z ∈ arms x, weightRoot hg z) := by
  obtain ⟨n,np,e⟩ := arm_exact hg ht F x
  rw [←e]
  calc
    _ = t*weightRoot hg x*1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ np

theorem weight_lt_arms {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (big : largest g<t) (F : CoupledFermat (gridData hg) t k) (x : Cell) :
    weightRoot hg x<∏ z ∈ arms x, weightRoot hg z := by
  have A : 0<∏ z ∈ arms x, weightRoot hg z := Finset.prod_pos fun _ _ => weightRoot_pos hg _
  have lt := (root_le_largest hg x).trans_lt big
  exact Nat.lt_of_mul_lt_mul_left ((arm_credit hg ht F x).trans_lt (Nat.mul_lt_mul_of_pos_right lt A))

/-- The two omitted weights may be arbitrary nonattacking physical cells. -/
theorem nonattacking_pair_bound {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (big : largest g<t) (F : CoupledFermat (gridData hg) t k)
    {x y : Cell} (sep : nonattacking x y) : t<(remaining hg x y)^3 := by
  let d := weightRoot hg
  let J := remaining hg x y
  have ne : x≠y := fun e => sep.1 (congrArg Prod.fst e)
  have ax : (∏ z ∈ arms x, d z)≤J := by
    apply Nat.le_of_dvd (Finset.prod_pos fun z _ => weightRoot_pos hg z)
    apply Finset.prod_dvd_prod_of_subset
    intro z hz
    obtain ⟨nz,hz⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp hz).2 (by simpa only [e] using sep),
      Finset.mem_erase.mpr ⟨nz,Finset.mem_univ _⟩⟩
  have rev : nonattacking y x := ⟨Ne.symm sep.1, Ne.symm sep.2⟩
  have az : (∏ z ∈ arms y, d z)≤J := by
    apply Nat.le_of_dvd (Finset.prod_pos fun z _ => weightRoot_pos hg z)
    apply Finset.prod_dvd_prod_of_subset
    intro z hz
    obtain ⟨nz,hz⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨nz,Finset.mem_erase.mpr
      ⟨fun e => (Finset.mem_filter.mp hz).2 (by simpa only [e] using rev),
        Finset.mem_univ _⟩⟩
  have dx := (weight_lt_arms hg ht big F x).trans_le ax
  have dy := (weight_lt_arms hg ht big F y).trans_le az
  have jp : 0<J := Finset.prod_pos fun z _ => weightRoot_pos hg z
  have eq := (pair_split hg ne).trans (total_roots hg ht F)
  change J*d x*d y=t at eq
  calc
    t = J*(d x*d y) := by rw [←eq]; ring
    _ < J*(J*J) := Nat.mul_lt_mul_of_pos_left
      ((Nat.mul_lt_mul_of_pos_right dx (weightRoot_pos hg y)).trans
        (Nat.mul_lt_mul_of_pos_left dy jp)) jp
    _ = J^3 := by ring


private theorem arm_swap {x y : Cell} (mem : y∈arms x) : x∈arms y := by
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp mem
  refine Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  exact fun a => (Finset.mem_filter.mp h).2 ⟨Ne.symm a.1,Ne.symm a.2⟩

/-- When the cells share a line the two large roots cancel from the cycle.
The remaining arm products bound the product of the two integer residues. -/
theorem aligned_cycle {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : hesseExcess hg=t^3)
    (big : largest g<t) (F : CoupledFermat (gridData hg) t k) {x y : Cell}
    (mem : y∈arms x) :
    let d := weightRoot hg
    let A := (∏ z ∈ (arms x).erase y, d z)
    let B := (∏ z ∈ (arms y).erase x, d z)
    ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧ t*d x*m=root g x*(A*d y) ∧
      t*d y*n=root g y*(B*d x) ∧ m*n < A*B := by
  let d := weightRoot hg
  let A := ∏ z ∈ (arms x).erase y, d z
  let B := ∏ z ∈ (arms y).erase x, d z
  have ax : A*d y=∏ z ∈ arms x,d z := Finset.prod_erase_mul _ _ mem
  have by' : B*d x=∏ z ∈ arms y,d z := Finset.prod_erase_mul _ _ (arm_swap mem)
  obtain ⟨m,mp,em⟩ := arm_exact hg ht F x
  obtain ⟨n,np,en⟩ := arm_exact hg ht F y
  change t*d x*m=root g x*(∏ z ∈ arms x,d z) at em
  change t*d y*n=root g y*(∏ z ∈ arms y,d z) at en
  rw [←ax] at em
  rw [←by'] at en
  have step (z : Cell) (v w : ℕ) (wp : 0<w) (e : t*d z*v=root g z*w) : d z*v<w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    rw [←mul_assoc,e]
    exact Nat.mul_lt_mul_of_pos_right ((root_le_largest hg z).trans_lt big) wp
  have ap : 0<A := Finset.prod_pos fun z _ => weightRoot_pos hg z
  have bp : 0<B := Finset.prod_pos fun z _ => weightRoot_pos hg z
  have lm := step x m (A*d y) (mul_pos ap (weightRoot_pos hg y)) em
  have ln := step y n (B*d x) (mul_pos bp (weightRoot_pos hg x)) en
  refine ⟨m,n,mp,np,em,en,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=d x*d y)
  calc
    _ = (d x*m)*(d y*n) := by ring
    _ < (A*d y)*(B*d x) :=
      (Nat.mul_lt_mul_of_pos_right lm (mul_pos (weightRoot_pos hg y) np)).trans
        (Nat.mul_lt_mul_of_pos_left ln (mul_pos ap (weightRoot_pos hg y)))
    _ = _ := by ring

private theorem cycle_sum (f : I→ℤ) (i : I) :
    f i+f (i+1)+f (i+2)=∑ j, f j := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 1+f 2+f 0=f 0+f 1+f 2; ring
  · change f 2+f 0+f 1=f 0+f 1+f 2; ring

private theorem ninth_of_additive (A : Grid ℤ) (L : ℤ)
    (h : ∀ i j, A i j+A 0 0=A i 0+A 0 j)
    (diag : A 0 0+A 1 1+A 2 2=L) (r c : I) :
    A r (c+1)+A r (c+2)+A (r+1) c+A (r+2) c=A r c+L := by
  have d : (∑ i, A i 0)+(∑ j, A 0 j)-3*A 0 0=L := by
    simp only [Fin.sum_univ_three]
    linarith only [diag,h 1 1,h 2 2]
  linarith only [d,h r (c+1),h r (c+2),h (r+1) c,h (r+2) c,h r c,
    cycle_sum (fun i => A i 0) r, cycle_sum (fun j => A 0 j) c]

private theorem physical_diag {g : Grid ℤ} (hg : Full g) :
    g 0 0^3+g 1 1^3+g 2 2^3=((gridData hg).S:ℤ) := by
  have h := (gridData hg).rows 0
  rw [Fin.sum_univ_three] at h
  change g 0 0^3+g 2 2^3+g 1 1^3=_ at h
  linarith only [h]

/-- The ninth cube is the center of the physical cross through the fixed marks. -/
theorem ninth_row {g : Grid ℤ} (hg : Full g) (r c : I) :
    g r (c+1)^3+g r (c+2)^3+g (r+1) c^3+g (r+2) c^3 =
      g r c^3+((gridData hg).S:ℤ) :=
  ninth_of_additive (fun i j => g i j^3) _ hg.1.2.2.2.2 (physical_diag hg) r c

theorem ninth_col {g : Grid ℤ} (hg : Full g) (r c : I) :
    g (r+1) c^3+g (r+2) c^3+g r (c+1)^3+g r (c+2)^3 =
      g r c^3+((gridData hg).S:ℤ) := by
  have h : ∀ i j, g j i^3+g 0 0^3=g 0 i^3+g j 0^3 := by
    intro i j
    rw [add_comm (g 0 i^3)]
    exact hg.1.2.2.2.2 j i
  exact ninth_of_additive (fun i j => g j i^3) _ h (physical_diag hg) c r

/-- The ninth equation excludes a repeated root of the quadratic in the
cubes of the two reciprocal scales. -/
theorem ninth_discriminant {x y w ν : ℚ} (xn : x≠0) (yn : y≠0) (wn : w≠0)
    (eq : x^3+y^3-w^3=ν) : ν^2≠4*(x*y)^3 := by
  intro ds
  let q := ν/(2*x*y)
  have dn : (2*x*y : ℚ)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) xn) yn
  have q2 : q^2=x*y := by
    change (ν/(2*x*y))^2=x*y
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ dn)).mpr
    linear_combination ds
  have q3 : q^3=ν/2 := calc
    _ = q*q^2 := by ring
    _ = (ν/(2*x*y))*(x*y) := by rw [q2]
    _ = _ := by field_simp
  have sq : (q^3)^2=(x*y)^3 := calc
    _ = (q^2)^3 := by ring
    _ = _ := by rw [q2]
  have v : (w*y)^3=(q^3-y^3)^2 := by
    linear_combination (-y^3)*eq - sq + (2*y^3)*q3
  have qn : q≠0 := by
    intro z
    rw [z,zero_pow (by decide : (2:ℕ)≠0)] at q2
    exact mul_ne_zero xn yn q2.symm
  have wy : w*y≠0 := mul_ne_zero wn yn
  have d : q^3-y^3≠0 := by
    intro z
    rw [z,zero_pow (by decide : (2:ℕ)≠0)] at v
    exact pow_ne_zero _ wy v
  let u := (q^3-y^3)/(w*y)
  have u3 : u^3=q^3-y^3 := by
    change ((q^3-y^3)/(w*y))^3=q^3-y^3
    rw [div_pow,v]
    apply (div_eq_iff (pow_ne_zero _ d)).mpr
    ring
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) y u q yn
    (div_ne_zero d wy) qn (by linarith only [u3])

#print axioms weight_cube
#print axioms total_roots
#print axioms arm_exact
#print axioms arm_credit
#print axioms weight_lt_arms
#print axioms nonattacking_pair_bound
#print axioms aligned_cycle
#print axioms ninth_row
#print axioms ninth_col
#print axioms ninth_discriminant
end OMA.SemiMagicCubes.WholeSquareXiaoHesseTopWeights
