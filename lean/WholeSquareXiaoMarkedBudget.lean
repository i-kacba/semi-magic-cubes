import WholeSquareXiaoHeight

/-! A height budget from the two physical lines through the largest root. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoMarkedBudget

open ResearchClaims WholeSquareXiaoHeight WholeSquareXiaoMatching
open WholeSquarePrimitiveFiniteness (candidates)
open scoped BigOperators

/-- The part of the cubed scale product not supplied by the common sum. -/
def deficit (X : Data) : ℕ := X.P^3 / (X.P^3).gcd X.S

private theorem deficit_mul (X : Data) : deficit X * (X.P^3).gcd X.S = X.P^3 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

/-- The exact scale deficit divides every admissible multiplier of the common sum. -/
theorem deficit_dvd_iff (X : Data) (k : ℕ) : deficit X ∣ k ↔ X.P^3 ∣ X.S*k := by
  let d := (X.P^3).gcd X.S
  have dp : 0<d := Nat.gcd_pos_of_pos_right _ X.sp
  constructor
  · intro h
    rw [←deficit_mul X]
    exact mul_dvd_mul h (Nat.gcd_dvd_right _ _) |>.trans (by rw [mul_comm X.S k])
  · intro h
    have hh := Nat.dvd_gcd (dvd_mul_right (X.P^3) k) h
    rw [Nat.gcd_mul_right] at hh
    change X.P^3 ∣ d*k at hh
    rw [Nat.mul_comm d k,←deficit_mul X] at hh
    exact Nat.dvd_of_mul_dvd_mul_right dp hh

theorem deficit_dvd_charge (X : Data) : deficit X ∣ charge X.r :=
  (deficit_dvd_iff X _).mpr X.scale_cube_dvd

def rowPair (X : Data) : ℤ := X.r 1 2 * X.r 2 0
def colPair (X : Data) : ℤ := X.r 1 0 * X.r 2 2

/-- Cubed residual weights of the marked physical row and column, added. -/
def weight (X : Data) : ℤ := X.r 0 1^3 * (rowPair X^3 + colPair X^3)

private theorem weight_pos (X : Data) : 0<weight X :=
  mul_pos (pow_pos (X.rpos 0 1) 3) (add_pos
    (pow_pos (mul_pos (X.rpos 1 2) (X.rpos 2 0)) 3)
    (pow_pos (mul_pos (X.rpos 1 0) (X.rpos 2 2)) 3))

/-- The same budget uses one actual complementary minor and the smaller pair. -/
theorem weight_minor (X : Data) : weight X = X.r 0 1^3 *
    (2*(min (rowPair X) (colPair X))^3 + |minor X.r 0 1|) := by
  have eq : minor X.r 0 1=rowPair X^3-colPair X^3 := rfl
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  rcases le_total (rowPair X) (colPair X) with h|h
  · rw [weight,eq,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr (mono h))]
    ring
  · rw [weight,eq,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr (mono h))]
    ring

private theorem row_product {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2 * g 2 0 * g 2 1 = ((gridData hg).P:ℤ)*(gridData hg).r 0 1*rowPair (gridData hg) := by
  let X := gridData hg
  change X.root 0 1 * X.root 1 2 * X.root 2 0 = (X.P:ℤ)*X.r 0 1*rowPair X
  rw [X.factor 0 1,X.factor 1 2,X.factor 2 0]
  simp only [Data.P,Nat.cast_mul,Fin.prod_univ_three,rowPair]
  ring

private theorem col_product {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2 * g 0 2 * g 1 2 = ((gridData hg).P:ℤ)*(gridData hg).r 0 1*colPair (gridData hg) := by
  let X := gridData hg
  change X.root 0 1 * X.root 2 2 * X.root 1 0 = (X.P:ℤ)*X.r 0 1*colPair X
  rw [X.factor 0 1,X.factor 2 2,X.factor 1 0]
  simp only [Data.P,Nat.cast_mul,Fin.prod_univ_three,colPair]
  ring

private theorem sum_bound {g : Grid ℤ} (hg : g∈candidates) :
    ((gridData hg).S:ℤ)≤3*g 2 2^3 := by
  let X := gridData hg
  have each (i j : I) : X.root i j≤g 2 2 := by
    change cross g i j≤g 2 2
    unfold cross
    exact ((hg.1.2.2.1 _).monotone (by omega)).trans
      ((hg.1.2.2.2.1 2).monotone (by omega))
  change (X.S:ℤ)≤_
  rw [←X.rows 0,Fin.sum_univ_three]
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  linarith only [mono (each 0 0),mono (each 0 1),mono (each 0 2)]

private theorem physical_bound {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^9 < 2*((g 2 2*g 2 0*g 2 1)^3+(g 2 2*g 0 2*g 1 2)^3) := by
  let Z := g 2 2
  let a := g 2 0^3
  let b := g 0 2^3
  have wp (i j : I) : 0<g i j^3 := pow_pos (hg.1.2.1 i j) 3
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  have row : a≤g 2 1^3 := mono ((hg.1.2.2.1 2).monotone (by decide : (0:I)≤1))
  have col : b≤g 1 2^3 := mono ((hg.1.2.2.2.1 2).monotone (by decide : (0:I)≤1))
  have eq : Z^3+g 0 0^3=a+b := hg.1.2.2.2.2 2 2
  have small : Z^3<a+b := by linarith only [eq,wp 0 0]
  have squared := pow_lt_pow_left₀ small (wp 2 2).le (by decide : 2≠0)
  have bound : Z^6<2*(a*g 2 1^3+b*g 1 2^3) := by
    have hr := mul_le_mul_of_nonneg_left row (wp 2 0).le
    have hc := mul_le_mul_of_nonneg_left col (wp 0 2).le
    nlinarith only [squared,sq_nonneg (a-b),hr,hc]
  calc
    _ = Z^3*Z^6 := by dsimp [Z]; ring
    _ < Z^3*(2*(a*g 2 1^3+b*g 1 2^3)) := mul_lt_mul_of_pos_left bound (wp 2 2)
    _ = _ := by dsimp [Z,a,b]; ring

private theorem scaled_physical_bound {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^9 < 2*((gridData hg).P:ℤ)^3*weight (gridData hg) := by
  let X := gridData hg
  have h := physical_bound hg
  rw [row_product hg,col_product hg] at h
  calc
    _ < 2*(((X.P:ℤ)*X.r 0 1*rowPair X)^3+((X.P:ℤ)*X.r 0 1*colPair X)^3) := h
    _ = _ := by change _ = 2*(X.P:ℤ)^3*weight X; unfold weight; ring

theorem scale_le_deficit {g : Grid ℤ} (hg : g∈candidates) :
    ((gridData hg).P:ℤ)^3 ≤ (deficit (gridData hg):ℤ)*(3*g 2 2^3) := by
  let X := gridData hg
  have h : (X.P:ℤ)^3 ≤ (deficit X:ℤ)*(X.S:ℤ) := by
    have dg := Nat.gcd_le_right (X.P^3) X.sp
    exact_mod_cast (deficit_mul X).symm.le.trans (Nat.mul_le_mul_left (deficit X) dg)
  exact h.trans (mul_le_mul_of_nonneg_left (sum_bound hg) (by positivity))

/-- All full primitive grids admit a height budget using just the two
residual matchings through their largest root. -/
theorem grid_height {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^6 < 6*(deficit (gridData hg):ℤ)*weight (gridData hg) := by
  let X := gridData hg
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  apply lt_of_mul_lt_mul_left _ (pow_nonneg zp.le 3)
  calc
    _ = Z^9 := by ring
    _ < 2*(X.P:ℤ)^3*weight X := scaled_physical_bound hg
    _ ≤ 2*((deficit X:ℤ)*(3*Z^3))*weight X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_le_deficit hg) (by decide))
        (weight_pos X).le
    _ = _ := by ring

private theorem row_residue_dvd (X : Data) : X.r 0 1 * rowPair X∣total X.r := by
  simp only [total,rowPair,Fin.prod_univ_three]
  exact ⟨X.r 0 0*X.r 0 2*X.r 1 0*X.r 1 1*X.r 2 1*X.r 2 2, by ring⟩

private theorem col_residue_dvd (X : Data) : X.r 0 1 * colPair X∣total X.r := by
  simp only [total,colPair,Fin.prod_univ_three]
  exact ⟨X.r 0 0*X.r 0 2*X.r 1 1*X.r 1 2*X.r 2 0*X.r 2 1, by ring⟩

theorem weight_le (X : Data) : weight X≤2*(total X.r)^3 := by
  have tp : 0<total X.r := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => X.rpos i j
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  have r := mono (Int.le_of_dvd tp (row_residue_dvd X))
  have c := mono (Int.le_of_dvd tp (col_residue_dvd X))
  unfold weight
  rw [mul_add,←mul_pow,←mul_pow]
  linarith only [r,c]

theorem grid_height_budget {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^6 < 12*(budget g:ℤ)^15 := by
  let X := gridData hg
  have d : (deficit X:ℤ)≤(charge X.r:ℤ) := by
    exact_mod_cast Nat.le_of_dvd (Data.charge_pos X.r) (deficit_dvd_charge X)
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have dp : 0≤(deficit X:ℤ) := by positivity
  have tp : 0<total X.r := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => X.rpos i j
  have h := mul_le_mul (d.trans (charge_le X.rpos)) (weight_le X)
    (weight_pos X).le (pow_nonneg tp.le _)
  calc
    _ < 6*(deficit X:ℤ)*weight X := grid_height hg
    _ ≤ 6*((total X.r)^12*(2*(total X.r)^3)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤6)
    _ = _ := by rw [←B]; ring

theorem third_budget_cutoff {g : Grid ℤ} (hg : g∈candidates) {C : ℤ}
    (small : (budget g:ℤ)^3≤C*g 2 2) : g 2 2 < 12*C^5 := by
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  have powcap := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 5)).monotone small
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 5)
  calc
    Z*Z^5 = Z^6 := by ring
    _ < 12*(budget g:ℤ)^15 := grid_height_budget hg
    _ = 12*((budget g:ℤ)^3)^5 := by ring
    _ ≤ 12*(C*Z)^5 := mul_le_mul_of_nonneg_left powcap (by decide)
    _ = _ := by ring

/-- The larger of the two residual products through the marked position. -/
def markedProduct (X : Data) : ℤ := X.r 0 1 * max (rowPair X) (colPair X)

theorem markedProduct_dvd (X : Data) : markedProduct X ∣ total X.r := by
  unfold markedProduct
  rcases le_total (rowPair X) (colPair X) with h|h
  · rw [max_eq_right h]; exact col_residue_dvd X
  · rw [max_eq_left h]; exact row_residue_dvd X

theorem weight_le_marked (X : Data) : weight X ≤ 2*markedProduct X^3 := by
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  have r := mono (le_max_left (rowPair X) (colPair X))
  have c := mono (le_max_right (rowPair X) (colPair X))
  unfold weight markedProduct
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_left (add_le_add r c) (pow_nonneg (X.rpos 0 1).le 3)
  linarith only [h]

private theorem family_cubes_dvd (f : I → ℕ) {L : ℕ}
    (unique : ∀ {p i j}, p.Prime → p∣f i → p∣f j → i=j)
    (dvd : ∀ i, (f i)^3 ∣ L) : ((∏ i, f i):ℤ)^3 ∣ (L:ℤ) := by
  rw [←Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne
    have cop : (f i).Coprime (f j) := by
      by_contra hn
      obtain ⟨p,hp,di,dj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact ne (unique hp di dj)
    exact cop.isCoprime.pow
  · intro i _
    exact_mod_cast dvd i

/-- Each of the two entire scale families contributes only a divisor of
one common sum. This estimate uses no minor and includes zero minors. -/
theorem P_cube_le_square (X : Data) : (X.P:ℤ)^3 ≤ (X.S:ℤ)^2 := by
  have dl := family_cubes_dvd X.u (fun hp di dj => X.unique_left hp di dj) X.scale_dvd_left
  have dr := family_cubes_dvd X.v (fun hp di dj => X.unique_right hp di dj) X.scale_dvd_right
  have sp : 0<(X.S:ℤ) := by exact_mod_cast X.sp
  rw [Data.P,Nat.cast_mul,mul_pow,pow_two]
  exact mul_le_mul (Int.le_of_dvd sp dl) (Int.le_of_dvd sp dr) (by positivity) sp.le

/-- The largest root is at most a constant times one residual product on
a physical line through it. -/
theorem linear_marked {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^3 < 36*markedProduct (gridData hg)^3 := by
  let X := gridData hg
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  have cap := (P_cube_le_square X).trans (pow_le_pow_left₀ (by positivity) (sum_bound hg) 2)
  have wp := weight_pos X
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 6)
  calc
    Z^3*Z^6 = Z^9 := by ring
    _ < 2*(X.P:ℤ)^3*weight X := scaled_physical_bound hg
    _ ≤ 2*(3*Z^3)^2*(2*markedProduct X^3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cap (by decide)) (weight_le_marked X) wp.le
        (by positivity)
    _ = _ := by ring

theorem linear_budget {g : Grid ℤ} (hg : g∈candidates) :
    g 2 2^3 < 36*(budget g:ℤ)^3 := by
  let X := gridData hg
  have tp : 0<total X.r := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => X.rpos i j
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have h := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
    (Int.le_of_dvd tp (markedProduct_dvd X))
  rw [B] at h
  exact (linear_marked hg).trans_le (mul_le_mul_of_nonneg_left h (by decide))

theorem quarter_budget_sharp {g : Grid ℤ} (hg : g∈candidates) {C : ℤ}
    (small : (budget g:ℤ)^4≤C*g 2 2) : g 2 2^3 < 119*C := by
  let Z := g 2 2
  let B : ℤ := budget g
  have zp : 0<Z := hg.1.2.1 2 2
  have cp : 0≤C := nonneg_of_mul_nonneg_left ((pow_nonneg (by positivity : 0≤B) 4).trans small) zp
  have h : Z^9 < 36^4*C^3 := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 3)
    calc
      Z^9*Z^3 = (Z^3)^4 := by ring
      _ < (36*B^3)^4 := pow_lt_pow_left₀ (linear_budget hg) (pow_nonneg zp.le _) (by decide)
      _ = 36^4*(B^4)^3 := by ring
      _ ≤ 36^4*(C*Z)^3 := mul_le_mul_of_nonneg_left
        ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small) (by decide)
      _ = _ := by ring
  apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  calc
    (Z^3)^3 = Z^9 := by ring
    _ < 36^4*C^3 := h
    _ ≤ 119^3*C^3 := mul_le_mul_of_nonneg_right (by decide) (pow_nonneg cp _)
    _ = _ := by ring

/-- If the excess is confined to a single crossing, its square is at most
`Z^3`. On the slice where the marked residual product is at most linear,
that estimate closes the height bound. -/
theorem cutoff_of_deficit_square {g : Grid ℤ} (hg : g∈candidates) {C : ℤ}
    (small : markedProduct (gridData hg)≤C*g 2 2)
    (square : (deficit (gridData hg):ℤ)^2≤g 2 2^3) : g 2 2^3<144*C^6 := by
  let X := gridData hg
  let Z := g 2 2
  let A : ℤ := deficit X
  have zp : 0<Z := hg.1.2.1 2 2
  have h : Z^3<12*A*C^3 := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 3)
    calc
      Z^3*Z^3 = Z^6 := by ring
      _ < 6*A*weight X := grid_height hg
      _ ≤ 6*A*(2*markedProduct X^3) := mul_le_mul_of_nonneg_left (weight_le_marked X) (by positivity)
      _ ≤ 6*A*(2*(C*Z)^3) := by
        have cp := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone small
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cp (by decide)) (by positivity)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_right _ (pow_nonneg zp.le 3)
  calc
    Z^3*Z^3 = (Z^3)^2 := by ring
    _ < (12*A*C^3)^2 := pow_lt_pow_left₀ h (pow_nonneg zp.le _) (by decide)
    _ = (144*C^6)*A^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left square (by positivity)

#print axioms deficit_dvd_iff
#print axioms deficit_dvd_charge
#print axioms weight_minor
#print axioms scale_le_deficit
#print axioms grid_height
#print axioms weight_le
#print axioms grid_height_budget
#print axioms third_budget_cutoff
#print axioms markedProduct_dvd
#print axioms weight_le_marked
#print axioms P_cube_le_square
#print axioms linear_marked
#print axioms linear_budget
#print axioms quarter_budget_sharp
#print axioms cutoff_of_deficit_square

end OMA.SemiMagicCubes.WholeSquareXiaoMarkedBudget
