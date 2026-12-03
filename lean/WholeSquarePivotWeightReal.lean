import WholeSquarePivotWeight

/-! A real cube grid with a fixed primitive transversal vector and exact
integral transversal products at unbounded height. -/
namespace OMA.SemiMagicCubes.WholeSquarePivotWeightReal

open ResearchClaims WholeSquareProjectiveTransversalGrowth WholeSquareProjectiveTransversalFiniteness
open WholeSquarePivotWeight (Cell perm)

private noncomputable def cubert (x : ℝ) : ℝ := x ^ ((1:ℝ)/3)

private theorem cubert_cube {x : ℝ} (xp : 0 ≤ x) : cubert x^3=x := by
  calc cubert x^3 = (x ^ ((1:ℝ)/3)) ^ (3:ℝ) := by simp [cubert]
    _ = x ^ (((1:ℝ)/3)*3) := (Real.rpow_mul xp _ _).symm
    _ = x := by norm_num

private theorem cube_strict : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)

private noncomputable def cubes (i j : Fin 3) : ℝ :=
  (![1,1000/3,108386287233688000/19904298914163] i : ℝ)+
    (![1,16145694169/343640337,246930132544/23041419] j : ℝ)-1

private theorem cubes_pos (i j : Fin 3) : 0 < cubes i j := by
  fin_cases i <;> fin_cases j <;> norm_num [cubes,Matrix.cons_val_two]

private noncomputable def grid (i j : Fin 3) := cubert (cubes i j)

private theorem grid_cube (i j : Fin 3) : grid i j^3=cubes i j := cubert_cube (cubes_pos i j).le

set_option maxHeartbeats 800000 in
private theorem grid_sorted : SortedRootGrid grid := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l eq
    have h := congrArg (fun x : ℝ => x^3) eq
    change grid i j^3=grid k l^3 at h
    rw [grid_cube,grid_cube] at h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [cubes,Matrix.cons_val_two] at h <;> decide
  · intro i j
    apply cube_strict.lt_iff_lt.mp
    simpa only [zero_pow (by decide : 3≠0),grid_cube] using cubes_pos i j
  · intro i j k jk
    apply cube_strict.lt_iff_lt.mp
    rw [grid_cube,grid_cube]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at jk <;> norm_num [cubes,Matrix.cons_val_two]
  · intro j i k ik
    apply cube_strict.lt_iff_lt.mp
    change grid i j^3 < grid k j^3
    rw [grid_cube,grid_cube]
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num at ik <;> norm_num [cubes,Matrix.cons_val_two]
  · intro i j
    simp only [grid_cube,cubes]
    ring

def modelScore (σ : Perm) : ℕ :=
  if σ 0=0 then (if σ 1=1 then 6222 else 13359)
  else if σ 0=1 then (if σ 1=0 then 21505 else 48070)
  else if σ 1=0 then 91688 else 95456

def product (g : Grid ℝ) (σ : Perm) := g 0 (σ 0)*g 1 (σ 1)*g 2 (σ 2)

private noncomputable def factorCube : ℝ := 445659708231246552341000/17511273593110526705102312121
private noncomputable def factor := cubert factorCube

private theorem factor_pos : 0 < factor := by
  apply cube_strict.lt_iff_lt.mp
  change (0:ℝ)^3 < cubert factorCube^3
  rw [cubert_cube (by norm_num [factorCube])]
  norm_num [factorCube]

private theorem factor_cubed : factor^3=factorCube := cubert_cube (by norm_num [factorCube])

theorem model_primitive : Finset.univ.gcd modelScore=1 := by
  have h (σ : Perm) : Finset.univ.gcd modelScore ∣ modelScore σ :=
    Finset.gcd_dvd (Finset.mem_univ _)
  have k := Nat.dvd_gcd (Nat.dvd_gcd (h 1) (h rightSwap)) (h leftSwap)
  change Finset.univ.gcd modelScore ∣ Nat.gcd (Nat.gcd 6222 13359) 21505 at k
  exact Nat.dvd_one.mp k

theorem scaled_gcd (n : ℕ) : Finset.univ.gcd (fun σ => n*modelScore σ)=n := by
  simp only [Finset.gcd_mul_left,normalize_eq,model_primitive,mul_one]

theorem scaled_relative_gcd (n : ℕ) (p : Cell) :
    (n*modelScore (perm p 1)).gcd (n*modelScore (perm p leftSwap)) =
      n*(modelScore (perm p 1)).gcd (modelScore (perm p leftSwap)) := Nat.gcd_mul_left _ _ _

def modelWeight (p : Cell) : ℕ :=
  let k := modelScore (perm p 1)
  let l := modelScore (perm p leftSwap)
  (k/k.gcd l)*k

theorem model_minimum : (∀ p : Cell, 211548 ≤ modelWeight p) ∧ modelWeight (0,0)=211548 := by
  decide

private theorem model_product (σ : Perm) : product grid σ=factor*(modelScore σ:ℝ) := by
  apply cube_strict.injective
  change (grid 0 (σ 0)*grid 1 (σ 1)*grid 2 (σ 2))^3 = (factor*(modelScore σ:ℝ))^3
  rw [mul_pow,mul_pow,grid_cube,grid_cube,grid_cube,mul_pow,factor_cubed]
  rcases perms σ with rfl|rfl|rfl|rfl|rfl|rfl
  · change cubes 0 0*cubes 1 1*cubes 2 2=factorCube*(6222:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]
  · change cubes 0 1*cubes 1 0*cubes 2 2=factorCube*(21505:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]
  · change cubes 0 0*cubes 1 2*cubes 2 1=factorCube*(13359:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]
  · change cubes 0 2*cubes 1 0*cubes 2 1=factorCube*(91688:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]
  · change cubes 0 1*cubes 1 2*cubes 2 0=factorCube*(48070:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]
  · change cubes 0 2*cubes 1 1*cubes 2 0=factorCube*(95456:ℝ)^3
    norm_num [cubes,factorCube,Matrix.cons_val_two]

private theorem sorted_scale {g : Grid ℝ} (hg : SortedRootGrid g) {x : ℝ} (xp : 0 < x) :
    SortedRootGrid (fun i j => x*g i j) := by
  refine ⟨?_,fun i j => mul_pos xp (hg.2.1 i j),?_,?_,?_⟩
  · intro i j k l eq
    exact hg.1 (mul_left_cancel₀ xp.ne' eq)
  · intro i j k h
    exact mul_lt_mul_of_pos_left (hg.2.2.1 i h) xp
  · intro j i k h
    exact mul_lt_mul_of_pos_left (hg.2.2.2.1 j h) xp
  · intro i j
    simp only [mul_pow,←mul_add,hg.2.2.2.2 i j]

def rawGap (v : Grid ℝ) : ℝ :=
  (v 1 0^3-v 0 0^3)*(v 2 0^3-v 0 0^3)*(v 2 0^3-v 1 0^3)*
    (v 0 1^3-v 0 0^3)*(v 0 2^3-v 0 0^3)*(v 0 2^3-v 0 1^3)

def modelGap : ℕ := 75081812158155813910698743217

private theorem gap_value : rawGap grid=(modelGap:ℝ)*factor^6 := by
  rw [show factor^6=(factor^3)^2 by ring,factor_cubed]
  norm_num [rawGap,grid_cube,factorCube,modelGap,cubes,Matrix.cons_val_two]

theorem ratio_not_cube : ¬∃ x : ℚ, x^3=(1000:ℚ)/3 := by
  rintro ⟨x,h⟩
  have hd : x.den^3=3 := by
    have q : (1000:ℚ)/3 = Rat.divInt (1000:ℤ) (3:ℤ) := by
      norm_num [Rat.divInt_eq_div]
    rw [←Rat.den_pow,h,q,Rat.den_divInt]
    decide
  have bound : x.den≤1 := by
    by_contra! ht
    have p : 2^3 ≤ x.den^3 := Nat.pow_le_pow_left (by omega) _
    omega
  rw [le_antisymm bound (Nat.succ_le_of_lt x.den_pos)] at hd
  norm_num at hd

/-- All six products are integers with gcd n, the same positive exact gap
residual and fixed relative gcds. The ratios of roots are still irrational. -/
theorem unbounded_exact_control (H : ℝ) :
    ∃ v : Grid ℝ, ∃ n : ℕ, SortedRootGrid v ∧ H < v 2 2 ∧ 0 < n ∧
      (∀ σ : Perm, product v σ=(n*modelScore σ:ℝ)) ∧
      rawGap v=(modelGap:ℝ)*(n:ℝ)^6 ∧ 3*(v 1 0)^3=1000*(v 0 0)^3 := by
  have gzp : 0 < grid 2 2 := grid_sorted.2.1 2 2
  let t : ℝ := max 1 (H/grid 2 2+1)
  have tp : 0 < t := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have ht : H < t*grid 2 2 := by
    have c := mul_le_mul_of_nonneg_right (show H/grid 2 2+1≤t from le_max_right _ _) gzp.le
    have q : (H/grid 2 2+1)*grid 2 2=H+grid 2 2 := by field_simp [gzp.ne']
    linarith only [c,q,gzp]
  obtain ⟨n,hn⟩ := exists_nat_gt (factor*t^3)
  have np : 0 < (n:ℝ) := (mul_pos factor_pos (pow_pos tp 3)).trans hn
  let s := cubert ((n:ℝ)/factor)
  have se : s^3=(n:ℝ)/factor := cubert_cube (div_pos np factor_pos).le
  have st : t < s := by
    apply cube_strict.lt_iff_lt.mp
    rw [se]
    exact (lt_div_iff₀ factor_pos).mpr (by simpa only [mul_comm] using hn)
  have sp := tp.trans st
  have factor_eq : s^3*factor=n := (eq_div_iff factor_pos.ne').mp se
  refine ⟨(fun i j => s*grid i j),n,sorted_scale grid_sorted sp,
    ht.trans (mul_lt_mul_of_pos_right st gzp),by exact_mod_cast np,?_,?_,?_⟩
  · intro σ
    calc
      _ = s^3*product grid σ := by unfold product; ring
      _ = _ := by rw [model_product,←mul_assoc,factor_eq]
  · calc
      _ = s^18*rawGap grid := by unfold rawGap; simp only [mul_pow]; ring
      _ = (modelGap:ℝ)*(s^3*factor)^6 := by rw [gap_value]; ring
      _ = _ := by rw [factor_eq]
  · simp only [mul_pow,grid_cube]
    norm_num [cubes,Matrix.cons_val_two]
    ring

#print axioms model_primitive
#print axioms scaled_gcd
#print axioms scaled_relative_gcd
#print axioms model_minimum
#print axioms ratio_not_cube
#print axioms unbounded_exact_control

end OMA.SemiMagicCubes.WholeSquarePivotWeightReal
