import WholeSquareFibreArithmetic
import WholeSquareCanonicalAxialCutoff
import Mathlib.NumberTheory.Height.NumberField

/-! Heights on the primitive grid and its four marked quotient coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareFibreHeight

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
  WholeSquareRectangleTorus
open WholeSquareCanonicalAxialCutoff (axes clear_axes)

local notation "H" => Height.mulHeight₁
local notation "normGrid" => WholeSquareProjectiveUniform.normalize

def Z (g : Grid ℤ) : ℝ := g 2 2

def axis (g : Grid ℤ) (i : Fin 4) : ℚ := (axes g i : ℚ)/(g 0 0 : ℚ)

noncomputable def R (g : Grid ℤ) : ℝ :=
  max (max (H (quotient (normGrid g) 1 1)) (H (quotient (normGrid g) 1 2)))
    (max (H (quotient (normGrid g) 2 1)) (H (quotient (normGrid g) 2 2)))

noncomputable def T (g : Grid ℤ) : ℝ := H (complement (normGrid g 1 0))

def axisLcm (g : Grid ℤ) : ℕ :=
  (axis g 0).den.lcm ((axis g 1).den.lcm ((axis g 2).den.lcm (axis g 3).den))

theorem reduced_height (q : ℚ) : H q = ((max q.num.natAbs q.den : ℕ) : ℝ) :=
  Rat.mulHeight₁_eq_max q

private theorem root_le {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.1.2.2.1 i).monotone (by omega : j ≤ 2)).trans
    ((hg.1.2.2.2.1 2).monotone (by omega : i ≤ 2))

/-- The projective height of the whole normalized tuple is its greatest
primitive integral root, with the original height normalization. -/
theorem projective_height {g : Grid ℤ} (hg : g ∈ candidates) :
    Height.mulHeight (fun e : Fin 3 × Fin 3 => normGrid g e.1 e.2) = Z g := by
  let f : Fin 3 × Fin 3 → ℤ := fun e => g e.1 e.2
  let d := Finset.univ.gcd f
  have div (i j : Fin 3) : d ∣ g i j := Finset.gcd_dvd (b := (i,j)) (Finset.mem_univ _)
  have dn : 0 ≤ d := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have cd : d = 1 := by
    have d1 : d.natAbs = 1 := by
      by_contra h
      obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
      have pi : (p : ℤ) ∣ d := Int.natCast_dvd.mpr pd
      exact hg.2 p hp (fun i j => pi.trans (div i j))
    exact (Int.natAbs_of_nonneg dn).symm.trans (by exact_mod_cast d1)
  have base : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  have eq : (fun e : Fin 3 × Fin 3 => normGrid g e.1 e.2) =
      (g 0 0 : ℚ)⁻¹ • (Int.cast ∘ f : Fin 3 × Fin 3 → ℚ) := by
    funext e
    simp [WholeSquareProjectiveUniform.normalize, f, Pi.smul_apply, div_eq_mul_inv, mul_comm]
  rw [eq, Height.mulHeight_smul_eq_mulHeight _ (inv_ne_zero base),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one cd]
  have s : (⨆ e, |f e|) = g 2 2 := by
    apply le_antisymm
    · apply ciSup_le
      intro e
      simpa [f,abs_of_pos (hg.1.2.1 e.1 e.2)] using root_le hg e.1 e.2
    · apply Finite.le_ciSup_of_le (2,2)
      simp [f,abs_of_pos (hg.1.2.1 2 2)]
  simp [Z,s]

private theorem axis_eq (g : Grid ℤ) :
    axis g 0 = normGrid g 0 1 ∧ axis g 1 = normGrid g 0 2 ∧
      axis g 2 = normGrid g 1 0 ∧ axis g 3 = normGrid g 2 0 := by
  simp [axis,axes,WholeSquareProjectiveUniform.normalize]

private theorem axis_fraction {g : Grid ℤ} (hg : g ∈ candidates) (i : Fin 4) :
    ((axis g i).den : ℤ)*axes g i=(axis g i).num*g 0 0 := by
  have b : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  apply Int.cast_injective (α := ℚ)
  push_cast
  have e := Rat.mul_den_eq_num (axis g i)
  unfold axis at e ⊢
  field_simp [b] at e
  linear_combination e

private theorem clear_of_den_dvd {g : Grid ℤ} (hg : g ∈ candidates) {d : ℕ}
    (hd : ∀ i, (axis g i).den ∣ d) : g 0 0 ∣ (d : ℤ) := by
  have a (i : Fin 4) : g 0 0 ∣ (d : ℤ)*axes g i := by
    obtain ⟨k,hk⟩ := hd i
    refine ⟨(k : ℤ)*(axis g i).num,?_⟩
    rw [hk,Nat.cast_mul]
    linear_combination (k : ℤ)*axis_fraction hg i
  have base : g 0 0 ∣ (d : ℤ)*g 0 0 := dvd_mul_left _ _
  apply clear_axes hg
  · intro j
    fin_cases j
    · exact base
    · exact a 0
    · exact a 1
  · intro i
    fin_cases i
    · exact base
    · exact a 2
    · exact a 3

/-- Only the four axial denominators are needed to recover the primitive
scale. The least common denominator of all nine coordinates is the same. -/
theorem pivot_lcm {g : Grid ℤ} (hg : g ∈ candidates) :
    (axisLcm g : ℤ) = g 0 0 ∧
      ∀ i j, (normGrid g i j).den ∣ axisLcm g := by
  have all (i j : Fin 3) : (normGrid g i j).den ∣ (g 0 0).natAbs := by
    apply Int.natCast_dvd.mp
    unfold WholeSquareProjectiveUniform.normalize
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one (i : Fin 4) : (axis g i).den ∣ (g 0 0).natAbs := by
    obtain ⟨a,b,c,d⟩ := axis_eq g
    fin_cases i
    · exact a.symm ▸ all 0 1
    · exact b.symm ▸ all 0 2
    · exact c.symm ▸ all 1 0
    · exact d.symm ▸ all 2 0
  have dvd_pivot : (axisLcm g : ℤ) ∣ g 0 0 := Int.natCast_dvd.mpr
    (Nat.lcm_dvd (one 0) (Nat.lcm_dvd (one 1) (Nat.lcm_dvd (one 2) (one 3))))
  have back : g 0 0 ∣ (axisLcm g : ℤ) := by
    apply clear_of_den_dvd hg
    intro i
    unfold axisLcm
    fin_cases i
    · exact Nat.dvd_lcm_left ..
    · exact (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..)
    · exact ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..)).trans (Nat.dvd_lcm_right ..)
    · exact ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..)).trans (Nat.dvd_lcm_right ..)
  have pp : 0 < axisLcm g := Nat.lcm_pos (axis g 0).den_pos
    (Nat.lcm_pos (axis g 1).den_pos (Nat.lcm_pos (axis g 2).den_pos (axis g 3).den_pos))
  have eq := le_antisymm (Int.le_of_dvd (hg.1.2.1 0 0) dvd_pivot)
    (Int.le_of_dvd (by exact_mod_cast pp) back)
  exact ⟨eq, fun i j => by
    have e : axisLcm g = (g 0 0).natAbs := by
      simpa only [Int.natAbs_natCast] using congrArg Int.natAbs eq
    rw [e]
    exact all i j⟩

private theorem small_height {x : ℚ} (hx : 0 ≤ x) (h1 : x ≤ 1) : H x = x.den := by
  have nn := Rat.num_nonneg.mpr hx
  have hp : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have le : x.num ≤ x.den := by
    have eq : (x.num : ℚ) ≤ x.den := by
      rw [←Rat.mul_den_eq_num]
      simpa using (mul_le_mul_of_nonneg_right h1 hp.le)
    exact_mod_cast eq
  have h : x.num.natAbs ≤ x.den := by
    exact_mod_cast (show (x.num.natAbs : ℤ) ≤ x.den by rw [Int.natAbs_of_nonneg nn]; exact le)
  rw [reduced_height, max_eq_right h]

private theorem one_sub_height {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : H (1-x) = H x := by
  rw [small_height (sub_nonneg.mpr h1) (by linarith), small_height h0 h1]
  exact_mod_cast (show (1-x).den=x.den by simp)

theorem complement_height {x : ℚ} (h : 1 < x) : H (complement x) = H x^3 := by
  have xp : 0 < x := by linarith
  have inv : x⁻¹ ≤ 1 := by
    rw [←one_div]
    exact (div_le_one xp).2 h.le
  unfold complement
  rw [one_div, ←inv_pow, one_sub_height (pow_nonneg (inv_nonneg.mpr xp.le) 3)
    (pow_le_one₀ (inv_nonneg.mpr xp.le) inv), Height.mulHeight₁_pow, Height.mulHeight₁_inv]

theorem complement_den {x : ℚ} (h : x ≠ 0) : (complement x).den = x.num.natAbs^3 := by
  have e : (1-(x^3)⁻¹).den = ((x^3)⁻¹).den := by simp
  unfold complement
  rw [one_div,e,Rat.den_inv_of_ne_zero (pow_ne_zero 3 h),Rat.num_pow,Int.natAbs_pow]

private theorem int_div_height {a b : ℤ} (ap : 0 < a) (bp : 0 < b) :
    H ((a : ℚ)/b) ≤ max (a : ℝ) b := by
  rw [reduced_height, ←Rat.divInt_eq_div]
  have nn : (Rat.divInt a b).num.natAbs ≤ a.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ap.ne')
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a bp.ne'))
  have dd : (Rat.divInt a b).den ≤ b.natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr bp.ne') (Int.natCast_dvd.mp (Rat.den_dvd a b))
  have e := max_le_max nn dd
  have an : (a.natAbs : ℝ) = a := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg ap.le]
  have bn : (b.natAbs : ℝ) = b := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg bp.le]
  rw [←an,←bn,←Nat.cast_max]
  exact Nat.cast_le.mpr e

private theorem div_height (x y : ℚ) : H (x/y) ≤ H x * H y := by
  rw [div_eq_mul_inv, ←Height.mulHeight₁_inv y]
  exact Height.mulHeight₁_mul_le _ _

/-- The product of the four individual affine root heights bounds the
greatest primitive root. Each axial numerator is used just once. -/
theorem axial_product {g : Grid ℤ} (hg : g ∈ candidates) :
    (Z g)^3 < 2*(∏ i : Fin 4, H (axis g i))^3 := by
  let d (i : Fin 4) : ℤ := (axis g i).den
  let rem (i : Fin 4) := ∏ j ∈ Finset.univ.erase i, d j
  let D := ∏ j, (axis g j).den
  have part (i : Fin 4) : rem i*d i=(D:ℤ) := by
    change (∏ j ∈ Finset.univ.erase i, d j)*d i = ((∏ j, (axis g j).den : ℕ):ℤ)
    push_cast
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have dp (i : Fin 4) : 0 < d i := by
    unfold d
    exact_mod_cast (axis g i).den_pos
  have pp : 0 < D := Finset.prod_pos fun j _ => (axis g j).den_pos
  have div : g 0 0 ∣ (D : ℤ) := clear_of_den_dvd hg fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have pivot := Int.le_of_dvd (show (0:ℤ)<D by exact_mod_cast pp) div
  have small (i : Fin 4) (axp : 0 < axes g i) :
      (axes g i : ℝ) ≤ ∏ j : Fin 4, H (axis g j) := by
    have mult : (D:ℤ)*axes g i=(rem i*(axis g i).num)*g 0 0 := by
      rw [←part i,mul_assoc,axis_fraction hg i,←mul_assoc]
    have b : axes g i ≤ rem i*(axis g i).num := by
      apply (mul_le_mul_iff_right₀ (hg.1.2.1 0 0)).mp
      have h := mul_le_mul_of_nonneg_right pivot axp.le
      linarith only [h,mult]
    have rd : (rem i : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, H (axis g j) := by
      change ((∏ j ∈ Finset.univ.erase i, d j : ℤ):ℝ) ≤ _
      push_cast
      apply Finset.prod_le_prod
      · intro j _
        exact_mod_cast (dp j).le
      · intro j _
        unfold d
        rw [Int.cast_natCast,reduced_height]
        exact Nat.cast_le.mpr (le_max_right (axis g j).num.natAbs (axis g j).den)
    have nn : 0 ≤ (axis g i).num := Rat.num_nonneg.mpr
      (div_pos (by exact_mod_cast axp) (by exact_mod_cast hg.1.2.1 0 0)).le
    have rn : ((axis g i).num : ℝ) ≤ H (axis g i) := by
      have e : ((axis g i).num.natAbs : ℝ) = (axis g i).num := by
        rw [←Int.cast_natCast,Int.natAbs_of_nonneg nn]
      rw [←e,reduced_height]
      exact Nat.cast_le.mpr (le_max_left (axis g i).num.natAbs (axis g i).den)
    calc
      _ ≤ (rem i : ℝ)*((axis g i).num : ℝ) := by exact_mod_cast b
      _ ≤ (∏ j ∈ Finset.univ.erase i, H (axis g j))*H (axis g i) :=
        mul_le_mul rd rn (by exact_mod_cast nn)
          (Finset.prod_nonneg fun j _ => Height.mulHeight₁_nonneg _)
      _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have a := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone (small 1 (hg.1.2.1 0 2))
  have b := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone (small 3 (hg.1.2.1 2 0))
  change (g 0 2 : ℝ)^3 ≤ _ at a
  change (g 2 0 : ℝ)^3 ≤ _ at b
  have add : (g 2 2 : ℝ)^3+(g 0 0 : ℝ)^3=(g 2 0 : ℝ)^3+(g 0 2 : ℝ)^3 := by
    exact_mod_cast hg.1.2.2.2.2 2 2
  have hp : (0:ℝ)<g 0 0 := by exact_mod_cast hg.1.2.1 0 0
  unfold Z
  linarith only [a,b,add,pow_pos hp 3]

/-- Joint upper bound using actual quotient and parameter heights. -/
theorem height_bridge {g : Grid ℤ} (hg : g ∈ candidates) :
    (Z g)^3 < 2*(R g)^12*(T g)^4 ∧ R g ≤ (Z g)^2 ∧ T g ≤ (Z g)^3 ∧
      (∏ i : Fin 4, H (axis g i))^3 ≤ (R g)^12*(T g)^4 := by
  let x := normGrid g
  let c (i : Fin 3) := complement (x i 0)
  let d (j : Fin 3) := complement (x 0 j)
  let L (i j : Fin 3) := 1-(quotient x i j)^3
  have hx : x ∈ normalized := normalize_mem hg
  have p := hx.1.2.1
  have n₀ (i j : Fin 3) : 1-(quotient x i j)^3 = c i*d j :=
    (complement_iff (p i 0).ne' (p 0 j).ne').2 (by simpa [hx.2] using hx.1.2.2.2.2 i j)
  have ord := (grid_shape hx).1
  have pos (i j : Fin 3) : 0 < (quotient x i j)^3 :=
    pow_pos (div_pos (p i j) (mul_pos (p i 0) (p 0 j))) _
  have lr₁ : H (quotient x 1 1) ≤ R g :=
    (le_max_left ..).trans (le_max_left ..)
  have lr₂ : H (quotient x 1 2) ≤ R g :=
    (le_max_right ..).trans (le_max_left ..)
  have lr₃ : H (quotient x 2 1) ≤ R g :=
    (le_max_left ..).trans (le_max_right ..)
  have lc {i j : Fin 3} (h : (quotient x i j)^3 ≤ 1) (hr : H (quotient x i j) ≤ R g) :
      H (L i j) ≤ (R g)^3 := by
    unfold L
    rw [one_sub_height (pos i j).le h,Height.mulHeight₁_pow]
    exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg _) hr _
  have l := lc ord.2.2.2.2.2.le lr₁
  have m := lc (ord.2.2.2.1.trans ord.2.2.2.2.2).le lr₂
  have n := lc (ord.2.2.2.2.1.trans ord.2.2.2.2.2).le lr₃
  have u₁ : 1 < x 1 0 := hx.2 ▸ hx.1.2.2.2.1 0 (by decide : (0 : Fin 3) < 1)
  have u₂ : 1 < x 2 0 := u₁.trans (hx.1.2.2.2.1 0 (by decide : (1 : Fin 3) < 2))
  have v₁ : 1 < x 0 1 := hx.2 ▸ hx.1.2.2.1 0 (by decide : (0 : Fin 3) < 1)
  have v₂ : 1 < x 0 2 := v₁.trans (hx.1.2.2.1 0 (by decide : (1 : Fin 3) < 2))
  have ispos {q : ℚ} (hq : 1 < q) : 0 < complement q := by
    unfold complement
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith) 3)).2 (one_lt_pow₀ hq (by decide)))
  have cn : c 1 ≠ 0 := (ispos u₁).ne'
  have dn : d 1 ≠ 0 := (ispos v₁).ne'
  have cu : c 2 = (L 2 1/L 1 1)*c 1 := by
    rw [show L 2 1=c 2*d 1 from n₀ 2 1,show L 1 1=c 1*d 1 from n₀ 1 1]
    field_simp [cn,dn] <;> ring
  have cd (j : Fin 3) : d j = L 1 j/c 1 :=
    (eq_div_iff cn).mpr (by simpa [mul_comm] using (n₀ 1 j).symm)
  have hR : 0 ≤ R g := (Height.mulHeight₁_nonneg _).trans lr₁
  have hT : 0 ≤ T g := Height.mulHeight₁_nonneg _
  have ub : H (x 2 0)^3 ≤ (R g)^6*T g := calc
    _ = H (c 2) := (complement_height u₂).symm
    _ ≤ H (L 2 1/L 1 1)*T g := by rw [cu]; exact Height.mulHeight₁_mul_le _ _
    _ ≤ (R g)^6*T g := by
      rw [pow_add (R g) 3 3]
      exact mul_le_mul_of_nonneg_right ((div_height ..).trans
        (mul_le_mul n l (Height.mulHeight₁_nonneg _) (pow_nonneg hR 3))) hT
  have vb (j : Fin 3) (hj : 1 < x 0 j) (hl : H (L 1 j) ≤ R g^3) :
      H (x 0 j)^3 ≤ R g^3*T g := calc
    _ = H (d j) := (complement_height hj).symm
    _ ≤ H (L 1 j)*T g := by rw [cd]; exact div_height _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hT
  have prod : (∏ i : Fin 4, H (axis g i))^3 ≤ (R g)^12*(T g)^4 := by
    obtain ⟨a,b,c',d'⟩ := axis_eq g
    rw [Fin.prod_univ_four,a,b,c',d',mul_pow,mul_pow,mul_pow,←complement_height u₁]
    change H (x 0 1)^3*H (x 0 2)^3*T g*H (x 2 0)^3 ≤ _
    calc
      _ ≤ (R g^3*T g)*(R g^3*T g)*T g*(R g^6*T g) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (vb 1 v₁ l) (vb 2 v₂ m)
          (pow_nonneg (Height.mulHeight₁_nonneg _) _) (mul_nonneg (pow_nonneg hR _) hT)) hT)
          ub (pow_nonneg (Height.mulHeight₁_nonneg _) _)
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hR _) hT)
            (mul_nonneg (pow_nonneg hR _) hT)) hT)
      _ = _ := by ring
  refine ⟨(axial_product hg).trans_le ?_,?_,?_,prod⟩
  · simpa [mul_assoc] using mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ)≤2)
  · have each (i j : Fin 3) : H (quotient x i j) ≤ (Z g)^2 := by
      have gp (i j : Fin 3) : (0:ℚ) < g i j := by exact_mod_cast hg.1.2.1 i j
      have he : quotient x i j = ((g 0 0*g i j : ℤ):ℚ)/(g i 0*g 0 j : ℤ) := by
        dsimp [quotient,x,WholeSquareProjectiveUniform.normalize]
        push_cast
        field_simp [(gp 0 0).ne',(gp i 0).ne',(gp 0 j).ne']
        <;> ring
      rw [he]
      apply (int_div_height (mul_pos (hg.1.2.1 ..) (hg.1.2.1 ..))
        (mul_pos (hg.1.2.1 ..) (hg.1.2.1 ..))).trans
      push_cast
      have cap (i j : Fin 3) : (g i j : ℝ) ≤ Z g := by
        unfold Z
        exact_mod_cast root_le hg i j
      have non (i j : Fin 3) : (0:ℝ) ≤ g i j := by exact_mod_cast (hg.1.2.1 i j).le
      have zp : 0 ≤ Z g := non 2 2
      exact max_le (by simpa [pow_two] using (mul_le_mul (cap 0 0) (cap i j) (non i j) zp))
        (by simpa [pow_two] using (mul_le_mul (cap i 0) (cap 0 j) (non 0 j) zp))
    exact max_le (max_le (each 1 1) (each 1 2)) (max_le (each 2 1) (each 2 2))
  · unfold T
    rw [complement_height u₁]
    apply pow_le_pow_left₀ (Height.mulHeight₁_nonneg _) ?_
    change H ((g 1 0 : ℚ)/(g 0 0 : ℚ)) ≤ Z g
    apply (int_div_height (hg.1.2.1 1 0) (hg.1.2.1 0 0)).trans
    unfold Z
    exact max_le (by exact_mod_cast root_le hg 1 0) (by exact_mod_cast root_le hg 0 0)

#print axioms reduced_height
#print axioms projective_height
#print axioms pivot_lcm
#print axioms complement_height
#print axioms complement_den
#print axioms axial_product
#print axioms height_bridge

end OMA.SemiMagicCubes.WholeSquareFibreHeight
