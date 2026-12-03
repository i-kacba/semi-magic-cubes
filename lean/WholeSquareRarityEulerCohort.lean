import WholeSquareRarityEulerDensity
import WholeSquareRarityMovingEuler

/-! Common labels and quantitative scaling for the Euler cohort. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityEulerCohort

open scoped BigOperators
open OMA.WitnessTripleContact
open WholeSquareRarityEulerDensity (root)
open WholeSquareRarityMovingEuler (affine_secants)

def eulerVector (p q : ℚ) : Fin 8 → ℚ :=
  ![aE p q,bE p q,cE p q,dE p q,uE p q,u2E p q,sE p q,s2E p q]

private def scale (n m : ℚ) : ℚ :=
  (root n m 0-root n m 1+(3/4)*(root n m 2-root n m 3))/(2*(1-(3/4:ℚ)^3))

/-- The homogeneous density branch is in the actual moving secant
coordinates, with the same signed projective scale for all eight roots. -/
theorem density_branch_in_moving {n m : ℚ} (hn : 0 < n) (hm : 0 ≤ m) :
    ∃ p q c : ℚ, mE p q = 3/4 ∧ q ≠ 0 ∧ c ≠ 0 ∧
      ∀ i, root n m i = c*eulerVector p q i := by
  let c := scale n m
  have hc : c ≠ 0 := by
    have ce : c = -(32/37:ℚ)*(103082*n^2+68450*n*m+(50653/2:ℚ)*m^2) := by
      change scale n m = _
      simp [scale,root]
      ring
    have neg : c < 0 := by
      rw [ce]
      apply mul_neg_of_neg_of_pos (by norm_num)
      nlinarith only [sq_pos_of_pos hn,mul_nonneg hn.le hm,sq_nonneg m]
    exact neg.ne
  let p := (3/4:ℚ)^2+(root n m 2-root n m 3)/(2*c)
  let q := (root n m 2+root n m 3)/(6*c)
  have hq : q ≠ 0 := by
    have plus : 0 < root n m 2+root n m 3 := by
      simp [root]
      nlinarith only [sq_pos_of_pos hn,mul_nonneg hn.le hm,sq_nonneg m]
    exact div_ne_zero plus.ne' (mul_ne_zero (by norm_num) hc)
  have em : mE p q = 3/4 := by
    dsimp only [mE,p,q]
    field_simp [hc]
    dsimp only [c,scale,root]
    simp
    ring
  have A : root n m 0 = c*aE p q := by
    rw [aE,em]
    dsimp only [p,q]
    field_simp [hc]
    dsimp only [c,scale,root]
    simp
    ring
  have B : root n m 1 = c*bE p q := by
    rw [bE,em]
    dsimp only [p,q]
    field_simp [hc]
    dsimp only [c,scale,root]
    simp
    ring
  have C : root n m 2 = c*cE p q := by
    rw [cE,em]
    dsimp only [p,q]
    field_simp [hc]
    ring
  have D : root n m 3 = c*dE p q := by
    rw [dE,em]
    dsimp only [p,q]
    field_simp [hc]
    ring
  have ad : root n m 0-root n m 1 = 2*c*(1-p*(3/4)) := by
    rw [A,B,aE,bE,em]
    ring
  have cd : root n m 2-root n m 3 = 2*c*(p-(3/4)^2) := by
    rw [C,D,cE,dE,em]
    ring
  obtain ⟨U,Um,S,Sm⟩ := affine_secants hq (by rw [em]; norm_num)
  rw [em] at U Um S Sm
  have hp : ((3/4:ℚ)^3-1)*(root n m 4+root n m 6) = 3*(3/4)^2*(root n m 0-root n m 1) := by
    simp [root]
    ring
  have hm₀ : ((3/4:ℚ)^3-1)*(root n m 4-root n m 6) = -((3/4)^3+2)*(root n m 2-root n m 3) := by
    simp [root]
    ring
  have hs : ((3/4:ℚ)^3-1)*(root n m 5+root n m 7) = (2*(3/4)^3+1)*(root n m 0-root n m 1) := by
    simp [root]
    ring
  have hsm : ((3/4:ℚ)^3-1)*(root n m 5-root n m 7) = -3*(3/4)*(root n m 2-root n m 3) := by
    simp [root]
    ring
  have up : root n m 4+root n m 6 = c*(uE p q+sE p q) := by
    linear_combination (-64/37:ℚ)*(hp-c*U+3*(3/4)^2*ad)
  have um : root n m 4-root n m 6 = c*(uE p q-sE p q) := by
    linear_combination (-64/37:ℚ)*(hm₀-c*Um-((3/4)^3+2)*cd)
  have sp : root n m 5+root n m 7 = c*(u2E p q+s2E p q) := by
    linear_combination (-64/37:ℚ)*(hs-c*S+(2*(3/4)^3+1)*ad)
  have sm : root n m 5-root n m 7 = c*(u2E p q-s2E p q) := by
    linear_combination (-64/37:ℚ)*(hsm-c*Sm-3*(3/4)*cd)
  refine ⟨p,q,c,em,hq,hc,?_⟩
  intro i
  fin_cases i
  · exact A
  · exact B
  · exact C
  · exact D
  · change root n m 4 = c*uE p q
    linarith
  · change root n m 5 = c*u2E p q
    linarith
  · change root n m 6 = c*sE p q
    linarith
  · change root n m 7 = c*s2E p q
    linarith

theorem density_image_in_moving {N : ℕ} (hN : 0 < N) {ij : ℕ × ℕ}
    (hi : ij ∈ WholeSquareRarityEulerDensity.coprimePairs N) :
    ∃ p q c : ℚ, mE p q = 3/4 ∧ q ≠ 0 ∧ c ≠ 0 ∧
      ∀ i, root (WholeSquareRarityEulerDensity.nParam N ij.1 : ℤ)
        (WholeSquareRarityEulerDensity.mParam N ij.2 : ℤ) i = c*eulerVector p q i := by
  have pair := Finset.mem_product.mp (Finset.mem_filter.mp hi).1
  obtain ⟨nb,_,mb,_,_⟩ := WholeSquareRarityEulerDensity.parameter_box hN
    (Finset.mem_range.mp pair.1) (Finset.mem_range.mp pair.2)
  have modPos : 0 < WholeSquareRarityEulerDensity.modulus := by
    norm_num [WholeSquareRarityEulerDensity.modulus,WholeSquareRarityEulerDensity.resultant]
  have N0 : (0:ℤ) < N := by exact_mod_cast hN
  have n0 : 0 < WholeSquareRarityEulerDensity.nParam N ij.1 := by
    exact (by positivity : 0 < 1999*WholeSquareRarityEulerDensity.modulus*(N:ℤ)).trans_le nb
  obtain ⟨p,q,c,em,q0,c0,bridge⟩ := density_branch_in_moving
    (n := (WholeSquareRarityEulerDensity.nParam N ij.1 : ℚ))
    (m := (WholeSquareRarityEulerDensity.mParam N ij.2 : ℚ))
    (by exact_mod_cast n0) (by exact_mod_cast mb.le)
  refine ⟨p,q,c,em,q0,c0,?_⟩
  intro i
  rw [← bridge i]
  fin_cases i <;> simp [root]

/-- In the fixed southeast labelling, forgetting the successful last test
cannot identify two different completions. -/
theorem fixed_hole_injective {g g' : Fin 3 → Fin 3 → ℤ}
    (off : ∀ i j, (i ≠ 2 ∨ j ≠ 2) → g i j = g' i j)
    (hg : (g 2 2)^3+(g 0 0)^3 = (g 2 0)^3+(g 0 2)^3)
    (hg' : (g' 2 2)^3+(g' 0 0)^3 = (g' 2 0)^3+(g' 0 2)^3) :
    g = g' := by
  have zero : (0 : Fin 3) ≠ 2 := by decide
  rw [off 0 0 (Or.inl zero),off 2 0 (Or.inr zero),off 0 2 (Or.inl zero)] at hg
  have cube : (g 2 2)^3 = (g' 2 2)^3 := by linarith only [hg,hg']
  have last := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).injective cube
  funext i j
  by_cases hi : i = 2
  · by_cases hj : j = 2
    · simpa only [hi,hj] using last
    · exact off i j (Or.inr hj)
  · exact off i j (Or.inl hi)

theorem matched_ratio {B f num den C c : ℝ} (B0 : 0 < B) (c0 : 0 < c)
    (lo : c*B ≤ den) (up : num ≤ C*B*f) (cf : 0 ≤ C*f) :
    num/den ≤ (C/c)*f := by
  have den0 : 0 < den := (mul_pos c0 B0).trans_le lo
  apply (div_le_iff₀ den0).mpr
  have coef : 0 ≤ (C/c)*f := by rw [div_mul_eq_mul_div]; positivity
  calc
    _ ≤ C*B*f := up
    _ = (C/c)*f*(c*B) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left lo coef

theorem euler_shell_power {B num den C c : ℝ} (B0 : 0 < B) (c0 : 0 < c)
    (C0 : 0 ≤ C) (lo : c*B ≤ den)
    (up : num ≤ C*B^(7/12:ℝ)*(Real.log (2*B))^12) :
    num/den ≤ (C/c)*(B^(-(5/12):ℝ)*(Real.log (2*B))^12) := by
  have ep : B^(7/12:ℝ) = B*B^(-(5/12):ℝ) := by
    have h := Real.rpow_add B0 (1:ℝ) (-(5/12):ℝ)
    norm_num at h
    convert h using 2
  apply matched_ratio B0 c0 lo
  · simpa only [ep,mul_assoc] using up
  · positivity

/-- Each disjoint shell contributes at most its count divided by its lower height. -/
theorem shell_reciprocal {σ : Type*} (S : Finset σ) (h : σ → ℝ) {B M : ℝ}
    (B0 : 0 < B) (height : ∀ s ∈ S, B ≤ h s) (cap : (S.card : ℝ) ≤ B*M) :
    ∑ s ∈ S, 1/h s ≤ M := by
  calc
    _ ≤ ∑ _ ∈ S, 1/B := Finset.sum_le_sum fun s hs =>
      one_div_le_one_div_of_le B0 (height s hs)
    _ = (S.card : ℝ)/B := by simp [div_eq_mul_inv]
    _ ≤ M := (div_le_iff₀ B0).mpr (by simpa [mul_comm] using cap)

theorem one_floor_deficit (B h : ℕ) (h0 : 0 < h) :
    (B:ℝ)/h - ((B/h:ℕ):ℝ) = (B%h:ℕ)/(h:ℝ) := by
  have hpos : (0:ℝ) < h := by exact_mod_cast h0
  have e := Nat.mod_add_div B h
  have E : ((B%h:ℕ):ℝ)+(h:ℝ)*((B/h:ℕ):ℝ)=B := by exact_mod_cast e
  field_simp
  linarith

theorem floor_deficit_budget {σ : Type*} (S : Finset σ) (h : σ → ℕ)
    (pos : ∀ s ∈ S, 0 < h s) (B : ℕ) :
    let head := S.filter (fun s => h s ≤ B)
    let tail := S.filter (fun s => B < h s)
    0 ≤ (B:ℝ)*(∑ s ∈ S, 1/(h s:ℝ)) - ∑ s ∈ S, ((B/h s:ℕ):ℝ) ∧
    (B:ℝ)*(∑ s ∈ S, 1/(h s:ℝ)) - ∑ s ∈ S, ((B/h s:ℕ):ℝ) ≤
      (head.card:ℝ)+(B:ℝ)*(∑ s ∈ tail, 1/(h s:ℝ)) := by
  classical
  have E : (B:ℝ)*(∑ s ∈ S, 1/(h s:ℝ)) - ∑ s ∈ S, ((B/h s:ℕ):ℝ) =
      ∑ s ∈ S, ((B%h s:ℕ):ℝ)/(h s:ℝ) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    simpa [div_eq_mul_inv] using one_floor_deficit B (h s) (pos s hs)
  dsimp only
  rw [E]
  constructor
  · exact Finset.sum_nonneg fun s _ => by positivity
  · calc
      _ ≤ ∑ s ∈ S, ((if h s≤B then 1 else 0:ℝ) +
                       (if B<h s then (B:ℝ)/(h s:ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro s hs
        by_cases hb : h s≤B
        · rw [if_pos hb,if_neg (not_lt_of_ge hb),add_zero]
          have hp : (0:ℝ)<h s := by exact_mod_cast pos s hs
          apply (div_le_iff₀ hp).mpr
          rw [one_mul]
          exact_mod_cast (Nat.mod_lt B (pos s hs)).le
        · have hb' : B < h s := lt_of_not_ge hb
          rw [if_neg hb,if_pos hb',zero_add,Nat.mod_eq_of_lt hb']
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.mul_sum]
        simp [div_eq_mul_inv]

theorem summable_transfer {x b : ℕ → ℝ} (x0 : ∀ j, 0 ≤ x j)
    (dom : ∀ j, x j ≤ b j) (bsum : Summable b) : Summable x :=
  Summable.of_nonneg_of_le x0 dom bsum

theorem normalized_shell_budget {n : ℕ → ℕ} {a : ℕ → ℝ} (aSum : Summable a)
    (cap : ∀ j, (n j : ℝ) ≤ (2:ℝ)^j*a j) :
    Summable (fun j => (n j : ℝ)/(2:ℝ)^j) := by
  apply summable_transfer (x0 := fun j => by positivity) _ aSum
  intro j
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
  simpa only [mul_comm] using cap j

theorem subunit_primitive_count {n : ℕ} {bound : ℝ} (cap : (n:ℝ) ≤ bound)
    (small : bound < 1) : n = 0 := by
  have hn : n < 1 := by exact_mod_cast cap.trans_lt small
  omega

theorem summable_need_not_be_subunit :
    Summable (fun j : ℕ => (1/2:ℝ)^j) ∧
      ∀ j : ℕ, (2:ℝ)^j*(1/2:ℝ)^j = 1 := by
  constructor
  · exact summable_geometric_of_norm_lt_one (by norm_num)
  · intro j
    rw [←mul_pow]
    norm_num

#print axioms density_branch_in_moving
#print axioms density_image_in_moving
#print axioms fixed_hole_injective
#print axioms matched_ratio
#print axioms euler_shell_power
#print axioms shell_reciprocal
#print axioms one_floor_deficit
#print axioms floor_deficit_budget
#print axioms summable_transfer
#print axioms normalized_shell_budget
#print axioms subunit_primitive_count
#print axioms summable_need_not_be_subunit

end OMA.SemiMagicCubes.WholeSquareRarityEulerCohort
