import WholeSquareArrangementRationalCurves

/-! Elimination of degree above three for stationary support. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementStationaryDegree

open WholeSquareArrangementLines (Additive)
local notation "Grid" => WholeSquareArrangementLines.Array
open Polynomial

private theorem rectangle {u : Grid ℝ} (h : Additive u) (i k j l : Fin 3) :
    u i j + u k l = u i l + u k j := by
  linarith only [h i j,h k l,h i l,h k j]

private theorem positiveRowOrColumn {u : Grid ℝ} (h : Additive u)
    (nn : ∀ i j, 0 ≤ u i j) {i j : Fin 3} (pos : 0 < u i j) :
    (∀ l, 0 < u i l) ∨ ∀ k, 0 < u k j := by
  classical
  by_contra! h'
  obtain ⟨l,hl⟩ := h'.1
  obtain ⟨k,hk⟩ := h'.2
  linarith only [pos, nn k l, rectangle h i k j l, hl, hk]

/-- Two disjoint nonempty positive supports in nonnegative additive
arrays contain full rows or full columns in a common orientation. -/
theorem disjointEndpointSupports {u v : Grid ℝ} (hu : Additive u) (hv : Additive v)
    (un : ∀ i j, 0 ≤ u i j) (vn : ∀ i j, 0 ≤ v i j)
    (up : ∃ i j, 0 < u i j) (vp : ∃ i j, 0 < v i j)
    (disj : ∀ i j, u i j = 0 ∨ v i j = 0) :
    (∃ i k, (∀ j, 0 < u i j) ∧ (∀ j, 0 < v k j)) ∨
      ∃ j l, (∀ i, 0 < u i j) ∧ (∀ i, 0 < v i l) := by
  obtain ⟨i,j,hij⟩ := up
  obtain ⟨k,l,hkl⟩ := vp
  rcases positiveRowOrColumn hu un hij with ur|uc <;>
    rcases positiveRowOrColumn hv vn hkl with vr|vc
  · exact Or.inl ⟨i,k,ur,vr⟩
  · exact ((disj i l).elim (ne_of_gt (ur l)) (ne_of_gt (vc i))).elim
  · exact ((disj k j).elim (ne_of_gt (uc k)) (ne_of_gt (vr j))).elim
  · exact Or.inr ⟨j,l,uc,vc⟩

def value (amp : Grid ℝ) (a b c : Grid ℕ) (s t : ℝ) : Grid ℝ :=
  fun i j => amp i j * s ^ a i j * t ^ b i j * (s+t) ^ c i j

private theorem twoUnused : ∀ u : Fin 3 → Bool,
    (∀ j l, u j = true → u l = true → j=l) →
    ∃ j l, j≠l ∧ u j = false ∧ u l = false := by
  decide +kernel

private theorem orientedRows {D : ℕ} (big : 3 < D)
    {amp : Grid ℝ} {a b c : Grid ℕ} (positive : ∀ i j, 0 < amp i j)
    (cap : ∀ i j, c i j ≤ 3) (total : ∀ i j, a i j + b i j + c i j = D)
    (add : ∀ s t : ℝ, Additive (value amp a b c s t))
    {s t : ℝ} (distinct : Function.Injective (fun e : Fin 3 × Fin 3 =>
      value amp a b c s t e.1 e.2))
    {i k : Fin 3} (left : ∀ j, a i j = 0) (right : ∀ j, b k j = 0) : False := by
  have ap (j) : 0 < a k j := by
    have h := total k j
    have hc := cap k j
    have hb := right j
    omega
  have bp (j) : 0 < b i j := by
    have h := total i j
    have hc := cap i j
    have ha := left j
    omega
  have vi₀ (j) : value amp a b c 0 1 i j = amp i j := by
    simp [value,left j]
  have vk₀ (j) : value amp a b c 0 1 k j = 0 := by
    simp [value,zero_pow (ap j).ne']
  have vi₁ (j) : value amp a b c 1 0 i j = 0 := by
    simp [value,zero_pow (bp j).ne']
  have vk₁ (j) : value amp a b c 1 0 k j = amp k j := by
    simp [value,right j]
  have ai (j) : amp i j = amp i 0 := by
    simpa only [vi₀,vk₀,add_zero] using rectangle (add 0 1) i k j 0
  have ak (j) : amp k j = amp k 0 := by
    simpa only [vi₁,vk₁,add_zero] using rectangle (add 1 0) k i j 0
  have ci : Function.Injective (c i) := by
    intro j l e
    have bj : b i j = b i l := by
      have h := total i j
      have h' := total i l
      have ha := left j
      have ha' := left l
      omega
    exact congrArg Prod.snd (distinct (a₁:=(i,j)) (a₂:=(i,l))
      (by simp [value, ai j, ai l, left j, left l, bj, e]))
  have ck : Function.Injective (c k) := by
    intro j l e
    have aj : a k j = a k l := by
      have h := total k j
      have h' := total k l
      have hb := right j
      have hb' := right l
      omega
    exact congrArg Prod.snd (distinct (a₁:=(k,j)) (a₂:=(k,l))
      (by simp [value, ak j, ak l, right j, right l, aj, e]))
  obtain ⟨j,l,jl,hj,hl⟩ := twoUnused (fun z => decide (a k z = 1)) (by
    intro j l hj hl
    apply ck
    have h := total k j
    have h' := total k l
    have hb := right j
    have hb' := right l
    have hj' : a k j = 1 := of_decide_eq_true hj
    have hl' : a k l = 1 := of_decide_eq_true hl
    omega)
  let g (r z : Fin 3) : ℝ[X] := C (amp r z) * (X ^ a r z * (X+1)^c r z)
  have e : g i j + g k l = g i l + g k j := by
    apply Polynomial.funext
    intro z
    simpa [g,value,mul_assoc] using rectangle (add z 1) i k j l
  have gi (z) : (g i z).coeff 1 = amp i z * (c i z : ℝ) := by
    simp [g,left z,coeff_X_add_one_pow]
  have gk (z) (hz : decide (a k z = 1) = false) : (g k z).coeff 1 = 0 := by
    have hne : a k z ≠ 1 := of_decide_eq_false hz
    have hn : ¬ a k z ≤ 1 := by have := ap z; omega
    simp [g,coeff_X_pow_mul',hn]
  have E := congrArg (fun p : ℝ[X] => p.coeff 1) e
  simp only [coeff_add,gi,gk j hj,gk l hl,add_zero,ai j,ai l] at E
  have ec : (c i j:ℝ) = (c i l:ℝ) := mul_left_cancel₀ (positive i 0).ne' E
  exact jl (ci (by exact_mod_cast ec))

/-- The stationary monomial chart through a positive distinct point
cannot have degree greater than three once each contact is at most three. -/
theorem noStationaryAboveThree {D : ℕ} (big : 3 < D)
    (amp : Grid ℝ) (a b c : Grid ℕ) (positive : ∀ i j, 0 < amp i j)
    (cap : ∀ i j, c i j ≤ 3) (total : ∀ i j, a i j + b i j + c i j = D)
    (add : ∀ s t : ℝ, Additive (value amp a b c s t))
    (endsS : ∃ i j, a i j = 0) (endsT : ∃ i j, b i j = 0)
    {s t : ℝ} (distinct : Function.Injective (fun e : Fin 3 × Fin 3 =>
      value amp a b c s t e.1 e.2)) : False := by
  have u (i j) : value amp a b c 0 1 i j = if a i j = 0 then amp i j else 0 := by
    by_cases h : a i j = 0 <;> simp [value,h,zero_pow]
  have v (i j) : value amp a b c 1 0 i j = if b i j = 0 then amp i j else 0 := by
    by_cases h : b i j = 0 <;> simp [value,h,zero_pow]
  have une (i j) : 0 ≤ value amp a b c 0 1 i j := by
    rw [u]
    split_ifs
    · exact (positive i j).le
    · exact le_rfl
  have vne (i j) : 0 ≤ value amp a b c 1 0 i j := by
    rw [v]
    split_ifs
    · exact (positive i j).le
    · exact le_rfl
  have up : ∃ i j, 0 < value amp a b c 0 1 i j := by
    obtain ⟨i,j,h⟩ := endsS
    exact ⟨i,j,by simpa [u,h] using positive i j⟩
  have vp : ∃ i j, 0 < value amp a b c 1 0 i j := by
    obtain ⟨i,j,h⟩ := endsT
    exact ⟨i,j,by simpa [v,h] using positive i j⟩
  have disj (i j) : value amp a b c 0 1 i j = 0 ∨ value amp a b c 1 0 i j = 0 := by
    by_cases h : a i j = 0
    · have h' : b i j ≠ 0 := by
        have he := total i j
        have hc := cap i j
        omega
      exact Or.inr (by simp [v,h'])
    · exact Or.inl (by simp [u,h])
  have s_exponent (i j) (h : 0 < value amp a b c 0 1 i j) : a i j = 0 := by
    by_contra! hn
    simp [u,hn] at h
  have t_exponent (i j) (h : 0 < value amp a b c 1 0 i j) : b i j = 0 := by
    by_contra! hn
    simp [v,hn] at h
  rcases disjointEndpointSupports (add 0 1) (add 1 0) une vne up vp disj with hh|hv
  · obtain ⟨i,k,hi,hk⟩ := hh
    exact orientedRows big positive cap total add distinct
      (fun j => s_exponent i j (hi j)) (fun j => t_exponent k j (hk j))
  · obtain ⟨i,k,hi,hk⟩ := hv
    let tr {R : Type} (w : Grid R) : Grid R := fun i j => w j i
    have add' (S T : ℝ) : Additive (value (tr amp) (tr a) (tr b) (tr c) S T) := by
      intro i j
      simpa only [value,tr] using (add S T j i).trans (add_comm _ _)
    have dist' : Function.Injective (fun e : Fin 3 × Fin 3 =>
        value (tr amp) (tr a) (tr b) (tr c) s t e.1 e.2) :=
      fun x y h => congrArg Prod.swap (distinct (a₁:=x.swap) (a₂:=y.swap) h)
    exact orientedRows big (fun i j => positive j i) (fun i j => cap j i)
      (fun i j => total j i) add' dist'
      (fun j => s_exponent j i (hi j)) (fun j => t_exponent j k (hk j))

end OMA.SemiMagicCubes.WholeSquareArrangementStationaryDegree

open OMA.SemiMagicCubes.WholeSquareArrangementStationaryDegree
#print axioms disjointEndpointSupports
#print axioms noStationaryAboveThree
