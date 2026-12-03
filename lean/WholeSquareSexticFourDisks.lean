import Mathlib

/-! Residue data for the eight-cube perimeter with both axial pairs in
branch disks. The local Coleman theorem is an explicit input. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticFourDisks

def values {R : Type*} [CommRing R] (h k l m : R) : Fin 3 → Fin 3 → R :=
  ![![1,l^3,10^3],![h^3,h^3+l^3-1,k^3],![9^3,m^3,12^3]]

theorem additive {R : Type*} [CommRing R] {h k l m : R}
    (hk : k^3-h^3=999) (lm : m^3-l^3=728) (i j : Fin 3) :
    values h k l m i j + values h k l m 0 0 =
      values h k l m i 0 + values h k l m 0 j := by
  fin_cases i <;> fin_cases j <;> norm_num [values]
  all_goals try ring1
  · linear_combination hk
  · linear_combination lm

theorem residue_table :
    values (-10 : ZMod 5) (-1) (-12) (-10) =
      ![![1,2,0],![0,1,4],![4,0,3]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- All gap residues on both axes are distinct, and each complete
line has a zero cube residue. The target at the centre is a local unit. -/
theorem residue_profile :
    let a := values (-10 : ZMod 5) (-1) (-12) (-10)
    (∀ i, Function.Injective (a i)) ∧
    (∀ j, Function.Injective (fun i => a i j)) ∧
    (∃ j, a 0 j=0) ∧ (∃ j, a 2 j=0) ∧
    (∃ i, a i 0=0) ∧ (∃ i, a i 2=0) ∧ a 1 1=1 := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [residue_table]
  exact ⟨by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel,
    by intro j i k; fin_cases j <;> fin_cases i <;> fin_cases k <;> decide +kernel,
    ⟨2,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,by decide⟩

def branch {R : Type*} [CommRing R] (h k : R) : Fin 4 → R×R :=
  ![(0,1),(-h,1),(-k,1),(1,0)]

def flip {R : Type*} [CommRing R] (h k : R) (t : R×R) : R×R :=
  (-k*(t.1+h*t.2),t.1+k*t.2)

/-- The hyperelliptic conjugation on the t-coordinate preserves the
four branch reductions, also when the denominator vanishes. -/
theorem flip_preserves_branch {F : Type*} [Field F] {h k : F}
    (kn : k≠0) (dn : k-h≠0) (i : Fin 4) :
    ∃ (j : Fin 4) (v : F), v≠0 ∧ flip h k (branch h k i)=v • branch h k j := by
  fin_cases i
  · refine ⟨1,k,kn,?_⟩
    ext <;> simp [flip,branch]
  · refine ⟨0,k-h,dn,?_⟩
    ext <;> simp [flip,branch]
    ring
  · refine ⟨3,k*(k-h),mul_ne_zero kn dn,?_⟩
    ext <;> simp [flip,branch]
    ring
  · refine ⟨2,1,one_ne_zero,?_⟩
    ext <;> simp [flip,branch]

/-- There is a branch reduction whenever one of the three shifted start
values vanishes. The order of the signed gaps and root labels is free. -/
theorem zero_value_branch {R : Type*} [CommRing R] {x y z : R}
    (zero : x=0 ∨ y=0 ∨ z=0) :
    ∃ i : Fin 4, (x,1)=branch (y-x) (z-x) i := by
  rcases zero with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,by simp [branch]⟩
  · exact ⟨2,by simp [branch]⟩

/-- Reordering a complete line preserves the three unit-gap conditions
and the branch hit. This applies to every denominator choice. -/
theorem permuted_line {F : Type*} [Field F] {v : Fin 3 → F}
    (inj : Function.Injective v) (zero : ∃ j, v j=0) (e : Equiv.Perm (Fin 3)) :
    let x := v (e 0)
    let h := v (e 1)-x
    let k := v (e 2)-x
    h≠0 ∧ k≠0 ∧ k-h≠0 ∧ ∃ i, (x,1)=branch h k i := by
  have different {i j : Fin 3} (ne : i≠j) : v (e i)≠v (e j) :=
    fun same => ne (e.injective (inj same))
  dsimp only
  refine ⟨sub_ne_zero.mpr (different (by decide)),sub_ne_zero.mpr (different (by decide)),?_ ,?_⟩
  · rw [show (v (e 2)-v (e 0))-(v (e 1)-v (e 0))=v (e 2)-v (e 1) by ring]
    exact sub_ne_zero.mpr (different (by decide))
  · apply zero_value_branch
    obtain ⟨j,hj⟩ := zero
    obtain ⟨i,rfl⟩ := e.surjective j
    fin_cases i
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)

/-- A rank-at-most-one Coleman estimate on each occupied disk is
incompatible with eight distinct rational points in four disks. -/
theorem rank_two_of_four_disks (r : ℕ) (n : Fin 4 → ℕ) (eight : 8≤∑ i, n i)
    (coleman : r≤1 → ∃ m : Fin 4 → ℕ, (∑ i, m i)≤2 ∧ ∀ i, n i ≤ m i+1) :
    2≤ r := by
  by_contra! h
  obtain ⟨m,hm,hn⟩ := coleman (by omega)
  have bound : (∑ i, n i) ≤ ∑ i, (m i+1) := Finset.sum_le_sum fun i _ => hn i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at bound
  omega

/-- For every model in a menu of two axes and three denominator choices,
a sound two-isogeny rank budget has sum at least four on this control. -/
theorem budget_floor (r left right : Fin 2 → Fin 3 → ℕ)
    (n : Fin 2 → Fin 3 → Fin 4 → ℕ)
    (eight : ∀ a d, 8≤∑ i, n a d i)
    (coleman : ∀ a d, r a d≤1 → ∃ m : Fin 4 → ℕ,
      (∑ i, m i)≤2 ∧ ∀ i, n a d i ≤ m i+1)
    (cap : ∀ a d, r a d+2≤left a d+right a d) (a : Fin 2) (d : Fin 3) :
    4≤left a d+right a d := by
  have two := rank_two_of_four_disks (r a d) (n a d) (eight a d) (coleman a d)
  have budget := cap a d
  omega

#print axioms additive
#print axioms residue_table
#print axioms residue_profile
#print axioms flip_preserves_branch
#print axioms zero_value_branch
#print axioms permuted_line
#print axioms rank_two_of_four_disks
#print axioms budget_floor

end OMA.SemiMagicCubes.WholeSquareSexticFourDisks
