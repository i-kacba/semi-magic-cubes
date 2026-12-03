import PrimitiveRootGrid
import SixGapProduct

/-! The primitive nonunit patterns at the ramified prime, derived from the signed cube digits. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNonunits

open ResearchClaims

/-- The representative in `{-1,0,1}` of the cube modulo nine. -/
def digit (x : ℤ) : ℤ := if x % 3=0 then 0 else if x % 3=1 then 1 else -1

theorem digit_bound (x : ℤ) : -1 ≤ digit x ∧ digit x ≤ 1 := by
  unfold digit
  split_ifs <;> omega

theorem digit_zero_iff (x : ℤ) : digit x=0 ↔ (3 : ℤ) ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero]
  unfold digit
  split_ifs <;> simp_all

theorem cube_digit (x : ℤ) : (9 : ℤ) ∣ x^3-digit x := by
  let d := digit x
  change (9 : ℤ) ∣ x^3-d
  have hd : (3 : ℤ) ∣ x-d := by
    dsimp [d,digit]
    split_ifs <;> omega
  have same : d^3=d := by
    dsimp [d,digit]
    split_ifs <;> norm_num
  obtain ⟨t,ht⟩ := hd
  refine ⟨d^2*t+3*d*t^2+3*t^3,?_⟩
  have h : x=d+3*t := by omega
  rw [h]
  linear_combination same

/-- Since a rectangle difference of the four signed digits is at most four
in absolute value, congruence modulo nine is equality. -/
theorem additive_digits {g : Grid ℤ} (h : SixGaps.AdditiveCubes g) :
    ∀ i j, digit (g i j)+digit (g 0 0)=digit (g i 0)+digit (g 0 j) := by
  intro i j
  have a := cube_digit (g i j)
  have b := cube_digit (g 0 0)
  have c := cube_digit (g i 0)
  have d := cube_digit (g 0 j)
  have ea := digit_bound (g i j)
  have eb := digit_bound (g 0 0)
  have ec := digit_bound (g i 0)
  have ed := digit_bound (g 0 j)
  have e := h i j
  omega

/-- One complete row, or its two-row complement, is the nonunit support. -/
def RowLines (g : Grid ℤ) : Prop :=
  ∃ r : Fin 3, (∀ i j, (3 : ℤ) ∣ g i j ↔ i=r) ∨
    (∀ i j, (3 : ℤ) ∣ g i j ↔ i≠r)

/-- The four nonunits form the off-diagonal blocks of a one-plus-two cut. -/
def FourSupport (g : Grid ℤ) : Prop :=
  ∃ r c : Fin 3, ∀ i j, (3 : ℤ) ∣ g i j ↔ (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)

/-- The five nonunits form the singleton and the two-by-two block of such a cut. -/
def FiveSupport (g : Grid ℤ) : Prop :=
  ∃ r c : Fin 3, ∀ i j, (3 : ℤ) ∣ g i j ↔ (i=r ∧ j=c) ∨ (i≠r ∧ j≠c)

private theorem one_or_two {P : Fin 3 → Prop} (some : ∃ i, P i) (other : ∃ i, ¬ P i) :
    ∃ r : Fin 3, (∀ i, P i ↔ i=r) ∨ (∀ i, P i ↔ i≠r) := by
  classical
  obtain ⟨i,hi⟩ := some
  by_cases pair : ∃ j, P j ∧ j≠i
  · obtain ⟨j,hj,ji⟩ := pair
    obtain ⟨k,hk⟩ := other
    have ik : i≠k := fun e => hk (e ▸ hi)
    have jk : j≠k := fun e => hk (e ▸ hj)
    refine ⟨k,Or.inr (fun l => ⟨fun hl e => hk (e ▸ hl),fun ne => ?_⟩)⟩
    obtain rfl | rfl : l=i ∨ l=j := by omega
    · exact hi
    · exact hj
  · refine ⟨i,Or.inl (fun l => ⟨fun hl => ?_,fun e => e.symm ▸ hi⟩)⟩
    by_contra ne
    exact pair ⟨l,hl,ne⟩

private theorem increasing_pair {f : Fin 3 → ℤ} (vary : ¬ ∀ i, f i=f 0) :
    ∃ i k, f i<f k := by
  push Not at vary
  obtain ⟨i,hi⟩ := vary
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨i,0,h⟩
  · exact ⟨0,i,h⟩

/-- When both axes vary, each has width one in the signed cube digits. -/
theorem two_axes {g : Grid ℤ} (h : SixGaps.AdditiveCubes g)
    (rv : ¬ ∀ i, digit (g i 0)=digit (g 0 0))
    (cv : ¬ ∀ j, digit (g 0 j)=digit (g 0 0)) :
    ∃ a b : Fin 3 → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧
      (∃ i, a i=0) ∧ (∃ i, a i=1) ∧ (∃ j, b j=0) ∧ (∃ j, b j=1) ∧
      ∀ i j, digit (g i j)=a i+b j-1 := by
  let R (i j : Fin 3) := digit (g i j)
  have rect (i k j l : Fin 3) : R i j+R k l=R i l+R k j := by
    dsimp [R]
    linarith only [additive_digits h i j,additive_digits h k l,
      additive_digits h i l,additive_digits h k j]
  have bd (i j : Fin 3) : -1 ≤ R i j ∧ R i j ≤ 1 := digit_bound _
  obtain ⟨i,k,hr⟩ := increasing_pair rv
  obtain ⟨j,l,hc⟩ := increasing_pair cv
  change R i 0 < R k 0 at hr
  change R 0 j < R 0 l at hc
  have hv : R i j=-1 ∧ R k j=0 ∧ R i l=0 ∧ R k l=1 := by
    have u := rect i k j 0
    have v := rect 0 i j l
    have w := rect i k j l
    have bj := bd i j
    have bl := bd k l
    omega
  obtain ⟨ij,kj,il,kl⟩ := hv
  let a (s : Fin 3) := R s j+1
  let b (t : Fin 3) := R i t+1
  refine ⟨a,b,?_ ,?_ ,⟨i,by simp [a,ij]⟩,⟨k,by simp [a,kj]⟩,
    ⟨j,by simp [b,ij]⟩,⟨l,by simp [b,il]⟩,?_⟩
  · intro s
    have eq := rect i s j l
    have bl := bd s l
    have bj := bd s j
    dsimp [a]
    omega
  · intro t
    have eq := rect i k j t
    have bt := bd k t
    have bi := bd i t
    dsimp [b]
    omega
  · intro s t
    change R s t=R s j+1+(R i t+1)-1
    have eq := rect i s j t
    omega

/-- The nonunit support of a primitive additive cube grid with a nonunit
is a line pattern on one of the axes, the four-cell cut, or the five-cell cut. -/
theorem support_classification {g : Grid ℤ} (h : SixGaps.AdditiveCubes g)
    (primitive : PrimitiveRoots.Primitive g) (nonunit : ∃ i j, (3 : ℤ) ∣ g i j) :
    RowLines g ∨ RowLines (SixGaps.transpose g) ∨ FourSupport g ∨ FiveSupport g := by
  classical
  have unit : ∃ i j, ¬ (3 : ℤ) ∣ g i j := by
    by_contra! none
    exact primitive 3 (by decide) none
  obtain ⟨i₀,j₀,h₀⟩ := nonunit
  obtain ⟨i₁,j₁,h₁⟩ := unit
  by_cases rv : ∀ i, digit (g i 0)=digit (g 0 0)
  · have eq (i j : Fin 3) : digit (g i j)=digit (g 0 j) := by
      linarith only [additive_digits h i j,rv i]
    have same (i j : Fin 3) : (3 : ℤ) ∣ g i j ↔ (3 : ℤ) ∣ g 0 j := by
      rw [← digit_zero_iff, ← digit_zero_iff, eq]
    obtain ⟨c, hc | hc⟩ := one_or_two (P := fun j => (3 : ℤ) ∣ g 0 j)
      ⟨j₀,(same i₀ j₀).1 h₀⟩ ⟨j₁,fun h => h₁ ((same i₁ j₁).2 h)⟩
    · exact Or.inr (Or.inl ⟨c,Or.inl (fun j i => (same i j).trans (hc j))⟩)
    · exact Or.inr (Or.inl ⟨c,Or.inr (fun j i => (same i j).trans (hc j))⟩)
  by_cases cv : ∀ j, digit (g 0 j)=digit (g 0 0)
  · have eq (i j : Fin 3) : digit (g i j)=digit (g i 0) := by
      linarith only [additive_digits h i j,cv j]
    have same (i j : Fin 3) : (3 : ℤ) ∣ g i j ↔ (3 : ℤ) ∣ g i 0 := by
      rw [← digit_zero_iff, ← digit_zero_iff, eq]
    obtain ⟨r, hr | hr⟩ := one_or_two (P := fun i => (3 : ℤ) ∣ g i 0)
      ⟨i₀,(same i₀ j₀).1 h₀⟩ ⟨i₁,fun h => h₁ ((same i₁ j₁).2 h)⟩
    · exact Or.inl ⟨r,Or.inl (fun i j => (same i j).trans (hr i))⟩
    · exact Or.inl ⟨r,Or.inr (fun i j => (same i j).trans (hr i))⟩
  obtain ⟨a,b,ba,bb,az,⟨i,hi⟩,bz,⟨j,hj⟩,digits⟩ := two_axes h rv cv
  obtain ⟨r, ar | ar⟩ := one_or_two az ⟨i,by omega⟩ <;>
    obtain ⟨c, bc | bc⟩ := one_or_two bz ⟨j,by omega⟩
  · refine Or.inr (Or.inr (Or.inl ⟨r,c,fun k l => ?_⟩))
    rw [← digit_zero_iff,digits]
    have x := ar k
    have y := bc l
    have ha := ba k
    have hb := bb l
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨r,c,fun k l => ?_⟩))
    rw [← digit_zero_iff,digits]
    have x := ar k
    have y := bc l
    have ha := ba k
    have hb := bb l
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨r,c,fun k l => ?_⟩))
    rw [← digit_zero_iff,digits]
    have x := ar k
    have y := bc l
    have ha := ba k
    have hb := bb l
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨r,c,fun k l => ?_⟩))
    rw [← digit_zero_iff,digits]
    have x := ar k
    have y := bc l
    have ha := ba k
    have hb := bb l
    omega

#print axioms additive_digits
#print axioms two_axes
#print axioms support_classification

end OMA.SemiMagicCubes.WholeSquareRamifiedNonunits
