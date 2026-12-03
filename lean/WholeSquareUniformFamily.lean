import WholeSquareMixedCubicBand
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Arithmetic interfaces for ramified covers and mixed labels on every band. -/
namespace OMA.SemiMagicCubes.WholeSquareUniformFamily

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareMixedCubicBand
open WholeSquareTwistCouplingBounds (raw)

/-- In the ninth-cell chart, simultaneous critical points on the two
elliptic factors have exactly these possible sums of affine cubes. -/
theorem critical_sum {K : Type*} [Field K] {h v x y u w : K}
    (eh : y^3-x^3=h) (ev : w^3-u^3=v)
    (hx : x=0 ∨ y=0) (hu : u=0 ∨ w=0) :
    x^3+u^3=0 ∨ x^3+u^3= -h ∨ x^3+u^3= -v ∨ x^3+u^3= -h-v := by
  rcases hx with rfl|rfl <;> rcases hu with rfl|rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (Or.inl (by linear_combination -ev)))
  · exact Or.inr (Or.inl (by linear_combination -eh))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination -eh-ev)))

/-- Dividing a nonzero rational coordinate by a radical retains exactly
the field of that radical. -/
theorem normalized_field {K : Type*} [Field K] [Algebra ℚ K] {a : ℚ} {t : K}
    (ha : a≠0) (ht : t≠0) :
    IntermediateField.adjoin ℚ ({algebraMap ℚ K a/t} : Set K) =
      IntermediateField.adjoin ℚ ({t} : Set K) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact div_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have a0 : algebraMap ℚ K a≠0 := (map_ne_zero (algebraMap ℚ K)).mpr ha
    have eq : algebraMap ℚ K a/(algebraMap ℚ K a/t)=t := by field_simp [a0,ht]
    have mem : algebraMap ℚ K a/(algebraMap ℚ K a/t) ∈
        IntermediateField.adjoin ℚ ({algebraMap ℚ K a/t} : Set K) :=
      div_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    rwa [eq] at mem

/-- A fixed Fermat model sees precisely the cubic field condition of
the actual mixed rectangle label, without choosing a representative. -/
theorem ordinate_iff {K : Type*} [Field K] [Algebra ℚ K]
    {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) :
    (∃ z : K, (algebraMap ℚ K (ratio g i j))^3+z^3=1) ↔
      ∃ t : K, t^3=algebraMap ℚ K (mixed g i j) := by
  have h : raw (mixed g i j) (mixed g i j) := ⟨1,one_ne_zero,by ring⟩
  obtain ⟨y,e⟩ := ratio_cubic hg h
  have y0 : y≠0 := by
    intro zero
    have eq : (ratio g i j)^3=(1:ℚ)^3 := by
      rw [zero,zero_pow (by decide : 3≠0),mul_zero] at e
      linear_combination -e
    have r := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eq
    exact (ratio_range hg i j).2.ne r
  have yK : algebraMap ℚ K y≠0 := (map_ne_zero (algebraMap ℚ K)).mpr y0
  have eq := congrArg (algebraMap ℚ K) e
  simp only [map_sub,map_one,map_mul,map_pow] at eq
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z/algebraMap ℚ K y,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ yK)]
    linear_combination eq+hz
  · rintro ⟨t,ht⟩
    refine ⟨t*algebraMap ℚ K y,?_⟩
    rw [mul_pow,ht]
    linear_combination -eq

def MarkIn (K : Type*) [Field K] [Algebra ℚ K] (g : Grid ℤ) (i j : I) : Prop :=
  ∃ z : K, (algebraMap ℚ K (ratio g i j))^3+z^3=1

/-- A fixed field whose positive rational cubes admit a finite class menu
gives finiteness if it contains all three marks on some band of every grid.
The branch permits any of the three row bands or three column bands. -/
theorem finite_marked_bands {K : Type*} [Field K] [Algebra ℚ K]
    (C : SplitCover) (F : SexticFiniteness)
    (RF : WholeSquareCanonicalFibres.FibreFinite)
    (SF : WholeSquareProjectiveUniform.ShiftFiniteness)
    {T : Set ℚ} (finite : T.Finite) (positive : ∀ d ∈ T, 0<d)
    (classes : ∀ d : ℚ, 0<d → (∃ t : K, t^3=algebraMap ℚ K d) → InMenu T d) :
    {g ∈ candidates | (∃ i : I, ∀ j : I, MarkIn K g i j) ∨
      (∃ j : I, ∀ i : I, MarkIn K g i j)}.Finite := by
  apply (finite_bands C F RF SF finite positive).subset
  rintro g ⟨hg,⟨i,hi⟩|⟨j,hj⟩⟩
  · exact ⟨hg,Or.inl ⟨i,fun j => classes _ (mixed_pos hg i j) ((ordinate_iff hg i j).mp (hi j))⟩⟩
  · exact ⟨hg,Or.inr ⟨j,fun i => classes _ (mixed_pos hg i j) ((ordinate_iff hg i j).mp (hj i))⟩⟩

/-- In the linear-form model the third factor of two adjacent cubes
can introduce a fresh prime with valuation one. -/
theorem fresh_sum {p : ℤ} (hp : 3<p) :
    p ∣ (p-1)^3+1 ∧ ¬ p^2 ∣ (p-1)^3+1 := by
  let f := p^2-3*p+3
  have q : (p-1)^3+1=p*f := by dsimp [f]; ring
  rw [q]
  refine ⟨⟨f,rfl⟩,?_⟩
  rintro ⟨k,hk⟩
  have eq : p*f=p*(p*k) := by linear_combination hk
  have e := mul_left_cancel₀ (by omega : p ≠ 0) eq
  have h3 : 3=p*(k-(p-3)) := by dsimp [f] at e; linear_combination e
  have hp3 : p≤3 := Int.le_of_dvd (by decide) ⟨_,h3⟩
  omega

/-- A fixed multiple under a nontrivial cubic CM action is torsion.
This tests the division-group hypothesis after a Galois twist. -/
theorem cm_fixed_multiple {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (cm : ∀ a : A, σ (σ a)+σ a+a=0) {P : A} {n : ℕ}
    (h : σ (n • P)=n • P) : (3*n) • P=0 := by
  rw [Nat.mul_comm 3 n,mul_nsmul]
  calc
    3 • (n • P) = σ (σ (n • P))+σ (n • P)+n • P := by
      simp only [h]
      abel
    _ = 0 := cm _

/-- Every reduced rectangle ratio gives integral coordinates on its
own integral Mordell model, with the mixed cube class as the twist. -/
theorem integral_ratio_mark {R : Type*} [CommRing R] (a b : R) :
    let D := b^3-a^3
    let L := b^2+a*b+a^2
    (36*(a+b)*L)^2=(12*L)^3-432*D^2 := by
  dsimp only
  ring

/-- For a normalized adjacent-gap triple, at most one valuation can be
nonzero at a given prime. Its product digit and one marked digit then
control the other two labels, even with arbitrary common content. -/
theorem band_product_and_mark {A : Type*} [AddCommGroup A] {a b d c : A}
    (ab : a=0 ∨ b=0) (ad : a=0 ∨ d=0) (bd : b=0 ∨ d=0)
    (whole : a+b+d=0) (mark : c+a=0 ∨ c+b=0 ∨ c+d=0) :
    c+a=0 ∧ c+b=0 ∧ c+d=0 := by
  have za : a=0 := by
    by_contra h
    exact h (by simpa [ab.resolve_left h,ad.resolve_left h] using whole)
  have zb : b=0 := by
    by_contra h
    exact h (by simpa [za,bd.resolve_left h] using whole)
  have zd : d=0 := by simpa [za,zb] using whole
  simpa [za,zb,zd] using mark

/-- A truncated-count lower estimate of the geometric ABC strength
would bound heights on the cubic lifts, with the displayed threshold. -/
theorem cubic_count_cutoff {h n t ε C B : ℝ} (small : ε<2/3)
    (cube : 3*t≤n) (firstMain : n≤h+B)
    (secondMain : (1-ε)*h-C≤t) :
    h≤(3*C+B)/(2-3*ε) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [cube,firstMain,secondMain]

#print axioms critical_sum
#print axioms normalized_field
#print axioms ordinate_iff
#print axioms finite_marked_bands
#print axioms fresh_sum
#print axioms cm_fixed_multiple
#print axioms integral_ratio_mark
#print axioms band_product_and_mark
#print axioms cubic_count_cutoff

end OMA.SemiMagicCubes.WholeSquareUniformFamily
