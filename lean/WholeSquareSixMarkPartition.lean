import ResearchClaims
import WholeSquareTranslationModuli

/-! Recovering the two triples of a rational six-point configuration from its cubical cross ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareSixMarkPartition

open ResearchClaims

abbrev Mark := Fin 3 ⊕ Fin 3

def first : Finset Mark := Finset.univ.image Sum.inl

def CubePair (a b c d : ℚ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ (a-c)*(b-d) = q^3*((a-d)*(b-c))

def Compatible (z : Mark → ℚ) (s : Finset Mark) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∉ s, ∀ d ∉ s, a ≠ b → c ≠ d → CubePair (z a) (z b) (z c) (z d)

theorem one_pairing {a b c d : ℚ} (ad : a ≠ d) (bc : b ≠ c) (h : CubePair a b c d) :
    ¬ CubePair a c b d := by
  obtain ⟨r,r0,hr⟩ := h
  rintro ⟨q,q0,hq⟩
  have e : (r^3+q^3-1)*((a-d)*(b-c))=0 := by
    linear_combination -hr + hq
  have eq := (mul_eq_zero.mp e).resolve_right (mul_ne_zero (sub_ne_zero.mpr ad) (sub_ne_zero.mpr bc))
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) r q 1 r0 q0 one_ne_zero
  linarith

private theorem mixed : ∀ s : Finset Mark, s.card = 3 → s ≠ first → s ≠ firstᶜ →
    ∃ i k j l : Fin 3, Sum.inl i ∈ s ∧ Sum.inl k ∉ s ∧ Sum.inr j ∈ s ∧ Sum.inr l ∉ s := by
  intro s size nf nc
  have witness (u v : Finset Mark) (cards : u.card=v.card) (ne : u≠v) : ∃ x∈u, x∉v := by
    by_contra! incl
    exact ne (Finset.eq_of_subset_of_card_le incl cards.ge)
  have fs : first.card=3 := by decide
  have cs : firstᶜ.card=3 := by decide
  have left (x : Mark) (hx : x∈first) : ∃ i, Sum.inl i=x := by simpa [first] using hx
  have right (x : Mark) (hx : x∉first) : ∃ j, Sum.inr j=x := by
    cases x <;> simp_all [first]
  obtain ⟨i,hi,ci⟩ := witness s firstᶜ (size.trans cs.symm) nc
  obtain ⟨k,ck,hk⟩ := witness first s (fs.trans size.symm) nf.symm
  obtain ⟨j,hj,cj⟩ := witness s first (size.trans fs.symm) nf
  obtain ⟨l,cl,hl⟩ := witness firstᶜ s (cs.trans size.symm) nc.symm
  obtain ⟨i,rfl⟩ := left i (by simpa using ci)
  obtain ⟨k,rfl⟩ := left k ck
  obtain ⟨j,rfl⟩ := right j cj
  obtain ⟨l,rfl⟩ := right l (by simpa using cl)
  exact ⟨i,k,j,l,hi,hk,hj,hl⟩

theorem unique_partition {z : Mark → ℚ} (inj : Function.Injective z)
    (base : Compatible z first) {s : Finset Mark} (size : s.card = 3) (alt : Compatible z s) :
    s = first ∨ s = firstᶜ := by
  by_contra! h
  obtain ⟨i,k,j,l,hi,hk,hj,hl⟩ := mixed s size h.1 h.2
  have ik : (Sum.inl i : Mark) ≠ Sum.inl k := fun e => hk (e ▸ hi)
  have jl : (Sum.inr j : Mark) ≠ Sum.inr l := fun e => hl (e ▸ hj)
  have orig := base _ (by simp [first]) _ (by simp [first]) _ (by simp [first]) _ (by simp [first]) ik jl
  have changed := alt _ hi _ hj _ hk _ hl (by simp) (by simp)
  exact one_pairing (fun e => by cases inj e) (fun e => by cases inj e) orig changed

def marks (g : Grid ℤ) : Mark → ℚ :=
  Sum.elim (fun i => (g i 0 : ℚ)^3) (fun j => (g 0 0 : ℚ)^3-(g 0 j : ℚ)^3)

theorem physical_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    marks g (.inl i) - marks g (.inr j) = (g i j : ℚ)^3 := by
  have eq : (g i j : ℚ)^3+(g 0 0 : ℚ)^3=(g i 0 : ℚ)^3+(g 0 j : ℚ)^3 := by
    exact_mod_cast hg.2.2.2.2 i j
  change (g i 0 : ℚ)^3 - ((g 0 0 : ℚ)^3 - (g 0 j : ℚ)^3) = _
  linear_combination -eq

theorem distinct_marks {g : Grid ℤ} (hg : SortedRootGrid g) : Function.Injective (marks g) := by
  have nz (i j : Fin 3) : marks g (.inl i) ≠ marks g (.inr j) := by
    have pos : 0 < (g i j : ℚ)^3 := pow_pos (by exact_mod_cast hg.2.1 i j) 3
    linarith only [physical_gap hg i j,pos]
  have cube := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  intro u v eq
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      have e : g i 0 = g k 0 := by exact_mod_cast cube eq
      exact congrArg Sum.inl (hg.1 e).1
    | inr l => exact (nz i l eq).elim
  | inr j =>
    cases v with
    | inl k => exact (nz k j eq.symm).elim
    | inr l =>
      change _ - _ = _ - _ at eq
      have e : g 0 j = g 0 l := by exact_mod_cast cube (sub_right_inj.mp eq)
      exact congrArg Sum.inr (hg.1 e).2

theorem physical_partition {g : Grid ℤ} (hg : SortedRootGrid g) : Compatible (marks g) first := by
  rintro (i|i) hi (k|k) hk (j|j) hj (l|l) hl _ _ <;> simp [first] at hi hk hj hl
  have pos (i j : Fin 3) : (0:ℚ) < g i j := by exact_mod_cast hg.2.1 i j
  refine ⟨(g i j : ℚ)*g k l/((g i l : ℚ)*g k j), (div_pos (mul_pos (pos _ _) (pos _ _))
    (mul_pos (pos _ _) (pos _ _))).ne', ?_⟩
  rw [physical_gap hg,physical_gap hg,physical_gap hg,physical_gap hg,div_pow,mul_pow,mul_pow]
  field_simp [(pos i l).ne',(pos k j).ne']

theorem physical_unique {g : Grid ℤ} (hg : SortedRootGrid g) {s : Finset Mark}
    (size : s.card=3) (h : Compatible (marks g) s) : s=first ∨ s=firstᶜ :=
  unique_partition (distinct_marks hg) (physical_partition hg) size h

open WholeSquareTranslationModuli (mobius)

theorem mobius_difference (A B C D x y : ℚ) (hx : C*x+D≠0) (hy : C*y+D≠0) :
    mobius A B C D x - mobius A B C D y = (A*D-B*C)*(x-y)/((C*x+D)*(C*y+D)) := by
  unfold mobius
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem compatible_mobius_iff (z : Mark → ℚ) (s : Finset Mark) {A B C D : ℚ}
    (det : A*D-B*C≠0) (finite : ∀ i, C*z i+D≠0) :
    Compatible (fun i => mobius A B C D (z i)) s ↔ Compatible z s := by
  have pair (a b c d : Mark) :
      CubePair (mobius A B C D (z a)) (mobius A B C D (z b)) (mobius A B C D (z c))
        (mobius A B C D (z d)) ↔ CubePair (z a) (z b) (z c) (z d) := by
    unfold CubePair
    apply exists_congr
    intro q
    apply and_congr_right
    intro _
    simp only [mobius_difference A B C D _ _ (finite _) (finite _)]
    field_simp [finite, det]
  constructor <;> intro h a ha b hb c hc d hd ab cd
  · exact (pair a b c d).mp (h a ha b hb c hc d hd ab cd)
  · exact (pair a b c d).mpr (h a ha b hb c hc d hd ab cd)

theorem physical_unique_mobius {g : Grid ℤ} (hg : SortedRootGrid g) {s : Finset Mark}
    {A B C D : ℚ} (det : A*D-B*C≠0) (finite : ∀ i, C*marks g i+D≠0)
    (size : s.card=3) (h : Compatible (fun i => mobius A B C D (marks g i)) s) :
    s=first ∨ s=firstᶜ :=
  physical_unique hg size ((compatible_mobius_iff _ _ det finite).mp h)

#print axioms one_pairing
#print axioms mixed
#print axioms unique_partition
#print axioms physical_gap
#print axioms distinct_marks
#print axioms physical_partition
#print axioms physical_unique
#print axioms mobius_difference
#print axioms compatible_mobius_iff
#print axioms physical_unique_mobius
end OMA.SemiMagicCubes.WholeSquareSixMarkPartition
