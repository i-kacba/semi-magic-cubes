import WholeSquareRamifiedCofactorDoubleLine

/-! Exact extraction of the ramified factor and its joint root-step budget. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareDoubleLineCofactorAspect WholeSquareDoubleLineCofactorBudget
open WholeSquareTwoAgreementResidual WholeSquarePairContentHeight WholeSquareRectangleContent
open WholeSquareRamifiedNonunits (RowLines FourSupport FiveSupport)
open WholeSquareInertDoubleLine (DoubleColumn)

local notation "v" => padicValInt 3

private abbrev BiLayout (z : Fin 3 → Fin 3 → Prop) : Prop :=
  AxisLayout z ∧ AxisLayout (fun i j => z j i)

private theorem labels_except : ∀ c : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ c ∧ k ≠ c := by decide

private theorem contains_pivot : ∀ r s : Fin 3, s ≠ WholeSquareRamifiedNonunits.complementPair r →
    (indexPair s).1=r ∨ (indexPair s).2=r := by decide +kernel

private theorem outside_pivot (r s : Fin 3) : (indexPair s).1 ≠ r ∨ (indexPair s).2 ≠ r := by
  by_cases h : (indexPair s).1=r
  · exact Or.inr (fun hr => (ordered s).ne (h.trans hr.symm))
  · exact Or.inl h

private theorem axis_of_two {z : Fin 3 → Fin 3 → Prop}
    (h : ∀ r, ∃ j k, j ≠ k ∧ OpenEdge z r j ∧ OpenEdge z r k) : AxisLayout z := by
  refine ⟨0,fun r => ?_,fun r _ => h r⟩
  obtain ⟨j,_,_,hj,_⟩ := h r
  exact ⟨j,hj⟩

private theorem single_layout (r : Fin 3) : BiLayout (fun i _ => i=r) := by
  constructor
  · exact axis_of_two (fun s => ⟨0,1,by decide,outside_pivot r s,outside_pivot r s⟩)
  · obtain ⟨j,k,jk,jr,kr⟩ := labels_except r
    exact axis_of_two (fun _ => ⟨j,k,jk,Or.inl jr,Or.inl kr⟩)

private theorem four_axis (r c : Fin 3) : AxisLayout
    (fun i j => (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)) := by
  obtain ⟨j,k,jk,jc,kc⟩ := labels_except c
  have h (s l : Fin 3) (lc : l ≠ c) :
      OpenEdge (fun i j => (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)) s l := by
    rcases outside_pivot r s with hh | hh
    · exact Or.inl (by simp [hh,lc])
    · exact Or.inr (by simp [hh,lc])
  exact axis_of_two (fun s => ⟨j,k,jk,h s j jc,h s k kc⟩)

private theorem four_layout (r c : Fin 3) : BiLayout
    (fun i j => (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)) := by
  refine ⟨four_axis r c,?_⟩
  simpa only [and_comm,or_comm] using four_axis c r

private theorem five_axis (r c : Fin 3) : AxisLayout
    (fun i j => (i=r ∧ j=c) ∨ (i≠r ∧ j≠c)) := by
  let z (i j : Fin 3) := (i=r ∧ j=c) ∨ (i≠r ∧ j≠c)
  have hc (s : Fin 3) : OpenEdge z s c := by
    rcases outside_pivot r s with h | h
    · exact Or.inl (by simp [z,h])
    · exact Or.inr (by simp [z,h])
  refine ⟨WholeSquareRamifiedNonunits.complementPair r,fun s => ⟨c,hc s⟩,?_⟩
  intro s hs
  have all (j : Fin 3) : OpenEdge z s j := by
    by_cases hj : j=c
    · exact hj.symm ▸ hc s
    · rcases contains_pivot r s hs with h | h
      · exact Or.inl (by simp [z,h,hj])
      · exact Or.inr (by simp [z,h,hj])
  exact ⟨0,1,by decide,all 0,all 1⟩

private theorem five_layout (r c : Fin 3) : BiLayout
    (fun i j => (i=r ∧ j=c) ∨ (i≠r ∧ j≠c)) := by
  refine ⟨five_axis r c,?_⟩
  simpa only [and_comm] using five_axis c r

private theorem bi_congr {f z : Fin 3 → Fin 3 → Prop} (e : ∀ i j, f i j ↔ z i j)
    (h : BiLayout z) : BiLayout f := by
  have eq : f=z := funext fun i => funext fun j => propext (e i j)
  exact eq ▸ h

/-- A fixed power of three absorbs every leading-digit correction, on both
axes, for the actual ramified contribution after the inert extraction. -/
theorem ramified_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (S : Finset ℕ) :
    2*v (afterInert g S) ≤ v (rootSteps g)+18 := by
  by_cases hu : ∀ i j, ¬ (3 : ℤ) ∣ g i j
  · have h := WholeSquareThreeMixed.valuation_bound hg hu
    have q := after_inert_val_le hg S
    omega
  push Not at hu
  have add : SixGaps.AdditiveCubes g := fun i j => hg.2.2.2.2 i j
  have cov := WholeSquareRamifiedNonunits.support_classification add prim hu
  have norm (L : BiLayout (fun i j => (3 : ℤ) ∣ g i j)) :=
    normal_grid_budget hg S L.1 L.2
  have q := after_inert_val_le hg S
  rcases cov with ⟨r,h|h⟩ | ⟨c,h|h⟩ | ⟨r,c,h⟩ | ⟨r,c,h⟩
  · exact norm (bi_congr h (single_layout r))
  · have ht := AxialSearch.transpose_grid hg
    have L := double_column_budget (g := SixGaps.transpose g) ht (c := r) (fun i j => h j i)
    rw [show SixGaps.gapProduct (SixGaps.transpose g)=SixGaps.gapProduct g from mul_comm _ _,
      minor_transpose,det_transpose,steps_transpose] at L
    omega
  · exact norm (bi_congr (fun i j => h j i) ⟨(single_layout c).2,(single_layout c).1⟩)
  · have L := double_column_budget hg (c := c) (fun i j => h j i)
    omega
  · exact norm (bi_congr h (four_layout r c))
  · exact norm (bi_congr h (five_layout r c))

noncomputable def ramifiedPart (g : Grid ℤ) (S : Finset ℕ) : ℤ := 3^v (afterInert g S)

noncomputable def splitCofactor (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  afterInert g S / ramifiedPart g S

theorem after_inert_pos {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    0 < afterInert g S := by
  have p := WholeSquareCubicCofactor.pos hg S
  rw [← after_inert_factor g S] at p
  apply pos_of_mul_pos_left p
  change 0 ≤ ∏ q ∈ (cofactor g S).natAbs.primeFactors.filter (fun q => q % 3 = 2),
    (q : ℤ)^padicValInt q (cofactor g S)
  exact Finset.prod_nonneg fun q _ => pow_nonneg (by positivity) _

theorem split_factor (g : Grid ℤ) (S : Finset ℕ) :
    splitCofactor g S * ramifiedPart g S = afterInert g S :=
  Int.ediv_mul_cancel (padicValInt_dvd _)

theorem split_pos {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    0 < splitCofactor g S := by
  have e := after_inert_pos hg S
  rw [← split_factor g S] at e
  exact pos_of_mul_pos_left e (pow_nonneg (by decide : (0 : ℤ) ≤ 3) _)

theorem no_three {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    ¬ (3 : ℤ) ∣ splitCofactor g S := by
  intro d
  have h := mul_dvd_mul d (dvd_refl (ramifiedPart g S))
  rw [split_factor] at h
  change (3 : ℤ)*3^v (afterInert g S) ∣ afterInert g S at h
  rw [← pow_succ'] at h
  have b := depth_le (after_inert_pos hg S).ne' h
  omega

theorem split_support {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {p : ℕ} (hp : p.Prime) (d : (p : ℤ) ∣ splitCofactor g S) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have dq : (p : ℤ) ∣ afterInert g S :=
    d.trans (show splitCofactor g S ∣ afterInert g S from ⟨_,(split_factor g S).symm⟩)
  have ni : p % 3 ≠ 2 := fun h => after_inert_no_inert hg S h dq
  have nz : p % 3 ≠ 0 := by
    intro m
    have e : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero m)
    subst p
    exact no_three hg S d
  omega

private theorem power_no_three {p : ℕ} (hp : p % 3 ≠ 0) (k : ℕ) : ¬ (3 : ℤ) ∣ (p : ℤ)^k := by
  intro bad
  have d : 3 ∣ p := by exact_mod_cast Int.prime_three.dvd_of_dvd_pow bad
  exact hp (Nat.mod_eq_zero_of_dvd d)

/-- These are the factors already allocated to the same step product. -/
noncomputable def previousBudget (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  (DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4) *
    (inertPart g S)^4

private theorem three_coprime_budget {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) : IsCoprime (3 : ℤ) (previousBudget g S) := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : ¬ (3 : ℤ) ∣ ∏ r, pairContent f r := by
    unfold pairContent
    apply Int.prime_three.not_dvd_finsetProd
    intro r _
    apply Int.prime_three.not_dvd_finsetProd
    intro j _
    apply Int.prime_three.not_dvd_finsetProd
    intro p h
    have hp := ((mem_pairPrimes hf r j p).mp h).2.1
    exact power_no_three (by omega) _
  have i : ¬ (3 : ℤ) ∣ incidenceProduct g :=
    Int.prime_three.not_dvd_mul (axis hg) (axis (AxialSearch.transpose_grid hg))
  have b : ¬ (3 : ℤ) ∣ budget g := by
    unfold budget blockProduct
    apply Int.prime_three.not_dvd_finsetProd
    intro r _
    apply Int.prime_three.not_dvd_finsetProd
    intro p h
    have hp := ((mem_blockPrimes hg r p).mp h).2.1
    exact power_no_three (by omega) _
  have p : ¬ (3 : ℤ) ∣ DeterminantCredit.credit S g := by
    unfold DeterminantCredit.credit
    apply Int.prime_three.not_dvd_finsetProd
    intro q h
    have hq := (hs q h).2.1
    exact power_no_three (by omega) _
  have j : ¬ (3 : ℤ) ∣ inertPart g S := by
    change ¬ (3 : ℤ) ∣ ∏ q ∈ (cofactor g S).natAbs.primeFactors.filter (fun q => q % 3=2),
      (q : ℤ)^padicValInt q (cofactor g S)
    apply Int.prime_three.not_dvd_finsetProd
    intro q h
    have hq := (Finset.mem_filter.mp h).2
    exact power_no_three (by omega) _
  have cop {z : ℤ} (h : ¬ (3 : ℤ) ∣ z) : IsCoprime (3 : ℤ) z :=
    Int.prime_three.coprime_iff_not_dvd.mpr h
  exact ((cop p).pow_right.mul_right ((cop i).pow_right.mul_right (cop b).pow_right)).mul_right
    (cop j).pow_right

/-- The extra fourth power fits in the same budget with the absolute factor
from the ramified leading digits. -/
theorem joint_steps_after_three {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    previousBudget g S * (ramifiedPart g S)^4 ∣ ((3:ℤ)^18*rootSteps g)^2 := by
  have old : previousBudget g S ∣ ((3:ℤ)^18*rootSteps g)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (cofactor_joint_steps hg prim hs) _
  have new : (ramifiedPart g S)^2 ∣ (3:ℤ)^18*rootSteps g := by
    unfold ramifiedPart
    rw [← pow_mul,Nat.mul_comm]
    have val := padicValInt.mul (p := 3) (by decide : (3:ℤ)^18 ≠ 0) (steps_pos hg).ne'
    rw [show v ((3 : ℤ)^18) = 18 by decide +kernel] at val
    exact depth_dvd (by have := ramified_budget hg prim S; omega)
  have square := pow_dvd_pow_of_dvd new 2
  rw [← pow_mul] at square
  exact ((three_coprime_budget hg hs).symm.pow_right.pow_right).mul_dvd old square

#print axioms ramified_budget
#print axioms split_factor
#print axioms split_support
#print axioms joint_steps_after_three

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
