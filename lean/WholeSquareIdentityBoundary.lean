import WholeSquareCanonicalFibres
import WholeSquareIdentityPowers

/-! Boundary orders of the six transversals, the four-point multiplicity
calculation on the cubed base, and the common denominator for primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareIdentityBoundary

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalFibres (content computed_budget)

abbrev I := Fin 3

/-- At a row centre the six off-row roots vanish to order one.
At a column centre use the inverse image of the distinguished column. -/
theorem exceptional_orders (σ : Equiv.Perm I) (j : I) :
    (Finset.univ.filter (fun i : I => i≠j)).card=2 ∧
    (Finset.univ.filter (fun i : I => σ i≠j)).card=2 := by
  have two (k : I) : (Finset.univ.filter (fun i : I => i≠k)).card=2 := by
    fin_cases k <;> decide
  have eq (i : I) : (σ i≠j) ↔ i≠σ.symm j := by
    apply not_congr
    constructor
    · rintro rfl
      exact (σ.symm_apply_apply i).symm
    · rintro rfl
      exact σ.apply_symm_apply j
  simpa only [eq] using And.intro (two j) (two (σ.symm j))

/-- The order on the strict transform of a cell hyperplane. -/
def cellOrder (σ : Equiv.Perm I) (i j : I) : ℤ :=
  (if σ i=j then 1 else 0) - (if i=j then 1 else 0)

theorem pole_iff (σ : Equiv.Perm I) (i j : I) :
    cellOrder σ i j<0 ↔ i=j ∧ σ i≠j := by
  by_cases h : i=j
  · subst j
    by_cases k : σ i=i <;> simp [k,cellOrder]
  · by_cases k : σ i=j <;> simp [h,k,cellOrder]

theorem common_poles (i j : I) : (∃ σ : Equiv.Perm I, cellOrder σ i j<0) ↔ i=j := by
  constructor
  · rintro ⟨σ,h⟩
    exact ((pole_iff _ _ _).mp h).1
  · rintro rfl
    obtain ⟨k,hk⟩ := exists_ne i
    exact ⟨Equiv.swap i k,(pole_iff _ _ _).mpr ⟨rfl,by simpa using hk⟩⟩

/-- For a homogeneous monomial, vanishing to full degree at a coordinate
point rules out its coordinate variable. Four independent points leave one variable. -/
theorem four_centres {a b c d e m : ℕ} (deg : a+b+c+d+e=m)
    (pa : m≤b+c+d+e) (pb : m≤a+c+d+e) (pc : m≤a+b+d+e) (pd : m≤a+b+c+e) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=m := by omega

theorem common_denominator {g : Grid ℤ} (hg : g ∈ candidates) :
    ∃ k : ℤ, 0<k ∧ transProd g 1=(content g:ℤ)^2*k ∧
      ∀ σ : Equiv.Perm I, (((transProd g σ:ℚ)/(transProd g 1:ℚ)).den:ℤ) ∣ k := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  obtain ⟨k,kp,eq,_⟩ := transversal_coordinates hg.1 hg.2 gp bd 1
  refine ⟨k,kp,eq,?_⟩
  intro σ
  obtain ⟨a,_,e,_⟩ := transversal_coordinates hg.1 hg.2 gp bd σ
  have gn : (content g:ℚ)≠0 := by exact_mod_cast gp.ne'
  have kn : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  have r : (transProd g σ:ℚ)/(transProd g 1:ℚ)=(a:ℚ)/k := by
    rw [e,eq]
    push_cast
    field_simp [gn,kn]
  rw [r,←Rat.divInt_eq_div]
  exact Rat.den_dvd _ _

open WholeSquareIdentityHesse (evenKey integralAt)
open WholeSquareTwistMenuDescent (evenP)
open WholeSquareProjectiveUniform (normalize)

/-- Both cyclic ratios have the identity score as a common denominator. -/
theorem bounded_identity_den {g : Grid ℤ} (hg : g ∈ candidates)
    {B : ℕ} (bound : transProd g 1 ≤ (content g:ℤ)^2*(B:ℤ)) :
    ((evenKey g).1+(evenKey g).2).den ≤ B := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  obtain ⟨k,kp,eq,_⟩ := transversal_coordinates hg.1 hg.2 gp bd 1
  have cap : k≤(B:ℤ) := (mul_le_mul_iff_right₀ (sq_pos_of_pos (computed_budget hg).1)).mp
    (eq ▸ bound)
  have nz (i j : I) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have gn : (content g:ℚ)≠0 := by exact_mod_cast gp.ne'
  have kn : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  have asRatio (j : I) : ∃ a : ℤ,
      evenP (normalize g) j/evenP (normalize g) 0=(a:ℚ)/k := by
    let σ : Equiv.Perm I := Equiv.addRight j
    obtain ⟨a,_,ea,_⟩ := transversal_coordinates hg.1 hg.2 gp bd σ
    refine ⟨a,?_⟩
    have scale (l : I) : evenP (normalize g) l =
        (transProd g (Equiv.addRight l):ℚ)/(g 0 0:ℚ)^3 := by
      dsimp only [WholeSquareProjectiveUniform.normalize,evenP,transProd]
      simp only [Equiv.coe_addRight,zero_add,Int.cast_mul]
      rw [add_comm l 1,add_comm l 2]
      field_simp [nz]
    rw [scale j,scale 0]
    change ((transProd g σ:ℚ)/(g 0 0:ℚ)^3)/
      ((transProd g (Equiv.addRight (0:I)):ℚ)/(g 0 0:ℚ)^3)=(a:ℚ)/k
    have id0 : Equiv.addRight (0:I)=(1:Equiv.Perm I) := by ext i; simp
    rw [id0,ea,eq]
    push_cast
    field_simp [gn,kn,nz]
  obtain ⟨a,ea⟩ := asRatio 1
  obtain ⟨b,eb⟩ := asRatio 2
  have cr : (evenKey g).1+(evenKey g).2=((a+b:ℤ):ℚ)/k := by
    change evenP (normalize g) 1/evenP (normalize g) 0+
      evenP (normalize g) 2/evenP (normalize g) 0=_
    rw [ea,eb,Int.cast_add,add_div]
  rw [cr]
  have den : ((((a+b:ℤ):ℚ)/k).den:ℤ) ∣ k := by
    rw [←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  exact_mod_cast (Int.le_of_dvd kp den).trans cap

theorem bounded_identity_integrality {g : Grid ℤ} (hg : g ∈ candidates)
    {B : ℕ} (bound : transProd g 1 ≤ (content g:ℤ)^2*(B:ℤ)) :
    integralAt (Finset.range (B+1)) ((evenKey g).1+(evenKey g).2) := by
  intro p _ hp
  have dn := bounded_identity_den hg bound
  have dp := ((evenKey g).1+(evenKey g).2).den_pos
  have le := Nat.le_of_dvd dp (show p ∣ ((evenKey g).1+(evenKey g).2).den by exact_mod_cast hp)
  exact Finset.mem_range.mpr (by omega)

open WholeSquareIdentityPowers WholeSquareIdentityHesse in
/-- Only the fourth-power cofactor is additional on the bounded identity slice. -/
theorem bounded_identity_fourth (DG : DarmonGranville) (F : SexticFinite)
    (g10 : CompanionFinite) (g82 : TransversalFinite) (B C : ℕ) :
    {g ∈ candidates | transProd g 1 ≤ (content g:ℤ)^2*(B:ℤ) ∧
      ∃ c : ℕ, 0<c ∧ c≤C ∧ parameter (evenKey g) ∈ quarticParameter c}.Finite := by
  apply (power_finiteness DG F g10 g82 (max B C)).subset
  rintro g ⟨hg,cap,⟨c,cp,cb,par⟩⟩
  let w := (evenKey g).1+(evenKey g).2
  exact ⟨hg,⟨c,cp,cb.trans (le_max_right _ _),par⟩,
    w.den,1,w.den_pos,(bounded_identity_den hg cap).trans (le_max_left _ _),by simp [w]⟩

#print axioms exceptional_orders
#print axioms pole_iff
#print axioms common_poles
#print axioms four_centres
#print axioms common_denominator
#print axioms bounded_identity_den
#print axioms bounded_identity_integrality
#print axioms bounded_identity_fourth
end OMA.SemiMagicCubes.WholeSquareIdentityBoundary
