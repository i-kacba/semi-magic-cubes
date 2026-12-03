import WholeSquareMomentRank
import RationalGapDenominator
import AxialGapSearch

/-! Common contents of the translation subresultants and their prime support. -/
namespace OMA.SemiMagicCubes.WholeSquareMomentResultant

open ResearchClaims WholeSquareMixedMinor WholeSquareMomentRank

abbrev Slot := Fin 2 × Fin 2

def wedge {F : Type} [CommRing F] (g : Grid F) (e f : ℕ) (u v : Slot) : F :=
  moment g e u.1 u.2 * moment g f v.1 v.2 - moment g e v.1 v.2 * moment g f u.1 u.2

def content (g : Grid ℤ) (e f : ℕ) : ℕ :=
  Finset.univ.gcd fun p : Slot × Slot => (wedge g e f p.1 p.2).natAbs

def shift (g : Grid ℤ) (a : ℤ) : Grid ℤ := fun i j => g i j-a

private theorem shifted_moments (g : Grid ℤ) (a : ℤ) (i j : Fin 2) :
    moment (shift g a) 1 i j=moment g 1 i j ∧
    moment (shift g a) 2 i j=moment g 2 i j-2*a*moment g 1 i j ∧
    moment (shift g a) 3 i j=moment g 3 i j-3*a*moment g 2 i j+3*a^2*moment g 1 i j := by
  unfold moment m shift
  exact ⟨by ring,by ring,by ring⟩

private theorem cube_moment_zero {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    moment g 3 i j=0 := by
  unfold moment m
  linear_combination -(AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ)

theorem wedge_shift (g : Grid ℤ) (a : ℤ) (u v : Slot) :
    wedge (shift g a) 1 2 u v=wedge g 1 2 u v := by
  unfold wedge
  rw [(shifted_moments g a u.1 u.2).1,(shifted_moments g a v.1 v.2).1,
    (shifted_moments g a u.1 u.2).2.1,(shifted_moments g a v.1 v.2).2.1]
  ring

/-- In a table with one missing cube, the spurious third moment in the
rectangle containing the chosen placeholder contributes linearly to both minors. -/
theorem defect_transfer (g : Grid ℤ) (a : ℤ) (u v : Slot) :
    wedge (shift g a) 1 3 u v = wedge g 1 3 u v - 3*a*wedge g 1 2 u v ∧
    wedge (shift g a) 2 3 u v =
      wedge g 2 3 u v - 2*a*wedge g 1 3 u v + 3*a^2*wedge g 1 2 u v := by
  have su := shifted_moments g a u.1 u.2
  have sv := shifted_moments g a v.1 v.2
  constructor <;> unfold wedge
  · rw [su.1, sv.1, su.2.2, sv.2.2]
    ring
  · rw [su.2.1, sv.2.1, su.2.2, sv.2.2]
    ring

theorem single_defect (g : Grid ℤ) (a : ℤ) (u v : Slot) (zero : moment g 3 u.1 u.2 = 0) :
    wedge (shift g a) 1 3 u v =
      -3*a*wedge g 1 2 u v + moment g 1 u.1 u.2*moment g 3 v.1 v.2 ∧
    wedge (shift g a) 2 3 u v =
      3*a^2*wedge g 1 2 u v + moment (shift g a) 2 u.1 u.2*moment g 3 v.1 v.2 := by
  have e := defect_transfer g a u v
  have h := (shifted_moments g a u.1 u.2).2.1
  unfold wedge at e
  simp only [zero, mul_zero, sub_zero] at e
  constructor
  · unfold wedge
    linear_combination e.1
  · unfold wedge
    have e₂ := e.2
    rw [h] at e₂ ⊢
    linear_combination e₂

/-- The quadratic resultant, after removing the universal factor nine. -/
def pairResultant (g : Grid ℤ) (u v : Slot) : ℤ :=
  (wedge g 1 3 u v)^2 - 3*wedge g 1 2 u v*wedge g 2 3 u v

theorem pair_resultant_shift (g : Grid ℤ) (a : ℤ) (u v : Slot) :
    pairResultant (shift g a) u v = pairResultant g u v := by
  have e := defect_transfer g a u v
  unfold pairResultant
  rw [wedge_shift, e.1, e.2]
  ring

/-- A resultant involving the missing rectangle has the cube defect as
an explicit factor, with a second factor determined by the retained row. -/
theorem pair_resultant_defect (g : Grid ℤ) (a : ℤ) (u v : Slot)
    (zero : moment g 3 u.1 u.2 = 0) :
    let E := moment g 3 v.1 v.2
    pairResultant (shift g a) u v =
      E*((moment g 1 u.1 u.2)^2*E - 3*wedge g 1 2 u v*moment g 2 u.1 u.2) := by
  have w (e : ℕ) : wedge g e 3 u v = moment g e u.1 u.2*moment g 3 v.1 v.2 := by
    unfold wedge
    simp only [zero, mul_zero, sub_zero]
  rw [pair_resultant_shift]
  unfold pairResultant
  rw [w 1, w 2]
  ring

def eightControl : Grid (ZMod 11) := ![![2,9,10], ![7,2,5], ![5,10,5]]

/-- The fourth equation is needed by the field rank obstruction.
Here three exact cube rectangles coexist with noncolliding axes and rank one. -/
theorem one_missing_rank_one :
    Function.Injective (fun i => (eightControl i 0)^3) ∧
      Function.Injective (fun j => (eightControl 0 j)^3) ∧
      (∀ i j : Fin 2, (i,j) ≠ (1,1) → moment eightControl 3 i j = 0) ∧
      moment eightControl 3 1 1 = 2 ∧ moment eightControl 1 0 0 ≠ 0 ∧
      (∀ u v : Slot, wedge eightControl 1 2 u v = 0) := by
  unfold Function.Injective
  decide +kernel

/-- Both degrees of subresultants share the same content after the exact
linear and quadratic factors of the common translation are removed. -/
theorem content_ladder {g : Grid ℤ} (hg : SortedRootGrid g) :
    let a := g 0 0
    let h := shift g a
    content h 1 2=content g 1 2 ∧
      content h 1 3=(3*a).natAbs*content g 1 2 ∧
      content h 2 3=(3*a^2).natAbs*content g 1 2 := by
  let a := g 0 0
  let h := shift g a
  have e₁ (u v : Slot) : wedge h 1 3 u v=-(3*a)*wedge g 1 2 u v := by
    simpa [h, cube_moment_zero hg v.1 v.2] using
      (single_defect g a u v (cube_moment_zero hg u.1 u.2)).1
  have e₂ (u v : Slot) : wedge h 2 3 u v=3*a^2*wedge g 1 2 u v := by
    simpa [h, cube_moment_zero hg v.1 v.2] using
      (single_defect g a u v (cube_moment_zero hg u.1 u.2)).2
  change content h 1 2=content g 1 2 ∧
    content h 1 3=(3*a).natAbs*content g 1 2 ∧ content h 2 3=(3*a^2).natAbs*content g 1 2
  unfold content
  refine ⟨?_,?_,?_⟩
  · simp_rw [h,wedge_shift]
  · simp_rw [e₁,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_mul,Finset.gcd_mul_left,normalize_eq]
  · simp_rw [e₂,Int.natAbs_mul,Finset.gcd_mul_left,normalize_eq]

private theorem cast_wedge {F : Type} [CommRing F] (g : Grid ℤ) (e f : ℕ) (u v : Slot) :
    (↑(wedge g e f u v):F)=wedge (fun i j => (g i j:F)) e f u v := by
  simp only [wedge,moment,m,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow]

private theorem cube_cast {F : Type} [CommRing F] {g : Grid ℤ} (hg : SortedRootGrid g) :
    Additive (fun i j => (g i j:F)^3) := by
  intro i j
  simpa only [Int.cast_add,Int.cast_pow] using
    congrArg (fun z : ℤ => (z:F)) (hg.2.2.2.2 i j)

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < content g 1 2 := by
  have cm := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have r : Function.Injective (fun i => (g i 0:ℚ)^3) := by
    intro i j e
    change (g i 0:ℚ)^3=(g j 0:ℚ)^3 at e
    have t : g i 0^3=g j 0^3 := by exact_mod_cast e
    exact (hg.2.2.2.1 0).injective (cm.injective t)
  have c : Function.Injective (fun j => (g 0 j:ℚ)^3) := by
    intro i j e
    change (g 0 i:ℚ)^3=(g 0 j:ℚ)^3 at e
    have t : g 0 i^3=g 0 j^3 := by exact_mod_cast e
    exact (hg.2.2.1 0).injective (cm.injective t)
  obtain ⟨i,j,k,l,e⟩ := rank_two (by norm_num : (2:ℚ)≠0) (by norm_num : (3:ℚ)≠0) r c (cube_cast hg)
  have nz : wedge g 1 2 (i,j) (k,l)≠0 := by
    intro h
    apply e
    change wedge (fun r s => (g r s:ℚ)) 1 2 (i,j) (k,l)=0
    rw [←cast_wedge,h,Int.cast_zero]
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (b := ((i,j),(k,l))) (Finset.mem_univ _))
    (Int.natAbs_pos.mpr nz)

/-- A prime outside two and three in the common translation content forces
a cubed-axis collision. No positivity is needed by the field obstruction. -/
theorem prime_collision {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [hp : Fact p.Prime]
    (large : 3 < p) (dv : p∣content g 1 2) :
    ¬ (Function.Injective (fun i => (g i 0:ZMod p)^3) ∧
       Function.Injective (fun j => (g 0 j:ZMod p)^3)) := by
  rintro ⟨r,c⟩
  have two : (2:ZMod p)≠0 := by
    intro e
    exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide)
      (ZMod.natCast_eq_zero_iff 2 p |>.mp (by simpa using e)))
  have three : (3:ZMod p)≠0 := by
    intro e
    exact (not_le_of_gt large) (Nat.le_of_dvd (by decide)
      (ZMod.natCast_eq_zero_iff 3 p |>.mp (by simpa using e)))
  obtain ⟨i,j,k,l,e⟩ := rank_two two three r c (cube_cast hg)
  have d : p∣(wedge g 1 2 (i,j) (k,l)).natAbs :=
    dv.trans (Finset.gcd_dvd (b := ((i,j),(k,l))) (Finset.mem_univ _))
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (wedge g 1 2 (i,j) (k,l)) p).mpr
    (Int.ofNat_dvd_left.mpr d)
  rw [cast_wedge] at z
  exact e z

private theorem inj_from_pairs {p : ℕ} {u : Fin 3 → ℤ}
    (d : ∀ s, ¬ (p:ℤ)∣u (indexPair s).2^3-u (indexPair s).1^3) :
    Function.Injective (fun i => (u i:ZMod p)^3) := by
  have lookup : ∀ i j : Fin 3, i < j → ∃ s, indexPair s=(i,j) := by decide
  have bad {i j : Fin 3} (ij : i < j) (h : (u i:ZMod p)^3=(u j:ZMod p)^3) : False := by
    obtain ⟨s,e⟩ := lookup i j ij
    apply d s
    rw [e]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr h.symm
  intro i j h
  rcases lt_trichotomy i j with ij | ij | ji
  · exact (bad ij h).elim
  · exact ij
  · exact (bad ji h.symm).elim

theorem prime_support {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (large : 3 < p) (dv : p∣content g 1 2) : (p:ℤ)∣SixGaps.gapProduct g := by
  by_contra h
  apply prime_collision hg large dv
  have side (f : Grid ℤ) (s : Fin 3) : SixGaps.gap f s∣∏ k, SixGaps.gap f k :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have r (s : Fin 3) : ¬ (p:ℤ)∣SixGaps.gap g s := by
    intro e
    exact h (e.trans ((side g s).trans (dvd_mul_right _ _)))
  have c (s : Fin 3) : ¬ (p:ℤ)∣SixGaps.gap (SixGaps.transpose g) s := by
    intro e
    exact h (e.trans ((side (SixGaps.transpose g) s).trans (dvd_mul_left _ _)))
  exact ⟨inj_from_pairs r,inj_from_pairs c⟩

private theorem inert_cancel {p : ℕ} (hp : p.Prime) (inert : p%3=2) {u v : ℤ}
    (e : (p:ℤ)∣u^3-v^3) : (p:ℤ)∣u-v := by
  by_cases hv : (p:ℤ)∣v
  · have u₃ := dvd_add e (dvd_pow hv (by decide : 3≠0))
    rw [sub_add_cancel] at u₃
    exact dvd_sub (RationalGapDenominator.prime_dvd_of_dvd_cube hp u₃) hv
  · exact RationalGapDenominator.root_congr hp inert hv e

/-- An inert prime in the common content divides all three root differences
of a parallel pair, rather than only the cube gap at one marked line. -/
theorem inert_parallel {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [hp : Fact p.Prime]
    (large : 3 < p) (inert : p%3=2) (dv : p∣content g 1 2) :
    (∃ i k : Fin 3, i < k ∧ ∀ j, (p:ℤ)∣g k j-g i j) ∨
      (∃ j l : Fin 3, j < l ∧ ∀ i, (p:ℤ)∣g i l-g i j) := by
  have bad := prime_collision hg large dv
  have pair {f : Fin 3 → ZMod p} (h : ¬Function.Injective f) :
      ∃ i j : Fin 3, i < j ∧ f i=f j := by
    by_contra! h'
    apply h
    intro i j e
    rcases lt_trichotomy i j with ij | ij | ji
    · exact (h' i j ij e).elim
    · exact ij
    · exact (h' j i ji e.symm).elim
  have cube {u v : ℤ} (e : (u:ZMod p)^3=(v:ZMod p)^3) : (p:ℤ)∣u^3-v^3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact sub_eq_zero.mpr e
  by_cases r : Function.Injective (fun i => (g i 0:ZMod p)^3)
  · right
    obtain ⟨j,l,jl,e⟩ := pair (fun c => bad ⟨r,c⟩)
    refine ⟨j,l,jl,fun i => inert_cancel hp.out inert ?_⟩
    have eq : g i l^3-g i j^3=g 0 l^3-g 0 j^3 := by
      linear_combination hg.2.2.2.2 i l-hg.2.2.2.2 i j
    exact eq.symm ▸ cube e.symm
  · left
    obtain ⟨i,k,ik,e⟩ := pair r
    refine ⟨i,k,ik,fun j => inert_cancel hp.out inert ?_⟩
    have eq : g k j^3-g i j^3=g k 0^3-g i 0^3 := by
      linear_combination hg.2.2.2.2 k j-hg.2.2.2.2 i j
    exact eq.symm ▸ cube e.symm

/-- Effective exclusion of the width below an inert common-content prime. -/
theorem inert_width {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime]
    (large : 3 < p) (inert : p%3=2) (dv : p∣content g 1 2) :
    (p:ℤ)≤g 2 2-g 0 0 := by
  rcases inert_parallel hg large inert dv with ⟨i,k,ik,d⟩ | ⟨j,l,jl,d⟩
  · have lo : g 0 0≤g i 0 := (hg.2.2.2.1 0).monotone (Fin.zero_le _)
    have hi : g k 0≤g 2 2 := ((hg.2.2.2.1 0).monotone (Fin.le_last k)).trans
      ((hg.2.2.1 2).monotone (Fin.zero_le _))
    have p0 := Int.le_of_dvd (sub_pos.mpr (hg.2.2.2.1 0 ik)) (d 0)
    linarith only [lo,hi,p0]
  · have lo : g 0 0≤g 0 j := (hg.2.2.1 0).monotone (Fin.zero_le _)
    have hi : g 0 l≤g 2 2 := ((hg.2.2.1 0).monotone (Fin.le_last l)).trans
      ((hg.2.2.2.1 2).monotone (Fin.zero_le _))
    have p0 := Int.le_of_dvd (sub_pos.mpr (hg.2.2.1 0 jl)) (d 0)
    linarith only [lo,hi,p0]

#print axioms wedge_shift
#print axioms defect_transfer
#print axioms single_defect
#print axioms pair_resultant_shift
#print axioms pair_resultant_defect
#print axioms one_missing_rank_one
#print axioms content_ladder
#print axioms content_pos
#print axioms prime_collision
#print axioms prime_support
#print axioms inert_parallel
#print axioms inert_width

end OMA.SemiMagicCubes.WholeSquareMomentResultant
