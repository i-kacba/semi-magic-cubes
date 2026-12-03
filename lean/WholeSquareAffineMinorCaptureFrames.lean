import WholeSquareAffineMinorMissed
import WholeSquarePredictionFrames
import WholeSquareMomentResultant

/-! Compatible-pair credit is invariant under physical row and column frames. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorCaptureFrames

open ResearchClaims CompatibleGap WholeSquareAffineMinorFactors WholeSquareAffineMinorBlocks
open WholeSquareAffineMinorExact (rootSpacings cube_spacings)
open WholeSquareMomentRank WholeSquareMomentResultant WholeSquareMixedMinor

def reindex (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) : Grid ℤ :=
  fun i j => g (r i) (c j)

private def pairSum (f : Fin 3 → Fin 3 → ℕ) :=
  f 1 0 + f 2 0 + f 2 1

private theorem pairSum_perm (f : Fin 3 → Fin 3 → ℕ) (sym : ∀ i j, f i j=f j i)
    (r : Equiv.Perm (Fin 3)) : pairSum (fun i j => f (r i) (r j)) = pairSum f := by
  have cases : ∀ s : Equiv.Perm (Fin 3),
      (s 0=0 ∧ s 1=1 ∧ s 2=2) ∨ (s 0=0 ∧ s 1=2 ∧ s 2=1) ∨
      (s 0=1 ∧ s 1=0 ∧ s 2=2) ∨ (s 0=1 ∧ s 1=2 ∧ s 2=0) ∨
      (s 0=2 ∧ s 1=0 ∧ s 2=1) ∨ (s 0=2 ∧ s 1=1 ∧ s 2=0) := by decide
  rcases cases r with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    simp only [pairSum,a,b,c,sym 0 1,sym 0 2,sym 1 2] <;> ac_rfl

private theorem val_swap (p : ℕ) (x y : ℤ) :
    padicValInt p (x-y)=padicValInt p (y-x) := by
  rw [show x-y=-(y-x) by ring]
  simp only [padicValInt,Int.natAbs_neg]

private theorem units_reindex (p : ℕ) (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) :
    (∀ i j, ¬ (p:ℤ) ∣ reindex g r c i j) ↔ (∀ i j, ¬ (p:ℤ) ∣ g i j) := by
  constructor
  · intro h i j
    simpa [reindex] using h (r.symm i) (c.symm j)
  · intro h i j
    exact h (r i) (c j)

private theorem row_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    g i j^3-g k j^3=g i 0^3-g k 0^3 := by
  linear_combination -(AxialSearch.rectangle hg i k 0 j)

private theorem vdm_abs_perm (a : Fin 3 → ℤ) (r : Equiv.Perm (Fin 3)) :
    (vdm (fun i => a (r i))).natAbs=(vdm a).natAbs := by
  have det (b : Fin 3 → ℤ) : vdm b=(Matrix.vandermonde b).det := by
    simp [vdm, Matrix.vandermonde, Matrix.det_fin_three]
    ring
  rw [det, det, show Matrix.vandermonde (fun i => a (r i)) =
    (Matrix.vandermonde a).submatrix r id from rfl, Matrix.det_permute]
  simp [Int.natAbs_mul]

theorem gap_abs_reindex {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Equiv.Perm (Fin 3)) :
    (SixGaps.gapProduct (reindex g r c)).natAbs=(SixGaps.gapProduct g).natAbs := by
  have e (f : Grid ℤ) (hf : SortedRootGrid f) (s t : Equiv.Perm (Fin 3)) :
      (vdm (fun i => (reindex f s t i 0)^3)).natAbs=
      (vdm (fun i => f i 0^3)).natAbs := by
    unfold reindex
    have same : vdm (fun i => f (s i) (t 0)^3)=vdm (fun i => f (s i) 0^3) := by
      unfold vdm
      simp only [row_gap hf]
    rw [same]
    exact vdm_abs_perm (fun i => f i 0^3) s
  rw [←cube_spacings,←cube_spacings,Int.natAbs_mul,Int.natAbs_mul,e g hg r c]
  have u := e (fun i j => g j i) (AxialSearch.transpose_grid hg) c r
  exact congrArg ((vdm (fun i => g i 0^3)).natAbs * ·) u

private def rowAgree (p : ℕ) (g : Grid ℤ) (i k : Fin 3) : Prop :=
  (fun j => (g i j:ZMod p))=(fun j => (g k j:ZMod p))

private theorem rowAgree_reindex (p : ℕ) (g : Grid ℤ) (r c : Equiv.Perm (Fin 3)) (i k : Fin 3) :
    rowAgree p (reindex g r c) i k ↔ rowAgree p g (r i) (r k) := by
  constructor
  · intro h
    funext j
    simpa [reindex] using congrFun h (c.symm j)
  · intro h
    funext j
    exact congrFun h (c j)

private theorem axisCredit_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (p : ℕ) (r c : Equiv.Perm (Fin 3)) :
    axisCredit p (fun i => (reindex g r c i 0)^3) (fun i j => (reindex g r c i j:ZMod p)) =
      axisCredit p (fun i => g i 0^3) (fun i j => (g i j:ZMod p)) := by
  classical
  let f (i k : Fin 3) := if rowAgree p g i k then padicValInt p (g i 0^3-g k 0^3) else 0
  have sym (i k : Fin 3) : f i k=f k i := by
    have h : rowAgree p g k i ↔ rowAgree p g i k := eq_comm
    simp only [f,h]
    split_ifs
    · exact val_swap p _ _
    · rfl
  have e (i k : Fin 3) :
      (if rowAgree p (reindex g r c) i k then
        padicValInt p ((reindex g r c i 0)^3-(reindex g r c k 0)^3) else 0) = f (r i) (r k) := by
    rw [show (reindex g r c i 0)^3-(reindex g r c k 0)^3=
      g (r i) 0^3-g (r k) 0^3 from row_gap hg (r i) (r k) (c 0)]
    simp only [f,rowAgree_reindex]
  change pairSum (fun i k => if rowAgree p (reindex g r c) i k then
      padicValInt p ((reindex g r c i 0)^3-(reindex g r c k 0)^3) else 0) = pairSum f
  simp only [e]
  exact pairSum_perm f sym r

private theorem gridCredit_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (p : ℕ) (r c : Equiv.Perm (Fin 3)) :
    gridCredit p (reindex g r c)=gridCredit p g := by
  unfold gridCredit
  exact congrArg₂ (·+·) (axisCredit_reindex hg p r c)
    (axisCredit_reindex (AxialSearch.transpose_grid hg) p c r)

private theorem vdm_three_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (unit : ∀ i j, ¬ (3:ℤ) ∣ g i j) (r c : Equiv.Perm (Fin 3)) :
    padicValInt 3 (vdm (fun i => reindex g r c i 0))=padicValInt 3 (vdm (fun i => g i 0)) := by
  have inj : Function.Injective (fun i => reindex g r c i 0) :=
    ((hg.2.2.2.1 (c 0)).injective).comp r.injective
  let f (i j : Fin 3) := padicValInt 3 (g i 0^3-g j 0^3)-1
  have e := pairSum_perm f (fun i j => by simp only [f,val_swap 3 (g i 0^3) (g j 0^3)]) r
  rw [(WholeSquareAffineMinorMissed.val_vdm_three _ inj (fun i => unit (r i) (c 0))).2,
    (WholeSquareAffineMinorMissed.val_vdm_three _ (hg.2.2.2.1 0).injective (fun i => unit i 0)).2]
  simpa only [pairSum,f,reindex,row_gap hg] using e

private theorem root_three_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (unit : ∀ i j, ¬ (3:ℤ) ∣ g i j) (r c : Equiv.Perm (Fin 3)) :
    padicValInt 3 (rootSpacings (reindex g r c))=padicValInt 3 (rootSpacings g) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nz {a : Fin 3 → ℤ} (ha : Function.Injective a) : vdm a≠0 := by
    unfold vdm
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ha.ne (by decide : (1:Fin 3)≠0)))
      (sub_ne_zero.mpr (ha.ne (by decide : (2:Fin 3)≠0)))) (sub_ne_zero.mpr (ha.ne (by decide : (2:Fin 3)≠1)))
  have nr : vdm (fun i => reindex g r c i 0)≠0 :=
    nz ((hg.2.2.2.1 (c 0)).injective.comp r.injective)
  have nc : vdm (reindex g r c 0)≠0 :=
    nz ((hg.2.2.1 (r 0)).injective.comp c.injective)
  unfold rootSpacings
  rw [padicValInt.mul (p:=3) nr nc,
    padicValInt.mul (nz (hg.2.2.2.1 0).injective) (nz (hg.2.2.1 0).injective)]
  exact congrArg₂ (·+·) (vdm_three_reindex hg unit r c)
    (vdm_three_reindex (AxialSearch.transpose_grid hg) (fun i j => unit j i) c r)

/-- Every credited exponent stays the same when the physical lines are reordered. -/
theorem exponent_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (p : ℕ) (r c : Equiv.Perm (Fin 3)) :
    exponent p (reindex g r c)=exponent p g := by
  classical
  unfold exponent
  simp only [units_reindex]
  split_ifs with units three inert
  · subst p
    exact root_three_reindex hg units r c
  · unfold padicValInt
    rw [gap_abs_reindex hg]
  · exact gridCredit_reindex hg p r c
  · rfl

theorem factor_reindex {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Equiv.Perm (Fin 3)) :
    capturedFactor (reindex g r c)=capturedFactor g := by
  simp only [capturedFactor,gap_abs_reindex hg,exponent_reindex hg]

theorem remaining_magnitude_reindex {g : Grid ℤ} (hg : SortedRootGrid g)
    (r c : Equiv.Perm (Fin 3)) :
    (SixGaps.gapProduct (reindex g r c)).natAbs/(capturedFactor (reindex g r c)).natAbs =
      (SixGaps.gapProduct g).natAbs/(capturedFactor g).natAbs := by
  rw [gap_abs_reindex hg,factor_reindex hg]

theorem factor_transpose (g : Grid ℤ) : capturedFactor (SixGaps.transpose g)=capturedFactor g := by
  classical
  have h (p : ℕ) : (∀ i j, ¬ (p:ℤ) ∣ SixGaps.transpose g i j) ↔ (∀ i j, ¬ (p:ℤ) ∣ g i j) :=
    ⟨fun u i j => u j i,fun u i j => u j i⟩
  have gap : SixGaps.gapProduct (SixGaps.transpose g)=SixGaps.gapProduct g := mul_comm _ _
  have roots : rootSpacings (SixGaps.transpose g)=rootSpacings g := mul_comm _ _
  have block (p : ℕ) : gridCredit p (SixGaps.transpose g)=gridCredit p g := add_comm _ _
  simp only [capturedFactor,exponent,gap,h,roots,block]

theorem prediction_frame {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    capturedFactor (WholeSquarePredictionFrames.frame g i j)=capturedFactor g := by
  let a := WholeSquarePredictionFrames.axis
  have h : ∀ t : Fin 3, Function.Bijective (a t) := by
    have inj : ∀ t i k : Fin 3, a t i=a t k → i=k := by decide
    exact fun t => ⟨fun i k => inj t i k, Finite.surjective_of_injective (fun i k => inj t i k)⟩
  exact factor_reindex hg (Equiv.ofBijective _ (h i)) (Equiv.ofBijective _ (h j))

/-- Translating the actual roots by a nonzero constant cannot produce
another additive cube table, even after a common nonzero scaling. -/
theorem affine_translation_zero {g : Grid ℤ} (hg : SortedRootGrid g) {a b : ℤ}
    (an : a≠0) (h : SixGaps.AdditiveCubes (fun i j => a*g i j+b)) : b=0 := by
  by_contra bn
  have nonzero : ∃ u v, wedge g 1 2 u v≠0 := by
    by_contra! no
    apply (content_pos hg).ne'
    rw [content, Finset.gcd_eq_zero_iff]
    intro p _
    simp [no]
  have zero {f : Grid ℤ} (hf : SixGaps.AdditiveCubes f) (i j : Fin 2) :
      moment f 3 i j=0 := by
    unfold moment m
    linear_combination hf i.castSucc j.succ + hf i.succ j.castSucc -
      hf i.castSucc j.castSucc - hf i.succ j.succ
  have rel (i j : Fin 2) : a*moment g 2 i j+b*moment g 1 i j=0 := by
    have e : 3*a*b*(a*moment g 2 i j+b*moment g 1 i j)=0 := by
      have h₁ := zero h i j
      have h₀ := zero hg.2.2.2.2 i j
      unfold moment m at h₁ h₀ ⊢
      linear_combination h₁-a^3*h₀
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (by decide) an) bn)
  obtain ⟨u,v,ne⟩ := nonzero
  have e : a*wedge g 1 2 u v=0 := by
    unfold wedge
    linear_combination moment g 1 u.1 u.2*(rel v.1 v.2)-moment g 1 v.1 v.2*(rel u.1 u.2)
  exact ne ((mul_eq_zero.mp e).resolve_left an)

#print axioms gap_abs_reindex
#print axioms exponent_reindex
#print axioms factor_reindex
#print axioms remaining_magnitude_reindex
#print axioms factor_transpose
#print axioms prediction_frame
#print axioms affine_translation_zero

end OMA.SemiMagicCubes.WholeSquareAffineMinorCaptureFrames
