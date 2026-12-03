import WitnessSingleSecantCosets

/-! Three good reductions detect every nonzero coefficient parity. -/

namespace OMA.WitnessSingleSecantCosets

open WeierstrassCurve
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW
  (curve coords coords_add coords_nsmul mulN addN eq_zero_of_coords zsmul_emod)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int eqn_c negY_c)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem good5 : Good 5 (coefficient:ℚ) (coefficient:ZMod 5) := by
  refine ⟨by simp [Intg],by simp,?_,?_,?_⟩ <;> decide +kernel
private theorem good11 : Good 11 (coefficient:ℚ) (coefficient:ZMod 11) := by
  refine ⟨by simp [Intg],by simp,?_,?_,?_⟩ <;> decide +kernel
private theorem good29 : Good 29 (coefficient:ℚ) (coefficient:ZMod 29) := by
  refine ⟨by simp [Intg],by simp,?_,?_,?_⟩ <;> decide +kernel

abbrev Readout := Option (ℕ × ℕ)

private def reading (p : ℕ) [Fact p.Prime] (i : Fin 3) : Readout :=
  some (((marked i).1 : ZMod p).val,((marked i).2 : ZMod p).val)

private theorem reads {p : ℕ} [Fact p.Prime] (g : Good p (coefficient:ℚ) (coefficient:ZMod p))
    (i : Fin 3) (hint : Intg p (marked i).1) :
    coords (redHom g (generator i))=reading p i := by
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g (generator i))=_
  unfold generator
  rw [redP_some_int g _ hint]
  rfl

private def halfRead (p : ℕ) [Fact p.Prime] (n : ℕ) (i : Fin 3) : Readout :=
  mulN p (reading p i) n

private def residueSum (p : ℕ) [Fact p.Prime] (n a b c : ℕ) : Readout :=
  addN p (addN p (mulN p (halfRead p n 0) a) (mulN p (halfRead p n 1) b))
    (mulN p (halfRead p n 2) c)

private theorem finite_parity (a b c : Fin 2)
    (h5 : residueSum 5 3 a.val b.val c.val = none)
    (h11 : residueSum 11 6 a.val b.val c.val = none)
    (h29 : residueSum 29 15 a.val b.val c.val = none) :
    a=0 ∧ b=0 ∧ c=0 := by
  revert a b c
  decide +kernel

private theorem local_parity {p : ℕ} [Fact p.Prime] (h2 : p≠2)
    (g : Good p (coefficient:ℚ) (coefficient:ZMod p)) (n : ℕ)
    (hint : ∀ i, Intg p (marked i).1) (hz : ∀ i, mulN p (halfRead p n i) 2=none)
    {a b c : ℤ} (e : a • generator 0+b • generator 1+c • generator 2=0) :
    residueSum p n (a%2).toNat (b%2).toNat (c%2).toNat=none := by
  let f := (nsmulAddMonoidHom (α:=(curve (coefficient:ZMod p)).toAffine.Point) n).comp (redHom g)
  have hc (i : Fin 3) : coords (f (generator i))=halfRead p n i :=
    coords_nsmul h2 (reads g i (hint i)) n
  have two (i : Fin 3) : (2:ℕ) • f (generator i)=0 :=
    eq_zero_of_coords ((coords_nsmul h2 (hc i) 2).trans (hz i))
  have raw := congrArg (fun T => coords (f T)) e
  change coords (f (a • generator 0+b • generator 1+c • generator 2))=coords (f 0) at raw
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zero,
    zsmul_emod (by decide) (two 0),zsmul_emod (by decide) (two 1),
    zsmul_emod (by decide) (two 2),coords_add h2,coords_add h2,
    coords_nsmul h2 (hc 0),coords_nsmul h2 (hc 1),coords_nsmul h2 (hc 2)] at raw
  exact raw

theorem relation_even {a b c : ℤ}
    (h : a • generator 0+b • generator 1+c • generator 2=0) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 := by
  let A : Fin 2 := ⟨(a%2).toNat,by omega⟩
  let B : Fin 2 := ⟨(b%2).toNat,by omega⟩
  let C : Fin 2 := ⟨(c%2).toNat,by omega⟩
  have hp := finite_parity A B C
    (local_parity (by decide) good5 3 (by decide +kernel) (by decide +kernel) h)
    (local_parity (by decide) good11 6 (by decide +kernel) (by decide +kernel) h)
    (local_parity (by decide) good29 15 (by decide +kernel) (by decide +kernel) h)
  obtain ⟨ha,hb,hc⟩ := hp
  have ea := congrArg Fin.val ha
  have eb := congrArg Fin.val hb
  have ec := congrArg Fin.val hc
  change (a%2).toNat=0 at ea
  change (b%2).toNat=0 at eb
  change (c%2).toNat=0 at ec
  omega

private theorem no_two_torsion {T : E.Point} (ht : (2:ℕ) • T=0) : T=0 := by
  cases T with
  | zero => rfl
  | some x y hT =>
    exfalso
    rw [two_nsmul] at ht
    by_cases hy : y=E.negY x y
    · rw [negY_c] at hy
      have hy0 : y=0 := by linarith
      have e := eqn_c hT.1
      have h := cubeRat_of_cube x
      have hx : x^3=(-(coefficient:ℚ)) := by rw [hy0] at e; linarith
      rw [hx] at h
      exact Bool.false_ne_true ((by decide +kernel : cubeRat (-(coefficient:ℚ))=false) ▸ h)
    · rw [Affine.Point.add_self_of_Y_ne hy] at ht
      cases ht

theorem independent (a b c : ℤ)
    (rel : a • generator 0+b • generator 1+c • generator 2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  suffices ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs+y.natAbs+z.natAbs=N →
      x • generator 0+y • generator 1+z • generator 2=0 →
      x=0 ∧ y=0 ∧ z=0 from this _ a b c rfl rel
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x y z hN e
    by_cases zN : N=0
    · omega
    obtain ⟨h0,h1,h2⟩ := relation_even e
    obtain ⟨x',rfl⟩ := Int.dvd_of_emod_eq_zero h0
    obtain ⟨y',rfl⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨z',rfl⟩ := Int.dvd_of_emod_eq_zero h2
    have e' : x' • generator 0+y' • generator 1+z' • generator 2=0 := by
      apply no_two_torsion
      rw [two_nsmul]
      calc
        _ = (2*x') • generator 0+(2*y') • generator 1+(2*z') • generator 2 := by
          simp only [mul_zsmul,two_zsmul]
          abel
        _ = 0 := e
    have lt : x'.natAbs+y'.natAbs+z'.natAbs < N := by
      simp only [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] at hN
      omega
    obtain ⟨ex,ey,ez⟩ := ih _ lt x' y' z' rfl e'
    simp [ex,ey,ez]

end OMA.WitnessSingleSecantCosets

#print axioms OMA.WitnessSingleSecantCosets.relation_even
#print axioms OMA.WitnessSingleSecantCosets.independent
