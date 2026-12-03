import WitnessOuterTwistLattice
import WitnessBandCosetCRTBridge

/-! A complete three-place obstruction for the odd half on the second R89 band. -/

namespace OMA.WitnessOuterTwistOddCoset

open WeierstrassCurve
open OMA.WitnessOuterTwistLattice
  (D J E coefficient marked generator commonPoint coords_common coords_mark halved_marks)
open OMA.WitnessBandCosetJoin (affineCoords_injective)
open OMA.WitnessAdjacentMordellJoin (modRat cube_intg)
open OMA.WitnessDriftMordellSearch
  (RP orbitTable orbit_lookup midPoly midpoint_numerator mask_of_mod_cube)
open OMA.WitnessMovingEdgeTwists (decode)
open OMA.WitnessBandCosetCRT (remainder_lt)
open OMA.WitnessBandCosetCRT (intg_of_mod_ne)
open OMA.WitnessDiagonalGapMWLattice (rem rem_mod cubeMask)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW
  (curve coords coords_add coords_nsmul eq_zero_of_coords zsmul_emod addN mulN)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Intg Good redHom redP_some_int redP_some_inf eqn_c intg_y intg_add intg_sub
   intg_mul intg_neg intg_ofNat intg_pow cast_add cast_sub cast_mul cast_pow)

structure Place where
  p : ℕ
  m : ℕ
  n : ℕ

def places : List Place := [⟨109,3,2⟩,⟨157,6,12⟩,⟨433,18,9⟩]

def gap := J 1

def index : Fin 3 → Fin 6 := ![0,1,3]

def redMark (p : ℕ) (i : Fin 3) : RP :=
  some ((modRat p (marked 1 (index i)).1).val,(modRat p (marked 1 (index i)).2).val)

def Place.redWord (r : Place) : ℕ × ℕ → RP :=
  let A := orbitTable r.p (redMark r.p 0) r.m
  let B := orbitTable r.p (redMark r.p 1) r.n
  fun w => addN r.p (redMark r.p 2)
    (addN r.p (A[w.1%r.m]?.getD none) (B[w.2%r.n]?.getD none))

def Place.poly (r : Place) (x y : ℕ) : ℤ :=
  midPoly D ((modRat r.p gap).val:ℤ) (x:ℤ) (y:ℤ)

def Place.passes (r : Place) : ℕ × ℕ → Bool :=
  let mask := cubeMask r.p
  fun w => match r.redWord w with
    | none => true
    | some (x,y) => mask.testBit (r.poly x y%(r.p:ℤ)).toNat

def Place.valid (r : Place) : Prop :=
  r.p.Prime ∧ 3 < r.p ∧ coefficient%(r.p:ℤ)≠0 ∧ gap.den%r.p≠0 ∧
  ∀ i : Fin 3, (marked 1 (index i)).1.den%r.p≠0

instance (r : Place) : Decidable r.valid := by unfold Place.valid; infer_instance

def Place.periods (r : Place) : Prop :=
  0 < r.m ∧ 0 < r.n ∧ r.m∣18 ∧ r.n∣36 ∧
  mulN r.p (redMark r.p 0) r.m=none ∧ mulN r.p (redMark r.p 1) r.n=none

instance (r : Place) : Decidable r.periods := by unfold Place.periods; infer_instance

def joint : List (ℕ × ℕ) :=
  let tests := places.map Place.passes
  ((List.range 18).flatMap fun i => (List.range 36).map (i,·)).filter
    (fun w => tests.all (fun test => test w))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked : places.all (fun r => decide (r.valid ∧ r.periods))=true ∧ joint=[] := by
  decide +kernel

theorem place_checked {r : Place} (h : r∈places) : r.valid ∧ r.periods :=
  of_decide_eq_true (List.all_eq_true.mp checked.1 r h)

theorem excludes_signed (n j : ℤ) :
    ¬ ∀ r∈places, r.passes (rem n r.m,rem j r.n)=true := by
  intro h
  have ht (r : Place) (hr : r∈places) : r.passes (rem n 18,rem j 36)=true := by
    have v := (place_checked hr).2
    have e : r.redWord (rem n 18,rem j 36)=r.redWord (rem n r.m,rem j r.n) := by
      simp [Place.redWord,rem_mod n (by decide : 0 < 18) v.2.2.1,
        rem_mod j (by decide : 0 < 36) v.2.2.2.1,
        Nat.mod_eq_of_lt (remainder_lt n v.1),Nat.mod_eq_of_lt (remainder_lt j v.2.1)]
    simpa only [Place.passes,e] using h r hr
  have hx : (rem n 18,rem j 36) ∈ joint := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨rem n 18,List.mem_range.mpr (remainder_lt n (by decide)),
      List.mem_map.mpr ⟨rem j 36,List.mem_range.mpr (remainder_lt j (by decide)),rfl⟩⟩,?_⟩
    exact List.all_eq_true.mpr (fun f hf => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
      exact ht r hr)
  simp only [checked.2,List.not_mem_nil] at hx

theorem good_model (r : Place) [Fact r.p.Prime] (h : r.valid) :
    Good r.p (coefficient:ℚ) (coefficient:ZMod r.p) := by
  have hz (n : ℕ) (hn : 0 < n) (hl : n < r.p) : (n : ZMod r.p) ≠ 0 := by
    intro e
    exact (not_le_of_gt hl) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n r.p).mp e))
  refine ⟨by simp [Intg], by simp, hz 2 (by decide) (by have := h.2.1; omega),
    hz 3 (by decide) h.2.1, ?_⟩
  intro e
  exact h.2.2.1 (by simpa using
    (ZMod.intCast_eq_intCast_iff' coefficient 0 r.p).mp (by simpa using e))

theorem mark_reduces (r : Place) [Fact r.p.Prime] (h : r.valid) (i : Fin 3) :
    coords (redHom (good_model r h) (generator 1 (index i)))=redMark r.p i := by
  have hi := intg_of_mod_ne (h.2.2.2.2 i)
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP (good_model r h)
    (generator 1 (index i)))=_
  unfold generator OMA.WitnessOuterTwistLattice.asPoint
  rw [redP_some_int _ _ hi]
  simp [coords,redMark,modRat,Rat.cast_def,div_eq_mul_inv]

noncomputable def groupWord (n j : ℤ) : E.Point :=
  generator 1 (index 2)+(n • generator 1 (index 0)+j • generator 1 (index 1))

theorem word_in_halved_basis (n j : ℤ) :
    groupWord n j = OMA.WitnessOuterTwistLattice.commonPoint 1 +
      (n • ((2:ℕ) • OMA.WitnessOuterTwistLattice.commonPoint 1) +
        j • OMA.WitnessOuterTwistLattice.commonPoint 0) := by
  have a : generator 1 (index 1)=commonPoint 0 := by
    apply affineCoords_injective
    rw [coords_mark,coords_common]
    decide +kernel
  have b : generator 1 (index 2)=commonPoint 1 := by
    apply affineCoords_injective
    rw [coords_mark,coords_common]
    decide +kernel
  rw [groupWord,a,b]
  rw [show index 0=0 by decide, ← halved_marks.2]

theorem word_reduces (r : Place) [Fact r.p.Prime] (h : r.valid) (v : r.periods) (n j : ℤ) :
    coords (redHom (good_model r h) (groupWord n j))=r.redWord (rem n r.m,rem j r.n) := by
  have hn : r.p≠2 := by have := h.2.1; omega
  let f := redHom (good_model r h)
  have hP := mark_reduces r h 0
  have hQ := mark_reduces r h 1
  have hR := mark_reduces r h 2
  have P₀ : r.m • f (generator 1 (index 0))=0 :=
    eq_zero_of_coords ((coords_nsmul hn hP r.m).trans v.2.2.2.2.1)
  have Q₀ : r.n • f (generator 1 (index 1))=0 :=
    eq_zero_of_coords ((coords_nsmul hn hQ r.n).trans v.2.2.2.2.2)
  change coords (f _) = _
  rw [groupWord,map_add,map_add,map_zsmul,map_zsmul,zsmul_emod v.1 P₀,
    zsmul_emod v.2.1 Q₀,coords_add hn,coords_add hn,hR,
    coords_nsmul hn hP,coords_nsmul hn hQ]
  have hm : (n % (r.m:ℤ)).toNat < r.m := remainder_lt n v.1
  have hj : (j % (r.n:ℤ)).toNat < r.n := remainder_lt j v.2.1
  change _ = r.redWord ((n % (r.m:ℤ)).toNat,(j % (r.n:ℤ)).toNat)
  simp only [Place.redWord,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hj,
    orbit_lookup _ _ _ _ hm.le,orbit_lookup _ _ _ _ hj.le]

theorem integral_poly {p : ℕ} [Fact p.Prime] (hH : Intg p gap) {x y : ℚ}
    (hx : Intg p x) (hy : Intg p y) :
    Intg p (midPoly (D:ℚ) gap x y) ∧
    ((midPoly (D:ℚ) gap x y:ℚ):ZMod p)=
      midPoly (D:ZMod p) (gap:ZMod p) (x:ZMod p) (y:ZMod p) := by
  have hD : Intg p (D:ℚ) := by simp [Intg]
  have d36 := intg_mul (intg_ofNat (ℓ := p) 36) hD
  have h216 := intg_mul (intg_ofNat (ℓ := p) 216) hH
  have a := intg_sub (intg_neg hy) d36
  have b := intg_mul h216 (intg_pow hx 3)
  refine ⟨intg_add (intg_pow a 3) b, ?_⟩
  unfold midPoly
  rw [cast_add (intg_pow a 3) b,cast_pow a,cast_sub (intg_neg hy) d36,
    cast_mul (intg_ofNat 36) hD,cast_mul h216 (intg_pow hx 3),
    cast_mul (intg_ofNat 216) hH,cast_pow hx]
  simp

theorem completion_passes (n j : ℤ) {x y z : ℚ} {nonsing : E.Nonsingular x y}
    (hr : groupWord n j=.some x y nonsing) (hx : x≠0)
    (hz : z^3=(decode D (x,y)).1^3+gap) (r : Place) (hp : r∈places) :
    r.passes (rem n r.m,rem j r.n)=true := by
  obtain ⟨h,v⟩ := place_checked hp
  let : Fact r.p.Prime := ⟨h.1⟩
  let g := good_model r h
  have hred := word_reduces r h v n j
  rw [hr] at hred
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g (.some x y nonsing)) =
    r.redWord (rem n r.m,rem j r.n) at hred
  by_cases hi : Intg r.p x
  · rw [redP_some_int g nonsing hi] at hred
    have hy := intg_y g hi (eqn_c nonsing.1)
    have hcube := midpoint_numerator (D:ℚ) gap x y z hx hz
    obtain ⟨hiF,castF⟩ := integral_poly (intg_of_mod_ne h.2.2.2.1) hi hy
    have hcubeI : Intg r.p ((6*x*z)^3) := hcube ▸ hiF
    have ht : Intg r.p (6*x*z) := cube_intg hcubeI
    have eq := congrArg (fun q : ℚ => (q : ZMod r.p)) hcube
    rw [cast_pow ht,castF] at eq
    unfold Place.passes
    rw [← hred]
    apply mask_of_mod_cube (r := ((6*x*z:ℚ):ZMod r.p))
    simpa [coords,Place.poly,midPoly,modRat,Rat.cast_def,div_eq_mul_inv] using eq
  · rw [redP_some_inf g nonsing hi] at hred
    unfold Place.passes
    rw [← hred]
    rfl

theorem no_completion (n j : ℤ) {x y : ℚ} {nonsing : E.Nonsingular x y}
    (hr : groupWord n j=.some x y nonsing) :
    ¬ ∃ z : ℚ, z^3=(decode D (x,y)).1^3+gap := by
  have hx : x≠0 := by
    intro hx
    have e := eqn_c nonsing.1
    rw [hx] at e
    have hD : (0:ℚ) < (D:ℚ)^2 := by decide +kernel
    push_cast [coefficient] at e
    nlinarith [sq_nonneg y]
  rintro ⟨z,hz⟩
  exact excludes_signed n j (fun r hp => completion_passes n j hr hx hz r hp)

end OMA.WitnessOuterTwistOddCoset

#print axioms OMA.WitnessOuterTwistOddCoset.checked
#print axioms OMA.WitnessOuterTwistOddCoset.word_in_halved_basis
#print axioms OMA.WitnessOuterTwistOddCoset.excludes_signed
#print axioms OMA.WitnessOuterTwistOddCoset.completion_passes
#print axioms OMA.WitnessOuterTwistOddCoset.no_completion
