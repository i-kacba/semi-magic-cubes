import WitnessBandCosetCRT
import WitnessAdjacentMordellBridge

/-! Any rational completion of a word in the R82 coset would pass all eight places. -/

namespace OMA.WitnessBandCosetCRT

open WeierstrassCurve
open OMA.WitnessBandCosetJoin (D H coefficient E mark generator groupWord)
open OMA.WitnessMovingEdgeTwists (decode)
open OMA.WitnessDriftMordellSearch
  (midPoly midpoint_numerator mask_of_mod_cube RP orbit_lookup)
open OMA.WitnessAdjacentMordellJoin (modRat)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW
  (curve coords coords_add coords_nsmul eq_zero_of_coords zsmul_emod)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg intg_iff redHom redP_some_int redP_some_inf eqn_c intg_y
   intg_add intg_sub intg_neg intg_ofNat intg_mul intg_pow cast_add cast_sub cast_mul cast_pow)
open OMA.WitnessDiagonalGapMWLattice (rem)

theorem intg_of_mod_ne {p : ℕ} [Fact p.Prime] {q : ℚ} (h : q.den%p ≠ 0) : Intg p q :=
  intg_iff.mpr (fun e => h (Nat.mod_eq_zero_of_dvd e))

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

theorem generator_reduces (r : Place) [Fact r.p.Prime] (h : r.valid) (i : Fin 3) :
    coords (redHom (good_model r h) (generator i))=redMark r.p i := by
  have hi := intg_of_mod_ne (h.2.2.2.2 i)
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP (good_model r h)
    (generator i))=_
  unfold generator
  rw [redP_some_int _ _ hi]
  simp [coords,redMark,modRat,Rat.cast_def,div_eq_mul_inv]

theorem word_reduces (r : Place) [Fact r.p.Prime] (h : r.valid) (v : r.periods) (n j : ℤ) :
    coords (redHom (good_model r h) (groupWord n j))=r.redWord (rem n r.m,rem j r.n) := by
  have hn : r.p≠2 := by have := h.2.1; omega
  let f := redHom (good_model r h)
  have hP := generator_reduces r h 0
  have hQ := generator_reduces r h 1
  have hR := generator_reduces r h 2
  have hv := Place.annihilates v
  have P₀ : r.m • f (generator 0)=0 :=
    eq_zero_of_coords ((coords_nsmul hn hP r.m).trans hv.1)
  have Q₀ : r.n • f (generator 1)=0 :=
    eq_zero_of_coords ((coords_nsmul hn hQ r.n).trans hv.2)
  change coords (f _) = _
  rw [groupWord,map_add,map_add,map_zsmul,map_zsmul,zsmul_emod v.1 P₀,
    zsmul_emod v.2.1 Q₀,coords_add hn,coords_add hn,hR,
    coords_nsmul hn hP,coords_nsmul hn hQ]
  have hm : (n % (r.m:ℤ)).toNat < r.m := remainder_lt n v.1
  have hj : (j % (r.n:ℤ)).toNat < r.n := remainder_lt j v.2.1
  change _ = r.redWord ((n % (r.m:ℤ)).toNat,(j % (r.n:ℤ)).toNat)
  simp only [Place.redWord,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hj,
    orbit_lookup _ _ _ _ hm.le,orbit_lookup _ _ _ _ hj.le]

theorem integral_poly {p : ℕ} [Fact p.Prime] (hH : Intg p H) {x y : ℚ}
    (hx : Intg p x) (hy : Intg p y) :
    Intg p (midPoly (D:ℚ) H x y) ∧
    ((midPoly (D:ℚ) H x y:ℚ):ZMod p)=
      midPoly (D:ZMod p) (H:ZMod p) (x:ZMod p) (y:ZMod p) := by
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
    (hz : z^3=(decode D (x,y)).1^3+H) (r : Place) (hp : r∈places) :
    r.passes (rem n r.m,rem j r.n)=true := by
  obtain ⟨h,v⟩ := place_verified hp
  let : Fact r.p.Prime := ⟨h.1⟩
  let g := good_model r h
  have hred := word_reduces r h v n j
  rw [hr] at hred
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g (.some x y nonsing)) =
    r.redWord (rem n r.m,rem j r.n) at hred
  by_cases hi : Intg r.p x
  · rw [redP_some_int g nonsing hi] at hred
    have hy := intg_y g hi (eqn_c nonsing.1)
    have hcube := midpoint_numerator (D:ℚ) H x y z hx hz
    obtain ⟨hiF,castF⟩ := integral_poly (intg_of_mod_ne h.2.2.2.1) hi hy
    have hcubeI : Intg r.p ((6*x*z)^3) := hcube ▸ hiF
    have ht : Intg r.p (6*x*z) := OMA.WitnessAdjacentMordellJoin.cube_intg hcubeI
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

/-- No third rational cube on any affine word of the R82 coset, at any denominator. -/
theorem coset_no_completion (n j : ℤ) {x y : ℚ} {nonsing : E.Nonsingular x y}
    (hr : groupWord n j=.some x y nonsing) :
    ¬ ∃ z : ℚ, z^3=(decode D (x,y)).1^3+H := by
  have hx : x≠0 := by
    intro h
    have e := eqn_c nonsing.1
    rw [h] at e
    have hp := OMA.WitnessBandCosetJoin.band_verified.1
    have hn : (0:ℚ)<(D:ℚ)^2 := pow_pos hp _
    push_cast [coefficient] at e
    nlinarith [sq_nonneg y]
  rintro ⟨z,hz⟩
  exact excludes_signed n j (fun r hp => completion_passes n j hr hx hz r hp)

end OMA.WitnessBandCosetCRT

#print axioms OMA.WitnessBandCosetCRT.word_reduces
#print axioms OMA.WitnessBandCosetCRT.completion_passes
#print axioms OMA.WitnessBandCosetCRT.coset_no_completion
