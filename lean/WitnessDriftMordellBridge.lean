import WitnessDriftMordellSearch
import ExclusiveDiagonalReduction

/-! Good reduction and midpoint cubeness for the finite signed search. -/

namespace OMA.WitnessDriftMordellSearch

open WeierstrassCurve
open OMA.SemiMagicCubes.ExclusiveDiagonalMW
  (curve coords coords_add coords_neg coords_nsmul negN)
open OMA.SemiMagicCubes.ExclusiveDiagonalReduction
  (Good Intg redHom redP_some_int redP_some_inf equation_c eqn_c intg_y
   intg_mul intg_add intg_sub intg_neg intg_ofNat intg_pow cast_add cast_sub cast_mul cast_pow)
open OMA.WitnessDiagonalGapMWLattice (cubeMask cubeMask_eq)
open OMA.WitnessMovingWeight (cubeResidue)
open OMA.WitnessMovingEdgeTwists (decode)

def coefficient (k : Fin 4) : ℤ := -432*(H k)^2
abbrev model (k : Fin 4) : WeierstrassCurve ℚ := curve (coefficient k : ℚ)

theorem model_smooth (k : Fin 4) : (model k).Δ ≠ 0 := by
  have hh : (H k:ℚ) ≠ 0 := by exact_mod_cast (lt_trans (band_data k).1 (band_data k).2.1).ne'
  have dd : (coefficient k:ℚ) ≠ 0 := by
    push_cast [coefficient]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hh)
  have E : (model k).Δ = (-(2:ℚ)^4*3^3)*(coefficient k:ℚ)^2 := by
    simp only [model,curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [E]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ dd)

theorem mark_equation (k : Fin 4) (second : Bool) :
    (mark k second).2^2=(mark k second).1^3+(coefficient k:ℚ) := by
  fin_cases k <;> cases second <;> decide +kernel

noncomputable def generator (k : Fin 4) (second : Bool) : (model k).toAffine.Point :=
  .some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (model_smooth k)).mp
    (equation_c (mark_equation k second)))

def signed {A : Type*} [AddGroup A] (n : ℤ) (P : A) : A :=
  if n < 0 then -(n.natAbs • P) else n.natAbs • P

theorem signed_eq {A : Type*} [AddGroup A] (n : ℤ) (P : A) : signed n P=n • P := by
  by_cases hn : n < 0
  · have eq : -(n.natAbs:ℤ)=n := by omega
    simpa only [signed,if_pos hn,neg_zsmul,natCast_zsmul] using congrArg (fun m : ℤ => m • P) eq
  · have eq : (n.natAbs:ℤ)=n := by omega
    simpa only [signed,if_neg hn,natCast_zsmul] using congrArg (fun m : ℤ => m • P) eq

noncomputable def groupWord (k : Fin 4) (w : Word) : (model k).toAffine.Point :=
  signed w.1 (generator k false)+signed w.2 (generator k true)

theorem good_model (k : Fin 4) {p : ℕ} [Fact p.Prime] (hp : p∈places k) :
    Good p (coefficient k:ℚ) (coefficient k:ZMod p) := by
  have h := valid_place hp
  have hz (n : ℕ) (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
    intro e
    exact (not_le_of_gt hl) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp e))
  have h2 : (2 : ZMod p) ≠ 0 := hz 2 (by decide) (by have := h.2.1; omega)
  have h3 : (3 : ZMod p) ≠ 0 := hz 3 (by decide) h.2.1
  have hH : (H k : ZMod p) ≠ 0 := by
    intro e
    exact h.2.2.1 (by simpa using (ZMod.intCast_eq_intCast_iff' (H k) 0 p).mp (by simpa using e))
  refine ⟨by simp [Intg], by simp, h2,h3,?_⟩
  have E : (coefficient k:ZMod p) = -((2:ZMod p)^4*3^3)*(H k:ZMod p)^2 := by
    push_cast [coefficient]
    ring
  rw [E]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))
    (pow_ne_zero _ hH)

theorem generator_reduces (k : Fin 4) {p : ℕ} [Fact p.Prime] (hp : p∈places k)
    (second : Bool) :
    coords (redHom (good_model k hp) (generator k second))=redMark k p second := by
  have hi : Intg p (mark k second).1 := by
    unfold Intg
    intro e
    exact (valid_place hp).2.2.2 second (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp e))
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP (good_model k hp)
    (generator k second))=_
  unfold generator
  rw [redP_some_int _ _ hi]
  simp [coords,redMark,Rat.cast_def,div_eq_mul_inv]

theorem signed_table {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {D : ZMod p}
    (P : (curve D).toAffine.Point) (A : RP) (hA : coords P=A) (n : ℤ)
    (hn : n.natAbs ≤ 32) :
    coords (signed n P)=localMultiple p (table p A) n := by
  unfold signed localMultiple
  rw [table_lookup _ _ _ hn]
  split <;> simp only [coords_neg,coords_nsmul h2 hA]

theorem word_reduces (k : Fin 4) (w : Word) (hw : radius w ≤ 32)
    {p : ℕ} [Fact p.Prime] (hp : p∈places k) :
    coords (redHom (good_model k hp) (groupWord k w))=redWord k p w := by
  have h2 : p ≠ 2 := by have := (valid_place hp).2.1; omega
  have ha : w.1.natAbs ≤ 32 := by unfold radius at hw; omega
  have hb : w.2.natAbs ≤ 32 := by unfold radius at hw; omega
  let f := redHom (good_model k hp)
  have m (n : ℤ) (P : (model k).toAffine.Point) : f (signed n P)=signed n (f P) := by
    unfold signed
    split <;> simp
  change coords (f _) = _
  rw [groupWord,map_add,m,m,coords_add h2,
    signed_table h2 _ _ (generator_reduces k hp false) _ ha,
    signed_table h2 _ _ (generator_reduces k hp true) _ hb]
  rfl

theorem midpoint_numerator (h m x y z : ℚ) (hx : x ≠ 0)
    (hz : z^3=(decode h (x,y)).1^3+m) :
    (6*x*z)^3=midPoly h m x y := by
  simp only [decode,div_pow] at hz
  field_simp [hx] at hz
  unfold midPoly
  linear_combination hz

theorem integral_midpoint {p : ℕ} [Fact p.Prime] (h m : ℤ) {x y : ℚ}
    (hx : Intg p x) (hy : Intg p y) :
    Intg p (midPoly (h:ℚ) (m:ℚ) x y) ∧
    ((midPoly (h:ℚ) (m:ℚ) x y:ℚ):ZMod p)=midPoly (h:ZMod p) (m:ZMod p) (x:ZMod p) (y:ZMod p) := by
  have h36 : Intg p (36*(h:ℚ)) := intg_mul (intg_ofNat 36) (by simp [Intg])
  have h216 : Intg p (216*(m:ℚ)) := intg_mul (intg_ofNat 216) (by simp [Intg])
  have hi := intg_sub (intg_neg hy) h36
  have hj := intg_mul h216 (intg_pow hx 3)
  refine ⟨intg_add (intg_pow hi 3) hj,?_⟩
  unfold midPoly
  rw [cast_add (intg_pow hi 3) hj,cast_pow hi,cast_sub (intg_neg hy) h36,
    cast_mul (intg_ofNat 36) (by simp [Intg]),cast_mul h216 (intg_pow hx 3),
    cast_mul (intg_ofNat 216) (by simp [Intg]),cast_pow hx]
  simp

theorem residue_midpoint {p : ℕ} [Fact p.Prime] (h m : ℤ) {x y z : ℚ}
    (hx : Intg p x) (hy : Intg p y) (hz : z^3=midPoly (h:ℚ) (m:ℚ) x y) :
    ∃ r : ZMod p, r^3=midPoly (h:ZMod p) (m:ZMod p) (x:ZMod p) (y:ZMod p) := by
  have hi := integral_midpoint (p := p) h m hx hy
  have hc : Intg p (z^3) := hz.symm ▸ hi.1
  have hzI : Intg p z := by
    unfold Intg at hc ⊢
    rw [Rat.den_pow,Nat.cast_pow] at hc
    exact fun e => hc (by rw [e]; norm_num)
  have eq := congrArg (fun q : ℚ => (q : ZMod p)) hz
  rw [cast_pow hzI,hi.2] at eq
  exact ⟨(z:ZMod p),eq⟩

theorem mask_of_mod_cube {p : ℕ} [Fact p.Prime] {a : ℤ} {r : ZMod p}
    (h : r^3=(a:ZMod p)) : (cubeMask p).testBit (a%(p:ℤ)).toNat=true := by
  rw [cubeMask_eq p (Fact.out : Nat.Prime p).ne_zero]
  unfold cubeResidue
  refine List.any_eq_true.mpr ⟨r.val,List.mem_range.mpr (ZMod.val_lt r),beq_iff_eq.mpr ?_⟩
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  simpa using h

theorem completion_passes (k : Fin 4) (w : Word) (hw : radius w ≤ 32)
    {x y z : ℚ} {nonsing : (model k).toAffine.Nonsingular x y}
    (hr : groupWord k w=.some x y nonsing) (hx : x ≠ 0)
    (hz : z^3=(decode (H k) (x,y)).1^3+(M k:ℚ)) (p : ℕ) (hp : p∈places k) :
    passes k p w=true := by
  let : Fact p.Prime := ⟨(valid_place hp).1⟩
  have hred := word_reduces k w hw hp
  rw [hr] at hred
  let g := good_model k hp
  change coords (OMA.SemiMagicCubes.ExclusiveDiagonalReduction.redP g (.some x y nonsing)) =
    redWord k p w at hred
  by_cases hi : Intg p x
  · rw [redP_some_int g nonsing hi] at hred
    have hy := intg_y g hi (eqn_c nonsing.1)
    have hz' := midpoint_numerator (H k) (M k) x y z hx hz
    obtain ⟨r,rr⟩ := residue_midpoint (H k) (M k) hi hy hz'
    unfold passes
    rw [← hred]
    apply mask_of_mod_cube (r := r)
    simpa [coords,midPoly] using rr
  · rw [redP_some_inf g nonsing hi] at hred
    unfold passes
    rw [← hred]
    rfl

def readPoint (k : Fin 4) : (model k).toAffine.Point → Option Pt
  | .zero => none
  | .some x y _ => some (x,y)

theorem mark_start (k : Fin 4) (second : Bool) :
    (decode (H k) (mark k second)).1=(pairAt k second).1 := by
  fin_cases k <;> cases second <;> decide +kernel

/-- In the actual rational group, a cube midpoint in this diamond implies a repeated start. -/
theorem no_new_row (k : Fin 4) (w : Word) (hw : radius w ≤ 32)
    {x y z : ℚ} {nonsing : (model k).toAffine.Nonsingular x y}
    (hr : groupWord k w=.some x y nonsing) (hx : x ≠ 0)
    (hz : z^3=(decode (H k) (x,y)).1^3+(M k:ℚ)) :
    (decode (H k) (x,y)).1=(base k 0).1 ∨ (decode (H k) (x,y)).1=(base k 0).2 := by
  have hit := surviving_words k w hw (completion_passes k w hw hr hx hz)
  have eq := congrArg (readPoint k) hr
  simp only [known,List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · simp [groupWord,signed,readPoint] at eq
  · have hh : mark k true=(x,y) := by simpa [groupWord,signed,readPoint,generator] using eq
    exact Or.inr (by rw [← hh,mark_start]; rfl)
  · have hh : mark k false=(x,y) := by simpa [groupWord,signed,readPoint,generator] using eq
    exact Or.inl (by rw [← hh,mark_start]; rfl)

end OMA.WitnessDriftMordellSearch

#print axioms OMA.WitnessDriftMordellSearch.signed_eq
#print axioms OMA.WitnessDriftMordellSearch.word_reduces
#print axioms OMA.WitnessDriftMordellSearch.completion_passes
#print axioms OMA.WitnessDriftMordellSearch.no_new_row
