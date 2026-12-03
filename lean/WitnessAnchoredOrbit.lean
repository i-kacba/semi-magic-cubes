import WitnessIndependentAxesData

/-! The fixed tangent/secant words and the missing-cell congruence. -/

namespace OMA.WitnessAnchoredOrbit

open OMA.WitnessIndependentAxes (Mask MaskOK Cubical)
open OMA.WitnessTwistedCubic (int_cube_of_rat_cube)

abbrev Triple (R : Type) := R × R × R

def castTriple {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Triple R) : Triple S := (f P.1, f P.2.1, f P.2.2)

def reflect {R : Type} [CommRing R] (P : Triple R) : Triple R :=
  (-P.2.1, -P.1, P.2.2)

def tangent {R : Type} [CommRing R] (y x : R) : Triple R :=
  let a := x^2
  let b := y^2
  let l := a^3-b^3
  let s := 3*(y*a^2-x*b^2)
  (-x*l+s*b, -y*l+s*a, l)

def secant {R : Type} [CommRing R] (y x : R) (P : Triple R) : Triple R :=
  let a := P.1-y*P.2.2
  let b := P.2.1-x*P.2.2
  let l := a^3-b^3
  let s := 3*(y^2*a-x^2*b)*P.2.2
  (-x*l-s*b, -y*l-s*a, l)

def stage {R : Type} [CommRing R] (y x : R) : ℕ → Triple R
  | 0 => tangent y x
  | n+1 => secant y x (stage y x n)

def branch {R : Type} [CommRing R] (b : Bool) (P : Triple R) : Triple R :=
  if b then reflect P else P

def signed {R : Type} [CommRing R] (y x : R) (n : ℕ) (b : Bool) : Triple R :=
  branch b (stage y x n)

section Hom
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem map_signed (y x : R) (n : ℕ) (b : Bool) :
    castTriple f (signed y x n b) = signed (f y) (f x) n b := by
  have h (n : ℕ) : castTriple f (stage y x n) = stage (f y) (f x) n := by
    induction n with
    | zero => simp [stage, castTriple, tangent, map_ofNat]
    | succ n ih =>
      change castTriple f (secant y x (stage y x n)) = secant (f y) (f x) (stage (f y) (f x) n)
      rw [← ih]
      simp [secant, castTriple, map_ofNat]
  cases b <;> simp only [signed, branch, Bool.false_eq_true, if_false, if_true]
  · exact h n
  · have e (q : Triple R) : castTriple f (reflect q) = reflect (castTriple f q) := by
      simp [reflect, castTriple]
    rw [e, h]
end Hom

def missingNum {R : Type} [CommRing R] (x z : R) (P : Triple R) : R :=
  P.2.1^3+(z^3-x^3)*P.2.2^3

def missing (x z : ℤ) (P : Triple ℤ) : ℚ :=
  ((P.2.1:ℚ)/P.2.2)^3+(z:ℚ)^3-(x:ℚ)^3

theorem missing_num_cube {x z : ℤ} {P : Triple ℤ} (hP : P.2.2 ≠ 0)
    (hc : Cubical (missing x z P)) : ∃ t : ℤ, missingNum x z P=t^3 := by
  obtain ⟨t, ht⟩ := hc
  have hd : (P.2.2:ℚ) ≠ 0 := by exact_mod_cast hP
  apply int_cube_of_rat_cube (r := (P.2.2:ℚ)*t)
  rw [mul_pow, ht]
  simp only [missingNum, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, missing]
  field_simp
  ring

def passes (m : Mask) (g : Triple ℤ) (n : ℕ) (b : Bool) : Bool :=
  let P := signed (g.2.1 : ZMod m.1) (g.1 : ZMod m.1) n b
  m.2.testBit (missingNum (g.1 : ZMod m.1) (g.2.2 : ZMod m.1) P).val

theorem passes_of_cube {m : Mask} (hm : MaskOK m) (g : Triple ℤ) (n : ℕ) (b : Bool)
    (h : ∃ t : ℤ, missingNum g.1 g.2.2 (signed g.2.1 g.1 n b)=t^3) :
    passes m g n b = true := by
  obtain ⟨t, ht⟩ := h
  have : NeZero m.1 := ⟨hm.1.ne'⟩
  let f : ℤ →+* ZMod m.1 := Int.castRingHom _
  have he (P : Triple ℤ) : f (missingNum g.1 g.2.2 P) =
      missingNum (f g.1) (f g.2.2) (castTriple f P) := by
    simp [missingNum, castTriple]
  have e := congrArg f ht
  rw [he, map_signed, map_pow] at e
  unfold passes
  change m.2.testBit (missingNum (f g.1) (f g.2.2) (signed (f g.2.1) (f g.1) n b)).val = true
  rw [e]
  let v : ZMod m.1 := f t
  have hv := List.all_eq_true.mp hm.2 v.val (List.mem_range.mpr (ZMod.val_lt v))
  let w : ℤ := (v.val:ℤ)^3
  have hc : (w : ZMod m.1) = v^3 := by simp [w]
  have hr : (v^3).val = (w % (m.1:ℤ)).toNat := by
    rw [← hc]
    simpa only [Int.toNat_natCast] using congrArg Int.toNat (ZMod.val_intCast (n := m.1) w)
  change m.2.testBit (v^3).val = true
  rw [hr]
  exact hv

def gaps {R : Type} (a : Triple R) : List (Triple R) :=
  [a, (a.1,a.2.2,a.2.1), (a.2.1,a.2.2,a.1)]

def rejected (M : List Mask) (a : Triple ℤ) : Bool :=
  (gaps a).all fun g => (List.range 5).all fun n => [false,true].all fun b =>
    M.any fun m => !(passes m g n b)

theorem no_missing {M : List Mask} (good : ∀ m ∈ M, MaskOK m) {a g : Triple ℤ}
    (test : rejected M a = true) (hg : g ∈ gaps a) {n : ℕ} (hn : n < 5) (b : Bool)
    (hP : (signed g.2.1 g.1 n b).2.2 ≠ 0) :
    ¬ Cubical (missing g.1 g.2.2 (signed g.2.1 g.1 n b)) := by
  intro hc
  have h₁ := List.all_eq_true.mp test g hg
  have h₂ := List.all_eq_true.mp h₁ n (List.mem_range.mpr hn)
  have h₃ := List.all_eq_true.mp h₂ b (by cases b <;> simp)
  obtain ⟨m, hm, hf⟩ := List.any_eq_true.mp h₃
  rw [passes_of_cube (good m hm) g n b (missing_num_cube hP hc)] at hf
  exact Bool.noConfusion hf

end OMA.WitnessAnchoredOrbit

#print axioms OMA.WitnessAnchoredOrbit.map_signed
#print axioms OMA.WitnessAnchoredOrbit.missing_num_cube
#print axioms OMA.WitnessAnchoredOrbit.passes_of_cube
#print axioms OMA.WitnessAnchoredOrbit.no_missing
