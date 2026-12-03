import WholeSquarePrymInterpolated
import SlopeQuarticReverseArithmetic
import WitnessEightCubeCertificate

/-! Quadratic branch fields of the six lines and their common prime support. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerNorms

def norm {R : Type*} [CommRing R] (x y z : R) :=
  x^2+y^2+z^2-x*y-y*z-z*x

def line {R : Type*} [CommRing R] (t h k : R) :=
  9*t*(h^2-h*k+k^2)+(h+k)^3

theorem norm_as_slope {F : Type*} [Field F] {x y z : F} (nz : z-x≠0) :
    (z-x)^2*(((y-x)/(z-x))^2-(y-x)/(z-x)+1)=norm x y z := by
  unfold norm
  field_simp [nz]
  ring

theorem hesse_identity {R : Type*} [CommRing R] (x y z : R) :
    let a := x^3+y^3+z^3
    let b := 3*x*y*z
    line (x^3) (y^3-x^3) (z^3-x^3) =
      (x+y+z)*norm x y z*(a^2+a*b+b^2) := by
  dsimp [norm,line]
  ring

theorem hesse_at {R : Type*} [CommRing R] (x y z h k : R)
    (hy : y^3=x^3+h) (hz : z^3=x^3+k) (hn : norm x y z=0) :
    line (x^3) h k=0 := by
  have H := hesse_identity x y z
  dsimp only at H
  rw [hn,mul_zero,zero_mul,hy,hz] at H
  simpa only [add_sub_cancel_left] using H

theorem double_zero {F : Type*} [Field F] (p : (3:F)≠0) {h k a b : F}
    (u : line a h k=0) (v : line b h k=0) (ne : a≠b) : h=0 ∧ k=0 := by
  have d : 9*(a-b)*(h^2-h*k+k^2)=0 := by
    unfold line at u v
    linear_combination u-v
  have nine : (9:F)≠0 := by simpa [show (9:F)=3*3 by ring] using mul_ne_zero p p
  have n := (mul_eq_zero.mp d).resolve_left (mul_ne_zero nine (sub_ne_zero.mpr ne))
  unfold line at u
  rw [n,mul_zero,zero_add] at u
  have e := pow_eq_zero_iff (n:=3) (by decide : 3 ≠ 0) |>.mp u
  have k' : k= -h := by linear_combination e
  rw [k'] at n
  have zero : 3*h^2=0 := by linear_combination n
  have h' : h=0 := by simpa using (mul_eq_zero.mp zero).resolve_left p
  exact ⟨h',by simp [k',h']⟩

/-- All three row norms zero at a prime force collapse of one entire axis.
Apply to the actual cubes reduced in the residue field and to their transpose. -/
theorem norm_support {F : Type*} [Field F] (p : (3:F)≠0) (g : Fin 3 → Fin 3 → F)
    (h k : F) (hy : ∀ i, (g i 1)^3=(g i 0)^3+h)
    (hz : ∀ i, (g i 2)^3=(g i 0)^3+k) (hn : ∀ i, norm (g i 0) (g i 1) (g i 2)=0) :
    (h=0 ∧ k=0) ∨ ∀ i, (g i 0)^3=(g 0 0)^3 := by
  have eq (i) := hesse_at _ _ _ _ _ (hy i) (hz i) (hn i)
  by_cases all : ∀ i, (g i 0)^3=(g 0 0)^3
  · exact Or.inr all
  push Not at all
  obtain ⟨i,ne⟩ := all
  exact Or.inl (double_zero p (eq i) (eq 0) ne)

theorem hesse_polynomial {R : Type*} [CommRing R] (t h k : R) :
    (t+(t+h)+(t+k))^3-27*t*(t+h)*(t+k)=line t h k := by unfold line; ring

theorem phase_product {R : Type*} [CommRing R] {w : R} (mu : w^2+w+1=0) (x y z : R) :
    (x+w*y+w^2*z)*(x+w^2*y+w*z)=norm x y z := by
  unfold norm
  linear_combination (x*y+x*z+(w^2-w+1)*y*z+(w-1)*(y^2+z^2))*mu

def starts : Fin 6 → ℚ := ![-27/13,-40/13,-79/13,-125/117,-359/117,-944/117]
theorem six_private_zeros :
    Function.Injective starts ∧
    (∀ i : Fin 3, line (starts (i.castAdd 3)+(![0,1,4]:Fin 3 → ℚ) i) 2 7=0) ∧
    (∀ i : Fin 3, line (starts (i.natAdd 3)+(![0,2,7]:Fin 3 → ℚ) i) 1 4=0) ∧
    (∀ i : Fin 6, ∀ h ∈ ([0,1,4]:List ℚ), ∀ k ∈ ([0,2,7]:List ℚ), starts i+h+k≠0) := by
  decide +kernel

/-- The two complete rows and columns of the historical rational boundary
already have four different private primes, each to an odd exponent. -/
def witnessNorm (i : Fin 4) : ℤ :=
  (![norm 74 291 555,norm 333 394 592,norm 74 333 1221,norm 555 592 1258] : Fin 4 → ℤ) i

theorem witness_private : ∀ i j : Fin 4,
    let p : ℕ := (![109,4231,61,7] : Fin 4 → ℕ) i
    let e := if i=j then (if i=3 then 3 else 1) else 0
    p.Prime ∧ p^e ∣ (witnessNorm j).natAbs ∧ ¬p^(e+1) ∣ (witnessNorm j).natAbs := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessNorm,norm,Nat.dvd_iff_mod_eq_zero] <;> decide +kernel

/-- At the two indicated good denominators, -Res/3 is a nonsquare. -/
theorem witness_residues :
    (let q : ZMod 17 := 6
     let r : ZMod 17 := 11
     (481:ZMod 17)≠0 ∧ (259:ZMod 17)≠0 ∧ 481*q=217 ∧ 259*r=61 ∧
       4*SlopeQuarticReverse.radSq q*SlopeQuarticReverse.radSq r-
       (SlopeQuarticReverse.mixed q r)^2=3*11 ∧ ∀ z : ZMod 17, z^2≠11) ∧
    (let q : ZMod 29 := 18
     let r : ZMod 29 := 26
     (31:ZMod 29)≠0 ∧ (19:ZMod 29)≠0 ∧ 31*q=7 ∧ 19*r=1 ∧
       4*SlopeQuarticReverse.radSq q*SlopeQuarticReverse.radSq r-
       (SlopeQuarticReverse.mixed q r)^2=3*21 ∧ ∀ z : ZMod 29, z^2≠21) := by decide +kernel

#print axioms witness_private
#print axioms witness_residues
#print axioms norm_as_slope
#print axioms hesse_identity
#print axioms hesse_at
#print axioms double_zero
#print axioms norm_support
#print axioms hesse_polynomial
#print axioms phase_product
#print axioms six_private_zeros
end OMA.SemiMagicCubes.WholeSquareSelmerNorms
