import WholeSquareScalarMixedTower
import WholeSquareScalarEqualFiniteness
import WholeSquareTransversalThreeClasses

/-! A taxicab rectangle on the boundary of every nonsplit scalar level.
The signed raw axial gaps are distinguished from the score Vandermondes. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarBoundaryArc
open WholeSquareVandermondeDirection (alt)
open ResearchClaims (Grid)

def array (a b c h t : ℚ) : Grid ℚ :=
  fun i j => a + (if i=0 then 0 else if i=1 then t*h else c-a) +
    (if j=0 then 0 else if j=1 then h else b-a)

def even (a b c h t : ℚ) := alt (a*(a+(1+t)*h)*(b+c-a))
  ((a+h)*(b+t*h)*c) (b*(a+t*h)*(c+h))
def odd (a b c h t : ℚ) := alt (a*(b+t*h)*(c+h))
  ((a+h)*(a+t*h)*(b+c-a)) (b*(a+(1+t)*h)*c)

theorem additive (a b c h t : ℚ) (i j : Fin 3) :
    array a b c h t i j+array a b c h t 0 0=
    array a b c h t i 0+array a b c h t 0 j := by
  simp only [array]
  ring

theorem parity_products (a b c h t : ℚ) :
    let g := array a b c h t
    let e := WholeSquareTwistMenuDescent.evenP g
    let o := WholeSquareTwistMenuDescent.oddP g
    alt (e 0) (e 1) (e 2)=even a b c h t ∧ alt (o 0) (o 1) (o 2)=odd a b c h t := by
  dsimp only [WholeSquareTwistMenuDescent.evenP,WholeSquareTwistMenuDescent.oddP,even,odd]
  constructor <;> congr 1 <;> dsimp [array] <;> ring

def reduced (a b c R h t : ℚ) : ℚ :=
  let e₀ := a*(a+(1+t)*h)*(b+c-a)
  let e₁ := (a+h)*(b+t*h)*c
  let e₂ := b*(a+t*h)*(c+h)
  let o₀ := a*(b+t*h)*(c+h)
  let o₁ := (a+h)*(a+t*h)*(b+c-a)
  let o₂ := b*(a+(1+t)*h)*c
  (o₀-o₁)*(o₁-o₂)*(b*(a-c)+t*c*(a-b)+a*t*h)-
    R*(e₀-e₁)*(e₀-e₂)*(b*(c-a)+t*c*(a-b)+t*(c-b)*h)

theorem reduced_eq (a b c R h t : ℚ) :
    odd a b c h t-R*even a b c h t=h*reduced a b c R h t := by
  have E : (a+h)*(b+t*h)*c-b*(a+t*h)*(c+h)=
      h*(b*(c-a)+t*c*(a-b)+t*(c-b)*h) := by ring
  have O : a*(b+t*h)*(c+h)-b*(a+(1+t)*h)*c=
      h*(b*(a-c)+t*c*(a-b)+a*t*h) := by ring
  unfold even odd alt reduced
  rw [E,O]; ring

theorem leading (a b c R t : ℚ) :
    reduced a b c R 0 t=(a*(b-a)*(c-a))^2*((1-R)*b*(c-a)+(1+R)*c*(b-a)*t) := by
  unfold reduced
  ring

def slope (a b c R : ℚ) := b*(c-a)*(R-1)/(c*(b-a)*(R+1))

theorem transverse {a b c R : ℚ} (nonzero : a*b*c*(b-a)*(c-a)*(R+1)≠0) (t : ℚ) :
    reduced a b c R 0 (slope a b c R+t)=
      (a*(b-a)*(c-a))^2*(1+R)*c*(b-a)*t ∧
    (a*(b-a)*(c-a))^2*(1+R)*c*(b-a)≠0 := by
  have cn : c≠0 := by intro e; simp [e] at nonzero
  have bn : b-a≠0 := by intro e; simp [e] at nonzero
  have rn : R+1≠0 := by intro e; simp [e] at nonzero
  have an : a≠0 := by intro e; simp [e] at nonzero
  have ca : c-a≠0 := by intro e; simp [e] at nonzero
  constructor
  · rw [leading]; unfold slope; field_simp [cn,bn,rn]; ring
  · rw [add_comm 1 R]; exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero an bn) ca)) rn) cn) bn

theorem even_nonzero_leading {a b c R : ℚ} (b0 : b-a≠0) (c0 : c≠0) (r0 : R+1≠0) :
    b*(c-a)+slope a b c R*c*(a-b)=2*b*(c-a)/(R+1) := by
  unfold slope
  field_simp [b0,c0,r0]; ring

theorem surviving_order (a b c h t : ℚ) :
    h*(b-a)*(b-a-h)=h*((b-a)*(b-a-h)) ∧
    (t*h)*(c-a)*(c-a-t*h)=h*(t*(c-a)*(c-a-t*h)) := by constructor <;> ring

theorem axial_residue {a b c R : ℚ} (b0 : b-a≠0) (c0 : c≠0) (r0 : R+1≠0) :
    slope a b c R*(c-a)^2/(b-a)^2=
    (b/c)*((c-a)/(b-a))^3*((R-1)/(R+1)) := by
  unfold slope; field_simp [b0,c0,r0]

theorem fixed_physical_mark (a b c h t : ℚ) :
    (array a b c h t 0 2-array a b c h t 0 0)*
      (array a b c h t 2 0-array a b c h t 0 0)=(b-a)*(c-a) := by
  dsimp [array]
  ring

theorem rational_boundary :
    (1:ℚ)^3+12^3=9^3+10^3 ∧ (2:ℚ)^3+16^3=9^3+15^3 ∧
    (9:ℚ)^3*(10^3-1)/(10^3*(9^3-1))≠9^3*(15^3-2^3)/(15^3*(9^3-2^3)) ∧
    (12:ℚ)^3*(1-10^3)/(12^3-10^3)≠16^3*(2^3-15^3)/(2^3*(16^3-15^3)) := by norm_num

/-- An eligible prime in the axial-ratio cube support must divide a
factor of the discriminant of the spread-out family. -/
def badInteger (A B : ℤ) := 6*A*B*(A-B)*(A+B)

theorem good_parameters {k : Type*} [Field k] {A B : k}
    (good : 6*A*B*(A-B)*(A+B)≠0) :
    B≠0 ∧ A/B≠0 ∧ (A/B)^2≠1 := by
  have b : B≠0 := by intro h; simp [h] at good
  have a : A≠0 := by intro h; simp [h] at good
  refine ⟨b,div_ne_zero a b,?_⟩
  intro h
  have q : (A-B)*(A+B)=0 := by
    field_simp [b] at h
    linear_combination h
  apply good
  calc
    _ = (6*A*B)*((A-B)*(A+B)) := by ring
    _ = 0 := by rw [q,mul_zero]

/-- The diagonal matching times a reference row is the relative axial
class. Divide by the score cube row₂/row₀ in the blowup chart.
All powers of the exceptional parameters cancel. -/
theorem crossing_unit (x u A B D J K L : ℚ) :
    ((x*A)*(x*D)*(-2*x*u))*((x*A)*(x*B)*J)*((x*A)*(x*B)*J)*(K*L)=
      x^6*(K*L*(-2*x*u))*(A^3*D*B^2*J^2) := by ring

theorem crossing_class {R : ℚ} (n : R+1≠0) :
    -((R-1)/2)^4*((R+1)/2)^2=
    ((R-1)/(R+1))*(-((R-1)*(R+1))/4)^3 := by field_simp [n]; ring

theorem blowup_slope (x u z R : ℚ) :
    (z*(9*(1+x*u)^2-(x*z)^2/4)-R*(9-x^2/4))=
    9*(z-R)+x*(18*z*u+x*(9*z*u^2-z^3/4+R/4)) := by ring

/-- Only one branch component passes through the generic quadric
point of an absolute mixed mark. At a dependent crossing its order
is two for the singleton and one for the four disjoint matches. -/
theorem abs_mark_order : ∀ (k l j₀ i j : Fin 3),
    let t := fun (a b : Fin 3) => (if a=k ∧ b=l then 2
      else if a≠k ∧ b≠l then 1 else 0 : ℕ)
    t i j+2=t i j+(t 0 j₀+t 1 j₀+t 2 j₀) := by decide +kernel

theorem height_bound {A B H : ℝ} (a : |A|≤H) (b : |B|≤H) :
    (6*A*B*(A-B)*(A+B))^2≤36*H^8 := by
  have hn := (abs_nonneg A).trans a
  have aa : A^2≤H^2 := by simpa only [←sq, sq_abs] using mul_self_le_mul_self (abs_nonneg A) a
  have bb : B^2≤H^2 := by simpa only [←sq, sq_abs] using mul_self_le_mul_self (abs_nonneg B) b
  have diff : |A^2-B^2|≤H^2 := abs_le.mpr ⟨by linarith [sq_nonneg A],by linarith [sq_nonneg B]⟩
  have dd : (A^2-B^2)^2≤(H^2)^2 := by
    simpa only [←sq,sq_abs] using mul_self_le_mul_self (abs_nonneg _) diff
  calc
    _ = 36*(A^2*B^2)*(A^2-B^2)^2 := by ring
    _ ≤ 36*(H^2*H^2)*(H^2)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul aa bb (sq_nonneg B) (sq_nonneg H)) (by norm_num))
        dd (sq_nonneg _) (by positivity)
    _ = _ := by ring

open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareTwistCouplingEscape (supported)
open WholeSquareMixedCubicBand (mixed verticalGap horizontalGap SplitCover SexticFiniteness)
open WholeSquareTransversalThreeClasses (axisProduct)
open WholeSquareScalarEqualFiniteness (parityV)
open WholeSquareProjectiveUniform (normalize ShiftFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareTwistMenuDescent (evenP oddP)

def level (A B : ℤ) (g : Grid ℤ) : Prop :=
  parityV (evenP (normalize g))≠0 ∧
  (B:ℚ)*parityV (oddP (normalize g))=(A:ℚ)*parityV (evenP (normalize g))

def axialQuotient (g : Grid ℤ) :=
  axisProduct (verticalGap g)/axisProduct (horizontalGap g)

def badPrimes (A B : ℤ) := (badInteger A B).natAbs.primeFactors

theorem concrete_support : badPrimes 2 1={2,3} ∧ badPrimes 7 1={2,3,7} := by decide +kernel

/-- At seven the unit part of a candidate 2^i 3^j 7^k is a cube
precisely for i=j. The norm restriction gives the unit test in the note. -/
theorem seven_unit_menu : ∀ i j : Fin 3,
    (∃ u : ZMod 7,u^3=2^i.val*3^j.val) ↔ i=j := by decide +kernel

/-- Arithmetic conclusion of the relative integral-model construction
in the note. The following finite transfer uses it on actual grids. -/
def GoodReductionSupport : Prop := ∀ A B : ℤ,badInteger A B≠0 →
    ∀ g∈candidates,level A B g → supported (badPrimes A B) (axialQuotient g)

theorem finite_marked_level (integral : GoodReductionSupport)
    (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {A B : ℤ} (good : badInteger A B≠0) (S : Finset ℕ) :
    {g ∈ candidates | level A B g ∧ ∃ σ : Equiv.Perm (Fin 3),
      ∀ i,supported S (mixed g i (σ i))}.Finite := by
  apply (WholeSquareTransversalThreeClasses.finite_relative_support C F RF SF (S∪badPrimes A B)).subset
  rintro g ⟨hg,lev,σ,marks⟩
  refine ⟨hg,⟨σ,fun i p hp out => marks i p hp (fun h => out (Finset.mem_union_left _ h))⟩,?_⟩
  intro p hp out
  exact integral A B good g hg lev p hp (fun h => out (Finset.mem_union_right _ h))

/-- A rational definition of cubicality over Q_p for good primes p≠3.
The exact equality handles the convention that padicValRat p 0 is zero. -/
def locallyCubical (p : ℕ) (q : ℚ) := ∃ x : ℚ,x≠0 ∧
  (q=x^3 ∨ 0<padicValRat p (q/x^3-1))

def exceptionalValue (A B : ℤ) := ((A:ℚ)-B)/(A+B)

/-- Specialization of the relative étale class to the 243 exceptional
curves in the proper model. -/
def ExceptionalResidue : Prop := ∀ A B : ℤ,badInteger A B≠0 →
    ∀ g∈candidates,level A B g → ∀ p : ℕ,p.Prime → p∉badPrimes A B →
      padicValRat p (axisProduct (horizontalGap g))%3≠0 →
        locallyCubical p (exceptionalValue A B/axialQuotient g)

/-- A bound only at the allowed exceptional primes of one actual row,
plus one actual marked cell of bounded class, suffices on the entire
stratum, even if the horizontal and vertical products have equal class. -/
theorem finite_one_mark (integral : GoodReductionSupport) (residue : ExceptionalResidue)
    (C : SplitCover) (F : SexticFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {A B : ℤ} (good : badInteger A B≠0) (S : Finset ℕ) :
    {g ∈ candidates | level A B g ∧ (∃ i j,supported S (mixed g i j)) ∧
      ∀ p : ℕ,p.Prime → p∉S → p∉badPrimes A B →
        locallyCubical p (exceptionalValue A B/axialQuotient g) →
        padicValRat p (axisProduct (horizontalGap g))%3=0}.Finite := by
  let T := S∪badPrimes A B
  apply (finite_marked_level integral C F RF SF good T).subset
  rintro g ⟨hg,lev,⟨i,j,mark⟩,atSplit⟩
  have ord : ∀ i : Fin 3, WholeSquareMixedCubicBand.lo i < WholeSquareMixedCubicBand.hi i := by decide
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have vp (i : Fin 3) : 0<verticalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ord i)))
  have hp (i : Fin 3) : 0<horizontalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ord i)))
  have vs : verticalGap g 0+verticalGap g 2=verticalGap g 1 := by
    dsimp [verticalGap,WholeSquareMixedCubicBand.lo,WholeSquareMixedCubicBand.hi]; ring
  have hs : horizontalGap g 0+horizontalGap g 2=horizontalGap g 1 := by
    dsimp [horizontalGap,WholeSquareMixedCubicBand.lo,WholeSquareMixedCubicBand.hi]; ring
  have hsup : supported T (axisProduct (horizontalGap g)) := by
    intro p pp out
    have ns : p∉S := fun h => out (Finset.mem_union_left _ h)
    have ng : p∉badPrimes A B := fun h => out (Finset.mem_union_right _ h)
    by_contra digit
    exact digit (atSplit p pp ns ng (residue A B good g hg lev p pp ng digit))
  have vsup : supported T (axisProduct (verticalGap g)) := by
    intro p pp out
    have : Fact p.Prime := ⟨pp⟩
    have v := integral A B good g hg lev p pp (fun h => out (Finset.mem_union_right _ h))
    have vn : axisProduct (verticalGap g)≠0 := Finset.prod_ne_zero_iff.mpr fun k _ => (vp k).ne'
    have hn : axisProduct (horizontalGap g)≠0 := Finset.prod_ne_zero_iff.mpr fun k _ => (hp k).ne'
    rw [axialQuotient,padicValRat.div vn hn] at v
    have h := hsup p pp out
    omega
  have mt : supported T (mixed g i j) :=
    fun p pp out => mark p pp (fun h => out (Finset.mem_union_left _ h))
  have all := WholeSquareTransversalThreeClasses.all_mixed_support vp hp vs hs vsup hsup mt
  exact ⟨hg,lev,Equiv.refl _,fun k => all k k⟩

#print axioms concrete_support
#print axioms seven_unit_menu
#print axioms finite_one_mark
#print axioms crossing_unit
#print axioms crossing_class
#print axioms blowup_slope
#print axioms abs_mark_order
#print axioms height_bound
#print axioms finite_marked_level
#print axioms parity_products
#print axioms even_nonzero_leading
#print axioms additive
#print axioms reduced_eq
#print axioms leading
#print axioms transverse
#print axioms surviving_order
#print axioms axial_residue
#print axioms fixed_physical_mark
#print axioms rational_boundary
#print axioms good_parameters
end OMA.SemiMagicCubes.WholeSquareScalarBoundaryArc
