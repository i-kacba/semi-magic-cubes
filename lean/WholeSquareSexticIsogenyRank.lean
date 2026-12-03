import WholeSquareTranslationDescentObstruction
import WholeSquareShiftDisk

/-! Rank and saturation transfers for the two complementary (3,3)-isogenies. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticIsogenyRank
open Module

/-- Valuations of two nonzero elements and their nonzero difference. -/
def ultr (a b k : ℤ) : Prop := (a=b ∧ a≤k) ∨ (a≠b ∧ min a b=k)

/-- With three distinct branch residues both Kummer evaluations have zero
valuation mod three, including at the residue characteristic three. -/
theorem unramified_values {a b c : ℤ} (cube : 3∣a+b-c)
    (ab : ultr a b 0) (ac : ultr a c 0) (bc : ultr b c 0) : 3∣a ∧ 3∣b := by
  unfold ultr at *
  omega

/-- The two colliding numerator branches give a single valuation line.
A collision depth divisible by three makes that entire line disappear. -/
theorem numerator_values {a b c h : ℤ} (cube : 3∣a+b-c)
    (ab : ultr a b h) (ac : ultr a c 0) (bc : ultr b c 0) :
    3∣a+b ∧ (3∣h → 3∣a ∧ 3∣b) := by
  unfold ultr at *
  omega

/-- A collision with the denominator leaves the other valuation zero. -/
theorem denominator_values {a b c : ℤ} (cube : 3∣a+b-c)
    (ab : ultr a b 0) (bc : ultr b c 0) : 3∣b := by
  unfold ultr at *
  omega

/-- The full mod-three quotient is an extension of the two isogeny images.
The dimensions of the support spaces enter only as upper bounds. -/
theorem rank_cap {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) U] [Module (ZMod 3) V] [Module (ZMod 3) W]
    [FiniteDimensional (ZMod 3) U] [FiniteDimensional (ZMod 3) V]
    [FiniteDimensional (ZMod 3) W]
    (i : U →ₗ[ZMod 3] V) (q : V →ₗ[ZMod 3] W)
    (exactness : q.ker=i.range) (inj : Function.Injective i) (surj : Function.Surjective q)
    (r split one shared saved : ℕ) (mw : finrank (ZMod 3) V=r+2)
    (characters : finrank (ZMod 3) U≤2*(split+1))
    (units : finrank (ZMod 3) W+saved≤one+2*shared) :
    r+saved≤one+2*shared+2*split := by
  have dims := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,exactness,
    LinearMap.finrank_range_of_inj inj,mw] at dims
  omega

/-- An abelian character of exponent three cannot be both invariant and
anti-invariant under complex conjugation on the cubic radical group. -/
theorem no_real_character {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (invariant : ∀ a, f (-a)=f a) (exp : ∀ b : B, 3 • b=0) :
    f=0 := by
  ext a
  have inv := invariant a
  rw [map_neg] at inv
  have eq : f a+f a=0 := by nth_rw 1 [←inv]; exact neg_add_cancel _
  have e := exp (f a)
  change f a=0
  rw [show (3:ℕ) • f a=f a+f a+f a by abel,eq,zero_add] at e
  exact e

/-- If the dual kernel has no points over the real field and the
constant-kernel torsor descends there, divisibility of a dual lift descends. -/
theorem saturation {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : B →+ A)
    (F : C →+ D) (G : D →+ C) (a : A →+ C) (b : B →+ D)
    (comp : ∀ x : A, g (f x)=3 • x) (wide : ∀ x : C, G (F x)=3 • x)
    (base : ∀ x : B, G (b x)=a (g x)) (faith : Function.Injective G)
    (desc : ∀ x : B, (∃ z, F z=b x) → ∃ q, f q=x) (q : B) :
    (∃ z : C, 3 • z=a (g q)) ↔ ∃ z : A, 3 • z=g q := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨u,hu⟩ := desc q ⟨z,faith (by rw [wide,h,base])⟩
    exact ⟨u,by rw [←comp,hu]⟩
  · rintro ⟨z,h⟩
    exact ⟨a z,by rw [←map_nsmul,h]⟩

/-- The involution which fixes both coordinates of the marked elliptic map. -/
theorem quotient_involution {F : Type*} [Field F] {u v t k : F} (un : u≠0)
    (tn : t≠0) (up : u+t≠0) :
    let U := t^2/u
    let V := t^3*v/u^3
    k*t*U/(U+t)^2=k*t*u/(u+t)^2 ∧ k*V/(U+t)^3=k*v/(u+t)^3 := by
  dsimp only
  rw [show t^2/u+t=t*(u+t)/u by field_simp [un]; ring]
  constructor <;> field_simp [un,tn,up]

/-- Pull-push for the three conjugate quotient maps sums to multiplication
by three because the cyclic quotient is a projective line. -/
theorem polarization_sum {A : Type*} [AddCommGroup A] (sigma inv : A →+ A)
    (norm : ∀ z, z+sigma z+sigma (sigma z)=0) (z : A) :
    (z+inv z)+(z+sigma (inv z))+(z+sigma (sigma (inv z)))=3 • z := by
  calc
    _ = (z+z+z)+(inv z+sigma (inv z)+sigma (sigma (inv z))) := by abel
    _ = _ := by rw [norm,add_zero]; abel

/-- Adjointness and Galois invariance identify each rational height pairing
with that of a single conjugate, with no index factor. -/
theorem marked_pairing {p a b c : ℝ} (total : a+b+c=3*p) (ab : a=b) (ac : a=c) :
    p=a := by linarith

/-- Trace-zero points from two distinct cubic lines are orthogonal on a
common rational target. A translation fixes one and cycles the three
conjugates of the other. -/
theorem trace_orthogonal {A : Type*} [AddCommGroup A] (pair : A →+ A →+ ℝ)
    (s : A →+ A) (isom : ∀ x y, pair (s x) (s y)=pair x y)
    {x y : A} (fix : s x=x) (zero : y+s y+s (s y)=0) : pair x y=0 := by
  have a := isom x y
  have b := isom x (s y)
  rw [fix] at a b
  have z := congrArg (pair x) zero
  simp only [map_add,map_zero] at z
  linarith

#print axioms unramified_values
#print axioms numerator_values
#print axioms denominator_values
#print axioms rank_cap
#print axioms no_real_character
#print axioms saturation
#print axioms quotient_involution
#print axioms polarization_sum
#print axioms marked_pairing
#print axioms trace_orthogonal
end OMA.SemiMagicCubes.WholeSquareSexticIsogenyRank

