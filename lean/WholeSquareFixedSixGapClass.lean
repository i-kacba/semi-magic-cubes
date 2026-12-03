import WholeSquareMixedCubicPerimeter

/-! Fixed cube class of the six gaps on an eight-root perimeter. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedSixGapClass

open ResearchClaims
open WholeSquareMixedCubicPerimeter (I values sixGap missing perimeter_gaps gaps)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareTwistCouplingEscape (Strip supported)
open scoped BigOperators

/-- Two moving gaps on a strip. The third gap is fixed by the core. -/
def moving (a b x : ℚ) := (x^3-a^3)*(x^3-b^3)

def vert (X : ℚ) := moving 1 9 X
def horiz (Z : ℚ) := moving 1 10 Z

theorem seed_six_gaps (X Z : ℚ) :
    sixGap (values X Z) = (727272:ℚ)*(vert X*horiz Z) := by
  rw [sixGap,(perimeter_gaps X Z).2.1,(perimeter_gaps X Z).2.2.1]
  simp only [Fin.prod_univ_three]
  dsimp [gaps,vert,horiz,moving,WholeSquareTwistCouplingEscape.D]
  ring

private theorem raw_nonzero {c v : ℚ} (cn : c ≠ 0) (h : raw c v) : v ≠ 0 := by
  obtain ⟨w,wn,e⟩ := h
  rw [e]
  exact mul_ne_zero cn (pow_ne_zero _ wn)

theorem normalized_class (X Z δ : ℚ) :
    raw δ (sixGap (values X Z)) ↔ raw (δ/727272) (vert X*horiz Z) := by
  rw [seed_six_gaps]
  constructor
  · rintro ⟨w,wn,e⟩
    refine ⟨w,wn,?_⟩
    linear_combination e / 727272
  · rintro ⟨w,wn,e⟩
    refine ⟨w,wn,?_⟩
    linear_combination 727272 * e

/-- Once a representative of the first factor's class is prescribed,
the second factor belongs to its inverse twist times δ. -/
theorem inverse_twist {f g c δ : ℚ} (cn : c ≠ 0) (hf : raw c f) :
    raw δ (f*g) ↔ raw (δ/c) g := by
  obtain ⟨u,un,eu⟩ := hf
  constructor
  · rintro ⟨w,wn,e⟩
    refine ⟨w/u,div_ne_zero wn un,?_⟩
    rw [eu] at e
    rw [div_pow]
    field_simp [cn,un]
    linear_combination e
  · rintro ⟨v,vn,e⟩
    refine ⟨u*v,mul_ne_zero un vn,?_⟩
    rw [eu,e,mul_pow]
    field_simp [cn]

theorem common_twist {f g δ : ℚ} (dn : δ ≠ 0) :
    raw δ (f*g) ↔ ∃ c : ℚ, c ≠ 0 ∧ raw c f ∧ raw (δ/c) g := by
  constructor
  · intro h
    have fn : f ≠ 0 := left_ne_zero_of_mul (raw_nonzero dn h)
    have hf : raw f f := ⟨1,one_ne_zero,by ring⟩
    exact ⟨f,fn,hf,(inverse_twist fn hf).mp h⟩
  · rintro ⟨c,cn,hf,hg⟩
    exact (inverse_twist cn hf).mpr hg

def StripFibre (h a b c : ℚ) : Set ℚ := {x | Strip h x ∧ raw c (moving a b x)}

/-- Geometric input. The normalization of u³=moving(a,b,x)/c on
the Fermat strip has eighteen simple branch zeros and genus nineteen
for the two strips used here. -/
def StripTwistsFinite (h a b : ℚ) : Prop :=
  ∀ c : ℚ, c ≠ 0 → (StripFibre h a b c).Finite

/-- The nonzero open containing the positive extensions of the
fixed core. One can impose all inequalities and tests for distinctness
by taking the appropriate subset. -/
def FixedPerimeters (δ : ℚ) : Set (ℚ × ℚ) :=
  {z | Strip 999 z.1 ∧ Strip 728 z.2 ∧ raw δ (vert z.1*horiz z.2)}

theorem fixed_twist_finite (FV : StripTwistsFinite 999 1 9)
    (FH : StripTwistsFinite 728 1 10) {c δ : ℚ}
    (cn : c ≠ 0) (dn : δ ≠ 0) :
    {z ∈ FixedPerimeters δ | raw c (vert z.1)}.Finite := by
  apply ((FV c cn).prod (FH (δ/c) (div_ne_zero dn cn))).subset
  rintro ⟨X,Z⟩ ⟨⟨vx,hz,eq⟩,mark⟩
  exact ⟨⟨vx,mark⟩,hz,(inverse_twist cn mark).mp eq⟩

/-- Finiteness of the fixed-six-gap slice is equivalent to finiteness
of the common twist classes actually realized on the two strips. -/
theorem fixed_finite_iff_menu (FV : StripTwistsFinite 999 1 9)
    (FH : StripTwistsFinite 728 1 10) {δ : ℚ} (dn : δ ≠ 0)
    {P : Set (ℚ × ℚ)} (sub : P ⊆ FixedPerimeters δ) :
    P.Finite ↔ ∃ T : Set ℚ, T.Finite ∧
      ∀ z ∈ P, ∃ c∈T, raw c (vert z.1) := by
  constructor
  · intro hf
    let T := (fun z : ℚ × ℚ => vert z.1) '' P
    exact ⟨T,hf.image _,fun z hz => ⟨vert z.1,⟨z,hz,rfl⟩,1,one_ne_zero,by ring⟩⟩
  · rintro ⟨T,tf,menu⟩
    let T' := {c ∈ T | c ≠ 0}
    have tf' : T'.Finite := tf.subset (fun _ h => h.1)
    have fins := tf'.biUnion (fun c hc => fixed_twist_finite FV FH hc.2 dn)
    apply fins.subset
    intro z hz
    obtain ⟨c,ct,mark⟩ := menu z hz
    have hz' := sub hz
    have fn := left_ne_zero_of_mul (raw_nonzero dn hz'.2.2)
    have cn : c ≠ 0 := by
      intro ez
      obtain ⟨u,_,e⟩ := mark
      rw [ez,zero_mul] at e
      exact fn e
    exact Set.mem_iUnion₂.mpr ⟨c,⟨ct,cn⟩,hz',mark⟩

theorem fixed_finite_of_support (FV : StripTwistsFinite 999 1 9)
    (FH : StripTwistsFinite 728 1 10) {δ : ℚ} (dn : δ ≠ 0) (S : Finset ℕ) :
    {z ∈ FixedPerimeters δ | supported S (vert z.1)}.Finite := by
  obtain ⟨T,tf,menu⟩ := WholeSquareTwistCouplingProducts.finite_classes S
  let T' := {c ∈ T | c ≠ 0}
  have tf' : T'.Finite := tf.subset (fun _ h => h.1)
  apply (tf'.biUnion (fun c hc => fixed_twist_finite FV FH hc.2 dn)).subset
  rintro z ⟨hz,hs⟩
  have fn := left_ne_zero_of_mul (raw_nonzero dn hz.2.2)
  obtain ⟨c,ct,u,un,e⟩ := menu _ fn hs
  have cn : c ≠ 0 := by
    intro ez
    rw [ez,zero_mul] at e
    exact fn e
  exact Set.mem_iUnion₂.mpr ⟨c,⟨ct,cn⟩,hz,u,un,e⟩

theorem one_arm_finite (FH : StripTwistsFinite 728 1 10) {δ : ℚ}
    (dn : δ ≠ 0) (X : ℚ) :
    {Z : ℚ | (X,Z) ∈ FixedPerimeters δ}.Finite := by
  by_cases xn : vert X = 0
  · apply Set.finite_empty.subset
    intro Z h
    exact (left_ne_zero_of_mul (raw_nonzero dn h.2.2) xn).elim
  · apply (FH (δ/vert X) (div_ne_zero dn xn)).subset
    intro Z h
    have hx : raw (vert X) (vert X) := ⟨1,one_ne_zero,by ring⟩
    exact ⟨h.2.1,(inverse_twist xn hx).mp h.2.2⟩

/-- Along an unramified curve map, a simple zero has order one and
every other order is divisible by three. The two positive orders add. -/
theorem unramified_sum_not_cube {a b : ℤ}
    (left : a=1 ∨ 3∣a) (right : b=1 ∨ 3∣b) (hit : a=1 ∨ b=1) :
    ¬ 3∣a+b := by
  rcases left with a|a <;> rcases right with b|b <;> omega

/-- The sum of the two ramification contributions at any point above the
branch zeros pays for at least one third of the pulled-back zero orders.
A zero order denotes the absence of a branch zero on that side. -/
theorem branch_charge {e f : ℕ} (hit : 0 < e+f) (div : 3∣e+f) :
    e+f ≤ 3*((e-1)+(f-1)) := by omega

theorem strip_cover_genus {g : ℤ}
    (hurwitz : 2*g-2 = 3*(2*1-2)+18*(3-1)) : g=19 := by omega

theorem both_projections_genus {g d₁ d₂ : ℤ}
    (d₁two : 2 ≤ d₁) (d₂two : 2 ≤ d₂)
    (charge : 6*(d₁+d₂) ≤ 2*(2*g-2)) : 7 ≤ g := by omega

theorem quotient_volume : (3:ℕ)*864=2*(2*19-2)^2 := by decide

/-- At each double branch pair the missing value reduces to the cube
at the corresponding core corner. This is an exact identity before
passing to any local field. -/
def seed : Fin 2 → Fin 2 → ℚ := ![![1,10],![9,12]]

theorem missing_at_branch (X Z : ℚ) (i j : Fin 2) :
    missing X Z = (seed i j)^3+(X^3-(seed i 0)^3)+(Z^3-(seed 0 j)^3) := by
  fin_cases i <;> fin_cases j <;> norm_num [seed,missing] <;> ring

/-- Away from the prescribed class, a fresh digit on either arm
requires the opposite digit on the other arm. -/
theorem coupled_digits {p : ℕ} [Fact p.Prime] {δ f g : ℚ}
    (dn : δ ≠ 0) (fix : raw δ (f*g)) (unit : padicValRat p δ % 3=0)
    (fresh : padicValRat p f % 3 ≠ 0) :
    padicValRat p g % 3 = 3-(padicValRat p f % 3) := by
  have n := raw_nonzero dn fix
  obtain ⟨w,wn,e⟩ := fix
  have eval := congrArg (padicValRat p) e
  rw [padicValRat.mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
    padicValRat.mul dn (pow_ne_zero _ wn),padicValRat.pow] at eval
  push_cast at eval
  omega

theorem ninth_branch_disjoint {a t : ℚ} (ap : 728<a) (zero : t+a=0) :
    t ≠ 1 ∧ t ≠ 1000 ∧ t+728 ≠ 0 := by
  constructor
  · intro h
    linarith only [ap,zero,h]
  · constructor <;> intro h <;> linarith only [ap,zero,h]

theorem ninth_joint_fibre_genus {g : ℤ}
    (hurwitz : 2*g-2 = (18+9)*(9-3)) : g=82 := by omega

#print axioms seed_six_gaps
#print axioms normalized_class
#print axioms inverse_twist
#print axioms common_twist
#print axioms fixed_twist_finite
#print axioms fixed_finite_iff_menu
#print axioms fixed_finite_of_support
#print axioms one_arm_finite
#print axioms unramified_sum_not_cube
#print axioms branch_charge
#print axioms strip_cover_genus
#print axioms both_projections_genus
#print axioms quotient_volume
#print axioms missing_at_branch
#print axioms coupled_digits
#print axioms ninth_branch_disjoint
#print axioms ninth_joint_fibre_genus

end OMA.SemiMagicCubes.WholeSquareFixedSixGapClass
