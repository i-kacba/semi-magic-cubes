import WholeSquareDirectionFibration
import WholeSquareDirectionSections

/-! Complete positive-score exclusion for the six same-parity chords
and the arithmetic needed to lift every other line to curves of genus
at least two. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionLines
open WholeSquareSpectralOneDirection WholeSquareDirectionSurface

def labels (p q : ℚ) : Triple := ![0,p,p+q]
def chord (p q v : ℚ) : Triple := ![p+q*v,(p+q)*(1-v),p*v]

theorem chord_endpoints (p q : ℚ) :
    chord p q 0=(![p,p+q,0] : Triple) ∧ chord p q 1=(![p+q,0,p] : Triple) := by
  constructor <;> funext i <;> fin_cases i <;> simp [chord]

theorem chord_ratio (p q v : ℚ) :
    p*(p+q)*row (labels p q) (chord p q v) 0=
      -(q^2)*col (labels p q) (chord p q v) 0 := by
  dsimp [row,col,labels,chord,cubic]
  ring

theorem no_positive_chord {p q v U V : ℚ} (p0 : 0<p) (q0 : 0<q)
    (u : 0<U) (v0 : 0<V) (h : col (labels p q) (chord p q v) 0≠0)
    (ratio : row (labels p q) (chord p q v) 0*U^3=col (labels p q) (chord p q v) 0*V^3) :
    False := by
  have eq := chord_ratio p q v
  let C := col (labels p q) (chord p q v) 0
  have z : C*(p*(p+q)*V^3+q^2*U^3)=0 := by
    dsimp [C]
    linear_combination U^3*eq-p*(p+q)*ratio
  have pos : 0<p*(p+q)*V^3+q^2*U^3 := by positivity
  exact (mul_ne_zero h pos.ne') z

/-- Twice-equal labels give the only ordinary double points after one
permutation triple is fixed. Their first two centered coordinates are
(-2a,a), (b,-2b), (c,c), with a+b+c=0. -/
theorem doubles_not_collinear {a b c : ℚ} (sum : a+b+c=0) (nz : a≠b) :
    (b+2*a)*(c-a)-(-2*b-a)*(c+2*a)≠0 := by
  intro flat
  have sq : 0<(a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr nz)
  have f : (a-b)^2+3*(a+b)^2=0 := by
    linear_combination (norm := ring) (-4/3 : ℚ)*flat+(4*(a+b))*sum
  nlinarith [sq_nonneg (a+b)]

/-- A line of real direction cannot lie in the conic of the six
permutations, whose quadratic coefficient is the sum of the squared
slopes of its three coordinates. -/
theorem conic_leading {x y z : ℝ} (nonzero : x≠0 ∨ y≠0 ∨ z≠0) :
    0<x^2+y^2+z^2 := by
  rcases nonzero with h|h|h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg y,sq_nonneg z]

/-- At most one triple at infinity can merge three of nine intersections,
while all ordinary double points merge only two. -/
theorem no_finite_triple {b : ℕ} (incidence : 9≤2*b+1) : 4≤b := by omega

theorem one_finite_triple {b : ℕ} (incidence : 6≤2*b)
    (not_three_doubles : b≠3) : 4≤b := by omega

theorem high_genus {d b g : ℕ} (dn : 0<d) (bn : 4≤b)
    (RH : 3*(2*(g:ℤ)-2)=(d:ℤ)*(2*b-6)) : 2≤g := by
  have rhs : 0<(d:ℤ)*(2*(b:ℤ)-6) := mul_pos (by exact_mod_cast dn) (by omega)
  omega

theorem branch_digits {r s : ℕ} (branch : 0<r+s) (principal : (r+2*s)%3=0) :
    2≤r+s := by omega

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareSpectralDenominator (first finite_small_denominator)

/-- Apply a finite plane image without a prescribed cubic-class menu.
The three named inputs are the existing fixed-score finiteness transfers. -/
theorem finite_plane_image (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (β : Triple) {T : Set Triple} (ft : T.Finite) :
    {g∈candidates | ∃ (e : Bool) (m h : ℚ), h≠0 ∧ cubes (roots g e)=affine m h β ∧
      normalized (roots g (!e)) m h∈T}.Finite := by
  let U := insert β T
  have fu : U.Finite := ft.insert _
  let vals := (fun x : Triple × Triple => (cardOf x.1 x.2).den) '' (U ×ˢ U)
  obtain ⟨N,hn⟩ := ((fu.prod fu).image (fun x : Triple × Triple => (cardOf x.1 x.2).den)).bddAbove
  apply (finite_small_denominator G RF SF N).subset
  rintro g ⟨hg,e,m,h,h0,br,ht⟩
  let t := normalized (roots g (!e)) m h
  have ts : total t=total β :=
    (physical_marks (D:=oriented g e) (k:=1) hg h0 one_ne_zero br (by simp)).1
  have tm : t∈U := Set.mem_insert_of_mem _ ht
  have bm : β∈U := Set.mem_insert _ _
  have opp : cubes (roots g (!e))=affine m h t := by
    funext j
    dsimp [cubes,affine,t,normalized]
    field_simp [h0]
    ring
  refine ⟨hg,(min_le_left _ _).trans (hn ?_)⟩
  change (first g).den∈vals
  cases e
  · change cubes (odd g)=affine m h β at br
    change cubes (even g)=affine m h t at opp
    exact ⟨(t,β),⟨tm,bm⟩,by rw [grid_card hg,opp,br,affine_card h0 ts]⟩
  · change cubes (even g)=affine m h β at br
    change cubes (odd g)=affine m h t at opp
    exact ⟨(β,t),⟨bm,tm⟩,by rw [grid_card hg,br,opp,affine_card h0 ts.symm]⟩

/-- Transfer from the actual normalized components above an affine
line, with Riemann--Hurwitz, Faltings and the low-branch sign exclusion
made explicit. Positive physical points have an unramified lift. -/
theorem finite_on_line (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (β base direction : Triple) {ι : Type} [Finite ι] (X : ι → Type)
    (marks : ∀ j,Set (X j)) (project : ∀ j,X j → Triple) (degree branch genus : ι → ℕ)
    (dn : ∀ j,0<degree j)
    (rh : ∀ j,3*(2*(genus j:ℤ)-2)=(degree j:ℤ)*(2*branch j-6))
    (faltings : ∀ j,2≤genus j → (marks j).Finite)
    (excluded : ∀ j,branch j<4 → marks j=∅)
    (lift : ∀ (g : Grid ℤ) (e : Bool) (m h z : ℚ),g∈candidates → h≠0 →
      cubes (roots g e)=affine m h β →
      normalized (roots g (!e)) m h=(fun i => base i+z*direction i) →
      ∃ j, ∃ P∈marks j,project j P=normalized (roots g (!e)) m h) :
    {g∈candidates | ∃ (e : Bool) (m h z : ℚ), h≠0 ∧ cubes (roots g e)=affine m h β ∧
      normalized (roots g (!e)) m h=(fun i => base i+z*direction i)}.Finite := by
  have fm (j : ι) : (marks j).Finite := by
    by_cases b : 4≤branch j
    · exact faltings j (high_genus (dn j) b (rh j))
    · rw [excluded j (by omega)]
      exact Set.finite_empty
  let T := ⋃ j,project j '' marks j
  have ft : T.Finite := Set.finite_iUnion (fun j => (fm j).image (project j))
  apply (finite_plane_image G RF SF β ft).subset
  rintro g ⟨hg,e,m,h,z,hn,hβ,hz⟩
  obtain ⟨j,P,hP,p⟩ := lift g e m h z hg hn hβ hz
  exact ⟨hg,e,m,h,hn,hβ,Set.mem_iUnion.mpr ⟨j,P,hP,p⟩⟩

open WholeSquareDirectionCharacters (F Digits charge)
def evaluate (u : Digits) (R C : Fin 3 → F) :=
  u.a*R 1+u.b*R 2+u.c*C 0+u.d*C 1+u.e*C 2

/-- On any prescribed normalized plane curve, its contact orders with
the nine lines give row and column sums. The pullback has zero inertia
exactly when all six sums agree modulo three. -/
theorem geometric_inertia (R C : Fin 3 → F) (tot : R 0+R 1+R 2=C 0+C 1+C 2) :
    (∀ x : Digits,charge x=0 → evaluate x R C=0) ↔
      (∀ i,R i=C 2) ∧ (∀ j,C j=C 2) := by
  constructor
  · intro test
    have rr := test ⟨1,0,0,0,-1⟩ (by decide)
    have rs := test ⟨0,1,0,0,-1⟩ (by decide)
    have cc := test ⟨0,0,1,0,-1⟩ (by decide)
    have cs := test ⟨0,0,0,1,-1⟩ (by decide)
    simp only [evaluate,one_mul,zero_mul,zero_add,add_zero,neg_one_mul] at rr rs cc cs
    constructor
    · intro i
      fin_cases i
      · change R 0=C 2
        linear_combination tot-rr-rs+cc+cs
      · change R 1=C 2
        linear_combination rr
      · change R 2=C 2
        linear_combination rs
    · intro j
      fin_cases j
      · change C 0=C 2
        linear_combination cc
      · change C 1=C 2
        linear_combination cs
      · rfl
  · rintro ⟨rr,cc⟩ x zero
    dsimp [evaluate]
    simp only [rr,cc 0,cc 1]
    unfold charge at zero
    linear_combination C 2*zero

/-- A positive real chamber in a completely specified rational
direction. Entries are the nine cube values, the root scale is fixed
by the upper-left one. -/
def exampleCube (i j : I) : ℚ := 1+(![0,5,12] : Triple) i+(![0,1,3] : Triple) j

theorem example_scores :
    let A : Triple := fun r => exampleCube 0 r*exampleCube 1 (r+1)*exampleCube 2 (r+2)
    let B : Triple := fun c => exampleCube 0 c*exampleCube 1 (c-1)*exampleCube 2 (c-2)
    A=affine 112 2 (![0,61,112]) ∧ B=affine 112 2 (![7,40,126]) ∧
    pair A-pair B=2520 := by
  dsimp only
  constructor
  · funext i; fin_cases i <;> decide +kernel
  constructor
  · funext i; fin_cases i <;> decide +kernel
  · decide +kernel

theorem example_eligible : (∀ i j,0<exampleCube i j) ∧
    Function.Injective (fun ij : I × I => exampleCube ij.1 ij.2) := by
  decide +kernel

theorem hilbert_degrees : (81*81:ℕ)=3^8 ∧ (81*81*9:ℕ)=3^10 := by decide

/-- Rational additive cube values with a prescribed ordered direction.
The rows are translates of (0,x,y) by 1, 1+u and 2. -/
def chamberScores (u x y : ℚ) : Triple :=
  ![(1+u+x)*(2+y), (1+x)*(1+u+y)*2, (1+y)*(1+u)*(2+x)]

theorem chamber_direction {p q u x y : ℚ}
    (solve : (p+u*(p+2*q)+(p+q-p*u)*y)*x=y*(u*(2*p+q)-q)) :
    p*(chamberScores u x y 2-chamberScores u x y 0)=
      (p+q)*(chamberScores u x y 1-chamberScores u x y 0) := by
  change p*((1+y)*(1+u)*(2+x)-(1+u+x)*(2+y))=
    (p+q)*((1+x)*(1+u+y)*2-(1+u+x)*(2+y))
  linear_combination -solve

theorem chamber_gap {p q u x y : ℚ} (p0 : 0<p) (u0 : 0<u) (y0 : 0<y)
    (bound : 0≤p*x+q*y) (margin : 0<p-p*u-(2*u+y)*q) :
    chamberScores u x y 0<chamberScores u x y 1 := by
  change (1+u+x)*(2+y)<(1+x)*(1+u+y)*2
  have a : 0≤(2*u+y)*(p*x+q*y) := mul_nonneg (by positivity) bound
  have b := mul_pos y0 margin
  by_contra! h
  have d := mul_nonneg p0.le (sub_nonneg.mpr h)
  linarith only [show (2*u+y)*(p*x+q*y)+y*(p-p*u-(2*u+y)*q)+
    p*((1+u+x)*(2+y)-(1+x)*(1+u+y)*2)=0 by ring,a,b,d]

theorem chamber_root_bounds {p q u y : ℚ} (p0 : 0<p) (q0 : 0<q)
    (u0 : 0<u) (y0 : 0<y) (cut : u*(2*p+q)<q) (pu : 0<p+q-p*u) :
    let x := y*(u*(2*p+q)-q)/(p+u*(p+2*q)+(p+q-p*u)*y)
    x<0 ∧ -q*y<p*x := by
  dsimp only
  have d : 0<p+u*(p+2*q)+(p+q-p*u)*y := by positivity
  constructor
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg y0 (sub_neg.mpr cut)) d
  · rw [← mul_div_assoc, lt_div_iff₀ d]
    have a := mul_pos (mul_pos q0 y0) (mul_pos u0 (show 0<p+2*q by positivity))
    have b := mul_pos (mul_pos q0 y0) (mul_pos pu y0)
    have c := mul_pos (mul_pos p0 y0) (mul_pos u0 (show 0<2*p+q by positivity))
    nlinarith only [a,b,c]

#print axioms chamber_direction
#print axioms chamber_gap
#print axioms chamber_root_bounds
#print axioms example_scores
#print axioms example_eligible
#print axioms hilbert_degrees
#print axioms geometric_inertia
#print axioms finite_plane_image
#print axioms finite_on_line
#print axioms chord_endpoints
#print axioms chord_ratio
#print axioms no_positive_chord
#print axioms doubles_not_collinear
#print axioms conic_leading
#print axioms no_finite_triple
#print axioms one_finite_triple
#print axioms high_genus
#print axioms branch_digits
end OMA.SemiMagicCubes.WholeSquareDirectionLines
