import WholeSquareScalarMonodromy

/-! The three conic pencils, their Fermat covers and the exceptional
cosets of the product on the equal Vandermonde levels. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarEqualFiniteness
open WholeSquareScalarMonodromy (evenV oddV)
open WholeSquareVandermondeDirection (alt)

theorem row_pencil (x y z : ℚ) :
    x*(y-1)-x*(z-1)=x*(y-z) ∧
    (x-1)*z-(x-1)*y=(1-x)*(y-z) ∧
    y*(z-1)-(y-1)*z= -(y-z) := by
  refine ⟨?_,?_,?_⟩ <;> ring

/-- Conjugate real marks lie on the unit circle. The three
distinguished ramification values are the three cube roots of unity. -/
theorem fermat_pencil {K : Type*} [Field K] {ω : K} (p : ω^2+ω+1=0) (t : K) :
    (t+ω)^3-(t+ω^2)^3=3*(ω-ω^2)*t*(t-1) := by
  linear_combination -(3*t*ω+ω^3)*(ω-1)*p

theorem marked_values {K : Type*} [Field K] {ω : K} (p : ω^2+ω+1=0) :
    ω^3=1 ∧ ω=ω^2*ω^2 ∧ 1+ω=ω*(1+ω^2) := by
  have h : ω^3=1 := by linear_combination (ω-1)*p
  refine ⟨h,?_,?_⟩
  · linear_combination -ω*(ω-1)*p
  · linear_combination -(ω-1)*p

/-- The projective antiholomorphic involution uses conjugation followed
by (u,w) ↦ (1/u,-w/u), up to a cubic phase. -/
theorem inversion_lift {K : Type*} [Field K] {u w : K} (n : u≠0)
    (curve : w^3=u^3-1) : (-w/u)^3=(1/u)^3-1 := by
  field_simp [n]; linear_combination -curve

/-- The unique harmonic row and two rows exchanged by t ↦ 1-t
force both oriented discriminants to vanish. -/
theorem harmonic_ties (t : ℚ) :
    evenV (1/2) t (1-t)=0 ∧ oddV (1/2) t (1-t)=0 := by
  dsimp [evenV,oddV,alt]; constructor <;> ring

theorem reflected_mark {K : Type*} [Field K] {ω : K} (p : ω^2+ω+1=0) (t : K) :
    (t+ω)*(1-t+ω)=(t+ω^2)*(1-t+ω^2) := by
  linear_combination (-ω^2+ω)*p

/-- Any proper intersection coset of an Eisenstein kernel has index
at least three. In particular two such intersections cannot cover it. -/
theorem eisenstein_mod_two : ∀ a b : ZMod 2,
    a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide +kernel

theorem two_small_intersections {n a b : ℕ} (p : 0<n)
    (i : 3*a≤n) (j : 3*b≤n) : a+b<n := by omega

/-- A real involution swaps both zero/pole pairs. A matched pair
therefore cancels in both directions, leaving the last divisor zero. -/
theorem reflected_cancellation {T : Type*} (σ : T → T)
    (z₀ z₁ p₀ p₁ z₂ p₂ : Set T)
    (flip₀ : σ '' z₀=p₀) (flip₁ : σ '' p₁=z₁) (matched : z₀=p₁)
    (divisor : ∀ t, z₀.indicator (fun _ => (1:ℤ)) t +
       z₁.indicator (fun _ => (1:ℤ)) t + z₂.indicator (fun _ => (1:ℤ)) t =
       p₀.indicator (fun _ => (1:ℤ)) t + p₁.indicator (fun _ => (1:ℤ)) t +
       p₂.indicator (fun _ => (1:ℤ)) t) : z₂=p₂ := by
  classical
  have swap : p₀=z₁ := by rw [←flip₀,matched,flip₁]
  ext t
  specialize divisor t
  rw [matched,swap] at divisor
  have h : z₂.indicator (fun _ => (1:ℤ)) t = p₂.indicator (fun _ => (1:ℤ)) t := by omega
  by_cases z : t∈z₂ <;> by_cases q : t∈p₂ <;> simp_all [Set.indicator]

/-- Geometric inputs: Chevalley–Weil and Mordell–Lang provide a
finite coset list, and the real-coset argument gives finite eligible
images on each member. Fixed score profiles have finite full fibers. -/
theorem finite_from_cosets {G P A : Type*} (profiles : G → P) (lift : G → A)
    (eligible : Set G) (cosets : Set (Set A)) (list : cosets.Finite)
    (covered : ∀ g∈eligible,∃ C∈cosets,lift g∈C)
    (realSlice : ∀ C∈cosets,(profiles '' {g | g∈eligible ∧ lift g∈C}).Finite)
    (fibers : ∀ p,(eligible ∩ profiles ⁻¹' {p}).Finite) : eligible.Finite := by
  have points : (profiles '' eligible).Finite := by
    apply (list.biUnion realSlice).subset
    rintro p ⟨g,hg,rfl⟩
    obtain ⟨C,hC,hh⟩ := covered g hg
    exact Set.mem_iUnion₂.mpr ⟨C,hC,g,⟨hg,hh⟩,rfl⟩
  apply (points.biUnion (fun p _ => fibers p)).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨profiles g,⟨g,hg,rfl⟩,hg,rfl⟩

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize normalize_inj normalized tr)
open WholeSquareTwistMenuDescent (evenP oddP)

def parityV (p : Fin 3 → ℚ) := alt (p 0^3) (p 1^3) (p 2^3)

theorem transpose_orientation (g : Grid ℚ) :
    parityV (evenP (tr g))= -parityV (evenP g) ∧
    parityV (oddP (tr g))=parityV (oddP g) := by
  have e₀ : evenP (tr g) 0=evenP g 0 := by rfl
  have e₁ : evenP (tr g) 1=evenP g 2 := by dsimp [evenP,tr]; ring
  have e₂ : evenP (tr g) 2=evenP g 1 := by dsimp [evenP,tr]; ring
  have o : ∀ i,oddP (tr g) i=oddP g i := by
    intro i; fin_cases i <;> dsimp [oddP,tr] <;> ring
  constructor
  · simpa only [parityV,e₀,e₁,e₂] using (WholeSquareVandermondeDirection.swap_sign
      (evenP g 0^3) (evenP g 1^3) (evenP g 2^3)).1
  · simp only [parityV,o]

def equalLevel : Set (Grid ℚ) := {g | g∈normalized ∧ parityV (evenP g)≠0 ∧
    (parityV (oddP g)=parityV (evenP g) ∨ parityV (oddP g)= -parityV (evenP g))}

/-- Transpose the negative sign. Normalize the resulting three column
marks to 0,1,infinity by their unique Mobius transformation. -/
def configuration (g : Grid ℚ) (i : Fin 3) : ℚ :=
  let b := if parityV (oddP g)=parityV (evenP g) then g else tr g
  let row := b i 0^3
  let c₁ := b 0 0^3-b 0 1^3
  let c₂ := b 0 0^3-b 0 2^3
  row*(c₁-c₂)/((row-c₂)*c₁)

abbrev Tuple := Fin 3 → ℂ × ℂ

def represents (ω : ℂ) (x : Fin 3 → ℚ) (P : Tuple) : Prop :=
  ∀ i,(P i).1*((x i : ℂ)+ω^2)=(x i : ℂ)+ω

theorem config_unique {ω : ℂ} (wn : ω≠ω^2) {P : Tuple} {x y : Fin 3 → ℚ}
    (h : represents ω x P) (j : represents ω y P) : x=y := by
  funext i
  have n : (P i).1≠1 := by
    intro e
    have f := h i
    rw [e,one_mul] at f
    apply wn
    linear_combination -f
  have cancel : ((P i).1-1)*((x i:ℂ)-(y i:ℂ))=0 := by linear_combination h i-j i
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left (sub_ne_zero.mpr n))

def fermatLocus (P : Tuple) : Prop :=
  (∀ i,(P i).2^3=(P i).1^3-1) ∧ (P 0).1*(P 1).1*(P 2).1= -1

def separated (ω : ℂ) : Set Tuple := {P | ∃ x : Fin 3 → ℚ, represents ω x P ∧
    evenV (x 0) (x 1) (x 2)≠0 ∧ oddV (x 0) (x 1) (x 2)≠0}

def overField (K : Subfield ℂ) (P : Tuple) : Prop :=
  ∀ i,(P i).1∈K ∧ (P i).2∈K

/-- External geometric bridges with the ambient finite-rank group and
its physical open specified. All are hypotheses, never new axioms. -/
def ProjectiveEtaleFieldBound (ω : ℂ) : Prop :=
  ∃ K : Subfield ℂ, FiniteDimensional ℚ K ∧ ω∈K ∧ ∀ g∈equalLevel,
    ∃ P : Tuple,overField K P ∧ fermatLocus P ∧ P∈separated ω ∧ represents ω (configuration g) P

def FermatMordellLang (cosets : Set (Set Tuple)) : Prop :=
  ∀ K : Subfield ℂ, FiniteDimensional ℚ K → ∃ T : Set (Set Tuple), T.Finite ∧ T⊆cosets ∧
    ∀ P : Tuple,overField K P → fermatLocus P → ∃ C∈T,P∈C

def FermatRealCosets (ω : ℂ) (cosets : Set (Set Tuple)) : Prop :=
  ∀ C∈cosets,(C∩separated ω).Finite

def Genus82ConfigurationFibres : Prop :=
  ∀ x : Fin 3 → ℚ,{g ∈ equalLevel | configuration g=x}.Finite

theorem finite_equal_normalized {ω : ℂ} (wn : ω≠ω^2) {cosets : Set (Set Tuple)}
    (etale : ProjectiveEtaleFieldBound ω) (ml : FermatMordellLang cosets)
    (realSlice : FermatRealCosets ω cosets) (fibres : Genus82ConfigurationFibres) :
    equalLevel.Finite := by
  classical
  obtain ⟨K,fd,_,cw⟩ := etale
  obtain ⟨T,ft,inc,cover⟩ := ml K fd
  let pool := ⋃ C∈T,C∩separated ω
  have fp : pool.Finite := ft.biUnion (fun C h => realSlice C (inc h))
  let fiber := fun P : Tuple => {g∈equalLevel | represents ω (configuration g) P}
  have ff (P : Tuple) : (fiber P).Finite := by
    by_cases some : (fiber P).Nonempty
    · obtain ⟨a,ha⟩ := some
      exact (fibres (configuration a)).subset fun g hg =>
        ⟨hg.1,config_unique wn hg.2 ha.2⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp some]
      exact Set.finite_empty
  apply (fp.biUnion (fun P _ => ff P)).subset
  intro g hg
  obtain ⟨P,k,l,s,h⟩ := cw g hg
  obtain ⟨C,c,p⟩ := cover P k l
  exact Set.mem_iUnion₂.mpr ⟨P,Set.mem_iUnion₂.mpr ⟨C,c,p,s⟩,hg,h⟩

theorem finite_equal_primitive {ω : ℂ} (wn : ω≠ω^2) {cosets : Set (Set Tuple)}
    (etale : ProjectiveEtaleFieldBound ω) (ml : FermatMordellLang cosets)
    (realSlice : FermatRealCosets ω cosets) (fibres : Genus82ConfigurationFibres) :
    {g ∈ candidates | normalize g ∈ equalLevel}.Finite :=
  Set.Finite.of_injOn (f:=normalize) (ht:=finite_equal_normalized wn etale ml realSlice fibres)
    (fun _ hg => hg.2) (normalize_inj.mono fun _ hg => hg.1)

theorem maximal_match {T : Type*} [DecidableEq T] (z p q : Finset T)
    (nz : 0<z.card) (mp : p.card≤z.card) (mq : q.card≤z.card)
    (cover : z⊆p∪q)
    (i : z⊆p ∨ 3*(z∩p).card≤z.card) (j : z⊆q ∨ 3*(z∩q).card≤z.card) :
    z=p ∨ z=q := by
  rcases i with a|a
  · exact Or.inl (Finset.eq_of_subset_of_card_le a mp)
  rcases j with b|b
  · exact Or.inr (Finset.eq_of_subset_of_card_le b mq)
  have subset : z⊆(z∩p)∪(z∩q) := by
    intro t ht
    rcases Finset.mem_union.mp (cover ht) with m|m
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,m⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ht,m⟩)
  have bound := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  exact False.elim ((not_lt_of_ge bound) (two_small_intersections nz a b))

/-- A single cubic root of the common axial factor supplies all
three elliptic coordinates over the Eisenstein field. -/
theorem one_fermat_radical {K : Type*} [Field K] {ω x D h η : K}
    (p : ω^2+ω+1=0) (n : x+ω^2≠0) (gap : x*(x-1)=D*h^3)
    (twist : η^3=3*(ω-ω^2)*D) :
    (η*h/(x+ω^2))^3=((x+ω)/(x+ω^2))^3-1 := by
  rw [div_pow,div_pow,mul_pow,twist]
  field_simp [n]
  linear_combination -(fermat_pencil p x)-3*(ω-ω^2)*gap

#print axioms transpose_orientation
#print axioms one_fermat_radical
#print axioms config_unique
#print axioms finite_equal_normalized
#print axioms finite_equal_primitive
#print axioms maximal_match
#print axioms row_pencil
#print axioms fermat_pencil
#print axioms marked_values
#print axioms inversion_lift
#print axioms harmonic_ties
#print axioms reflected_mark
#print axioms eisenstein_mod_two
#print axioms two_small_intersections
#print axioms reflected_cancellation
#print axioms finite_from_cosets
end OMA.SemiMagicCubes.WholeSquareScalarEqualFiniteness
