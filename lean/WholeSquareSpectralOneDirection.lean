import WholeSquareSpectralDenominator

/-! A single direction of three distinct parity scores and one cubic twist.
Real polar residues and the fixed-coordinate Kummer fibre are separated
from the arithmetic transfer to the primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralOneDirection

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z cube_balance)
open WholeSquareSpectralDenominator (first second finite_small_denominator)
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

abbrev I := Fin 3
abbrev Triple := I → ℚ
def total (t : Triple) := t 0+t 1+t 2
def pair (t : Triple) := t 0*t 1+t 0*t 2+t 1*t 2
def prod (t : Triple) := t 0*t 1*t 2
def cubic (v : Triple) (t : ℚ) := (t-v 0)*(t-v 1)*(t-v 2)

def marks (β : Triple) (D : ℚ) : Set Triple := {t |
  total t=total β ∧ ∀ i, ∃ w : ℚ, w≠0 ∧ cubic β (t i)=D*w^3}

private theorem sign_odd (ε : I → Bool) :
    (∑ i, if ε i then (1:ℚ) else -1)≠0 := by
  rw [Fin.sum_univ_three]
  cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> norm_num

/-- On an oriented circle, a map of degree ±m meets the unique real
simple pole m times, with residue ±1/m at each pole after rescaling.
The union of the real pole sets is the finite type α. -/
theorem real_pole_balance {α : Type*} [Fintype α] [DecidableEq α]
    (poles : I → Finset α) (ε : I → Bool) (res : I → ℚ)
    (degree : ∀ i, ((poles i).card:ℚ)*res i = if ε i then 1 else -1)
    (balance : ∀ p : α, (∑ i, if p∈poles i then res i else 0)=0) : False := by
  classical
  have h : (∑ p : α, ∑ i, if p∈poles i then res i else 0)=0 := by simp [balance]
  rw [Finset.sum_comm] at h
  have one (i : I) : (∑ p : α, if p∈poles i then res i else 0)=((poles i).card:ℚ)*res i := by
    rw [←Finset.sum_filter]
    simp
  simp only [one,degree] at h
  exact sign_odd ε h

/-- If reflection permutes all three branch values, the complementary
constant coordinate is a branch value. -/
theorem reflection_branch (β : Triple) (L : ℚ) (σ : Equiv.Perm I)
    (rel : ∀ i, L-β i=β (σ i)) : ∃ i, total β-L=β i := by
  revert σ
  have sym : ∀ σ : Equiv.Perm I, σ 0=0 ∨ σ 1=1 ∨ σ 2=2 ∨ σ (σ 0)≠0 := by decide
  intro σ rel
  have s : 3*L=2*total β := by
    have H := Equiv.sum_comp σ β
    rw [Fin.sum_univ_three,Fin.sum_univ_three] at H
    unfold total
    linarith only [H,rel 0,rel 1,rel 2]
  rcases sym σ with h|h|h|h
  · exact ⟨0,by linarith only [s,show L-β 0=β 0 from (rel 0).trans (congrArg β h)]⟩
  · exact ⟨1,by linarith only [s,show L-β 1=β 1 from (rel 1).trans (congrArg β h)]⟩
  · exact ⟨2,by linarith only [s,show L-β 2=β 2 from (rel 2).trans (congrArg β h)]⟩
  · have cycle : ∀ τ : Equiv.Perm I, τ (τ 0)≠0 → τ (τ (τ 0))=0 := by decide
    have last := (rel (σ (σ 0))).trans (congrArg β (cycle σ h))
    exact ⟨0,by linarith only [s,last,rel (σ 0),rel 0]⟩

theorem private_branch {β t : Triple} {D : ℚ} (dn : D≠0) (mem : t∈marks β D)
    (i j : I) : t i≠β j := by
  obtain ⟨w,wn,eq⟩ := mem.2 i
  intro e
  rw [e] at eq
  have hz : cubic β (β j)=0 := by fin_cases j <;> simp [cubic]
  exact (mul_ne_zero dn (pow_ne_zero _ wn)) (hz ▸ eq.symm)

def fixedFibre (β : Triple) (D q : ℚ) : Set ℚ := {u |
  ∃ w v : ℚ, cubic β u=D*w^3 ∧ cubic β (total β-q-u)=D*v^3}

def constantCover (β : Triple) (D : ℚ) :=
  ∃ S : Set ℚ, S.Finite ∧ ∀ t∈marks β D, ∃ i, t i∈S

private theorem remaining_index (t : Triple) {i j : I} (ij : i≠j) :
    ∃ k : I, total t=t i+t j+t k := by
  have allPairs : ∀ i j : I, i≠j →
      (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=2) ∨
      (i=2 ∧ j=0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by decide
  rcases allPairs i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨2,by unfold total; ring⟩
  · exact ⟨1,by unfold total; ring⟩
  · exact ⟨1,by unfold total; ring⟩
  · exact ⟨0,by unfold total; ring⟩
  · exact ⟨0,by unfold total; ring⟩

theorem overlap_diagonal {β : Triple} {q : ℚ} (away : ∀ i, q≠β i) {i j : I}
    (eq : total β-q-β i=β j) : i=j ∧ 2*β i=total β-q := by
  have same : i=j := by
    by_contra h
    obtain ⟨k,hk⟩ := remaining_index β h
    exact away k (by linarith only [hk,eq])
  exact ⟨same,by rw [←same] at eq; linarith only [eq]⟩

theorem finite_marks {β : Triple} {D : ℚ} (dn : D≠0) (cover : constantCover β D)
    (fibres : ∀ q, (∀ j, q≠β j) → (fixedFibre β D q).Finite) : (marks β D).Finite := by
  obtain ⟨S,fs,all⟩ := cover
  let T := S ∩ {q | ∀ j, q≠β j}
  let U := S ∪ ⋃ q∈T, fixedFibre β D q
  have ft : T.Finite := fs.subset Set.inter_subset_left
  have fu : U.Finite := fs.union (ft.biUnion (fun q h => fibres q h.2))
  apply (Set.Finite.pi' (fun _ : I => fu)).subset
  intro t ht
  obtain ⟨i,hi⟩ := all t ht
  intro j
  by_cases ij : i=j
  · exact Or.inl (ij ▸ hi)
  · obtain ⟨k,hk⟩ := remaining_index t ij
    obtain ⟨w,_,hw⟩ := ht.2 j
    obtain ⟨v,_,hv⟩ := ht.2 k
    have tk : total β-t i-t j=t k := by linarith only [ht.1,hk]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨t i,⟨hi,private_branch dn ht i⟩,w,v,hw,tk ▸ hv⟩)

def even (g : Grid ℤ) : Triple := ![a g,b g,c g]
def odd (g : Grid ℤ) : Triple := ![x g,y g,z g]
def roots (g : Grid ℤ) (e : Bool) : Triple := if e then even g else odd g
def cubes (v : Triple) : Triple := fun i => v i^3
def affine (m h : ℚ) (v : Triple) : Triple := fun i => m+h*v i

def oriented (g : Grid ℤ) (e : Bool) : ℚ :=
  if e then (SixGaps.gapProduct g:ℚ) else -(SixGaps.gapProduct g:ℚ)

theorem physical_equations {g : Grid ℤ} (hg : g∈candidates) (e : Bool) :
    let A := cubes (roots g e); let B := cubes (roots g (!e));
    total A=total B ∧ prod A=prod B ∧ pair A-pair B=oriented g e := by
  have h := WholeSquareTieTorus.grid_disc hg
  have m := congrArg (fun t : ℚ => t^3) (WholeSquareTieTorus.grid_prod g)
  have s : (a g:ℚ)^3+(b g:ℚ)^3+(c g:ℚ)^3=(x g:ℚ)^3+(y g:ℚ)^3+(z g:ℚ)^3 :=
    by exact_mod_cast cube_balance hg.1
  change _*_+_*_+_*_-(_*_+_*_+_*_)=_ at h
  cases e <;> dsimp [roots,even,odd,oriented,total,prod,pair,cubes]
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first | linear_combination s | linear_combination -s |
    linear_combination h | linear_combination -h | linear_combination m | linear_combination -m

def normalized (v : Triple) (m h : ℚ) : Triple := fun i => (v i^3-m)/h

theorem physical_marks {g : Grid ℤ} (hg : g∈candidates) {e : Bool} {β : Triple}
    {m h D k : ℚ} (hn : h≠0) (kn : k≠0)
    (branch : cubes (roots g e)=affine m h β) (cl : oriented g e=D*k^3) :
    normalized (roots g (!e)) m h ∈ marks β D := by
  let V := roots g (!e)
  have nz (i : I) : V i≠0 := by
    have c0 := WholeSquareCyclicGrowth.comparisons hg.1
    obtain ⟨ap,ax,ay,xb,_,xc,_,bz,_⟩ := c0
    cases e <;> fin_cases i <;> dsimp [V,roots,even,odd] <;> exact_mod_cast (by omega : _)
  obtain ⟨s,p,d⟩ := physical_equations hg e
  have br (i : I) : (roots g e i)^3=m+h*β i := congrFun branch i
  have st : total (cubes (roots g e))=total (cubes V) := s
  refine ⟨?_,fun i => ?_⟩
  · unfold normalized total
    dsimp [total,cubes] at st
    rw [br 0,br 1,br 2] at st
    field_simp [hn]
    linear_combination -st
  · have cp : cubic (cubes (roots g e)) (V i^3)-cubic (cubes V) (V i^3) =
        oriented g e*(V i)^3 :=
      (WholeSquareSpectralNorm.characteristic s p (V i^3)).trans (by rw [←d]; rfl)
    have z : cubic (cubes V) (V i^3)=0 := by fin_cases i <;> simp [cubic,cubes]
    rw [z,sub_zero,cl] at cp
    refine ⟨k*V i/h,div_ne_zero (mul_ne_zero kn (nz i)) hn,?_⟩
    unfold cubic normalized
    field_simp [hn]
    unfold cubic cubes at cp
    rw [br 0,br 1,br 2] at cp
    linear_combination cp

def cardOf (E O : Triple) : ℚ := -4*(pair E-pair O)/(O 2-O 1)^2

theorem affine_card {E O : Triple} {m h : ℚ} (hn : h≠0) (sum : total E=total O) :
    cardOf (affine m h E) (affine m h O) = cardOf E O := by
  have inv : pair (affine m h E)-pair (affine m h O)=h^2*(pair E-pair O) := by
    dsimp [pair,affine,total] at sum ⊢
    linear_combination 2*m*h*sum
  unfold cardOf
  rw [inv,show affine m h O 2-affine m h O 1=h*(O 2-O 1) by dsimp [affine]; ring,mul_pow]
  by_cases on : O 2-O 1=0
  · simp [on]
  · field_simp [hn,on]

theorem grid_card {g : Grid ℤ} (hg : g∈candidates) :
    first g=cardOf (cubes (even g)) (cubes (odd g)) := by
  have d := (physical_equations hg true).2.2
  change pair (cubes (even g))-pair (cubes (odd g))=(SixGaps.gapProduct g:ℚ) at d
  rw [cardOf,d]
  unfold first WholeSquareSpectralDenominator.parameter
  push_cast
  rfl

def eligible (g : Grid ℤ) (β : Triple) (D : ℚ) : Prop :=
  ∃ (e : Bool) (m h k : ℚ), h≠0 ∧ k≠0 ∧ cubes (roots g e)=affine m h β ∧ oriented g e=D*k^3

theorem fixed_menu (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {B : Set Triple} {C : Set ℚ} (fb : B.Finite) (fc : C.Finite)
    (geo : ∀ β∈B, ∀ D∈C, (marks β D).Finite) :
    {g∈candidates | ∃ β∈B, ∃ D∈C, eligible g β D}.Finite := by
  let U := B ∪ ⋃ β∈B, ⋃ D∈C, marks β D
  have fu : U.Finite := fb.union (fb.biUnion (fun β b => fc.biUnion (geo β b)))
  let values := (fun e : Triple × Triple => (cardOf e.1 e.2).den) '' (U ×ˢ U)
  obtain ⟨N,hn⟩ := ((fu.prod fu).image (fun e : Triple × Triple => (cardOf e.1 e.2).den)).bddAbove
  apply (finite_small_denominator G RF SF N).subset
  rintro g ⟨hg,β,hb,D,hd,e,m,h,k,h0,k0,br,cl⟩
  let t := normalized (roots g (!e)) m h
  have ht : t∈marks β D := physical_marks hg h0 k0 br cl
  have tin : t∈U := Or.inr (Set.mem_iUnion₂.mpr ⟨β,hb,Set.mem_iUnion₂.mpr ⟨D,hd,ht⟩⟩)
  have bin : β∈U := Or.inl hb
  have opp : cubes (roots g (!e))=affine m h t := by
    funext i
    dsimp [cubes,affine,t,normalized]
    field_simp [h0]
    ring
  refine ⟨hg,(min_le_left _ _).trans (hn ?_)⟩
  change (first g).den ∈ values
  have ts : total t=total β := ht.1
  cases e
  · change cubes (odd g)=affine m h β at br
    change cubes (even g)=affine m h t at opp
    exact ⟨(t,β),⟨tin,bin⟩,by rw [grid_card hg,opp,br,affine_card h0 ts]⟩
  · change cubes (even g)=affine m h β at br
    change cubes (odd g)=affine m h t at opp
    exact ⟨(β,t),⟨bin,tin⟩,by rw [grid_card hg,br,opp,affine_card h0 ts.symm]⟩

/-- The signed leading coefficients have been divided by the nonzero
leading coefficient of the unique real pole. -/
def polarException : Prop :=
  ∃ (n : ℕ) (poles : I → Finset (Fin n)) (pos : I → Bool) (res : I → ℚ),
    (∀ i, ((poles i).card:ℚ)*res i = if pos i then 1 else -1) ∧
    (∀ p : Fin n, (∑ i, if p∈poles i then res i else 0)=0)

theorem cover_of_polar_data {β : Triple} {D : ℚ} (S : Set ℚ) (fs : S.Finite)
    (cosets : ∀ t∈marks β D, (∃ i, t i∈S) ∨ polarException) : constantCover β D := by
  refine ⟨S,fs,fun t ht => ?_⟩
  rcases cosets t ht with good | ⟨_,poles,pos,res,degree,balance⟩
  · exact good
  · exact (real_pole_balance poles pos res degree balance).elim

theorem finite_one_direction (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {B : Set Triple} {C : Set ℚ} (fb : B.Finite) (fc : C.Finite)
    (dn : ∀ D∈C, D≠0)
    (cover : ∀ β∈B, ∀ D∈C, constantCover β D)
    (fibres : ∀ β∈B, ∀ D∈C, ∀ q, (∀ j, q≠β j) → (fixedFibre β D q).Finite) :
    {g∈candidates | ∃ β∈B, ∃ D∈C, eligible g β D}.Finite :=
  fixed_menu G RF SF fb fc fun β hb D hd =>
    finite_marks (dn D hd) (cover β hb D hd) (fibres β hb D hd)

theorem private_zero_pair {β : Triple} (inj : Function.Injective β) {q : ℚ}
    (away : ∀ i, q≠β i) :
    ∃ i : I, (∀ j, total β-q-β i≠β j) ∧ (∀ j, β i≠total β-q-β j) := by
  classical
  suffices h : ∃ i, ∀ j, total β-q-β i≠β j by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi,fun j eq => hi j (by linarith only [eq])⟩
  by_contra! h
  choose φ hφ using h
  have fi : Function.Injective φ := by
    intro i j ij
    apply inj
    linarith only [hφ i,hφ j,congrArg β ij]
  let σ : Equiv.Perm I := Equiv.ofBijective φ ((Finite.injective_iff_bijective).mp fi)
  obtain ⟨i,hi⟩ := reflection_branch β (total β-q) σ hφ
  exact away i (by linarith only [hi])

#print axioms overlap_diagonal
#print axioms private_zero_pair
#print axioms finite_one_direction
#print axioms cover_of_polar_data
#print axioms affine_card
#print axioms grid_card
#print axioms fixed_menu
#print axioms real_pole_balance
#print axioms reflection_branch
#print axioms private_branch
#print axioms finite_marks
#print axioms physical_equations
#print axioms physical_marks
end OMA.SemiMagicCubes.WholeSquareSpectralOneDirection
