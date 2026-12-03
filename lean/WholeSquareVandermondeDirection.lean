import WholeSquareSpectralOneDirection

/-! A single parity direction and the ratio of the two Vandermondes. -/
namespace OMA.SemiMagicCubes.WholeSquareVandermondeDirection
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection
open WholeSquareSpectralDenominator (first finite_small_denominator)
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def alt {F : Type*} [CommRing F] (u v w : F) := (u-v)*(u-w)*(v-w)
def vand (v : Triple) := alt (v 0) (v 1) (v 2)

theorem affine_vand (m h : ℚ) (v : Triple) : vand (affine m h v)=h^3*vand v := by
  dsimp [vand,alt,affine]
  ring

theorem affine_smooth {F : Type*} [Field F] [CharZero F] {a b k : F}
    (kn : k≠0) (eq : a*b*(a+b)=k) : (2*a+b)*b≠0 ∨ a*(a+2*b)≠0 := by
  by_contra! h
  apply kn
  linear_combination -eq+(a*h.1+b*h.2)/3

theorem at_infinity {F : Type*} [Field F] {a b : F} (nz : a≠0 ∨ b≠0)
    (eq : a*b*(a+b)=0) : (2*a+b)*b≠0 ∨ a*(a+2*b)≠0 := by
  rcases mul_eq_zero.mp eq with h|h
  · rcases mul_eq_zero.mp h with ha|hb
    · subst a
      simp_all
    · subst b
      simp_all
  · have hb : b= -a := by linear_combination h
    subst b
    have an : a≠0 := by simpa using nz
    left
    rw [show 2*a+ -a=a by ring]
    exact mul_ne_zero an (neg_ne_zero.mpr an)

theorem slice_equation {F : Type*} [CommRing F] (u v w : F) :
    (v-w)^3-(3*u-(u+v+w))^2*(v-w)+4*alt u v w=0 := by unfold alt; ring

/-- Rational position of a branch line forbids tangency even at a geometric point. -/
theorem slice_simple {F : Type*} [Field F] [CharZero F] {b c : ℚ} (cn : c≠0)
    {s : F} (eq : s^3-(b:F)^2*s+4*(c:F)=0) : 3*s^2-(b:F)^2≠0 := by
  intro tang
  have B : (b:F)^2=3*s^2 := by linear_combination -tang
  have C : 2*(c:F)=s^3 := by linear_combination (eq-s*tang)/2
  have D : (b:F)^6=108*(c:F)^2 := by
    calc
      _ = ((b:F)^2)^3 := by ring
      _ = (3*s^2)^3 := by rw [B]
      _ = 27*(2*(c:F))^2 := by rw [C]; ring
      _ = _ := by ring
  have d : b^6=108*c^2 := by exact_mod_cast D
  have impossible : IsSquare (3:ℚ) := by
    refine ⟨b^3/(6*c),?_⟩
    field_simp [cn]
    linear_combination -d
  norm_num at impossible

theorem common_third {F : Type*} [CommRing F] {a b c u v w : F}
    (trace : u+v+w=a+b+c) (h : u=a) (k : v=b) :
    w=c ∧ alt u v w=alt a b c := by
  subst u; subst v
  have eq : w=c := by linear_combination trace
  simp [eq]

theorem swap_sign {F : Type*} [CommRing F] (a b c : F) :
    alt a c b= -alt a b c ∧ alt b c a=alt a b c := by
  unfold alt
  constructor <;> ring

theorem at_most_one_order {F : Type*} [Field F] [CharZero F] {a b c k : F}
    (kn : k≠0) (hb : alt a b c=k) : alt a c b≠k := by
  rw [(swap_sign a b c).1,hb]
  intro e
  apply kn
  linear_combination -e/2

theorem tie_overlap {β : Triple} (inj : Function.Injective β) {i j : I}
    (eq : total β-2*β i=β j) : i=j := by
  by_contra h
  have pairs : ∀ i j : I, i≠j → ∃ k : I, k≠i ∧
      ∀ t : Triple, total t=t i+t j+t k := by
    intro i j ij
    have choices : ∀ i j : I, i≠j →
        (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) ∨
        (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by decide
    rcases choices i j ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨2,by decide,fun t => rfl⟩
    · exact ⟨1,by decide,fun t => by unfold total; ring⟩
    · exact ⟨2,by decide,fun t => by unfold total; ring⟩
    · exact ⟨0,by decide,fun t => by unfold total; ring⟩
    · exact ⟨1,by decide,fun t => by unfold total; ring⟩
    · exact ⟨0,by decide,fun t => by unfold total; ring⟩
  obtain ⟨k,ne,tot⟩ := pairs i j h
  exact ne (inj (by linarith only [tot β,eq]))

def rotations {F : Type*} [DecidableEq F] (a b c : F) : Finset (F × F × F) :=
  {(a,b,c),(b,c,a),(c,a,b)}

/-- Every common zero on a nonzero Vandermonde fibre is an ordered
permutation. The sign of the level fixes its orientation. -/
theorem common_zeros {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {a b c k u v w : F} (kn : k≠0) (sum : u+v+w=a+b+c) (level : alt u v w=k) :
    ((u=a ∨ u=b ∨ u=c) ∧ (v=a ∨ v=b ∨ v=c)) ↔
      ((u,v,w)∈rotations a b c ∧ k=alt a b c) ∨
      ((u,v,w)∈rotations a c b ∧ k= -alt a b c) := by
  have uv : u≠v := by rintro rfl; simp [alt] at level; exact kn level.symm
  constructor
  · rintro ⟨hu,hv⟩
    have cases : ((u,v,w)∈rotations a b c) ∨ ((u,v,w)∈rotations a c b) := by
      simp only [rotations,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
      rcases hu with h|h|h <;> rcases hv with j|j|j <;> grind
    rcases cases with perm|perm
    · refine Or.inl ⟨perm,?_⟩
      rw [←level]
      simp only [rotations,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at perm
      rcases perm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold alt <;> ring
    · refine Or.inr ⟨perm,?_⟩
      rw [←level]
      simp only [rotations,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at perm
      rcases perm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold alt <;> ring
  · intro h
    rcases h with ⟨p,_⟩|⟨p,_⟩ <;> simp only [rotations,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq] at p <;> grind

theorem ramified_genera : (3*(2*1-2:ℤ)+2*18=2*19-2) ∧
    (3*(2*1-2:ℤ)+2*12=2*13-2) ∧ (3*(-2:ℤ)+2*6=2*4-2) ∧
    (3*(-2:ℤ)+2*4=2*2-2) := by decide

def locus (β : Triple) (c : ℚ) : Set Triple := {t |
  total t=total β ∧ vand t=c ∧ (∀ i, cubic β (t i)≠0) ∧
  ∀ i j, ∃ r : ℚ, cubic β (t i)=r^3*cubic β (t j)}

theorem to_locus {β t : Triple} {D : ℚ} (dn : D≠0) (ht : t∈marks β D) :
    t∈locus β (vand t) := by
  refine ⟨ht.1,rfl,?_,?_⟩
  · intro i
    obtain ⟨w,hn,e⟩ := ht.2 i
    rw [e]
    exact mul_ne_zero dn (pow_ne_zero _ hn)
  · intro i j
    obtain ⟨w,_,e⟩ := ht.2 i
    obtain ⟨v,vn,f⟩ := ht.2 j
    refine ⟨w/v,?_⟩
    rw [e,f]
    field_simp [vn]

def eligibleAt (g : Grid ℤ) (β : Triple) (r : ℚ) : Prop :=
  ∃ (e : Bool) (m h : ℚ), h≠0 ∧ cubes (roots g e)=affine m h β ∧
    vand (cubes (roots g (!e)))=r*vand (cubes (roots g e))

theorem finite_from_ratio (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    {B : Set Triple} {R : Set ℚ} (fb : B.Finite) (fr : R.Finite)
    (fibre : ∀ β∈B, ∀ r∈R, (locus β (r*vand β)).Finite) :
    {g∈candidates | ∃ β∈B, ∃ r∈R, eligibleAt g β r}.Finite := by
  let U := B ∪ ⋃ β∈B, ⋃ r∈R, locus β (r*vand β)
  have fu : U.Finite := fb.union (fb.biUnion (fun β b => fr.biUnion (fibre β b)))
  let values := (fun e : Triple × Triple => (cardOf e.1 e.2).den) '' (U ×ˢ U)
  obtain ⟨N,hn⟩ := ((fu.prod fu).image (fun e : Triple × Triple => (cardOf e.1 e.2).den)).bddAbove
  apply (finite_small_denominator G RF SF N).subset
  rintro g ⟨hg,β,hb,r,hr,e,m,h,h0,br,vr⟩
  let t := normalized (roots g (!e)) m h
  have dn : oriented g e≠0 := by
    have d : 0<(SixGaps.gapProduct g:ℚ) := by exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1
    cases e <;> simp [oriented,d.ne']
  have ht : t∈marks β (oriented g e) := physical_marks hg h0 one_ne_zero br (by ring)
  have opp : cubes (roots g (!e))=affine m h t := by
    funext i
    dsimp [cubes,affine,t,normalized]
    field_simp [h0]
    ring
  rw [opp,br,affine_vand,affine_vand] at vr
  have tr : vand t=r*vand β := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h0)
    linear_combination vr
  have mem := to_locus dn ht
  rw [tr] at mem
  have tin : t∈U := Or.inr (Set.mem_iUnion₂.mpr ⟨β,hb,Set.mem_iUnion₂.mpr ⟨r,hr,mem⟩⟩)
  have bin : β∈U := Or.inl hb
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

#print axioms affine_vand
#print axioms affine_smooth
#print axioms at_infinity
#print axioms slice_equation
#print axioms slice_simple
#print axioms common_third
#print axioms swap_sign
#print axioms at_most_one_order
#print axioms tie_overlap
#print axioms common_zeros
#print axioms ramified_genera
#print axioms to_locus
#print axioms finite_from_ratio
end OMA.SemiMagicCubes.WholeSquareVandermondeDirection

