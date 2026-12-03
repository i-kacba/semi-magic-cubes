import WholeSquareTieTorus

/-! The two geometric inputs on a fixed elliptic twist are a finite coset cover
with a constant projection or a flex triangle, and the genus-four fibres. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorus

def equations (D : ℚ) (v w : Three) :=
  (∀ i, 0<v i ∧ w i≠0 ∧ v i^3+D*(w i)^2=1) ∧
  w 0+w 1+w 2+D*w 0*w 1*w 2=0

def flexTriangle (v : Three) := ∃ i j k, v j+v k = -4/(v i)^2

/-- Finite rational cosets and the divisor argument supply this cover. -/
def projectionCover (D : ℚ) := ∃ A : Set ℚ, A.Finite ∧
  ∀ (v w : Three), equations D v w → (∃ i, w i ∈ A) ∨ flexTriangle v

/-- Ordinates on the triple cover of the second elliptic curve in a
fixed nonexceptional first ordinate. -/
def ordinateFibre (D a : ℚ) : Set ℚ :=
  {b | ∃ x z : ℚ, x^3=1-D*b^2 ∧ z^3=1+D*a*b}

theorem pair_cube {D a b c x y z : ℚ} (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (hx : x^3=1-D*a^2) (hy : y^3=1-D*b^2) (hz : z^3=1-D*c^2)
    (rel : a+b+c+D*a*b*c=0) :
    ∃ h : ℚ, h^3=1+D*a*b := by
  let U := 1+D*a*b
  let t := x*y/z
  have eq : z^3*U^2=(x*y)^3 := by
    rw [mul_pow,hz,hx,hy]
    dsimp [U]
    linear_combination D*(a+b-c*(1+D*a*b))*rel
  have tn : t≠0 := div_ne_zero (mul_ne_zero xn yn) zn
  have lift : t^3=U^2 := by
    dsimp [t]
    rw [div_pow,div_eq_iff (pow_ne_zero _ zn)]
    linear_combination -eq
  have un : U≠0 := by
    intro zero
    rw [zero,zero_pow (by decide)] at lift
    exact (pow_ne_zero _ tn) lift
  refine ⟨U/t,?_⟩
  rw [div_pow,lift]
  field_simp [un]
  ring

private theorem fixed_pair {D : ℚ} {v w : Three} (h : equations D v w) {i j : Fin 3}
    (ij : i≠j) : w j∈ordinateFibre D (w i) := by
  have spare : ∀ i j : Fin 3, ∃ k : Fin 3, k≠i ∧ k≠j := by decide
  obtain ⟨k,ki,kj⟩ := spare i j
  have rel : w i+w j+w k+D*w i*w j*w k=0 := by
    have H := h.2
    have cases3 (n : Fin 3) : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      rcases cases3 k with rfl|rfl|rfl <;> first | contradiction | linear_combination H
  have eq (n) : v n^3=1-D*(w n)^2 := by linarith only [(h.1 n).2.2]
  obtain ⟨t,ht⟩ := pair_cube (h.1 i).1.ne' (h.1 j).1.ne' (h.1 k).1.ne'
    (eq i) (eq j) (eq k) rel
  exact ⟨_,_,eq j,ht⟩

/-- A fixed first ordinate gives a genus-four curve, with the three private
simple branch points above b=-1/(Da). Their x-coordinates are nonzero. -/
theorem private_branch {D a : ℚ} (dn : D≠0) (an : a≠0) (good : 1-D*a^2≠0) :
    1+D*a*(-1/(D*a))=0 ∧ 1-D*(-1/(D*a))^2≠0 := by
  constructor
  · field_simp [dn,an]
    ring
  · intro h
    apply good
    field_simp [dn,an] at h
    linear_combination -h

/-- The cover and one fixed-fibre Faltings input imply finiteness of the
actual positive abscissa triples. None of their coordinates can lie in
a full three-flex orbit. -/
theorem finite_locus {D : ℚ} (cover : projectionCover D)
    (fibres : ∀ a : ℚ, a≠0 → 1-D*a^2≠0 → (ordinateFibre D a).Finite) :
    (locus D).Finite := by
  obtain ⟨A,fa,cover⟩ := cover
  let S := {a∈A | a≠0 ∧ 1-D*a^2≠0}
  have fs : S.Finite := fa.subset fun _ h => h.1
  let W := A ∪ ⋃ a∈S, ordinateFibre D a
  have fw : W.Finite := fa.union (fs.biUnion fun a ha => fibres a ha.2.1 ha.2.2)
  let V := (fun x : ℚ => x^3) ⁻¹' ((fun w : ℚ => 1-D*w^2) '' W)
  have fv : V.Finite := (fw.image _).preimage
    (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective.injOn
  apply (Set.Finite.pi' (fun _ : Fin 3 => fv)).subset
  rintro v ⟨w,h⟩
  obtain ⟨i,hi⟩ | ⟨i,j,k,bad⟩ := cover v w h
  · have eq (j) : v j^3=1-D*(w j)^2 := by linarith only [(h.1 j).2.2]
    have wi : w i∈S := ⟨hi,(h.1 i).2.1,eq i ▸ pow_ne_zero 3 (h.1 i).1.ne'⟩
    intro j
    refine ⟨w j,?_,(eq j).symm⟩
    by_cases same : i=j
    · exact Or.inl (same ▸ hi)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_,wi,fixed_pair h same⟩)
  · exact False.elim (positive_excludes_orbit (h.1 i).1 (h.1 j).1 (h.1 k).1 bad)

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (SplitCover SexticFiniteness InMenu)
open WholeSquareMixedCubicMarks (Flags count)
open WholeSquareMixedCubicGrid (marked)
open WholeSquareMixedCubicBlock (EllipticCosetPairing)
open WholeSquareMixedCubicBlockFour (OrdinateCosetPairing)
open WholeSquareMixedCubicStars (StarCosetPairing OffTies)
open WholeSquareFourMixedInvariant (scoreInvariant)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

/-- A sufficient criterion for a uniform bound on one axial gap of
every primitive grid. The square-class alternative on a tie requires
no marked cubic classes at all. The menus are shared by all grids. -/
theorem global_gap (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (B : OrdinateCosetPairing) (G : StarCosetPairing) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T U S : Set ℚ} (ft : T.Finite) (tp : ∀ t∈T, 0<t)
    (fu : U.Finite) (up : ∀ u∈U, 0<u) (fs : S.Finite)
    (geo : ∀ D ∈ S, ∀ d ∈ ({D,-D} : Set ℚ), projectionCover d ∧
      ∀ a : ℚ, a≠0 → 1-d*a^2≠0 → (ordinateFibre d a).Finite)
    (cover : ∀ g∈candidates, (Tied g ∧ ∃ D∈S,squareClass g D) ∨
      ∃ f : Flags, marked T g f ∧ 4≤count f ∧
        (OffTies g ∨ InMenu U (scoreInvariant g) ∨ 5≤count f)) :
    ∃ B : ℤ, ∀ g∈candidates, ∃ H, Axial g H ∧ H≤B := by
  apply finite_iff_bounded_gap.mp
  have one {D d : ℚ} (ds : D∈S) (mem : d∈({D,-D} : Set ℚ)) : (locus d).Finite :=
    finite_locus (geo D ds d mem).1 (geo D ds d mem).2
  have ties := finite_tied RF SF fs fun D ds => ⟨one ds (by simp),one ds (by simp)⟩
  have other := WholeSquareFourMixedInvariant.finite_four C F E B G RF SF ft tp fu up
  exact (ties.union other).subset fun g hg => (cover g hg).elim
    (fun h => Or.inl ⟨hg,h⟩) (fun h => Or.inr ⟨hg,h⟩)

/-- Normalizing the repeated score to one gives a symmetric test for
the three opposite ratios. Their product is then the remaining score. -/
theorem reciprocal_iff {p q r : ℚ} (p1 : 1-p^3≠0) (q1 : 1-q^3≠0) (r1 : 1-r^3≠0) :
    1/(1-p^3)+1/(1-q^3)+1/(1-r^3)=1 ↔
      (p*q*r)^3+1+1=p^3+q^3+r^3 := by
  constructor
  · intro h
    field_simp [p1,q1,r1] at h
    linear_combination h
  · intro h
    field_simp [p1,q1,r1]
    linear_combination h

#print axioms reciprocal_iff

#print axioms global_gap

#print axioms pair_cube
#print axioms private_branch
#print axioms finite_locus
end OMA.SemiMagicCubes.WholeSquareTieTorus

