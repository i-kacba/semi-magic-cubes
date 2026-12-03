import WholeSquareIdentityHesse
import WholeSquareParityMordell
import WholeSquareMordellSquareTorsion

/-! Equations for the diagonal cubic cover of the dual Hesse arrangement
and transfer from paired projective score triples to primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareDualHesse

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a b c x y z)
open WholeSquareParityMordell (evenK oddK)
open WholeSquareIdentityHesse (evenKey oddKey TransversalFinite)

section Polynomial

variable {R : Type*} [CommRing R]

def vandermonde (x y z : R) :=
  (x^3-y^3)*(y^3-z^3)*(z^3-x^3)

def cyclicA (x y z : R) := x^2*y+y^2*z+z^2*x
def cyclicB (x y z : R) := x^2*z+x*y^2+y*z^2

theorem fermat_factor (x y z : R) :
    cyclicB x y z ^ 3 - cyclicA x y z ^ 3 = vandermonde x y z := by
  unfold cyclicA cyclicB vandermonde
  ring

theorem pencil_factor (x y z ζ : R) (h : ζ^3=1) :
    (x-ζ*y)*(y-ζ*z)*(z-ζ*x) = -ζ*cyclicA x y z+ζ^2*cyclicB x y z := by
  unfold cyclicA cyclicB
  linear_combination -(x*y*z)*h

theorem torus_bases (x y : R) (hx : x^3=1) (hy : y^3=1) :
    cyclicA x y 1 = x*(1+x*y+(x*y)^2) ∧
      cyclicB x y 1 = y*(1+x*y+(x*y)^2) := by
  unfold cyclicA cyclicB
  constructor
  · linear_combination -y^2*hx
  · linear_combination -x^2*hy

theorem base_jacobian (x y : R) (hx : x^3=1) (hy : y^3=1) :
    (2*x*y+1)^2-(x^2+2*y)*(2*x+y^2) = 3*((x*y)^2-1) := by
  linear_combination -2*hx-2*hy

theorem vandermonde_scale (s x y z : R) :
    vandermonde (s*x) (s*y) (s*z) = s^9*vandermonde x y z := by
  unfold vandermonde
  ring

end Polynomial

/-- The first pencil has affine equation D u³ = t(1−t). -/
theorem pencil_coordinates {D w x y z : ℚ} (hL : z^3-y^3 ≠ 0)
    (h : vandermonde x y z=D*w^3) :
    let L := z^3-y^3
    let t := (x^3-y^3)/L
    let u := -w/L
    D*u^3=t*(1-t) := by
  dsimp only
  unfold vandermonde at h
  field_simp [hL]
  linear_combination h

theorem mordell_coordinates {D u t : ℚ} (h : D*u^3=t*(1-t)) :
    (4*D*(2*t-1))^2 = (-4*D*u)^3+16*D^2 := by
  linear_combination 64*D^2*h

theorem fermat_coordinates {D w x y z : ℚ} (hw : w≠0)
    (h : vandermonde x y z=D*w^3) :
    (cyclicB x y z/w)^3+(-cyclicA x y z/w)^3=D := by
  have f := (fermat_factor x y z).trans h
  field_simp [hw]
  linear_combination f

theorem fermat_weierstrass {D w A B : ℚ} (hn : B-A≠0) (h : B^3-A^3=D*w^3) :
    (36*D*(B+A)/(B-A))^2 = (12*D*w/(B-A))^3-432*D^2 := by
  field_simp [hn]
  linear_combination 1728*D^2*h

/-- The restriction to a branch line has a repeated root only on a
singular member of the Hesse pencil. -/
theorem branch_contact {F : Type*} [Field F] [CharZero F] {l ζ r : F}
    (hζ : ζ^3=1) (h : r^3-l*ζ*r+2=0) (h' : 3*r^2-l*ζ=0) :
    l^3=27 := by
  have hr : r^3=1 := by linear_combination (-1/2:F)*h+(r/2)*h'
  have e : (l*ζ)^3=(3*r^2)^3 := congrArg (fun s : F => s^3) (sub_eq_zero.mp h').symm
  rw [mul_pow,hζ,mul_one,show (3*r^2)^3=27*(r^3)^2 by ring,hr] at e
  simpa using e

def hesse (x y z : ℚ) := (x^3+y^3+z^3)/(x*y*z)

theorem hesse_eq {a b c x y z : ℚ} (h : a^3+b^3+c^3=x^3+y^3+z^3)
    (p : a*b*c=x*y*z) : hesse a b c=hesse x y z := by
  unfold hesse
  rw [h,p]

theorem hesse_gt_three {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hne : x≠y) :
    3<hesse x y z := by
  unfold hesse
  apply (lt_div_iff₀ (show 0<x*y*z by positivity)).mpr
  have hp : 0<(x-y)^2+(y-z)^2+(z-x)^2 := by
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith only [h,sq_nonneg (y-z),sq_nonneg (z-x)]
  nlinarith only [mul_pos (show 0<x+y+z by positivity) hp]

theorem genus_hesse_fibre {g : ℤ} (hurwitz : 2*g-2=3*(2*1-2)+27*(3-1)) :
    g=28 := by omega

theorem excluded_classes {D w x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (dn : D≠0) (hw : w≠0) (h : vandermonde x y z=D*w^3) :
    (¬∃ k : ℚ, D=k^3) ∧ (¬∃ k : ℚ, D=2*k^3) := by
  have ap : 0<cyclicA x y z := by unfold cyclicA; positivity
  have bp : 0<cyclicB x y z := by unfold cyclicB; positivity
  have e := (fermat_factor x y z).trans h
  constructor
  · rintro ⟨k,hk⟩
    have kn : k≠0 := by intro e; exact dn (by simp [hk,e])
    have q : (cyclicB x y z)^3+(-cyclicA x y z)^3=(k*w)^3 := by
      rw [hk] at e
      linear_combination e
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) _ _ _ bp.ne'
      (neg_ne_zero.mpr ap.ne') (mul_ne_zero kn hw) q
  · rintro ⟨k,hk⟩
    have q : (cyclicB x y z)^3+(-cyclicA x y z)^3=2*(k*w)^3 := by
      rw [hk] at e
      linear_combination e
    rcases CubeProgressions.rational_cube_progression.mp q with he|he
    · linarith only [he.1,he.2,ap,bp]
    · have kn : k=0 := (mul_eq_zero.mp he.1).resolve_right hw
      exact dn (by simp [hk,kn])

/-- Every positive off-branch triple supplies an infinite-order point on
the first elliptic factor of its own Vandermonde twist. -/
theorem nontorsion_pencil {D w x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (dn : D≠0) (hw : w≠0) (hL : z^3-y^3≠0) (h : vandermonde x y z=D*w^3) :
    let K := 4*D
    let X := -4*D*(-w/(z^3-y^3))
    let Y := 4*D*(2*((x^3-y^3)/(z^3-y^3))-1)
    ∃ hp : (WholeSquareMordellSquareTorsion.model K).toAffine.Nonsingular X Y,
      ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some X Y hp) := by
  dsimp only
  have hn : 4*D≠0 := mul_ne_zero (by decide) dn
  have nc : ¬∃ k : ℚ, 4*D=k^3 := by
    rintro ⟨k,hk⟩
    exact (excluded_classes hx hy hz dn hw h).2 ⟨k/2,by linear_combination hk/4⟩
  have e := mordell_coordinates (pencil_coordinates hL h)
  have curve : (4*D*(2*((x^3-y^3)/(z^3-y^3))-1))^2 =
      (-4*D*(-w/(z^3-y^3)))^3+(4*D)^2 := by
    linear_combination e
  have hp := WholeSquareMordellSquareTorsion.nonsingular hn curve
  have negD : (-4:ℚ)*D≠0 := mul_ne_zero (by decide) dn
  exact ⟨hp,fun ht =>
    (mul_ne_zero negD (div_ne_zero (neg_ne_zero.mpr hw) hL))
      ((WholeSquareMordellSquareTorsion.affine_torsion_noncube_iff hn nc hp).mp ht).1⟩

def evenV (g : Grid ℤ) := vandermonde (a g : ℚ) (b g : ℚ) (c g : ℚ)
def oddV (g : Grid ℤ) := vandermonde (x g : ℚ) (y g : ℚ) (z g : ℚ)

theorem grid_twists (g : Grid ℤ) :
    evenK g = -4*(SixGaps.gapProduct g : ℚ)*evenV g ∧
      oddK g = 4*(SixGaps.gapProduct g : ℚ)*oddV g := by
  unfold evenK oddK WholeSquareParityMordell.twist WholeSquareParityMordell.coeff
    evenV oddV vandermonde
  constructor <;> ring

theorem grid_hesse {g : Grid ℤ} (hg : g∈candidates) :
    3 < hesse (a g) (b g) (c g) ∧ hesse (a g) (b g) (c g) = hesse (x g) (y g) (z g) := by
  obtain ⟨ap,ax,_,xb,_,xc,_,_,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have ab := ax.trans xb
  have ac := ax.trans xc
  refine ⟨hesse_gt_three (by exact_mod_cast ap) (by exact_mod_cast (ap.trans ab))
    (by exact_mod_cast (ap.trans ac)) (by exact_mod_cast ab.ne), hesse_eq ?_ ?_⟩
  · exact_mod_cast WholeSquareCyclicGrowth.cube_balance hg.1
  · simp only [a,b,c,x,y,z,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid]
    push_cast
    ring

theorem class_transport {K Δ V m d k r : ℚ} (hd : d≠0) (hr : r≠0)
    (hK : K=m*k^3) (hΔ : Δ=d*r^3) (h : K=4*Δ*V ∨ K= -4*Δ*V) :
    ∃ w : ℚ, V=(m/(4*d))*w^3 := by
  rcases h with h|h
  · refine ⟨k/r,?_⟩
    field_simp [hd,hr]
    rw [hK,hΔ] at h
    linear_combination -h
  · refine ⟨-(k/r),?_⟩
    field_simp [hd,hr]
    rw [hK,hΔ] at h
    linear_combination h

def oddShape (g : Grid ℤ) := ((oddKey g).1/(oddKey g).2.2,(oddKey g).2.1/(oddKey g).2.2)

private theorem odd_key_third_pos {g : Grid ℤ} (hg : g∈candidates) : 0<(oddKey g).2.2 := by
  have hp := (WholeSquareProjectiveUniform.normalize_mem hg).1.2.1
  unfold oddKey WholeSquareTwistMenuDescent.evenP WholeSquareTwistMenuDescent.oddP
  exact div_pos (mul_pos (mul_pos (hp _ _) (hp _ _)) (hp _ _))
    (mul_pos (mul_pos (hp _ _) (hp _ _)) (hp _ _))

/-- The independently normalized shapes determine their relative scale. -/
theorem recover_odd_key {g h : Grid ℤ} (hg : g∈candidates) (hh : h∈candidates)
    (ev : evenKey g=evenKey h) (od : oddShape g=oddShape h) : oddKey g=oddKey h := by
  have pg := (WholeSquareIdentityHesse.key_equations hg).2.2.2.1
  have ph := (WholeSquareIdentityHesse.key_equations hh).2.2.2.1
  have nzg := (odd_key_third_pos hg).ne'
  have nzh := (odd_key_third_pos hh).ne'
  have go : (oddKey g).1*(oddKey g).2.1*(oddKey g).2.2 ≠ 0 := by
    rw [pg]
    have he := WholeSquareIdentityHesse.key_equations hg
    exact mul_ne_zero he.1.ne' he.2.1.ne'
  have nshape : (oddShape g).1*(oddShape g).2≠0 :=
    mul_ne_zero (div_ne_zero (fun e => go (by simp [e])) nzg)
      (div_ne_zero (fun e => go (by simp [e])) nzg)
  have p (f : Grid ℤ) (nz : (oddKey f).2.2≠0) :
      (oddShape f).1*(oddShape f).2*(oddKey f).2.2^3 =
        (oddKey f).1*(oddKey f).2.1*(oddKey f).2.2 := by
    unfold oddShape
    field_simp [nz]
  have products : (evenKey g).1*(evenKey g).2=(evenKey h).1*(evenKey h).2 := by rw [ev]
  have eq := (p g nzg).trans (pg.trans (products.trans (ph.symm.trans (p h nzh).symm)))
  rw [←od] at eq
  have q := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective (mul_left_cancel₀ nshape eq)
  apply Prod.ext
  · exact (div_left_inj' nzg).mp (by simpa only [oddShape,←q] using congrArg Prod.fst od)
  · apply Prod.ext
    · exact (div_left_inj' nzg).mp (by simpa only [oddShape,←q] using congrArg Prod.snd od)
    · exact q

theorem finite_from_paired_shapes (fibres : TransversalFinite)
    {O : Set ((ℚ × ℚ) × (ℚ × ℚ))}
    (hO : O.Finite) :
    {g ∈ candidates | (evenKey g,oddShape g)∈O}.Finite := by
  classical
  let F (p : (ℚ × ℚ) × (ℚ × ℚ)) := {g ∈ candidates | (evenKey g,oddShape g)=p}
  have hf (p) : (F p).Finite := by
    by_cases hn : (F p).Nonempty
    · obtain ⟨h,hh,hm⟩ := hn
      apply (fibres (evenKey h) (oddKey h)).subset
      rintro g ⟨hg,hp⟩
      have eq := hp.trans hm.symm
      exact ⟨hg,congrArg Prod.fst eq,recover_odd_key hg hh (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact Set.finite_empty
  apply (hO.biUnion (fun p _ => hf p)).subset
  intro g hg
  exact Set.mem_iUnion₂.mpr ⟨_,hg.2,hg.1,rfl⟩

#print axioms fermat_factor
#print axioms pencil_factor
#print axioms torus_bases
#print axioms base_jacobian
#print axioms vandermonde_scale
#print axioms pencil_coordinates
#print axioms mordell_coordinates
#print axioms fermat_coordinates
#print axioms fermat_weierstrass
#print axioms branch_contact
#print axioms hesse_eq
#print axioms hesse_gt_three
#print axioms genus_hesse_fibre
#print axioms excluded_classes
#print axioms nontorsion_pencil
#print axioms grid_twists
#print axioms grid_hesse
#print axioms class_transport
#print axioms recover_odd_key
#print axioms finite_from_paired_shapes

end OMA.SemiMagicCubes.WholeSquareDualHesse
