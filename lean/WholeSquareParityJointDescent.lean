import WholeSquareParityMordell
import WholeSquareTwistMenuDescent

/-! The two parity Mordell curves have a common 3-isogeny descent class. -/
namespace OMA.SemiMagicCubes.WholeSquareParityJointDescent
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform
open WholeSquareTwistMenuDescent (evenP oddP edge relative cr cross_formula cross_iff edge_nonzero)
open WholeSquareParityMordell (coeff twist evenK oddK)
open WholeSquareCyclicGrowth (a b c x y z)

/-- The representative of the cubic descent class at a nonzero mark. -/
def mark (p q J t : ℚ) : ℚ := coeff p q J*(2*p*q/t-p-q)-twist p q J

theorem mark_factor {p q J t : ℚ} (tn : t ≠ 0) :
    mark p q J t = (-2*coeff p q J*p)*((t-q)/t) := by
  unfold mark twist
  field_simp [tn]
  ring

theorem mark_ratio {p q J t u : ℚ} (tn : t ≠ 0) (un : u ≠ 0)
    (cn : coeff p q J ≠ 0) (pn : p ≠ 0) (tq : t-q ≠ 0) :
    mark p q J u / mark p q J t = (u-q)*t/(u*(t-q)) := by
  rw [mark_factor un,mark_factor tn]
  field_simp [tn,un,cn,pn,tq]

private def eCube (g : Grid ℤ) (r : Fin 3) : ℚ := (![a g,c g,b g] r : ℤ)^3
private def oCube (g : Grid ℤ) (j : Fin 3) : ℚ := (![y g,x g,z g] j : ℤ)^3
private def scale (g : Grid ℤ) : ℚ := (g 0 0 : ℚ)^9

private theorem scale_ne {g : Grid ℤ} (hg : g ∈ candidates) : scale g ≠ 0 := by
  exact pow_ne_zero _ (by exact_mod_cast (hg.1.2.1 0 0).ne')

private theorem physical_edge {g : Grid ℤ} (hg : g ∈ candidates) (r j : Fin 3) :
    edge (normalize g) r j = (oCube g j-eCube g r)/scale g := by
  have nz : (g 0 0 : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 0 0).ne'
  fin_cases r <;> fin_cases j <;>
    simp [edge,evenP,oddP,WholeSquareProjectiveUniform.normalize,eCube,oCube,scale,a,b,c,x,y,z,
      WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid,
      show (-1 : Fin 3) = 2 by decide, show (-2 : Fin 3) = 1 by decide] <;>
    field_simp [nz]

private theorem physical_edge_ne {g : Grid ℤ} (hg : g ∈ candidates) (r j : Fin 3) :
    oCube g j-eCube g r ≠ 0 := by
  have h := edge_nonzero (normalize_mem hg) r j
  rwa [physical_edge hg, div_ne_zero_iff, and_iff_left (scale_ne hg)] at h

private def ep (g : Grid ℤ) := eCube g 2-eCube g 0
private def eq (g : Grid ℤ) := eCube g 1-eCube g 0
private def op (g : Grid ℤ) := oCube g 1-oCube g 2
private def oq (g : Grid ℤ) := oCube g 0-oCube g 2
private def discr (g : Grid ℤ) : ℚ := SixGaps.gapProduct g

def evenMark (g : Grid ℤ) (j : Fin 3) : ℚ :=
  mark (ep g) (eq g) (discr g) (oCube g j-eCube g 0)

def oddMark (g : Grid ℤ) (i : Fin 3) : ℚ :=
  mark (op g) (oq g) (-discr g) (eCube g i-oCube g 2)

private theorem parameters_ne {g : Grid ℤ} (hg : g ∈ candidates) :
    ep g ≠ 0 ∧ eq g ≠ 0 ∧ op g ≠ 0 ∧ oq g ≠ 0 ∧ discr g ≠ 0 := by
  obtain ⟨_,ax,_,xb,yb,xc,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have lift {u v : ℤ} (h : u < v) : (u : ℚ) < v := by exact_mod_cast h
  have m := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have h : 0 < (SixGaps.gapProduct g : ℚ) := by
    exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1
  exact ⟨(sub_pos.mpr (m (lift (ax.trans xb)))).ne',
    (sub_pos.mpr (m (lift (ax.trans xc)))).ne',
    (sub_neg.mpr (m (lift (xb.trans bz)))).ne,
    (sub_neg.mpr (m (lift (yb.trans bz)))).ne, h.ne'⟩

theorem marked_ratios {g : Grid ℤ} (hg : g ∈ candidates) :
    evenMark g 1 / evenMark g 0 = cr (edge (normalize g)) 0 0 ∧
    oddMark g 1 / oddMark g 0 = cr (edge (normalize g)) 0 2 := by
  let d := normalize g
  have sn := scale_ne hg
  have nz := physical_edge_ne hg
  have ⟨epn,eqn,opn,oqn,jn⟩ := parameters_ne hg
  have four : (4 : ℚ) ≠ 0 := by norm_num
  have ec : coeff (ep g) (eq g) (discr g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four epn) eqn) jn
  have oc : coeff (op g) (oq g) (-discr g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four opn) oqn) (neg_ne_zero.mpr jn)
  have en : (oCube g 0-eCube g 0)-eq g ≠ 0 := by
    rw [show (oCube g 0-eCube g 0)-eq g = oCube g 0-eCube g 1 by unfold eq; ring]
    exact nz 1 0
  have on : (eCube g 0-oCube g 2)-oq g ≠ 0 := by
    rw [show (eCube g 0-oCube g 2)-oq g = -(oCube g 0-eCube g 0) by unfold oq; ring]
    exact neg_ne_zero.mpr (nz 0 0)
  constructor
  · unfold evenMark
    rw [mark_ratio (nz 0 0) (nz 0 1) ec epn en]
    change _ = edge d 0 0*edge d 1 1/(edge d 0 1*edge d 1 0)
    dsimp only [d]
    simp only [physical_edge hg]
    unfold eq
    field_simp [sn,nz]
    ring
  · unfold oddMark
    have os (i : Fin 3) : eCube g i-oCube g 2 ≠ 0 := sub_ne_zero.mpr
      (sub_ne_zero.mp (nz i 2)).symm
    rw [mark_ratio (os 0) (os 1) oc opn on]
    change _ = edge d 0 2*edge d 1 0/(edge d 0 0*edge d 1 2)
    dsimp only [d]
    simp only [physical_edge hg]
    unfold oq
    have a0 : eCube g 0-oCube g 0 ≠ 0 := sub_ne_zero.mpr
      (sub_ne_zero.mp (nz 0 0)).symm
    rw [show eCube g 0-oCube g 2-(oCube g 0-oCube g 2)=eCube g 0-oCube g 0 by ring]
    field_simp [sn,nz,os,a0]
    ring

theorem common_class {g : Grid ℤ} (hg : g ∈ candidates) :
    (∃ h : ℚ, evenMark g 1 / evenMark g 0 = relative (normalize g)*h^3) ∧
    (∃ h : ℚ, oddMark g 1 / oddMark g 0 = relative (normalize g)*h^3) := by
  rw [(marked_ratios hg).1,(marked_ratios hg).2]
  exact ⟨⟨_,cross_formula (normalize_mem hg) 0 0⟩,
    ⟨_,cross_formula (normalize_mem hg) 0 2⟩⟩

theorem tie_forces_cube {g : Grid ℤ} (hg : g ∈ candidates)
    (tie : b g = c g ∨ x g = y g) : WholeSquareTwistMenuDescent.Cube (relative (normalize g)) := by
  let d := normalize g
  have nz := edge_nonzero (normalize_mem hg)
  have one (u v : ℚ) (un : u ≠ 0) (vn : v ≠ 0) : u*v/(v*u) = 1 := by
    rw [mul_comm v u,div_self (mul_ne_zero un vn)]
  rcases tie with he|ho
  · apply (cross_iff (normalize_mem hg) 1 0).mp
    have rows (j : Fin 3) : edge d 1 j = edge d 2 j := by
      dsimp only [d]
      rw [physical_edge hg, physical_edge hg]
      simp [eCube,he]
    have h : cr (edge d) 1 0 = 1 := by
      change edge d 1 0*edge d 2 1/(edge d 1 1*edge d 2 0) = 1
      rw [←rows 0,←rows 1]
      exact one _ _ (nz 1 0) (nz 1 1)
    exact ⟨1,by simpa using h⟩
  · apply (cross_iff (normalize_mem hg) 0 0).mp
    have cols (i : Fin 3) : edge d i 0 = edge d i 1 := by
      dsimp only [d]
      rw [physical_edge hg, physical_edge hg]
      simp [oCube,ho]
    have h : cr (edge d) 0 0 = 1 := by
      change edge d 0 0*edge d 1 1/(edge d 0 1*edge d 1 0) = 1
      rw [←cols 0,←cols 1]
      exact div_self (mul_ne_zero (nz 0 0) (nz 1 0))
    exact ⟨1,by simpa using h⟩

/-- In the translated equation the first factor is the chosen descent mark. -/
theorem mark_curve {p q J t s : ℚ} (tn : t ≠ 0)
    (ev : t*(t-p)*(t-q) = J*s^3) :
    mark p q J t*(mark p q J t+2*twist p q J) = (coeff p q J*(s/t))^3 := by
  unfold mark
  linear_combination WholeSquareParityMordell.mordell_point tn ev

private theorem mark_point {p q J t s : ℚ} (tn : t ≠ 0) (sn : s ≠ 0)
    (cn : coeff p q J ≠ 0) (ev : t*(t-p)*(t-q) = J*s^3) :
    mark p q J t ≠ 0 ∧ mark p q J t+2*twist p q J ≠ 0 ∧
      ∃ X : ℚ, mark p q J t*(mark p q J t+2*twist p q J) = X^3 := by
  have e := mark_curve tn ev
  have hn := pow_ne_zero 3 (mul_ne_zero cn (div_ne_zero sn tn))
  have nz : mark p q J t*(mark p q J t+2*twist p q J) ≠ 0 := by rwa [e]
  obtain ⟨m,n⟩ := mul_ne_zero_iff.mp nz
  exact ⟨m,n,_,e⟩

theorem grid_mark_points {g : Grid ℤ} (hg : g ∈ candidates) (j : Fin 3) :
    (evenMark g j ≠ 0 ∧ evenMark g j+2*evenK g ≠ 0 ∧
      ∃ X : ℚ, evenMark g j*(evenMark g j+2*evenK g) = X^3) ∧
    (oddMark g j ≠ 0 ∧ oddMark g j+2*oddK g ≠ 0 ∧
      ∃ X : ℚ, oddMark g j*(oddMark g j+2*oddK g) = X^3) := by
  let eRoot (i : Fin 3) : ℚ := (![a g,c g,b g] i : ℤ)
  let oRoot (i : Fin 3) : ℚ := (![y g,x g,z g] i : ℤ)
  have nz := physical_edge_ne hg
  obtain ⟨epn,eqn,opn,oqn,jn⟩ := parameters_ne hg
  have four : (4 : ℚ) ≠ 0 := by norm_num
  have ec : coeff (ep g) (eq g) (discr g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four epn) eqn) jn
  have oc : coeff (op g) (oq g) (-discr g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero four opn) oqn) (neg_ne_zero.mpr jn)
  have pn (i j : Fin 3) : (g i j : ℚ) ≠ 0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  have en : eRoot j ≠ 0 := by
    fin_cases j <;>
      simp [eRoot,a,b,c,WholeSquareCanonicalCyclic.cycle,WholeSquareCanonicalCyclic.trGrid,
        pn]
  have on : oRoot j ≠ 0 := by fin_cases j <;> simp [oRoot,x,y,z,pn]
  have es : twist (ep g) (eq g) (discr g) = evenK g := rfl
  have os : twist (op g) (oq g) (-discr g) = oddK g := rfl
  constructor
  · rw [←es]
    apply mark_point (nz 0 j) on ec
    fin_cases j
    · have h := WholeSquareParityMordell.evaluation hg true 1
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,ep,eq,discr,oRoot]
      linear_combination h
    · have h := WholeSquareParityMordell.evaluation hg true 0
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,ep,eq,discr,oRoot]
      linear_combination h
    · have h := WholeSquareParityMordell.evaluation hg true 2
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,ep,eq,discr,oRoot]
      linear_combination h
  · rw [←os]
    have tn : eCube g j-oCube g 2 ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (nz j 2)).symm
    apply mark_point tn en oc
    fin_cases j
    · have h := WholeSquareParityMordell.evaluation hg false 0
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,op,oq,discr,eRoot]
      linear_combination h
    · have h := WholeSquareParityMordell.evaluation hg false 2
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,op,oq,discr,eRoot]
      linear_combination h
    · have h := WholeSquareParityMordell.evaluation hg false 1
      simp [WholeSquareSpectralOneDirection.cubic,WholeSquareSpectralOneDirection.cubes,
        WholeSquareSpectralOneDirection.roots,WholeSquareSpectralOneDirection.even,
        WholeSquareSpectralOneDirection.odd,WholeSquareSpectralOneDirection.oriented] at h
      simp [oCube,eCube,op,oq,discr,eRoot]
      linear_combination h

theorem valuation_of_neutral_twist {p : ℕ} [Fact p.Prime] {m h X : ℚ}
    (mn : m ≠ 0) (an : m+h ≠ 0) (e : m*(m+h) = X^3)
    (hv : padicValRat p h % 3 = 0) : padicValRat p m % 3 = 0 := by
  have sum := congrArg (padicValRat p) e
  rw [padicValRat.mul mn an,padicValRat.pow] at sum
  by_cases hn : h = 0
  · simp [hn] at sum
    omega
  rcases lt_trichotomy (padicValRat p m) (padicValRat p h) with l | q | l
  · rw [padicValRat.add_eq_of_lt an mn hn l] at sum
    omega
  · omega
  · rw [padicValRat.add_eq_min an mn hn l.ne',min_eq_right l.le] at sum
    omega

theorem common_valuation_support {g : Grid ℤ} (hg : g ∈ candidates)
    {p : ℕ} [Fact p.Prime] (hr : padicValRat p (relative (normalize g)) % 3 ≠ 0) :
    padicValRat p (2*evenK g) % 3 ≠ 0 ∧ padicValRat p (2*oddK g) % 3 ≠ 0 := by
  have gg0 := grid_mark_points hg 0
  have gg1 := grid_mark_points hg 1
  have support {m n h : ℚ} (u : m ≠ 0 ∧ m+h ≠ 0 ∧ ∃ X : ℚ, m*(m+h) = X^3)
      (v : n ≠ 0 ∧ n+h ≠ 0 ∧ ∃ X : ℚ, n*(n+h) = X^3)
      (cc : ∃ k : ℚ, n/m = relative (normalize g)*k^3) :
      padicValRat p h % 3 ≠ 0 := by
    rintro hh
    obtain ⟨mn,an,X,x⟩ := u
    obtain ⟨nn,bn,Y,y⟩ := v
    obtain ⟨k,c⟩ := cc
    have product : relative (normalize g)*k^3 ≠ 0 := by
      rw [←c]
      exact div_ne_zero nn mn
    obtain ⟨rn,kpn⟩ := mul_ne_zero_iff.mp product
    have cv := congrArg (padicValRat p) c
    rw [padicValRat.div nn mn,padicValRat.mul rn kpn,padicValRat.pow] at cv
    have u := valuation_of_neutral_twist mn an x hh
    have v := valuation_of_neutral_twist nn bn y hh
    omega
  exact ⟨support gg0.1 gg1.1 (common_class hg).1,
    support gg0.2 gg1.2 (common_class hg).2⟩

#print axioms mark_factor
#print axioms marked_ratios
#print axioms common_class
#print axioms tie_forces_cube
#print axioms mark_curve
#print axioms grid_mark_points
#print axioms valuation_of_neutral_twist
#print axioms common_valuation_support
end OMA.SemiMagicCubes.WholeSquareParityJointDescent
