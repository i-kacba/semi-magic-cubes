import WholeSquareCornerComplementKummer
import WholeSquareComplementSexticMarks
import WholeSquareFourCubeDescent
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Arithmetic strata for the two corner complement cube classes. -/
namespace OMA.SemiMagicCubes.WholeSquareCornerComplementClasses

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareProjectiveUniform (normalize normalize_mem)
open WholeSquareRectangleTorus (quotient complement complement_iff grid_shape)
open WholeSquareCornerComplementProduct (parameter level physical_range)
open WholeSquareCornerComplementKummer (grid_splits)
open WholeSquareComplementSexticMarks (crossed_tie crossed_fixed)

def CubeClass (c z : ℚ) : Prop := ∃ h : ℚ, z=c*h^3

private theorem class_trans {a b c : ℚ} (h : CubeClass b a) (k : CubeClass c b) : CubeClass c a := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨v*u,by rw [hu,hv]; ring⟩

private theorem class_cancel {a b c : ℚ} (an : a≠0) (h : CubeClass b a) (k : CubeClass c a) :
    CubeClass c b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  have un : u≠0 := by intro z; apply an; simp [hu,z]
  refine ⟨v/u,?_⟩
  field_simp [un]
  linear_combination hv-hu

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)

private theorem complement_positive {x : ℚ} (h : x<1) : 0<1-x^3 :=
  sub_pos.mpr (by simpa using cube_mono h)

theorem no_complement_one {s : ℚ} (sp : 0<s) (ss : s<1) : ¬ CubeClass 1 (1-s^3) := by
  rintro ⟨h,hh⟩
  have hn : h≠0 := by intro z; have := complement_positive ss; simp [hh,z] at this
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) s h 1
    sp.ne' hn one_ne_zero (by linear_combination -hh)

theorem no_complement_two {s : ℚ} (sp : 0<s) (ss : s<1) : ¬ CubeClass 2 (1-s^3) := by
  rintro ⟨h,hh⟩
  have eq : (1:ℚ)^3+(-s)^3=2*h^3 := by linear_combination hh
  rcases CubeProgressions.rational_cube_progression.mp eq with ⟨e,f⟩|⟨e,_⟩
  · linarith
  · have := complement_positive ss
    simp [hh,e] at this

theorem tied_q_classes {s : ℚ} (sp : 0<s) (ss : s<1) :
    ¬CubeClass 1 (level s s) ∧ ¬CubeClass 4 (level s s) := by
  have nz := (complement_positive ss).ne'
  constructor
  · rintro ⟨h,hh⟩
    apply no_complement_one sp ss
    refine ⟨h^2/(1-s^3),?_⟩
    have sq := congrArg (fun x : ℚ => x^2) hh
    unfold level at sq
    field_simp [nz]
    linear_combination sq
  · rintro ⟨h,hh⟩
    apply no_complement_two sp ss
    refine ⟨2*h^2/(1-s^3),?_⟩
    have sq := congrArg (fun x : ℚ => x^2) hh
    unfold level at sq
    field_simp [nz]
    linear_combination sq

theorem tied_complement_class {s c : ℚ} (sn : s≠0) :
    CubeClass c (1-level s s) ↔ CubeClass c (2-s^3) := by
  have f : 1-level s s=s^3*(2-s^3) := by unfold level; ring
  rw [f]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h/s,?_⟩
    field_simp [sn]
    linear_combination e
  · rintro ⟨h,e⟩
    exact ⟨s*h,by rw [e]; ring⟩

theorem tied_one_sub_q_classes {s : ℚ} (sp : 0<s) (ss : s<1) :
    ¬CubeClass 1 (1-level s s) ∧ padicValRat 2 (1-level s s)%3≠2 := by
  have low : 0<2-s^3 := by have := complement_positive ss; linarith
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (tied_complement_class sp.ne').mp h
    have eq : s^3+t^3=2*(1:ℚ)^3 := by linear_combination -ht
    rcases CubeProgressions.rational_cube_progression.mp eq with ⟨e,_⟩|⟨e,_⟩
    · exact ss.ne e
    · exact one_ne_zero e
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have two : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
    have cube : padicValRat 2 (-(s^3))=3*padicValRat 2 s := by
      rw [padicValRat.neg,padicValRat.pow]; rfl
    have ne : padicValRat 2 (2:ℚ) ≠ padicValRat 2 (-(s^3)) := by rw [two,cube]; omega
    have hn : (2:ℚ)+ -(s^3)≠0 := by simpa [←sub_eq_add_neg] using low.ne'
    have m := padicValRat.add_eq_min hn (by norm_num) (neg_ne_zero.mpr (pow_ne_zero _ sp.ne')) ne
    rw [←sub_eq_add_neg,two,cube] at m
    rw [show 1-level s s=s^3*(2-s^3) by unfold level; ring,
      padicValRat.mul (pow_ne_zero _ sp.ne') low.ne',padicValRat.pow,m]
    omega

theorem cube_class_two_order {c z : ℚ} (zn : z≠0) (h : CubeClass c z) :
    padicValRat 2 z%3=padicValRat 2 c%3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u,hu⟩ := h
  have prod : c*u^3≠0 := hu ▸ zn
  rw [hu,padicValRat.mul (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod),padicValRat.pow]
  omega

private theorem tie_parameter {g : Grid ℤ} (hg : g∈candidates)
    (ht : WholeSquareCyclicGrowth.b g=WholeSquareCyclicGrowth.c g) :
    ∃ s : ℚ, 0<s ∧ s<1 ∧ parameter g=level s s := by
  let n := normalize g
  let s := quotient n 2 1
  have hn := normalize_mem hg
  have hp := hn.1.2.1
  have sp : 0<s := div_pos (hp 2 1) (mul_pos (hp 2 0) (hp 0 1))
  obtain ⟨⟨_,_,_,_,bc,lim⟩,_⟩ := grid_shape hn
  have sl : s<1 := cube_mono.lt_iff_lt.mp (by simpa using bc.trans lim)
  have eq := (crossed_fixed (b:=quotient n 1 2) sp).mp ((crossed_tie hg).mpr ht)
  have q : parameter g=level s s := (grid_splits hg).2.trans (by rw [eq])
  exact ⟨s,sp,sl,q⟩

/-- The tied antidiagonal excludes two classes of `Q`, the cube class
of `1-Q`, and all classes with 2-adic order two modulo three. -/
theorem grid_even_tie {g : Grid ℤ} (hg : g∈candidates)
    (ht : WholeSquareCyclicGrowth.b g=WholeSquareCyclicGrowth.c g) :
    ¬CubeClass 1 (parameter g) ∧ ¬CubeClass 4 (parameter g) ∧
      ¬CubeClass 1 (1-parameter g) ∧ padicValRat 2 (1-parameter g)%3≠2 := by
  obtain ⟨s,sp,sl,q⟩ := tie_parameter hg ht
  rw [q]
  exact ⟨(tied_q_classes sp sl).1,(tied_q_classes sp sl).2,
    (tied_one_sub_q_classes sp sl).1,(tied_one_sub_q_classes sp sl).2⟩

/-- The descent for the sum of two cubes eliminates class two on the crossed tie. -/
theorem grid_even_tie_class_two {g : Grid ℤ} (hg : g∈candidates)
    (ht : WholeSquareCyclicGrowth.b g=WholeSquareCyclicGrowth.c g) :
    ¬CubeClass 2 (parameter g) ∧ ¬CubeClass 2 (1-parameter g) := by
  obtain ⟨s,sp,sl,q⟩ := tie_parameter hg ht
  rw [q]
  have noComp {z : ℚ} (zn : z≠0) (zs : z≠1) : ¬CubeClass 4 (1-z^3) := by
    rintro ⟨h,hh⟩
    have hn : h≠0 := by
      intro e
      rw [e] at hh
      apply zs
      exact cube_mono.injective (by norm_num at hh ⊢; linarith)
    exact WholeSquareFourCubeDescent.no_four_rat 1 (-z) h one_ne_zero (neg_ne_zero.mpr zn) hn (by linear_combination hh)
  constructor
  · rintro ⟨h,hh⟩
    apply noComp sp.ne' sl.ne
    refine ⟨h^2/(1-s^3),?_⟩
    have sq := congrArg (fun x : ℚ => x^2) hh
    unfold level at sq
    field_simp [(complement_positive sl).ne']
    linear_combination sq
  · intro h
    obtain ⟨t,ht'⟩ := (tied_complement_class sp.ne').mp h
    have tn : t≠0 := by
      intro e
      have low := complement_positive sl
      rw [e] at ht'
      norm_num at ht'
      linarith
    have t1 : t≠1 := by
      intro e
      have pp := pow_pos sp 3
      rw [e] at ht'
      norm_num at ht'
      linarith
    exact noComp tn t1 ⟨s/2,by linear_combination ht'/2⟩

private theorem class_mul {a b c d : ℚ} (h : CubeClass c a) (k : CubeClass d b) :
    CubeClass (c*d) (a*b) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u*v,by rw [hu,hv]; ring⟩

private theorem force_same {e x y : ℚ} (ne : e≠0) (h : ¬CubeClass 1 (x*y))
    (hx : CubeClass e x) (hy : CubeClass e y ∨ CubeClass e⁻¹ y) : CubeClass e y := by
  rcases hy with hy|hy
  · exact hy
  · have p := class_mul hx hy
    rw [mul_inv_cancel₀ ne] at p
    exact (h p).elim

private theorem common_choice {a b c d e : ℚ} (en : e≠0)
    (ac : ¬CubeClass 1 (a*c)) (ad : ¬CubeClass 1 (a*d)) (bc : ¬CubeClass 1 (b*c))
    (a' : CubeClass e a) (b' : CubeClass e b ∨ CubeClass e⁻¹ b)
    (c' : CubeClass e c ∨ CubeClass e⁻¹ c) (d' : CubeClass e d ∨ CubeClass e⁻¹ d) :
    CubeClass e a ∧ CubeClass e b ∧ CubeClass e c ∧ CubeClass e d := by
  have cv := force_same en ac a' c'
  exact ⟨a',force_same en (by simpa [mul_comm] using bc) cv b',cv,force_same en ad a' d'⟩

private theorem common_product {a b c d e : ℚ}
    (ha : CubeClass e a) (hb : CubeClass e b) (hc : CubeClass e c) (hd : CubeClass e d) :
    CubeClass e (a*b*c*d) := by
  obtain ⟨r,er⟩ := ha
  obtain ⟨s,es⟩ := hb
  obtain ⟨t,et⟩ := hc
  obtain ⟨u,eu⟩ := hd
  exact ⟨e*r*s*t*u,by rw [er,es,et,eu]; ring⟩

/-- With the common scale, a cube class of `Q` in the subgroup
generated by `2` forces the four axis classes to span rank at least two. -/
theorem rank_one_exclusion {a b c d : ℚ} (nz : a*b*c*d≠0)
    (a1 : ¬CubeClass 1 a) (a2 : ¬CubeClass 2 a)
    (ac1 : ¬CubeClass 1 (a*c)) (ad1 : ¬CubeClass 1 (a*d)) (bc1 : ¬CubeClass 1 (b*c))
    (ac2 : ¬CubeClass 2 (a*c))
    (rank : ∃ e : ℚ, e≠0 ∧ (CubeClass e a ∨ CubeClass e⁻¹ a) ∧
      (CubeClass e b ∨ CubeClass e⁻¹ b) ∧ (CubeClass e c ∨ CubeClass e⁻¹ c) ∧
      (CubeClass e d ∨ CubeClass e⁻¹ d)) :
    ¬CubeClass 1 (a*b*c*d) ∧ ¬CubeClass 2 (a*b*c*d) ∧ ¬CubeClass 4 (a*b*c*d) := by
  obtain ⟨e,en,ha,hb,hc,hd⟩ := rank
  have same : ∃ f, CubeClass f a ∧ CubeClass f b ∧ CubeClass f c ∧ CubeClass f d := by
    rcases ha with ha|ha
    · exact ⟨e,common_choice en ac1 ad1 bc1 ha hb hc hd⟩
    · refine ⟨e⁻¹,common_choice (inv_ne_zero en) ac1 ad1 bc1 ha ?_ ?_ ?_⟩
      · simpa only [inv_inv] using hb.symm
      · simpa only [inv_inv] using hc.symm
      · simpa only [inv_inv] using hd.symm
  obtain ⟨f,fa,fb,fc,fd⟩ := same
  have p := common_product fa fb fc fd
  refine ⟨fun h => a1 (class_trans fa (class_cancel nz p h)),
    fun h => a2 (class_trans fa (class_cancel nz p h)),?_⟩
  intro h
  have q := class_cancel nz p h
  obtain ⟨r,hr⟩ := class_trans fa q
  obtain ⟨s,hs⟩ := class_trans fc q
  exact ac2 ⟨2*r*s,by rw [hr,hs]; ring⟩

def axisComplements (g : Grid ℤ) : Fin 4→ℚ :=
  let n := normalize g
  ![complement (n 1 0),complement (n 2 0),complement (n 0 1),complement (n 0 2)]

theorem grid_axis_rank_one {g : Grid ℤ} (hg : g∈candidates)
    (rank : ∃ e : ℚ, e≠0 ∧ ∀ i, CubeClass e (axisComplements g i) ∨ CubeClass e⁻¹ (axisComplements g i)) :
    ¬CubeClass 1 (parameter g) ∧ ¬CubeClass 2 (parameter g) ∧ ¬CubeClass 4 (parameter g) := by
  let n := normalize g
  let a := axisComplements g
  have hn := normalize_mem hg
  have hp := hn.1.2.1
  have fac (i j : Fin 3) :
      1-(quotient n i j)^3=complement (n i 0)*complement (n 0 j) := by
    apply (complement_iff (hp i 0).ne' (hp 0 j).ne').mpr
    simpa [hn.2] using hn.1.2.2.2.2 i j
  have q : parameter g=a 0*a 1*a 2*a 3 := by
    have e := (grid_splits hg).1
    unfold level at e
    rw [fac,fac] at e
    apply e.trans
    change _ = (complement (n 1 0)*complement (n 2 0)) *
      complement (n 0 1) * complement (n 0 2)
    ring
  obtain ⟨⟨_,_,_,bc,cb,lim⟩,_⟩ := grid_shape hn
  have bounds (i j : Fin 3) (lt : (quotient n i j)^3<1) :
      ¬CubeClass 1 (complement (n i 0)*complement (n 0 j)) ∧
      ¬CubeClass 2 (complement (n i 0)*complement (n 0 j)) := by
    rw [←fac]
    have p := div_pos (hp i j) (mul_pos (hp i 0) (hp 0 j))
    have small : quotient n i j<1 := cube_mono.lt_iff_lt.mp (by simpa using lt)
    exact ⟨no_complement_one p small,no_complement_two p small⟩
  have a01 : 1<n 1 0 := hn.2 ▸ hn.1.2.2.2.1 0 (by decide)
  have ai : 0<1/n 1 0 := one_div_pos.mpr (hp 1 0)
  have aj : 1/n 1 0<1 := (div_lt_one (hp 1 0)).mpr a01
  have id : a 0=1-(1/n 1 0)^3 := by
    change complement (n 1 0)=_
    unfold complement
    rw [div_pow,one_pow]
  obtain ⟨e,en,h⟩ := rank
  rw [q]
  exact rank_one_exclusion (q ▸ (physical_range hg).1.ne')
    (id.symm ▸ no_complement_one ai aj) (id.symm ▸ no_complement_two ai aj)
    (bounds 1 1 lim).1 (bounds 1 2 (bc.trans lim)).1 (bounds 2 1 (cb.trans lim)).1 (bounds 1 1 lim).2
    ⟨e,en,h 0,h 1,h 2,h 3⟩

theorem q_cube_seed : level (2/11) (1/2)=(21/22 : ℚ)^3 := by norm_num [level]

theorem one_sub_q_cube_seed : 1-level (1/10) (1/9)=(2/15 : ℚ)^3 := by norm_num [level]

theorem q_cube_fibre {u v w : ℚ} (un : 1-u^3≠0) (h : level u v=w^3) :
    v^3+(1-u^3)⁻¹*w^3=1 := by
  unfold level at h
  field_simp [un]
  linear_combination -h

theorem one_sub_q_cube_fibre {u v w : ℚ} (un : u≠0) (h : 1-level u v=w^3) :
    (w/u)^3-(1-u^3)*(v/u)^3=1 := by
  unfold level at h
  field_simp [un]
  linear_combination -h

section Boundary

open PowerSeries
open WholeSquareCornerComplementKummer (product)
open WholeSquareJointReciprocity (pointed_formal_root)

private noncomputable def smallAxes (c : ℚ) (i : Fin 4) : PowerSeries ℚ :=
  if i=0 then C c*X^4 else if i=1 then X else if i=2 then X^5 else X^2

/-- A rational formal branch through the simultaneous zero of the four
complements carries the full lift and the prescribed class of `Q`. -/
theorem q_boundary_series (c : ℚ) :
    let a := smallAxes c
    product a=C c*(X^4)^3 ∧
      (∀ i, ∃ z : PowerSeries ℚ, z^3=1-a i) ∧
      ∀ i j, ∃ z : PowerSeries ℚ, z^3=1-WholeSquareCornerComplementKummer.cell a i j := by
  let a := smallAxes c
  have zero (i : Fin 4) : constantCoeff (a i)=0 := by
    fin_cases i <;> simp [a,smallAxes]
  have root (f : PowerSeries ℚ) (e : constantCoeff f=0) : ∃ z : PowerSeries ℚ, z^3=1-f := by
    obtain ⟨z,_,hz⟩ := pointed_formal_root (1-f) (by simp [e]) 3 (by decide)
    exact ⟨z,hz⟩
  refine ⟨?_,fun i => root (a i) (zero i),fun i j =>
    root (WholeSquareCornerComplementKummer.cell a i j) (by simp [WholeSquareCornerComplementKummer.cell,zero])⟩
  change C c*X^4*X*X^5*X^2=C c*(X^4)^3
  ring

/-- The parameter `1-Q` has its cube root on the branch with axial
reciprocals `X`, `X^3`, `X^2`, and `X^4`. -/
theorem one_sub_q_boundary_series : ∃ w : PowerSeries ℚ,
    w^3=1-(1-X^3)*(1-X^9)*(1-X^6)*(1-X^12) := by
  let f : PowerSeries ℚ := 1+(1-X^3)*X^6+(1-X^3)*(1-X^9)*X^3+(1-X^3)*(1-X^9)*(1-X^6)*X^9
  obtain ⟨z,_,hz⟩ := pointed_formal_root f (by simp [f]) 3 (by decide)
  refine ⟨X*z,?_⟩
  rw [mul_pow,hz]
  dsimp only [f]
  ring

/-- Distinct axial orders leave a cube leading term in the interior
rectangle ratio. -/
theorem boundary_rectangle_root {m n : ℕ} (h : m<n) : ∃ z : PowerSeries ℚ,
    z^3=X^(3*m)+X^(3*n)-X^(3*(m+n)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have kp : 3*k≠0 := by omega
  have mp : 3*(m+k)≠0 := by omega
  let f : PowerSeries ℚ := 1+X^(3*k)-X^(3*(m+k))
  obtain ⟨z,_,hz⟩ := pointed_formal_root f (by simp [f,zero_pow kp,zero_pow mp]) 3 (by decide)
  refine ⟨X^m*z,?_⟩
  rw [mul_pow,hz,←pow_mul,Nat.mul_comm m 3]
  simp only [f,Nat.mul_add,pow_add]
  ring

end Boundary

#print axioms no_complement_one
#print axioms no_complement_two
#print axioms tied_q_classes
#print axioms tied_complement_class
#print axioms tied_one_sub_q_classes
#print axioms cube_class_two_order
#print axioms grid_even_tie
#print axioms grid_even_tie_class_two
#print axioms rank_one_exclusion
#print axioms grid_axis_rank_one
#print axioms q_cube_seed
#print axioms one_sub_q_cube_seed
#print axioms q_cube_fibre
#print axioms one_sub_q_cube_fibre
#print axioms q_boundary_series
#print axioms one_sub_q_boundary_series
#print axioms boundary_rectangle_root

end OMA.SemiMagicCubes.WholeSquareCornerComplementClasses
