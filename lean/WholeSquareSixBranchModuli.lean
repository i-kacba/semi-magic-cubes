import WholeSquareProductShapeGrid
import SixGapProduct

/-! Rosenhain coordinates for the six physical branch points. -/
namespace OMA.SemiMagicCubes.WholeSquareSixBranchModuli

open ResearchClaims
open WholeSquareProductShape (axis Ordered Interior)
open CubeProgressions (CubeValue)
open scoped BigOperators

abbrev I := Fin 3

def P (g : Grid ℤ) (i : I) : ℤ := g i 0^3
def Q (g : Grid ℤ) (j : I) : ℤ := g 0 0^3-g 0 j^3

theorem cross_difference {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    P g i-Q g j=g i j^3 := by
  dsimp [P,Q]
  linarith only [hg.2.2.2.2 i j]

/-- The factor over all pairs from opposite triples in the monic
discriminant. The six remaining pairs are the six axial gaps. -/
theorem cross_discriminant {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i : I, ∏ j : I, (P g i-Q g j)^2) =
      (∏ i : I, ∏ j : I, g i j)^6 := by
  simp_rw [cross_difference hg, ←pow_mul]
  simp only [Finset.prod_pow]

def tripleDisc (a : I → ℤ) : ℤ :=
  (a 1-a 0)^2*(a 2-a 0)^2*(a 2-a 1)^2

def branchDiscriminant (g : Grid ℤ) : ℤ :=
  tripleDisc (P g)*tripleDisc (Q g)*(∏ i : I, ∏ j : I, (P g i-Q g j)^2)

theorem discriminant_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    branchDiscriminant g=(SixGaps.gapProduct g)^2*(∏ i : I, ∏ j : I, g i j)^6 := by
  rw [branchDiscriminant,cross_discriminant hg]
  have first : tripleDisc (P g) = (∏ i : I, SixGaps.gap g i)^2 := by
    rw [Fin.prod_univ_three]
    change ((g 1 0^3-g 0 0^3)^2*(g 2 0^3-g 0 0^3)^2*(g 2 0^3-g 1 0^3)^2) =
      ((g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3))^2
    rw [mul_pow,mul_pow]
  have second : tripleDisc (Q g) = (∏ i : I, SixGaps.gap (SixGaps.transpose g) i)^2 := by
    rw [Fin.prod_univ_three]
    change (((g 0 0^3-g 0 1^3)-(g 0 0^3-g 0 0^3))^2*
      ((g 0 0^3-g 0 2^3)-(g 0 0^3-g 0 0^3))^2*
      ((g 0 0^3-g 0 2^3)-(g 0 0^3-g 0 1^3))^2) =
      ((g 0 1^3-g 0 0^3)*(g 0 2^3-g 0 0^3)*(g 0 2^3-g 0 1^3))^2
    ring
  rw [first,second,SixGaps.gapProduct,mul_pow]

/-- The affine formula for the map sending $a,0,b$ to $0,\infty,1$.
Its three other values are the product shape in Rosenhain coordinates. -/
theorem rosenhain_chart {a b c d e : ℚ}
    (bn : b≠0) (cn : c≠0) (dn : d≠0) (en : e≠0)
    (ab : b≠a) (ad : a≠d) (ae : a≠e) :
    let f := fun t : ℚ => b*(t-a)/((b-a)*t)
    let u := axis a b
    f a=0 ∧ f b=1 ∧ f c=axis a c/u ∧
      f d=1/(u*axis a (a-d)) ∧ f e=1/(u*axis a (a-e)) := by
  dsimp [axis]
  have ba : b-a≠0 := sub_ne_zero.mpr ab
  have ha : a-d≠0 := sub_ne_zero.mpr ad
  have he : a-e≠0 := sub_ne_zero.mpr ae
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> field_simp [bn,cn,dn,en,ba,ha,he] <;> ring

theorem ordered_real_chart {k v w : ℚ} (h : Ordered k v w) :
    0<k ∧ k<1 ∧ 1<1/w ∧ 1/w<1/v := by
  obtain ⟨kp,ku,vp,vw,wu⟩ := h
  have wp := vp.trans vw
  exact ⟨kp,ku,(one_lt_div wp).mpr wu,one_div_lt_one_div_of_lt vp vw⟩

theorem finite_rational_height (C : ℕ) :
    {x : ℚ | x.num.natAbs ≤ C ∧ x.den ≤ C}.Finite := by
  let f := fun x : ℚ => (x.num,x.den)
  have inj : Function.Injective f := by
    intro x y h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    change x.num=y.num at e₁
    change x.den=y.den at e₂
    exact (Rat.num_div_den x).symm.trans (by rw [e₁,e₂,Rat.num_div_den])
  let B := Set.Icc (-(C:ℤ)) (C:ℤ) ×ˢ Set.Iic C
  have bf : B.Finite := (Set.finite_Icc _ _).prod (Set.finite_Iic _)
  apply (bf.preimage inj.injOn).subset
  rintro x ⟨a,b⟩
  have xabs : |x.num|≤(C:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast a
  exact ⟨abs_le.mp xabs,b⟩

/-- The ordinary four-point ratio measured by a grid rectangle. -/
def rectangleRatio {F : Type*} [Field F] (a b c d : F) : F :=
  (a-c)*(b-d)/((a-d)*(b-c))

theorem anchored_ratio {F : Type*} [Field F] {a b c : F} :
    rectangleRatio a b 0 c=a*(b-c)/((a-c)*b) := by
  simp [rectangleRatio]

theorem anchored_cube_iff {a b d : ℚ}
    (hn : a≠0) (hd : a-d≠0) (hb : b≠0)
    (ca : CubeValue a) (cb : CubeValue b) (cd : CubeValue (a-d)) :
    CubeValue (rectangleRatio a b 0 d) ↔ CubeValue (b-d) := by
  obtain ⟨x,ex⟩ := ca
  obtain ⟨y,ey⟩ := cb
  obtain ⟨z,ez⟩ := cd
  rw [anchored_ratio]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r*z*y/x, ?_⟩
    have H := (eq_div_iff (mul_ne_zero hd hb)).mp hr
    rw [div_pow,mul_pow,mul_pow,ex,ey,ez]
    field_simp [hn]
    linear_combination H
  · rintro ⟨r,hr⟩
    refine ⟨x*r/(z*y), ?_⟩
    rw [div_pow,mul_pow,mul_pow,ex,ey,ez,hr]

/-- Projective covariants for the reduction of a marked four-point ratio. -/
def bracket {R : Type*} [CommRing R] (a b : R × R) := a.1*b.2-a.2*b.1

def act {R : Type*} [CommRing R] (x y z w : R) (a : R × R) : R × R :=
  (x*a.1+y*a.2,z*a.1+w*a.2)

theorem bracket_change {R : Type*} [CommRing R] (a b : R × R) (x y z w : R) :
    bracket (act x y z w a) (act x y z w b)=(x*w-y*z)*bracket a b := by
  unfold bracket act
  ring

theorem bracket_plucker {R : Type*} [CommRing R] (a b c d : R × R) :
    bracket a d*bracket b c-bracket a c*bracket b d= -bracket a b*bracket c d := by
  unfold bracket
  ring

def projectiveRatio {F : Type*} [Field F] (a b c d : F × F) :=
  bracket a c*bracket b d/(bracket a d*bracket b c)

theorem projective_change {F : Type*} [Field F] (a b c d : F × F)
    {x y z w : F} (h : x*w-y*z≠0) :
    projectiveRatio (act x y z w a) (act x y z w b) (act x y z w c) (act x y z w d) =
      projectiveRatio a b c d := by
  simp only [projectiveRatio, bracket_change]
  rw [show (x*w-y*z)*bracket a c*((x*w-y*z)*bracket b d) =
      (x*w-y*z)^2*(bracket a c*bracket b d) by ring,
    show (x*w-y*z)*bracket a d*((x*w-y*z)*bracket b c) =
      (x*w-y*z)^2*(bracket a d*bracket b c) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ h)]

/-- On reduction, distinct marked points give cross-ratios outside
$0,1,\infty$, including when one label reduces to infinity. -/
theorem reduced_ratio {F : Type*} [Field F] {a b c d : F × F}
    (ab : bracket a b≠0) (ac : bracket a c≠0) (ad : bracket a d≠0)
    (bc : bracket b c≠0) (bd : bracket b d≠0) (cd : bracket c d≠0) :
    projectiveRatio a b c d≠0 ∧ projectiveRatio a b c d≠1 := by
  have den := mul_ne_zero ad bc
  refine ⟨div_ne_zero (mul_ne_zero ac bd) den, ?_⟩
  intro h
  have eq := (div_eq_iff den).mp h
  have pl := bracket_plucker a b c d
  rw [one_mul] at eq
  rw [eq,sub_self] at pl
  exact (mul_ne_zero (neg_ne_zero.mpr ab) cd) pl.symm

/-- A fixed Rosenhain chart gives one genus-two constraint on the
remaining affine parameter. Its four branch poles are distinct. -/
def fiberRead (k v w h : ℚ) : ℚ :=
  (h-1)*(1-v*h)/((h-k)*(1-w*h))

theorem fiber_cube {k v w h : ℚ}
    (_ord : Ordered k v w) (range : WholeSquareProductShape.InRange v w h)
    (b : WholeSquareProductShape.Boundary k v w h) :
    CubeValue (fiberRead k v w h) := by
  obtain ⟨⟨a,ha⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := b
  have hn : h≠0 := by have := range.1; linarith
  refine ⟨a*d/(c*e),?_⟩
  rw [div_pow,mul_pow,mul_pow,ha,hc,hd,he]
  have r : 1-1/h=(h-1)/h := by field_simp
  have q : 1-k/h=(h-k)/h := by field_simp
  rw [r,q,mul_comm h v,mul_comm h w]
  unfold fiberRead
  calc
    (h-1)/h*(1-v*h)/((h-k)/h*(1-w*h)) =
        (((h-1)*(1-v*h))/h)/(((h-k)*(1-w*h))/h) := by ring
    _ = _ := div_div_div_cancel_right₀ hn _ _

theorem finite_boundary {k v w : ℚ} (ord : Ordered k v w)
    (finite : {h : ℚ | CubeValue (fiberRead k v w h)}.Finite) :
    {h : ℚ | WholeSquareProductShape.InRange v w h ∧
      WholeSquareProductShape.Boundary k v w h}.Finite := by
  apply finite.subset
  rintro h ⟨hr,hb⟩
  exact fiber_cube ord hr hb

#print axioms cross_difference
#print axioms cross_discriminant
#print axioms discriminant_factor
#print axioms rosenhain_chart
#print axioms ordered_real_chart
#print axioms finite_rational_height
#print axioms anchored_ratio
#print axioms anchored_cube_iff
#print axioms bracket_change
#print axioms bracket_plucker
#print axioms projective_change
#print axioms reduced_ratio
#print axioms fiber_cube
#print axioms finite_boundary

end OMA.SemiMagicCubes.WholeSquareSixBranchModuli
