import WholeSquareRectangleContents
import WholeSquareRarityCornerDefect
import WholeSquareHeronPairCriterion
import WholeSquareSimultaneousPell

/-! Divisor catalogues for small mixed root deficits, and a cube-sum
reading of the Heron pair. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityResidualShapes

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareLocalGapContent (Corners)
open WholeSquareNineCornerCharts (left right pairIndex)
open WholeSquareRectangleContents (I height rectangleKey Key Mark)
open scoped BigOperators

def endDefect (d s : ℤ) := s*(3*d^2+3*d*s+s^2)

theorem deficit_factor (x : Corners) :
    3*(x.b-x.a)*(x.c-x.a)*(x.a+x.d+x.mixed) =
      endDefect x.d x.mixed + (x.a^3+x.d^3-x.b^3-x.c^3) := by
  unfold endDefect Corners.mixed
  ring

theorem divisor_label (x : Corners) :
    x.a+x.d+x.mixed ∣ endDefect x.d x.mixed +
      (x.a^3+x.d^3-x.b^3-x.c^3) :=
  ⟨3*(x.b-x.a)*(x.c-x.a),by rw [←deficit_factor]; ring⟩

theorem endDefect_pos_of_window {d s t : ℤ} (dp : 0<d) (sp : 0<s)
    (w : |t|<3*d^2) : 0<endDefect d s+t := by
  have s1 : (1 : ℤ) ≤ s := by omega
  have lower : (3*d^2) ≤ s*(3*d^2+3*d*s+s^2) := by
    calc
      _ ≤ 3*d^2+3*d*s+s^2 := by
        nlinarith only [show 0≤3*d*s by positivity,sq_nonneg s]
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right s1
          (show 0≤3*d^2+3*d*s+s^2 by positivity)
  have tn := (abs_lt.mp w).1
  unfold endDefect
  omega

/-- A canonical rectangle with both opposite steps positive. The order of
the middle roots can be exchanged at a cost of two in enumeration. -/
def canonical (x : Corners) : Prop :=
  0<x.a ∧ x.a<x.b ∧ x.b≤x.c ∧ x.c<x.d

theorem label_inj {x y : Corners} (hx : canonical x) (hy : canonical y)
    (hd : x.d=y.d) (hs : x.mixed=y.mixed)
    (ht : x.a^3+x.d^3-x.b^3-x.c^3=y.a^3+y.d^3-y.b^3-y.c^3)
    (hu : x.a+x.d+x.mixed=y.a+y.d+y.mixed) : x=y := by
  have ha : x.a=y.a := by linarith
  have sum : x.b+x.c=y.b+y.c := by
    unfold Corners.mixed at hu
    linarith only [hu]
  have p := deficit_factor x
  have q := deficit_factor y
  have nz : 3*(x.a+x.d+x.mixed) ≠ 0 := by
    have e : x.a+x.d+x.mixed=x.b+x.c := by unfold Corners.mixed; ring
    rw [e]
    have b : 0<x.b := hx.1.trans hx.2.1
    have c : 0<x.c := b.trans_le hx.2.2.1
    positivity
  have prod : (x.b-x.a)*(x.c-x.a)=(y.b-y.a)*(y.c-y.a) := by
    apply mul_left_cancel₀ nz
    calc
      _ = endDefect x.d x.mixed + (x.a^3+x.d^3-x.b^3-x.c^3) := by
        linear_combination p
      _ = endDefect y.d y.mixed + (y.a^3+y.d^3-y.b^3-y.c^3) := by rw [ht,hd,hs]
      _ = _ := by rw [hu]; linear_combination -q
  have bp : x.b*x.c=y.b*y.c := by
    rw [←ha] at prod
    linear_combination prod + x.a*sum
  have either : (x.b-y.b)*(x.b-y.c)=0 := by
    linear_combination x.b*sum - bp
  have be : x.b=y.b := by
    rcases mul_eq_zero.mp either with e|e
    · exact sub_eq_zero.mp e
    · have hbc : x.b=y.c := sub_eq_zero.mp e
      have hcb : x.c=y.b := by linarith
      have a : x.b≤x.c := hx.2.2.1
      have b : y.b≤y.c := hy.2.2.1
      omega
  have ce : x.c=y.c := by linarith
  cases x
  cases y
  cases ha
  cases be
  cases ce
  cases hd
  rfl

theorem count_deficit_labels (R : Set Corners) {d s t : ℤ}
    (hR : ∀ x∈R, canonical x ∧ x.d=d ∧ x.mixed=s ∧
      x.a^3+x.d^3-x.b^3-x.c^3=t) (N : 0<endDefect d s+t) :
    R.Finite ∧ R.ncard ≤ (endDefect d s+t).natAbs.divisors.card := by
  let f (x : Corners) := (x.a+x.d+x.mixed).natAbs
  let V := (endDefect d s+t).natAbs.divisors
  have sign (x : Corners) (h : canonical x) : 0<x.a+x.d+x.mixed := by
    unfold Corners.mixed
    have b : 0<x.b := h.1.trans h.2.1
    have c : 0<x.c := b.trans_le h.2.2.1
    omega
  have maps : Set.MapsTo f R (V : Set ℕ) := by
    intro x hx
    obtain ⟨p,h,q,z⟩ := hR x hx
    have a := divisor_label x
    rw [z,show endDefect x.d x.mixed = endDefect d s by rw [h,q]] at a
    exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr a,
      Int.natAbs_ne_zero.mpr N.ne'⟩
  have inj : Set.InjOn f R := by
    intro x hx y hy e
    obtain ⟨px,dx,sx,tx⟩ := hR x hx
    obtain ⟨py,dy,sy,ty⟩ := hR y hy
    apply label_inj px py (dx.trans dy.symm) (sx.trans sy.symm) (tx.trans ty.symm)
    have E := congrArg (fun n : ℕ => (n:ℤ)) e
    simpa only [f,Int.natAbs_of_nonneg (sign x px).le,Int.natAbs_of_nonneg (sign y py).le] using E
  exact ⟨Set.Finite.of_injOn maps inj V.finite_toSet,
    by simpa using Set.ncard_le_ncard_of_injOn f maps inj V.finite_toSet⟩

/-- Exact analogue of the mixed derivative estimate, with integer
coefficients and no asymptotic range. -/
theorem deficit_by_gap_product {x : Corners} (hx : x.additive)
    (ha : 0<x.a) (ab : x.a<x.b) (ac : x.a<x.c) (bd : x.b<x.d) (cd : x.c<x.d)
    (hs : 0≤x.mixed) :
    9*x.a^5*x.mixed ≤ 2*x.horizontal*x.vertical := by
  let A := x.a
  let D := x.d
  let U := x.b-x.a
  let V := x.c-x.a
  let s := x.mixed
  have a0 : 0 ≤ A := ha.le
  have dp : 0 < D := ha.trans (ab.trans bd)
  have d0 : 0 ≤ D := dp.le
  have u0 : 0 ≤ U := sub_nonneg.mpr ab.le
  have v0 : 0 ≤ V := sub_nonneg.mpr ac.le
  have sum : A+D+s ≤ 2*D := by dsimp [A,D,s,Corners.mixed]; omega
  have id := deficit_factor x
  have exact' : 3*U*V*(A+D+s)=s*(3*D^2+3*D*s+s^2) := by
    dsimp [U,V,A,D,s,endDefect] at id ⊢
    unfold Corners.additive at hx
    linarith only [id,hx]
  have low : 3*s*D^2 ≤ s*(3*D^2+3*D*s+s^2) := by
    nlinarith only [mul_nonneg hs (show 0≤3*D*s + s^2 by positivity)]
  have up : 3*U*V*(A+D+s) ≤ 6*U*V*D := by
    have h := mul_le_mul_of_nonneg_left sum (show 0≤3*U*V by positivity)
    nlinarith only [h]
  have sd : s*D ≤ 2*U*V := by
    have q := (low.trans_eq exact'.symm).trans up
    apply le_of_mul_le_mul_left (a := 3*D) _ (by positivity)
    nlinarith only [q]
  have sa : s*A ≤ 2*U*V := (mul_le_mul_of_nonneg_left (ab.trans bd).le hs).trans sd
  have h : 3*A^2*U≤x.horizontal := by
    unfold Corners.horizontal
    dsimp [A,U]
    nlinarith only [mul_nonneg (sq_nonneg (x.b-x.a)) (show 0≤x.b+2*x.a by omega)]
  have v : 3*A^2*V≤x.vertical := by
    unfold Corners.vertical
    dsimp [A,V]
    nlinarith only [mul_nonneg (sq_nonneg (x.c-x.a)) (show 0≤x.c+2*x.a by omega)]
  have q := mul_le_mul h v (show 0≤3*A^2*V by positivity)
    ((show 0≤3*A^2*U by positivity).trans h)
  have f := mul_le_mul_of_nonneg_left sa (show 0≤9*A^4 by positivity)
  calc
    _ ≤ 18*A^4*U*V := by change 9*A^5*s ≤ _; nlinarith only [f]
    _ ≤ _ := by nlinarith only [q]

/-- Thin gaps below this integer boundary are excluded on each exact
rectangle independently of a common rectangle normalization. -/
theorem rectangle_gap_floor {x : Corners} (hx : x.additive)
    (ha : 0<x.a) (ab : x.a<x.b) (ac : x.a<x.c) (bd : x.b<x.d) (cd : x.c<x.d) :
    27*x.a^5 ≤ x.horizontal*x.vertical := by
  have pos : 0<x.mixed := mixed_difference_pos _ _ _ _ ha ab ac hx
  have div : (6:ℤ) ∣ x.mixed := six_dvd_mixed_difference _ _ _ _ hx
  obtain ⟨n,hn⟩ := div
  have s6 : 6≤x.mixed := by omega
  have p := mul_le_mul_of_nonneg_left s6 (show 0≤9*x.a^5 by positivity)
  have b := deficit_by_gap_product hx ha ab ac bd cd pos.le
  nlinarith only [p,b]

section HeronSum

open WholeSquareXiaoMatching (cross cross_back cross_sums transversalTotal)

def lineSum (g : Grid ℤ) := g 0 0^3+g 1 1^3+g 2 2^3

theorem opposite_reading {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    g (left i) (left j)^3+g (right i) (right j)^3=lineSum g-g i j^3 := by
  fin_cases i <;> fin_cases j <;> simp [left,right,pairIndex,indexPair,lineSum] <;>
    linarith only [hg.1.2.2.2.2 1 1,hg.1.2.2.2.2 1 2,
      hg.1.2.2.2.2 2 1,hg.1.2.2.2.2 2 2]

/-- The factor on the right is the cube-sum class of one aligned pair of
raw Heron packet entries. A common rational scale does not change it. -/
theorem heron_sum_reading {g : Grid ℤ} (hg : g∈candidates) (j : I) :
    (cross g 0 j*cross g 1 j)^3+(cross g 0 j*cross g 2 j)^3 =
      (cross g 0 j)^3*(lineSum g-(cross g 0 j)^3) := by
  let a : Grid ℚ := fun i j => (g i j : ℚ)^3
  have e := (cross_sums (a := a) (fun i j => by
    dsimp [a]; exact_mod_cast hg.1.2.2.2.2 i j)).2 j
  have col : (cross g 0 j)^3+(cross g 1 j)^3+(cross g 2 j)^3 = lineSum g := by
    have e' : ((cross g 0 j : ℤ) : ℚ)^3 + ((cross g 1 j : ℤ) : ℚ)^3 +
        ((cross g 2 j : ℤ) : ℚ)^3 = (g 0 0:ℚ)^3+(g 1 1:ℚ)^3+(g 2 2:ℚ)^3 := by
      simpa [cross,a,Fin.sum_univ_three,transversalTotal] using e
    unfold lineSum
    exact_mod_cast e'
  ring_nf at col ⊢
  linear_combination (cross g 0 j)^3*col

def sumMarks (d B : ℕ) : Set Mark :=
  {p | ∃ x y q : ℕ, 0<x ∧ 0<y ∧ x≤B ∧ y≤B ∧ 0<q ∧
    x^3+y^3=d*q^3 ∧ p=((x:ℚ)/q,(y:ℚ)/q)}

def sumKey (p : Mark × Mark) : Key :=
  (p.2.1/p.1.1,p.2.2/p.1.1,p.1.2/p.1.1)

theorem rectangle_in_sum_catalogue {g : Grid ℤ} (hg : g∈candidates)
    {B d q : ℕ} (hB : height g≤B) (hq : 0<q) (i j : I)
    (eq : lineSum g-g i j^3=(d:ℤ)*(q:ℤ)^3) :
    rectangleKey (left i) (right i) (left j) (right j) g ∈
      sumKey '' (sumMarks d B ×ˢ sumMarks d B) := by
  let a := g (left i) (left j)
  let b := g (left i) (right j)
  let c := g (right i) (left j)
  let e := g (right i) (right j)
  have pos (i j : I) : 0 < (g i j).natAbs := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  have cap (i j : I) : (g i j).natAbs≤B := by
    have r : g i j ≤ g 2 2 :=
      ((hg.1.2.2.1 i).monotone (show j≤2 from Fin.le_last j)).trans
        ((hg.1.2.2.2.1 2).monotone (show i≤2 from Fin.le_last i))
    have R : (g i j).natAbs≤height g := by
      exact_mod_cast (show ((g i j).natAbs:ℤ) ≤ ((g 2 2).natAbs:ℤ) by
        rwa [Int.natAbs_of_nonneg (hg.1.2.1 i j).le,Int.natAbs_of_nonneg (hg.1.2.1 2 2).le])
    exact R.trans hB
  have A : a^3+e^3=(d:ℤ)*(q:ℤ)^3 := (opposite_reading hg i j).trans eq
  have E : b^3+c^3=(d:ℤ)*(q:ℤ)^3 := by
    have R := AxialSearch.rectangle hg.1 (left i) (right i) (left j) (right j)
    dsimp only [a,b,c,e] at A ⊢
    linarith only [A,R]
  have one (i j k l : I) (H : g i j^3+g k l^3=(d:ℤ)*(q:ℤ)^3) :
      (((g i j:ℤ):ℚ)/q,((g k l:ℤ):ℚ)/q) ∈ sumMarks d B := by
    have i0 := Int.natAbs_of_nonneg (hg.1.2.1 i j).le
    have k0 := Int.natAbs_of_nonneg (hg.1.2.1 k l).le
    refine ⟨(g i j).natAbs,(g k l).natAbs,q,pos i j,pos k l,cap i j,cap k l,hq,?_,?_⟩
    · exact_mod_cast (show ((g i j).natAbs:ℤ)^3+((g k l).natAbs:ℤ)^3=
        (d:ℤ)*(q:ℤ)^3 by rwa [i0,k0])
    · have h₁ : ((g i j).natAbs:ℚ) = (g i j:ℚ) := by rw [←Int.cast_natCast,i0]
      have h₂ : ((g k l).natAbs:ℚ) = (g k l:ℚ) := by rw [←Int.cast_natCast,k0]
      rw [h₁,h₂]
  refine ⟨(((a:ℚ)/q,(e:ℚ)/q),((b:ℚ)/q,(c:ℚ)/q)),
    ⟨one _ _ _ _ A,one _ _ _ _ E⟩,?_⟩
  have nq : (q:ℚ)≠0 := by exact_mod_cast hq.ne'
  simp only [sumKey,rectangleKey,a,b,c,e,div_div_div_cancel_right₀ nq]

theorem count_one_sum_class {T : Set (Grid ℤ)} {B d : ℕ} (i j : I)
    (hg : T⊆candidates) (hB : ∀ g∈T, height g≤B)
    (read : ∀ g∈T, ∃ q : ℕ, 0<q ∧ lineSum g-g i j^3=(d:ℤ)*(q:ℤ)^3)
    (f : (sumMarks d B).Finite) :
    let C := rectangleKey (left i) (right i) (left j) (right j) '' T
    C.Finite ∧ C.ncard ≤ (sumMarks d B).ncard^2 := by
  dsimp only
  let C := rectangleKey (left i) (right i) (left j) (right j) '' T
  let P := sumMarks d B ×ˢ sumMarks d B
  have cover : C ⊆ sumKey '' P := by
    rintro u ⟨g,gm,rfl⟩
    obtain ⟨q,hq,h⟩ := read g gm
    exact rectangle_in_sum_catalogue (hg gm) (hB g gm) hq i j h
  have fp : P.Finite := f.prod f
  refine ⟨(fp.image _).subset cover,(Set.ncard_le_ncard cover (fp.image _)).trans ?_⟩
  exact (Set.ncard_image_le (hs := fp)).trans (by simp [P,Set.ncard_prod,pow_two])

end HeronSum

section Step

theorem midpoint_norms {a b c u v w G : ℤ}
    (ha : 3*a*u^2+a^3=4*G) (hb : 3*b*v^2+b^3=4*G) (hc : 3*c*w^2+c^3=4*G) :
    3*((a*u)^2-(a*b)*v^2)=a*(b^3-a^3) ∧
      3*((a*u)^2-(a*c)*w^2)=a*(c^3-a^3) := by
  constructor
  · linear_combination a*ha-a*hb
  · linear_combination a*ha-a*hc

noncomputable def unitKey (x u v : ℝ) : ℝ × ℝ × ℝ :=
  ((x+u)/(x-v),(x-u)/(x-v),-(x+v)/(x-v))

theorem unit_equation {X U V C₁ C₂ : ℝ} (xp : 0<X) (up : 0<U) (vp : 0<V)
    (h₁ : X^2-U^2=C₁) (h₂ : X^2-V^2=C₂) (n₁ : C₁≠0) (n₂ : C₂≠0)
    (nc : C₁≠C₂) :
    let k := unitKey X U V
    k.1+k.2.1+k.2.2=1 ∧
    k.1≠0 ∧ k.2.1≠0 ∧ k.2.2≠0 ∧
    k.1+k.2.1≠0 ∧ k.1+k.2.2≠0 ∧ k.2.1+k.2.2≠0 := by
  have v0 : X-V≠0 := by
    intro r
    have : X=V := sub_eq_zero.mp r
    exact n₂ (by simpa [this] using h₂.symm)
  have u0 : X-U≠0 := by
    intro r
    have : X=U := sub_eq_zero.mp r
    exact n₁ (by simpa [this] using h₁.symm)
  have uv : U-V≠0 := by
    intro r
    have : U=V := sub_eq_zero.mp r
    exact nc (by rw [← h₁,← h₂,this])
  have d1 : 0<X+U := add_pos xp up
  have d2 : 0<X+V := add_pos xp vp
  dsimp only [unitKey]
  refine ⟨?_,div_ne_zero d1.ne' v0,div_ne_zero u0 v0,
    div_ne_zero (neg_ne_zero.mpr d2.ne') v0,?_⟩
  · field_simp
    ring
  · rw [←add_div,←add_div,←add_div]
    refine ⟨div_ne_zero ?_ v0,div_ne_zero ?_ v0,div_ne_zero ?_ v0⟩
    · linarith only [xp]
    · convert uv using 1
      ring
    · linarith only [up,vp]

theorem unit_key_recovers {X U V Y R S C₁ C₂ : ℝ}
    (xp : 0<X) (yp : 0<Y) (up : 0<U) (rp : 0<R) (vp : 0<V) (sp : 0<S)
    (h₁ : X^2-U^2=C₁) (h₂ : X^2-V^2=C₂)
    (j₁ : Y^2-R^2=C₁) (j₂ : Y^2-S^2=C₂)
    (n₁ : C₁≠0) (n₂ : C₂≠0) (nc : C₁≠C₂)
    (eq : unitKey X U V=unitKey Y R S) : X=Y ∧ U=R ∧ V=S := by
  let k := unitKey X U V
  have vd : X-V≠0 := by
    intro h
    exact n₂ (by rw [←h₂,sub_eq_zero.mp h,sub_self])
  have sd : Y-S≠0 := by
    intro h
    exact n₂ (by rw [←j₂,sub_eq_zero.mp h,sub_self])
  have recover (x u v : ℝ) (n : x-v≠0) (h : x^2-u^2=C₁) :
      ((unitKey x u v).1+(unitKey x u v).2.1)^2 * C₁ =
        4*x^2*((unitKey x u v).1*(unitKey x u v).2.1) := by
    simp only [unitKey]
    field_simp
    linear_combination -4*x^2*h
  have a := recover X U V vd h₁
  have b := recover Y R S sd j₁
  rw [←eq] at b
  have nz := unit_equation xp up vp h₁ h₂ n₁ n₂ nc
  have f : (unitKey X U V).1*(unitKey X U V).2.1≠0 :=
    mul_ne_zero nz.2.1 nz.2.2.1
  have sq : X^2=Y^2 := by
    apply mul_right_cancel₀ f
    linear_combination (b-a)/4
  have eqX : X=Y := (sq_eq_sq₀ xp.le yp.le).mp sq
  have eqU : U=R := (sq_eq_sq₀ up.le rp.le).mp (by linarith only [sq,h₁,j₁])
  have eqV : V=S := (sq_eq_sq₀ vp.le sp.le).mp (by linarith only [sq,h₂,j₂])
  exact ⟨eqX,eqU,eqV⟩

theorem ordered_strip_data {g : Grid ℤ} (hg : g∈candidates) {i k : I} (ik : i<k) :
    let a := fun j => g k j-g i j
    let u := fun j => g k j+g i j
    (∀ j, 0<a j ∧ 0<u j) ∧ StrictAnti a ∧
      ∀ j, 3*a j*(u j)^2+(a j)^3=4*(g k 0^3-g i 0^3) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j
    exact ⟨sub_pos.mpr (hg.1.2.2.2.1 j ik),add_pos (hg.1.2.1 k j) (hg.1.2.1 i j)⟩
  · intro j l jl
    have R : g i j^3+g k l^3=g i l^3+g k j^3 := by
      linarith only [AxialSearch.rectangle hg.1 i k j l]
    have b := mixed_difference_pos _ _ _ _ (hg.1.2.1 i j)
      (hg.1.2.2.1 i jl) (hg.1.2.2.2.1 j ik) R
    linarith only [b]
  · intro j
    have step := WholeSquareSimultaneousPell.midpoint_identity (g i j) (g k j-g i j)
    linear_combination -step + 4*(AxialSearch.rectangle hg.1 i k 0 j)

end Step

#print axioms deficit_factor
#print axioms divisor_label
#print axioms endDefect_pos_of_window
#print axioms label_inj
#print axioms count_deficit_labels
#print axioms deficit_by_gap_product
#print axioms rectangle_gap_floor
#print axioms opposite_reading
#print axioms heron_sum_reading
#print axioms rectangle_in_sum_catalogue
#print axioms count_one_sum_class
#print axioms ordered_strip_data
#print axioms midpoint_norms
#print axioms unit_equation
#print axioms unit_key_recovers

end OMA.SemiMagicCubes.WholeSquareRarityResidualShapes
