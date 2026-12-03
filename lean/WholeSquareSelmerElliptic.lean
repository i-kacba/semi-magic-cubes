import WholeSquareSelmerInterlace

/-! The three boundary parameters, inversion of branch pairs, and the ten
abscissas in the complementary-slope case of the rational rank floor. -/
namespace OMA.SemiMagicCubes.WholeSquareSelmerElliptic
open SlopeQuarticReverse

theorem boundary_squares {R : Type*} [CommRing R] (q : R) :
    pencil q 0=q^4 ∧ pencil q 1=(1-q)^4 := by
  dsimp [pencil,center,coeff]; constructor <;> ring

/-- An inversion x ↦ h/x exchanging two monic quadratics preserves
the squared sum of the roots divided by their product. -/
theorem inverse_pair {F : Type*} [Field F] {a b k s r : F}
    (sa : a*b=s^4) (qa : a+b=2*center s)
    (ra : (k/a)*(k/b)=r^4) (qr : k/a+k/b=2*center r) (an : a≠0) (bn : b≠0)
    (two : (2:F)≠0) : (center s)^2*r^4=(center r)^2*s^4 := by
  have e : k^2=r^4*(a*b) := by
    field_simp [an,bn] at ra; linear_combination ra
  have m : k*(a+b)=2*center r*(a*b) := by
    field_simp [an,bn] at qr; linear_combination qr
  rw [qa,sa] at m
  rw [sa] at e
  have eq : k*center s=center r*s^4 := by
    apply mul_left_cancel₀ two
    linear_combination m
  have sn : s^4≠0 := by rw [←sa]; exact mul_ne_zero an bn
  apply mul_right_cancel₀ sn
  linear_combination (center s)^2* -e+(k*center s+center r*s^4)*eq

theorem chamber_invariant {q r : ℝ} (q0 : 0<q) (r0 : 0<r) (qr : q≠r)
    (h : (center q)^2*r^4=(center r)^2*q^4) : q*r=1 := by
  have positive (x : ℝ) (xp : 0<x) : 0<center x := by
    unfold center coeff
    exact mul_pos xp (by nlinarith [sq_nonneg (2*x-3/2)])
  have hz : (center q*r^2-center r*q^2)*(center q*r^2+center r*q^2)=0 := by
    linear_combination h
  have n : center q*r^2+center r*q^2≠0 := (add_pos (mul_pos (positive q q0) (pow_pos r0 2))
    (mul_pos (positive r r0) (pow_pos q0 2))).ne'
  have e := (mul_eq_zero.mp hz).resolve_right n
  have f : (2*q*r*(q-r))*(q*r-1)=0 := by unfold center coeff at e; linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) q0.ne') r0.ne') (sub_ne_zero.mpr qr)))

/-- The same sign argument works when both transformed slopes are negative. -/
theorem negative_chamber {q r : ℝ} (q0 : q<0) (r0 : r<0) (qr : q≠r)
    (h : (center q)^2*r^4=(center r)^2*q^4) : q*r=1 := by
  have negative (x : ℝ) (xp : x<0) : center x<0 := by
    unfold center coeff
    exact mul_neg_of_neg_of_pos xp (by nlinarith [sq_nonneg x])
  have hz : (center q*r^2-center r*q^2)*(center q*r^2+center r*q^2)=0 := by
    linear_combination h
  have n : center q*r^2+center r*q^2≠0 := (add_neg
    (mul_neg_of_neg_of_pos (negative q q0) (sq_pos_of_ne_zero r0.ne))
    (mul_neg_of_neg_of_pos (negative r r0) (sq_pos_of_ne_zero q0.ne))).ne
  have e := (mul_eq_zero.mp hz).resolve_right n
  have f : (2*q*r*(q-r))*(q*r-1)=0 := by unfold center coeff at e; linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) q0.ne) r0.ne) (sub_ne_zero.mpr qr)))

theorem transform_pair {F : Type*} [Field F] {q r : F} (qn : q≠0) (rn : r≠0)
    (h : (1-1/q)*(1-1/r)=1) : q+r=1 := by
  field_simp [qn,rn] at h
  linear_combination -h

def tval {R : Type*} [CommRing R] (q : R) := 3-4*(q^2-q+1)^2
def evenModel {R : Type*} [CommRing R] (t c x : R) := x^4+c*x^2+t^2

theorem even_chart (q x : ℚ) :
    16*pencil q ((x+1)/2)*pencil (1-q) ((x+1)/2)=
      evenModel (tval q) (-2*tval q-(2-4*center q)^2) x := by
  dsimp [pencil,center,coeff,tval,evenModel]; ring

theorem complementary_window {q l : ℝ} (q0 : 0<q) (qr : q<1-q)
    (lo : (1-q)^3<l) (hi : l<q) :
    0<1-2*l ∧ 1-2*l<tval q ∧ tval q<1 := by
  have qp : 0<q^2-q+1 := by nlinarith [sq_nonneg (q-1/2)]
  have fac : 2*(q^2-q+1)^2-1-(1-q)^3=q*(2*q-1)*(q^2-q+1) := by ring
  have neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg q0 (by linarith : 2*q-1<0)) qp
  have low : 3/4≤q^2-q+1 := by nlinarith [sq_nonneg (q-1/2)]
  have small := mul_self_le_mul_self (by norm_num : (0:ℝ)≤3/4) low
  unfold tval
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem even_orbit {F : Type*} [Field F] (t c x : F) (xn : x≠0) :
    evenModel t c (-x)=evenModel t c x ∧
    evenModel t c (t/x)=(t/x^2)^2*evenModel t c x := by
  dsimp [evenModel]
  constructor
  · ring
  · field_simp [xn]; ring

/-- Boundary points in the kernel and distinguishable character values
give disjoint translates. This is the counting step used with Mazur. -/
theorem coset_count {A C I J : Type*} [AddCommGroup A] [AddCommGroup C]
    [Fintype A] [Fintype I] [Fintype J] (f : A →+ C) (b : I → A) (p : J → A)
    (inj : Function.Injective b) (ker : ∀ i, f (b i)=0)
    (distinct : Function.Injective fun j => f (p j)) :
    Fintype.card I*Fintype.card J≤Fintype.card A := by
  let pair := fun x : I × J => b x.1+p x.2
  have one : Function.Injective pair := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    change b i+p j=b i'+p j' at h
    have e := congrArg f h
    simp only [map_add,ker,zero_add] at e
    have hj := distinct e
    subst j'
    exact Prod.ext (inj (add_right_cancel h)) rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective pair one

/-- The four positive magnitudes generate eight different finite ordinates
up to sign, in addition to zero and infinity. -/
theorem ordered_keys {x t : ℝ} (xp : 0<x) (xt : x<t) (t1 : t<1) :
    0<x ∧ x<t ∧ t<1 ∧ 1<t/x := ⟨xp,xt,t1,(one_lt_div xp).mpr xt⟩

theorem involution_boundary {X : Type*} [DecidableEq X] (S : Finset X) (f : X → X)
    (inv : ∀ x, f (f x)=x) (card : S.card=3) (few : (S ∪ S.image f).card≤4)
    (fixed : (S.filter fun x => f x=x).card≤1) :
    ∃ x ∈ S, f x ∈ S ∧ f x≠x := by
  have inj : Function.Injective f := fun x y h => (inv x).symm.trans ((congrArg f h).trans (inv y))
  have a := Finset.card_union_add_card_inter S (S.image f)
  rw [Finset.card_image_of_injective S inj,card] at a
  by_contra! h
  have sub : S ∩ S.image f ⊆ S.filter fun x => f x=x := by
    intro x hx
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    have fx : f x=i := by rw [←e,inv]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,h x (Finset.mem_inter.mp hx).1 (by rw [fx]; exact hi)⟩
  have b := Finset.card_le_card sub
  omega

#print axioms boundary_squares
#print axioms inverse_pair
#print axioms chamber_invariant
#print axioms negative_chamber
#print axioms transform_pair
#print axioms even_chart
#print axioms complementary_window
#print axioms even_orbit
#print axioms coset_count
#print axioms ordered_keys
#print axioms involution_boundary
end OMA.SemiMagicCubes.WholeSquareSelmerElliptic
