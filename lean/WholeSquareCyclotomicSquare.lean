import WholeSquareCyclotomicCube

/-! Quadratic classes of the adaptive cyclotomic levels. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicSquare

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareAnyRectangleProduct (Chart omitted value hit finite_levels rectangle_regular level_ne_one)
open WholeSquareCornerComplementProduct (level)
open WholeSquareCyclotomicRectangleProduct
  (base phi form integerValue integer_support homogeneous positive variable_powers)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)

def squareBase (d : ℚ) : Set ℚ := {z | ∃ w : ℚ, base z = d*w^2}

def squareLevels (D : Set ℚ) : Set ℚ :=
  {q | ∃ k : ℕ, ∃ d ∈ D, ∃ w : ℚ, phi k q = d*w^2}

/-- Only finiteness on the twists in the chosen menu is needed, even for
unbounded indices. -/
theorem finite_square_levels {D : Set ℚ} (fd : D.Finite)
    (curves : ∀ d ∈ D, (squareBase d).Finite) : (squareLevels D).Finite := by
  let T := ⋃ d ∈ D, squareBase d
  have ft : T.Finite := fd.biUnion curves
  apply (ft.biUnion fun z _ => variable_powers z).subset
  rintro q ⟨k,d,hd,w,e⟩
  let z := (q^(3^k))^2
  have hz : z ∈ T := Set.mem_iUnion₂.mpr ⟨d,hd,w,e⟩
  exact Set.mem_iUnion₂.mpr ⟨z,hz,3^k*2,by positivity,pow_mul q _ _⟩

theorem finite_grids (F : SmoothSexticFiniteness) {D : Set ℚ} (fd : D.Finite)
    (curves : ∀ d ∈ D, (squareBase d).Finite) :
    {g ∈ candidates | hit (squareLevels D) g}.Finite :=
  finite_levels F (finite_square_levels fd curves)

/-- The reverse direction needs no assumption about rational points. -/
theorem menu_of_finite (h : candidates.Finite) :
    ∃ D : Set ℚ, D.Finite ∧ (∀ d ∈ D, 0 < d) ∧
      ∀ g ∈ candidates, hit (squareLevels D) g := by
  let o : Chart := (1,1)
  let p : Chart := (Equiv.swap 1 2,Equiv.swap 1 2)
  let z (g : Grid ℤ) := phi 0 (level (value g o) (value g p))
  refine ⟨z '' candidates,h.image _,?_,?_⟩
  · rintro _ ⟨g,_,rfl⟩
    exact positive _
  · intro g hg
    exact ⟨o,p,by decide,0,_,⟨g,hg,rfl⟩,1,by simp [z]⟩

theorem finite_iff_adaptive_square (F : SmoothSexticFiniteness)
    (twists : ∀ d : ℚ, 0 < d → (squareBase d).Finite) :
    candidates.Finite ↔ ∃ D : Set ℚ, D.Finite ∧ (∀ d ∈ D, 0 < d) ∧
      ∀ g ∈ candidates, hit (squareLevels D) g := by
  refine ⟨menu_of_finite,?_⟩
  rintro ⟨D,fd,pos,all⟩
  exact (finite_grids F fd (fun d hd => twists d (pos d hd))).subset
    fun g hg => ⟨hg,all g hg⟩

theorem integer_square_factor (k : ℕ) (q : ℚ) :
    (integerValue k q:ℚ)=phi k q*(((q.den:ℚ)^(3^k))^6)^2 := by
  have dn : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have e := homogeneous k (q.num:ℚ) (q.den:ℚ) dn
  rw [Rat.num_div_den] at e
  have exp : (((q.den:ℚ)^(3^k))^4)^3=(((q.den:ℚ)^(3^k))^6)^2 := by ring
  rw [exp] at e
  simpa [integerValue,form] using e

theorem integer_square_class (k : ℕ) (q d : ℚ) :
    (∃ w : ℚ, (integerValue k q : ℚ)=d*w^2) ↔ ∃ w : ℚ, phi k q=d*w^2 := by
  let t : ℚ := ((q.den:ℚ)^(3^k))^6
  have dn : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have tn : t≠0 := pow_ne_zero _ (pow_ne_zero _ dn)
  have h : (integerValue k q:ℚ)=phi k q*t^2 := integer_square_factor k q
  constructor
  · rintro ⟨w,e⟩
    refine ⟨w/t,?_⟩
    rw [h] at e
    field_simp [tn]
    exact e
  · rintro ⟨w,e⟩
    exact ⟨w*t,by rw [h,e,mul_pow,mul_assoc]⟩

theorem integer_positive (k : ℕ) (q : ℚ) : 0 < integerValue k q := by
  have dp : (0:ℚ)<q.den := by exact_mod_cast q.den_pos
  exact_mod_cast (show (0:ℚ)<(integerValue k q:ℚ) by
    rw [integer_square_factor]
    exact mul_pos (positive _) (by positivity))

theorem squarefree_rep (k : ℕ) (q : ℚ) :
    ∃ d c : ℕ, 0<d ∧ Squarefree d ∧ integerValue k q=(d:ℤ)*(c:ℤ)^2 := by
  have pos := integer_positive k q
  have eq : ((integerValue k q).toNat:ℤ)=integerValue k q :=
    Int.toNat_of_nonneg pos.le
  have pn : 0 < (integerValue k q).toNat := by
    exact_mod_cast (show (0:ℤ) < ((integerValue k q).toNat:ℤ) by rwa [eq])
  obtain ⟨d,c,dp,_,ec,sq⟩ := Nat.sq_mul_squarefree_of_pos pn
  refine ⟨d,c,dp,sq,?_⟩
  have e : (c:ℤ)^2*d=((integerValue k q).toNat:ℤ) := by exact_mod_cast ec
  rw [←eq,←e,mul_comm]

/-- An integral version using squarefree representatives of the classes. -/
def integralLevels (D : Set ℕ) : Set ℚ :=
  {q | ∃ k : ℕ, ∃ d ∈ D, ∃ c : ℕ, integerValue k q=(d:ℤ)*(c:ℤ)^2}

theorem finite_iff_adaptive_integer (F : SmoothSexticFiniteness)
    (twists : ∀ d : ℕ, 0<d → Squarefree d → (squareBase (d:ℚ)).Finite) :
    candidates.Finite ↔ ∃ D : Set ℕ, D.Finite ∧ (∀ d ∈ D, 0<d ∧ Squarefree d) ∧
      ∀ g∈candidates, hit (integralLevels D) g := by
  constructor
  · intro h
    let o : Chart := (1,1)
    let p : Chart := (Equiv.swap 1 2,Equiv.swap 1 2)
    let q (g : Grid ℤ) := level (value g o) (value g p)
    let d (g : Grid ℤ) := Classical.choose (squarefree_rep 0 (q g))
    have rep (g : Grid ℤ) :
        ∃ c : ℕ, 0<d g ∧ Squarefree (d g) ∧ integerValue 0 (q g)=(d g:ℤ)*(c:ℤ)^2 :=
      Classical.choose_spec (squarefree_rep 0 (q g))
    refine ⟨d '' candidates,h.image _,?_,?_⟩
    · rintro _ ⟨g,_,rfl⟩
      obtain ⟨_,dp,sq,_⟩ := rep g
      exact ⟨dp,sq⟩
    · intro g hg
      obtain ⟨c,_,_,e⟩ := rep g
      exact ⟨o,p,by decide,0,d g,⟨g,hg,rfl⟩,c,e⟩
  · rintro ⟨D,fd,squarefree,all⟩
    let E := (fun d : ℕ => (d:ℚ)) '' D
    have curves : ∀ e∈E, (squareBase e).Finite := by
      rintro _ ⟨d,hd,rfl⟩
      exact twists d (squarefree d hd).1 (squarefree d hd).2
    apply (finite_grids F (fd.image _ : E.Finite) curves).subset
    intro g hg
    obtain ⟨o,p,ne,k,d,hd,c,e⟩ := all g hg
    exact ⟨hg,o,p,ne,k,d,⟨d,hd,rfl⟩,
      (integer_square_class k _ _).mp ⟨c,by exact_mod_cast e⟩⟩

theorem quartic_expression {R : Type*} [CommRing R] (k : ℕ) (q : R) :
    phi k q = let X := q^(3^(k+1)); X^4-X^2+1 := by
  simp only [phi,base,pow_add,←pow_mul]
  ring

/-- The extra high power is retained when marking the elliptic twist. -/
theorem twist_mark {X d w : ℚ} (h : X^4-X^2+1=d*w^2) :
    let x := d*X^2
    let y := d^2*X*w
    y^2=x^3-d*x^2+d^2*x := by
  dsimp only
  linear_combination -d^3*X^2*h

theorem trivial_class_level
    (abscissae : ∀ x y : ℚ, y^2=x^3-x^2+x → x=0 ∨ x=1)
    {k : ℕ} {q w : ℚ} (e : phi k q=w^2) : q=0 ∨ q=1 ∨ q= -1 := by
  let X := q^(3^(k+1))
  have quartic : X^4-X^2+1=1*w^2 := by
    simpa [quartic_expression,X] using e
  have mark : (X*w)^2=(X^2)^3-(X^2)^2+X^2 := by
    simpa using twist_mark quartic
  have odd : Odd (3^(k+1)) := (by decide : Odd (3:ℕ)).pow
  have inj := (Odd.strictMono_pow (R:=ℚ) odd).injective
  rcases abscissae _ _ mark with zero|one
  · have x0 : X=0 := by
      by_contra ne
      exact pow_ne_zero 2 ne zero
    left
    apply inj
    simpa [X,zero_pow (show 3^(k+1)≠0 by positivity)] using x0
  · have sq : X^2=(1:ℚ)^2 := by simpa using one
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with ex|ex
    · right; left
      apply inj
      simpa [X] using ex
    · right; right
      apply inj
      simpa [X,odd.neg_one_pow] using ex

theorem grid_non_square
    (abscissae : ∀ x y : ℚ, y^2=x^3-x^2+x → x=0 ∨ x=1)
    (k : ℕ) {g : Grid ℤ} (hg : g∈candidates) (o p : Chart) :
    ¬ ∃ w : ℚ, (integerValue k (level (value g o) (value g p)):ℚ)=w^2 := by
  rintro ⟨w,eq⟩
  let u := value g o
  let v := value g p
  have sq := (integer_square_class k (level u v) 1).mp
    ⟨w,by simpa only [one_mul,u,v] using eq⟩
  obtain ⟨t,et⟩ := sq
  rw [one_mul] at et
  obtain ⟨up,uo⟩ := rectangle_regular hg o
  obtain ⟨vp,vo⟩ := rectangle_regular hg p
  rcases trivial_class_level abscissae et with zero|one|neg
  · have nz {r : ℚ} (ro : r≠1) : 1-r^3≠0 := by
      intro e
      apply ro
      apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      simpa only [one_pow] using (sub_eq_zero.mp e).symm
    exact (mul_ne_zero (nz uo) (nz vo)) zero
  · exact level_ne_one up.ne' vp.ne' one
  · exact WholeSquareCyclotomicCube.level_ne_neg_one up.ne' neg

private def affineCount (p : ℕ) (d : ZMod p) [Fintype (ZMod p)] : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2^2=xy.1^3-d*xy.1^2+d^2*xy.1)).card

theorem good_counts_five : ∀ d : ZMod 5, d≠0 →
    affineCount 5 d=3 ∨ affineCount 5 d=7 := by decide +kernel

theorem good_counts_seven : ∀ d : ZMod 7, d≠0 →
    affineCount 7 d=7 := by decide +kernel

theorem two_torsion_seven : ∀ d : ZMod 7, d≠0 →
    (Finset.univ.filter (fun x : ZMod 7 => x^3-d*x^2+d^2*x=0)).card=3 := by decide +kernel

/-- The doubling formula's numerator vanishes only at the two candidate
halving abscissae. Positivity on a positive twist then selects the first. -/
theorem half_zero {x y d : ℚ} (dp : 0 < d) (yn : y≠0)
    (h : y^2=x^3-d*x^2+d^2*x) (num : (x^2-d^2)^2=0) :
    x=d ∧ y^2=d^3 := by
  have xp : 0 < x := by
    have hp : 0 < x^2-d*x+d^2 := by nlinarith [sq_nonneg (2*x-d)]
    have hy : 0 < y^2 := sq_pos_of_ne_zero yn
    rw [show x^3-d*x^2+d^2*x=x*(x^2-d*x+d^2) by ring] at h
    exact pos_of_mul_pos_left (h ▸ hy) hp.le
  have sub0 : x^2-d^2=0 := by
    by_contra ne
    exact pow_ne_zero 2 ne num
  have e : x^2=d^2 := sub_eq_zero.mp sub0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with ex|ex
  · exact ⟨ex, by rw [ex] at h; linear_combination h⟩
  · linarith

/-- On the untwisted curve every nonzero rational abscissa is a square.
This supplies the trivial first image in the standard 2-isogeny descent. -/
theorem untwisted_abscissa {x y : ℚ} (h : y^2=x^3-x^2+x) : IsSquare x := by
  let a := x.num
  let b : ℤ := x.den
  let N := a^2-a*b+b^2
  have bq : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast x.den_nz
  have xq : (a:ℚ)/b=x := by simpa [a,b] using x.num_div_den
  have cp : IsCoprime a b := Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using x.reduced)
  have ca : IsCoprime a N := by
    rw [show N=b^2+a*(a-b) by dsimp [N]; ring]
    exact cp.pow_right.add_mul_left_right _
  have cb : IsCoprime b N := by
    rw [show N=a^2+b*(b-a) by dsimp [N]; ring]
    exact cp.symm.pow_right.add_mul_left_right _
  have cab : IsCoprime (a*b) N := ca.mul_left cb
  have sq : IsSquare (((a*b*N:ℤ):ℚ)) := by
    refine ⟨y*(b:ℚ)^2,?_⟩
    rw [←xq] at h
    field_simp [bq] at h
    dsimp [N]
    push_cast
    linear_combination -(b:ℚ)*h
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  obtain ⟨r,hr⟩ := Int.sq_of_isCoprime cab (by simpa only [pow_two] using hw)
  have xp : 0 ≤ x := by
    have hp : 0 < x^2-x+1 := by nlinarith [sq_nonneg (2*x-1)]
    rw [show x^3-x^2+x=x*(x^2-x+1) by ring] at h
    exact nonneg_of_mul_nonneg_left (h ▸ sq_nonneg y) hp
  have abq : (0:ℚ) ≤ (a:ℚ)*b := by
    rw [show (a:ℚ)*b=x*(b:ℚ)^2 by rw [←xq]; field_simp]
    exact mul_nonneg xp (sq_nonneg _)
  have sq_ab : (a:ℚ)*(b:ℚ)=(r:ℚ)^2 := by
    rcases hr with hr|hr
    · exact_mod_cast hr
    · have eq : (a:ℚ)*(b:ℚ)= -(r:ℚ)^2 := by exact_mod_cast hr
      nlinarith only [eq,abq,sq_nonneg (r:ℚ)]
  refine ⟨(r:ℚ)/b,?_⟩
  rw [←xq]
  field_simp [bq]
  linear_combination sq_ab

/-- Already a single prime in the squarefree divisor caps the index. -/
theorem square_divisor_bound {d : ℕ} (dn : d≠1) (k : ℕ) (q : ℚ)
    (hd : (d:ℤ) ∣ integerValue k q) :
    1+4*3^(k+2) ≤ d := by
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd dn
  have : Fact p.Prime := ⟨hp⟩
  have two := hp.two_le
  have pd' : (p:ℤ) ∣ d := by exact_mod_cast pd
  have h := integer_support k q (pd'.trans hd)
  have le' := Nat.le_of_dvd (by omega : 0<p-1) h
  have dp : 0<d := by
    by_contra! dh
    have z : d=0 := by omega
    exact (integer_positive k q).ne' (by simpa [z] using hd)
  have lp := Nat.le_of_dvd dp pd
  omega

theorem support_cutoff {d B : ℕ} {k : ℕ} {q : ℚ}
    (hd : (d:ℤ) ∣ integerValue k q)
    (support : ∀ p : ℕ, p.Prime → p∣d → p ≤ B)
    (large : B < 1+4*3^(k+2)) : d=1 := by
  by_contra ne
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
  have pd' : (p:ℤ) ∣ d := by exact_mod_cast pd
  exact (not_le_of_gt large) ((square_divisor_bound hp.ne_one k q
    (pd'.trans hd)).trans (support p hp pd))

theorem grid_support_bound
    (abscissae : ∀ x y : ℚ, y^2=x^3-x^2+x → x=0 ∨ x=1)
    {k d c B : ℕ} {g : Grid ℤ} (hg : g∈candidates) (o p : Chart)
    (eq : integerValue k (level (value g o) (value g p))=(d:ℤ)*(c:ℤ)^2)
    (support : ∀ r : ℕ, r.Prime → r∣d → r ≤ B) :
    1+4*3^(k+2) ≤ B := by
  by_contra! h
  have one := support_cutoff ⟨(c:ℤ)^2,eq⟩ support h
  rw [one,Nat.cast_one,one_mul] at eq
  exact grid_non_square abscissae k hg o p ⟨c,by exact_mod_cast eq⟩

private theorem phi_six {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    phi k x = ((x^(3^k))^6)^2-(x^(3^k))^6+1 := by
  unfold phi base
  ring

theorem later_not_zero {R : Type*} [CommRing R] (three : (3:R)≠0)
    (x : R) (k j : ℕ) (e : phi k x=0) : phi (k+1+j) x≠0 := by
  let Z := (x^(3^k))^6
  have he : Z^2-Z+1=0 := by
    simpa only [phi_six,Z] using e
  have Z3 : Z^3= -1 := by linear_combination (Z+1)*he
  have late : (x^(3^(k+1+j)))^6= -1 := by
    calc
      _ = (Z^3)^(3^j) := by
        simp only [Z,pow_add,←pow_mul]; congr 1; ring
      _ = -1 := by
        rw [Z3]
        exact ((by decide : Odd (3:ℕ)).pow : Odd (3^j)).neg_one_pow
  have eval : phi (k+1+j) x=3 := by
    rw [phi_six,late]
    ring
  exact eval ▸ three

/-- On an affine translation of the additive values, each defect has a
constant numerator. The product for any two rectangles has degree-four denominator. -/
theorem translated_defect {K : Type*} [Field K] (t a b c d : K)
    (h : (t+a+c)*(t+b+d)≠0) :
    1-(t+a+d)*(t+b+c)/((t+a+c)*(t+b+d)) =
      (b-a)*(c-d)/((t+a+c)*(t+b+d)) := by
  rw [← div_self h,← sub_div]
  congr 1
  ring

/-- Odd-degree extensions preserve the distinction between square classes. -/
theorem square_descends_odd {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (n : ℕ) (degree : Module.finrank F K=2*n+1)
    {q : F} (hq : q≠0) {a : K} (ha : a^2=algebraMap F K q) :
    ∃ t : F, q=t^2 := by
  have norms := congrArg (Algebra.norm F) ha
  rw [map_pow,Algebra.norm_algebraMap,degree] at norms
  refine ⟨Algebra.norm F a/q^n,?_⟩
  rw [div_pow,norms,pow_add,pow_one,←pow_mul,mul_comm 2 n]
  field_simp [hq]

private theorem mod_eight_table :
    ∀ a b : ZMod 8, (a.val%2≠0 ∨ b.val%2≠0) →
      a^12-a^6*b^6+b^12=1 := by decide +kernel

/-- The positive squarefree part is 1 modulo 8, in addition to the splitting
condition on each of its individual primes. -/
theorem squarefree_mod_eight {k : ℕ} {q : ℚ} {d c : ℕ}
    (eq : integerValue k q=(d:ℤ)*(c:ℤ)^2) : (d:ZMod 8)=1 := by
  let A : ℤ := q.num^(3^k)
  let B : ℤ := (q.den:ℤ)^(3^k)
  have cop : IsCoprime q.num (q.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have copAB : IsCoprime A B := cop.pow
  have odd : (A:ZMod 8).val%2≠0 ∨ (B:ZMod 8).val%2≠0 := by
    by_contra! h
    have cv (z : ℤ) (e : (z:ZMod 8).val%2=0) : (2:ℤ)∣z := by
      have := ZMod.val_intCast (n:=8) z
      omega
    exact (by decide : ¬IsUnit (2:ℤ)) (copAB.isUnit_of_dvd' (cv A h.1) (cv B h.2))
  have fact : (integerValue k q:ZMod 8)=1 := by
    have e : integerValue k q=A^12-A^6*B^6+B^12 := rfl
    rw [e]
    push_cast
    exact mod_eight_table _ _ odd
  rw [eq] at fact
  push_cast at fact
  exact (by decide +kernel : ∀ d c : ZMod 8, d*c^2=1 → d=1) _ _ fact

#print axioms finite_square_levels
#print axioms finite_grids
#print axioms menu_of_finite
#print axioms finite_iff_adaptive_square
#print axioms integer_square_factor
#print axioms integer_square_class
#print axioms integer_positive
#print axioms squarefree_rep
#print axioms finite_iff_adaptive_integer
#print axioms quartic_expression
#print axioms twist_mark
#print axioms trivial_class_level
#print axioms grid_non_square
#print axioms good_counts_five
#print axioms good_counts_seven
#print axioms two_torsion_seven
#print axioms half_zero
#print axioms untwisted_abscissa
#print axioms square_divisor_bound
#print axioms support_cutoff
#print axioms grid_support_bound
#print axioms later_not_zero
#print axioms translated_defect
#print axioms square_descends_odd
#print axioms squarefree_mod_eight
end OMA.SemiMagicCubes.WholeSquareCyclotomicSquare
