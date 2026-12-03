import EdgeProductGluing

/-! # Elementary arithmetic for the quartic twists of a rectangle

The rectangle notation and the original ten descent assertions are imported
from `EdgeProductGluing`. Curves and rectangles have rational coordinates.
The descent uses positive integral right triangles.

Fermat's fourth-power descent handles D=3. For D=12 and D=108 we descend on
the positive integral hypotenuse of a right triangle. If its area is k times a
square (k=1 or 3), Euclid's primitive parameters m,n give pairwise coprime
m,n,m+n,m-n. Reduction modulo three forces m and m±n to be squares, and
these square roots produce another triangle with the same area condition.

`smooth_classes_five` is unconditional. The three quartics in
`three_quartics_iff_bounds` are open inputs to `smooth_classes_from_three_bounds`.
The marked abscissa alone is equivalent to the full nonzero-ordinate test on
each remaining curve. Additional conditions on a rectangle include its real
slope and the compatibility of its roots with neighboring rectangles.

Build this module and its imports with `lake build +SmoothClassDescent`.
-/

namespace OMA.SemiMagicCubes.SmoothClassDescent

open EdgeGluing

/-- Fermat's descent for fourth powers, in the rational normalization used
by the isogeny below. -/
theorem fourth_plus_one_not_square (u : ℚ) (hu : u ≠ 0) :
    ¬ IsSquare (u^4+1) := by
  rintro ⟨v,hv⟩
  have d : (u.den:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  have un : (u.num:ℚ)=u*u.den := (div_eq_iff d).mp u.num_div_den
  have sq : IsSquare (((u.num^4+(u.den:ℤ)^4:ℤ):ℚ)) := by
    refine ⟨v*(u.den:ℚ)^2,?_⟩
    push_cast
    rw [un]
    linear_combination (u.den:ℚ)^4*hv
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp sq
  apply not_fermat_42 (a:=u.num) (b:=(u.den:ℤ)) (c:=w) (Rat.num_ne_zero.mpr hu)
    (by exact_mod_cast u.den_ne_zero)
  simpa only [pow_two] using hw

/-- The entire twist with coefficient -4 has no rational point of nonzero
ordinate. The map to the Fermat quartic is explicit at every such point. -/
theorem no_ordinate_neg_four : NoNonzeroOrdinate (-4) := by
  intro x y eq
  by_contra hy
  have hx : x≠0 := by rintro rfl; norm_num at eq; exact hy eq
  let u := y/(2*x)
  let v := (x^2+4)/(4*x)
  have hu : u≠0 := div_ne_zero hy (mul_ne_zero (by norm_num) hx)
  apply fourth_plus_one_not_square u hu
  refine ⟨v,?_⟩
  dsimp [u,v]
  field_simp
  linear_combination 16*(y^2+x^3-4*x)*eq

/-- Rational fourth-power changes of the coefficient preserve this assertion. -/
theorem fourth_scale (A s : ℚ) (hs : s≠0) :
    NoNonzeroOrdinate (A*s^4) ↔ NoNonzeroOrdinate A := by
  constructor
  · intro h x y e
    have hy := h (x*s^2) (y*s^3) (by linear_combination s^6*e)
    exact (mul_eq_zero.mp hy).resolve_right (pow_ne_zero _ hs)
  · intro h x y e
    have hy := h (x/s^2) (y/s^3) (by field_simp; linear_combination e)
    exact (div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero _ hs)

/-- This discharges the full, unmarked D=3 member of SmoothDescentBounds. -/
theorem no_ordinate_class_three : NoNonzeroOrdinate (-108*3) := by
  convert (fourth_scale (-4) 3 (by norm_num)).mpr no_ordinate_neg_four using 1; norm_num

theorem smooth_bounds_without_three :
    SmoothDescentBounds ↔
    ∀ D : ℚ, D ∈ ([1,2,4,6,12,18,36,108,216] : List ℚ) → NoNonzeroOrdinate (-108*D) := by
  constructor
  · intro h D hD
    apply h D
    simp only [ExcludedClass,List.mem_cons,List.mem_nil_iff,or_false] at hD ⊢
    tauto
  · intro h D hD
    by_cases h3 : D=3
    · subst D; exact no_ordinate_class_three
    apply h D
    simp only [ExcludedClass,List.mem_cons,List.mem_nil_iff,or_false] at hD ⊢
    tauto

#print axioms fourth_plus_one_not_square
#print axioms no_ordinate_neg_four
#print axioms fourth_scale
#print axioms no_ordinate_class_three
#print axioms smooth_bounds_without_three

private theorem cancel_square {a k : ℤ} (hk : k≠0) (h : IsSquare (k^2*a)) : IsSquare a := by
  obtain ⟨v,hv⟩ := h
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(v:ℚ)/k,?_⟩
  have hq : (k:ℚ)≠0 := by exact_mod_cast hk
  field_simp
  exact_mod_cast (show a*k^2=v^2 by linear_combination hv)

private theorem coprime_three {a : ℤ} (h : a%3≠0) : IsCoprime a 3 := by
  by_cases r : a%3=1
  · exact ⟨1,-(a/3),by omega⟩
  · exact ⟨-1,a/3+1,by omega⟩

private theorem square_factor {a b : ℤ} (ha : 0<a) (cop : IsCoprime a b)
    (h : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp cop)
    (show a*b=v^2 by simpa only [pow_two] using hv)
  rcases hr with e|e
  · exact ⟨r,by simpa only [pow_two] using e⟩
  · exfalso; nlinarith [sq_nonneg r]

private theorem euler_factors {k m n : ℤ} (hk : k=1 ∨ k=3) (hn : 0<n) (hm : n < m)
    (cop : IsCoprime m n) (par : m%2=0 ∧ n%2=1 ∨ m%2=1 ∧ n%2=0)
    (sq : IsSquare (k*m*n*(m+n)*(m-n))) :
    IsSquare m ∧ IsSquare (m+n) ∧ IsSquare (m-n) ∧ IsSquare (k*n) := by
  have ms : IsCoprime m (m+n) := by simpa using cop.mul_add_left_right 1
  have md : IsCoprime m (m-n) := by
    simpa using (IsCoprime.mul_sub_left_right_iff (x:=m) (y:=n) (z:=1)).mpr cop
  have ns : IsCoprime n (m+n) := by simpa using cop.symm.add_mul_left_right 1
  have nd : IsCoprime n (m-n) := by
    simpa using (IsCoprime.sub_mul_left_right_iff (x:=n) (y:=m) (z:=1)).mpr cop.symm
  have cs : IsCoprime (m+n) 2 := ⟨1,-((m+n)/2),by rcases par with h|h <;> omega⟩
  have sd : IsCoprime (m+n) (m-n) := by
    have H := (IsCoprime.mul_sub_left_right_iff (x:=m+n) (y:=2*n) (z:=1)).mpr
      (cs.mul_right ns.symm)
    rwa [show (m+n)*1-2*n=m-n by ring] at H
  have factor (a b : ℤ) (ha : 0<a) (hc : IsCoprime a b)
      (prod : a*b=m*n*(m+n)*(m-n)) (unit : a%3≠0) : IsSquare a := by
    have ck : IsCoprime a k := by rcases hk with rfl|rfl; exact isCoprime_one_right; exact coprime_three unit
    apply square_factor ha (ck.mul_right hc)
    convert sq using 1
    linear_combination k*prod
  have fm := factor m (n*(m+n)*(m-n)) (hn.trans hm) ((cop.mul_right ms).mul_right md) (by ring)
  have fnn := factor n (m*(m+n)*(m-n)) hn ((cop.symm.mul_right ns).mul_right nd) (by ring)
  have fs := factor (m+n) (m*n*(m-n)) (by omega) ((ms.symm.mul_right ns.symm).mul_right sd) (by ring)
  have fd := factor (m-n) (m*n*(m+n)) (by omega) ((md.symm.mul_right nd.symm).mul_right sd.symm) (by ring)
  have residues (a : ℤ) (H : a%3≠0 → IsSquare a) : a%3=0 ∨ a%3=1 := by
    by_cases ha : a%3=0
    · exact Or.inl ha
    obtain ⟨r,hr⟩ := H ha
    have rt : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
    rw [hr,Int.mul_emod]
    rcases rt with e|e|e <;> rw [e] <;> decide
  have rm := residues _ fm
  have rn := residues _ fnn
  have rs := residues _ fs
  have rd := residues _ fd
  obtain ⟨u,v,bez⟩ := cop
  have nonzero : ¬(m%3=0 ∧ n%3=0) := by
    rintro ⟨M,N⟩
    have d : (3:ℤ)∣1 := bez ▸ dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero M) u)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero N) v)
    norm_num at d
  have M := fm (by omega)
  have S := fs (by omega)
  have D := fd (by omega)
  refine ⟨M,S,D,?_⟩
  obtain ⟨a,ha⟩ := M
  obtain ⟨b,hb⟩ := S
  obtain ⟨c,hc⟩ := D
  have abc : a*b*c≠0 := by
    have h₁ : a≠0 := by rintro rfl; simp at ha; omega
    have h₂ : b≠0 := by rintro rfl; simp at hb; omega
    have h₃ : c≠0 := by rintro rfl; simp at hc; omega
    exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  apply cancel_square abc
  convert sq using 1
  calc (a*b*c)^2*(k*n) = (a*a)*(b*b)*(c*c)*(k*n) := by ring
    _ = _ := by rw [←ha,←hb,←hc]; ring

#print axioms euler_factors

private theorem positive_root {a : ℤ} (ha : 0<a) (h : IsSquare a) :
    ∃ r : ℤ, 0<r ∧ a=r^2 := by
  obtain ⟨r,hr⟩ := h
  refine ⟨|r|,abs_pos.mpr (by rintro rfl; simp at hr; omega),?_⟩
  rw [sq_abs,pow_two]
  exact hr

private theorem primitive_step {k X Y Z : ℤ} (hk : k=1 ∨ k=3)
    (hx : 0<X) (hy : 0<Y) (hz : 0<Z) (tri : PythagoreanTriple X Y Z)
    (cop : Int.gcd X Y=1) (oddX : X%2=1) (area : IsSquare (2*k*X*Y)) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ z<Z ∧ PythagoreanTriple x y z ∧ IsSquare (2*k*x*y) := by
  obtain ⟨m,n,hx',hy',hz',hmn,par,hm⟩ := tri.coprime_classification' cop oddX hz
  have hm' : 0 < m := by
    by_contra! h
    have hzero : m=0 := by omega
    simp [hzero] at hy'
    omega
  have hn : 0<n := by
    rw [hy'] at hy
    exact pos_of_mul_pos_right hy (by positivity)
  have hlt : n < m := by
    by_contra! h
    have e : m^2≤n^2 := by gcongr
    omega
  have prod : IsSquare (k*m*n*(m+n)*(m-n)) := by
    apply cancel_square (k:=2) (by decide)
    convert area using 1
    rw [hx',hy']; ring
  obtain ⟨M,S,D,⟨w,hw⟩⟩ := euler_factors hk hn hlt (Int.isCoprime_iff_gcd_eq_one.mpr hmn) par prod
  obtain ⟨u,hu,hu'⟩ := positive_root hm' M
  obtain ⟨s,hs,hs'⟩ := positive_root (by omega) S
  obtain ⟨r,hr,hr'⟩ := positive_root (by omega) D
  have hrs : r<s := by
    by_contra! H
    have e : s^2≤r^2 := by gcongr
    omega
  refine ⟨s+r,s-r,2*u,by omega,by omega,by omega,?_,?_,?_⟩
  · have two : 2 ≤ m := by omega
    have big := mul_nonneg hm (sub_nonneg.mpr two)
    nlinarith only [hz',hu',big,Int.le_self_sq u,sq_pos_of_pos hn]
  · change (s+r)*(s+r)+(s-r)*(s-r)=(2*u)*(2*u)
    linear_combination 4*hu'-2*hs'-2*hr'
  · refine ⟨2*w,?_⟩
    linear_combination 4*hw+2*k*(hr'-hs')

/-- No positive integer right triangle has area one or three times a rational
square. In integral coordinates the common predicate is that 2*k*X*Y is square. -/
theorem no_triangle_square_area (k : ℤ) (hk : k=1 ∨ k=3) (Z : ℕ) (X Y : ℤ)
    (hx : 0<X) (hy : 0<Y) (tri : PythagoreanTriple X Y Z)
    (area : IsSquare (2*k*X*Y)) : False := by
  induction Z using Nat.strong_induction_on generalizing X Y with
  | h Z ih =>
    have hz : 0<(Z:ℤ) := by
      have p := tri.eq
      by_contra! H
      have z0 : (Z:ℤ)=0 := by omega
      rw [z0] at p
      nlinarith only [p,sq_pos_of_pos hx,sq_pos_of_pos hy]
    have step (x y z : ℤ) (hx' : 0<x) (hy' : 0<y) (hz' : 0<z) (less : z<Z)
        (tr : PythagoreanTriple x y z) (ar : IsSquare (2*k*x*y)) : False := by
      apply ih z.toNat (by omega) x y hx' hy' _ ar
      simpa only [Int.toNat_of_nonneg hz'.le] using tr
    by_cases cop : Int.gcd X Y=1
    · rcases tri.even_odd_of_coprime cop with p|p
      · obtain ⟨x,y,z,ex,ey,ez,lt,tr,ar⟩ := primitive_step hk hy hx hz tri.symm
          (by rwa [Int.gcd_comm]) p.2 (by convert area using 1; ring)
        exact step x y z ex ey ez lt tr ar
      · obtain ⟨x,y,z,ex,ey,ez,lt,tr,ar⟩ := primitive_step hk hx hy hz tri cop p.1 area
        exact step x y z ex ey ez lt tr ar
    · let g : ℤ := Int.gcd X Y
      have gz : Int.gcd X Y≠0 := fun h => hx.ne' (Int.gcd_eq_zero_iff.mp h).1
      have hg : 1<g := by dsimp [g]; omega
      obtain ⟨x,hx'⟩ := Int.gcd_dvd_left X Y
      obtain ⟨y,hy'⟩ := Int.gcd_dvd_right X Y
      obtain ⟨z,hz'⟩ := tri.gcd_dvd
      change X=g*x at hx'
      change Y=g*y at hy'
      change (Z:ℤ)=g*z at hz'
      have px : 0<x := pos_of_mul_pos_right (hx' ▸ hx) (by omega : 0≤g)
      have py : 0<y := pos_of_mul_pos_right (hy' ▸ hy) (by omega : 0≤g)
      have pz : 0<z := pos_of_mul_pos_right (hz' ▸ hz) (by omega : 0≤g)
      refine step x y z px py pz (by nlinarith only [hz',mul_pos (sub_pos.mpr hg) pz]) ?_ ?_
      · have e:=tri.eq
        rw [hx',hy',hz'] at e
        change x*x+y*y=z*z
        apply (mul_left_cancel₀ (pow_ne_zero 2 (by omega : g≠0)))
        linear_combination e
      · apply cancel_square (k:=g) (by omega)
        convert area using 1
        rw [hx',hy']; ring

#print axioms no_triangle_square_area

/-- The denominator of x gives integer legs |num(x)^2-k^2*den(x)^2|
and |2*k*num(x)*den(x)|. A nonzero ordinate would give the forbidden area. -/
theorem no_ordinate_negative_square (k : ℤ) (hk : k=1 ∨ k=3) :
    NoNonzeroOrdinate (-(k:ℚ)^2) := by
  intro x y e
  by_contra hy
  have kpos : 0<k := by rcases hk with rfl|rfl <;> decide
  let a := x.num
  let d : ℤ := x.den
  let X := a^2-(k*d)^2
  let Y := 2*k*a*d
  let Z := a^2+(k*d)^2
  have hd : 0<d := by dsimp [d]; exact_mod_cast x.den_pos
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have ha : (a:ℚ)=x*d := (div_eq_iff hd').mp (by simpa [a,d] using x.num_div_den)
  have hZ : 0<Z := by dsimp [Z]; positivity
  have H : (2*(k:ℚ)*(X:ℚ)*(Y:ℚ))=(2*(k:ℚ)*(d:ℚ)^2*y)^2 := by
    dsimp [X,Y]; push_cast; rw [ha]
    linear_combination -4*(k:ℚ)^2*(d:ℚ)^4*e
  have hp : 0 < (2*(k:ℚ)*(X:ℚ)*(Y:ℚ)) := by
    have hk' : (k:ℚ)≠0 := by exact_mod_cast kpos.ne'
    rw [H]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk')
      (pow_ne_zero _ hd')) hy)
  have hp' : 0<2*k*X*Y := by exact_mod_cast hp
  have xy : 0<X*Y := pos_of_mul_pos_right (by simpa only [mul_assoc] using hp') (by positivity : 0≤2*k)
  have Q : IsSquare (2*k * |X| * |Y|) := by
    apply Rat.isSquare_intCast_iff.mp
    rw [mul_assoc,← abs_mul,abs_of_pos xy,← mul_assoc]
    push_cast
    exact ⟨2*(k:ℚ)*(d:ℚ)^2*y, by simpa only [pow_two] using H⟩
  apply no_triangle_square_area k hk Z.toNat |X| |Y| (abs_pos.mpr (left_ne_zero_of_mul xy.ne'))
    (abs_pos.mpr (right_ne_zero_of_mul xy.ne')) _ Q
  rw [Int.toNat_of_nonneg hZ.le]
  change |X| * |X| + |Y| * |Y|=Z*Z
  rw [←sq,←sq,sq_abs,sq_abs]
  dsimp [X,Y,Z]; ring

theorem no_ordinate_class_twelve : NoNonzeroOrdinate (-108*12) := by
  convert (fourth_scale (-1) 6 (by norm_num)).mpr
    (by convert no_ordinate_negative_square 1 (Or.inl rfl) using 1; norm_num) using 1; norm_num

theorem no_ordinate_class_one_hundred_eight : NoNonzeroOrdinate (-108*108) := by
  convert (fourth_scale (-9) 6 (by norm_num)).mpr
    (by convert no_ordinate_negative_square 3 (Or.inr rfl) using 1; norm_num) using 1; norm_num

theorem remaining_full_bounds :
    SmoothDescentBounds ↔
    ∀ D : ℚ, D ∈ ([1,2,4,6,18,36,216] : List ℚ) → NoNonzeroOrdinate (-108*D) := by
  rw [smooth_bounds_without_three]
  constructor
  · intro h D hD
    apply h D
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD ⊢
    tauto
  · intro h D hD
    by_cases h12 : D=12
    · subst D; exact no_ordinate_class_twelve
    by_cases h108 : D=108
    · subst D; exact no_ordinate_class_one_hundred_eight
    apply h D
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD ⊢
    tauto

#print axioms no_ordinate_negative_square
#print axioms no_ordinate_class_twelve
#print axioms no_ordinate_class_one_hundred_eight
#print axioms remaining_full_bounds

/-- The elliptic equation and this quartic give the same nontrivial-point
question. For the reverse direction one can use x=(u²+v)/2 and y=u*x. -/
theorem no_ordinate_iff_quartic (A : ℚ) (hA : A≠0) :
    NoNonzeroOrdinate A ↔ ∀ u v : ℚ, u^4-4*A=v^2 → u=0 := by
  constructor
  · intro h u v eq
    let x := (u^2+v)/2
    have hx : x≠0 := by
      intro e
      have ev : v= -u^2 := by dsimp [x] at e; linarith
      rw [ev] at eq
      apply hA
      linear_combination -eq/4
    have hc : x^2-u^2*x+A=0 := by dsimp [x]; linear_combination -eq/4
    have yy := h x (u*x) (by linear_combination -x*hc)
    exact (mul_eq_zero.mp yy).resolve_right hx
  · intro h x y eq
    by_contra hy
    have hx : x≠0 := by rintro rfl; norm_num at eq; exact hy eq
    let u:=y/x
    have hux : u^2*x=x^2+A := by dsimp [u]; field_simp; linear_combination eq
    have hu := h u (2*x-u^2) (by linear_combination 4*hux)
    exact (div_ne_zero hy hx) hu

private theorem impossible_product {a b c d t D : ℚ} (h : PositiveRect a b c d)
    (ht : 0<t) (hD : NoNonzeroOrdinate (-108*D)) : edge a b c d≠D*t^4 := by
  intro e
  have eq := marked_curve h ht.ne' e
  have nz := rectangle_positive h
  have hy := hD (marked a b c d t).1 (marked a b c d t).2 (by linear_combination eq)
  have pos : 0<(marked a b c d t).2 := by dsimp [marked]; obtain ⟨_,_⟩ := nz; positivity
  exact pos.ne' hy

/-- Five fourth-power classes remain for a 2,3-supported rectangle without any
rank or torsion assumptions. -/
theorem smooth_classes_five
    {a b c d t : ℚ} (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4)
    (he : edge a b c d=((2:ℚ)^i.val*3^j.val)*t^4) :
    (2:ℚ)^i.val*3^j.val ∈ ([1,4,9,27,36] : List ℚ) := by
  let D : ℚ := (2:ℚ)^i.val*3^j.val
  obtain ⟨k,hk⟩ := even_edge_valuation h
  rw [he,padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity)] at hk
  have h₂ : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide)
  have h₃ : padicValRat 2 (3:ℚ)=0 := by
    rw [show (3:ℚ)=((3:ℤ):ℚ) by norm_num,padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by decide : ¬(2:ℤ)∣3),Nat.cast_zero]
  simp only [padicValRat.pow,h₂,h₃,mul_one,mul_zero,add_zero,Nat.cast_ofNat] at hk
  have ei : i=0 ∨ i=2 := by fin_cases i <;> simp_all <;> omega
  have opts : D=9 ∨ D=27 ∨ D∈([1,4,36] : List ℚ) ∨ D=3 ∨ D=12 ∨ D=108 := by
    dsimp only [D]
    rcases ei with rfl|rfl <;> fin_cases j <;> norm_num
  change D ∈ ([1,4,9,27,36] : List ℚ)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at opts ⊢
  rcases opts with a9|a27|bds|h3|h12|h108
  · tauto
  · tauto
  · tauto
  all_goals exfalso; apply impossible_product h ht (D:=D) _ he
  · rw [h3]; exact no_ordinate_class_three
  · rw [h12]; exact no_ordinate_class_twelve
  · rw [h108]; exact no_ordinate_class_one_hundred_eight

/-- The marked rectangle classification now requires just three of the original
ten elliptic assertions. -/
theorem smooth_classes_from_three_bounds
    (bounds : ∀ D : ℚ, D ∈ ([1,4,36] : List ℚ) → NoNonzeroOrdinate (-108*D))
    {a b c d t : ℚ} (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4)
    (he : edge a b c d=((2:ℚ)^i.val*3^j.val)*t^4) :
    (2:ℚ)^i.val*3^j.val=9 ∨ (2:ℚ)^i.val*3^j.val=27 := by
  let D : ℚ := (2:ℚ)^i.val*3^j.val
  have opts := smooth_classes_five h ht i j he
  change D ∈ _ at opts
  have ex : D ∉ ([1,4,36] : List ℚ) := fun e => impossible_product h ht (bounds D e) he
  change D=9 ∨ D=27
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ex opts
  tauto

/-- Normalized quartics for the three cases left in the rectangle theorem.
These are the remaining arithmetic hypotheses, with nonzero u required. -/
def QuarticExclusion (c : ℚ) : Prop := ∀ u v : ℚ, u^4+c=v^2 → u=0

private theorem normalize_quartic (A s c : ℚ) (hs : s≠0) (hc : c≠0) (e : A=(-c/4)*s^4) :
    NoNonzeroOrdinate A ↔ QuarticExclusion c := by
  rw [e,fourth_scale _ _ hs,no_ordinate_iff_quartic _ (by exact div_ne_zero (neg_ne_zero.mpr hc) (by norm_num))]
  unfold QuarticExclusion
  simp_rw [show ∀ u : ℚ, u^4-4*(-c/4)=u^4+c by intro u; ring]

theorem three_quartics_iff_bounds :
    (QuarticExclusion 27 ∧ QuarticExclusion 108 ∧ QuarticExclusion 12) ↔
    ∀ D : ℚ, D ∈ ([1,4,36] : List ℚ) → NoNonzeroOrdinate (-108*D) := by
  have A := normalize_quartic (-108*1) 2 27 (by norm_num) (by norm_num) (by norm_num)
  have B := normalize_quartic (-108*4) 2 108 (by norm_num) (by norm_num) (by norm_num)
  have C := normalize_quartic (-108*36) 6 12 (by norm_num) (by norm_num) (by norm_num)
  constructor
  · rintro ⟨a,b,c⟩ D h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact A.mpr a
    · exact B.mpr b
    · exact C.mpr c
  · intro h
    exact ⟨A.mp (h 1 (by decide)),B.mp (h 4 (by decide)),C.mp (h 36 (by decide))⟩

#print axioms no_ordinate_iff_quartic
#print axioms smooth_classes_five
#print axioms smooth_classes_from_three_bounds
#print axioms three_quartics_iff_bounds

/-- For square D, every curve with coefficient -108*D has the form -3*c².
Any nonzero ordinate forces another nonzero ordinate whose abscissa has the
rectangle's required square class -3. This uses no torsion or rank bounds. -/
theorem no_ordinate_iff_marked_abscissa (c : ℚ) (hc : c≠0) :
    NoNonzeroOrdinate (-3*c^2) ↔
    ∀ w y : ℚ, y^2=(-3*w^2)^3+(-3*c^2)*(-3*w^2) → y=0 := by
  constructor
  · intro h w y e
    exact h (-3*w^2) y e
  · intro markedOnly
    apply (no_ordinate_iff_quartic _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))).mpr
    intro u v eq
    by_contra hu
    have ev : v^2=u^4+12*c^2 := by linear_combination -eq
    have hv : v≠0 := by intro zero; rw [zero] at ev; nlinarith [sq_pos_of_ne_zero hc,sq_nonneg (u^2)]
    have ne : u^4-12*c^2≠0 := by
      intro zero
      have hs : IsSquare (3:ℚ) := by
        refine ⟨u^2/(2*c),?_⟩
        field_simp
        linear_combination -zero
      norm_num at hs
    let w := 2*c*u/v
    let s := c*(u^4-12*c^2)/v^2
    have hw : w≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hu) hv
    have hs : s≠0 := div_ne_zero (mul_ne_zero hc ne) (pow_ne_zero _ hv)
    have circle : s^2=c^2-3*w^4 := by
      dsimp [s,w]; field_simp
      linear_combination -(v^2+u^4+12*c^2)*ev
    have hzero := markedOnly w (3*w*s) (by linear_combination 9*w^2*circle)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hs hzero

#print axioms no_ordinate_iff_marked_abscissa

/-- For a 2,3-supported rectangle, nonsquare product, class 27 and a slope
integral at 3 are equivalent without any further descent assumptions. -/
theorem smooth_label_at_three {a b c d t : ℚ} (h : PositiveRect a b c d) (ht : 0<t) (i j : Fin 4)
    (he : edge a b c d=((2:ℚ)^i.val*3^j.val)*t^4) :
    let D := (2:ℚ)^i.val*3^j.val
    (¬IsSquare (edge a b c d) ↔ D=27) ∧ (0≤padicValRat 3 (slope a b c d) ↔ D=27) := by
  dsimp only
  let D := (2:ℚ)^i.val*3^j.val
  change edge a b c d=D*t^4 at he
  have options := smooth_classes_five h ht i j he
  change D ∈ _ at options
  have other (hd : D≠27) : IsSquare (edge a b c d) := by
    have sq : IsSquare D := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at options
      rcases options with h|h|h|h|h <;> first | exact False.elim (hd h) | rw [h]; norm_num
    rw [he]
    exact sq.mul ⟨t^2,by ring⟩
  have squareval (sq : IsSquare (edge a b c d)) : Even (padicValRat 3 (edge a b c d)) := by
    obtain ⟨v,hv⟩:=sq
    rw [hv,← pow_two,padicValRat.pow]
    exact ⟨padicValRat 3 v,by ring⟩
  have v27 (hd : D=27) : padicValRat 3 (edge a b c d)=3+4*padicValRat 3 t := by
    have self : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide)
    rw [he,hd,show (27:ℚ) = 3^3 by norm_num,padicValRat.mul (by norm_num) (by positivity),
      padicValRat.pow,padicValRat.pow,self]
    norm_num
  constructor
  · exact ⟨fun h => by_contra fun hd => h (other hd),fun hd sq => by
      obtain ⟨k,hk⟩:=squareval sq; have H:=v27 hd; omega⟩
  · have eq := slope_edge_three h
    dsimp only at eq
    constructor
    · intro integral
      by_contra hn
      obtain ⟨k,hk⟩:=squareval (other hn)
      rw [if_neg (not_lt.mpr integral)] at eq
      omega
    · intro hd
      have H:=v27 hd
      split at eq <;> omega

/-- An even number of the nine normalized classes equal 27 in every complete
2,3-supported grid, including when the square classes 1, 4 or 36 remain in play. -/
theorem even_class27_count {g : Fin 3 → Fin 3 → ℚ} (hg : OrderedCubeGrid g)
    (f₂ f₃ : GridIndex → Fin 4)
    (classes : ∀ q, ClassAt g q ((2:ℚ)^(f₂ q).val*3^(f₃ q).val)) :
    Even ((Finset.univ.filter fun q : GridIndex => (2:ℚ)^(f₂ q).val*3^(f₃ q).val=27).card) := by
  classical
  let D (q : GridIndex) := (2:ℚ)^(f₂ q).val*3^(f₃ q).val
  have hlt (i : Fin 3) : (ends i).1 < (ends i).2 := by fin_cases i <;> decide
  have labels (q : GridIndex) : ¬ zVal g q<0 ↔ D q=27 := by
    obtain ⟨t,ht,e⟩:=classes q
    rw [not_lt]
    exact (smooth_label_at_three (hg _ _ _ _ (hlt q.1) (hlt q.2)) ht (f₂ q) (f₃ q) e).2
  have pop := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun q : GridIndex => zVal g q<0)
  have fs : (Finset.univ.filter fun q => ¬zVal g q<0) =
      (Finset.univ.filter fun q => D q=27) := by
    ext q
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using labels q
  rw [fs] at pop
  change poleCount g + (Finset.univ.filter fun q => D q=27).card = _ at pop
  have size : (Finset.univ : Finset GridIndex).card=9 := by simp [GridIndex]
  rw [size] at pop
  have odd := Nat.odd_iff.mp (odd_number_of_poles hg)
  change Even ((Finset.univ.filter fun q => D q=27).card)
  exact Nat.even_iff.mpr (by omega)

#print axioms smooth_label_at_three
#print axioms even_class27_count

end OMA.SemiMagicCubes.SmoothClassDescent
