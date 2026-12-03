import PrimitiveRootGrid
import WholeSquareOuterSlopeFibers
import WholeSquareOuterSlopeCertifiedHeight
import WholeSquareOuterSlopeDenominators

/-! The canonical ordinary slope certificate of a primitive full grid. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeGrid

open ResearchClaims PrimitiveRoots WholeSquareOuterSlopeCertificate

def rowSlope (g : Grid ℤ) (i : Fin 3) : ℚ :=
  WholeSquareOuterSlopeDenominators.slope (g i 0) (g i 1) (g i 2)

def colSlope (g : Grid ℤ) (j : Fin 3) : ℚ :=
  rowSlope (fun i j => g j i) j

def horizontalDen (g : Grid ℤ) : ℕ := (rowSlope g 0).den.lcm (rowSlope g 2).den
def verticalDen (g : Grid ℤ) : ℕ := (colSlope g 0).den.lcm (colSlope g 2).den
def outerDen (g : Grid ℤ) : ℕ := (horizontalDen g).lcm (verticalDen g)
def outerProduct (g : Grid ℤ) : ℕ := (rowSlope g 0).den*(rowSlope g 2).den*
  ((colSlope g 0).den*(colSlope g 2).den)

def numerator (s : ℚ) (H : ℕ) : ℤ :=
  let k : ℕ := H / s.den
  s.num * (k : ℤ)

theorem num_eq {s : ℚ} {H : ℕ} (dv : s.den∣H) :
    (numerator s H : ℚ)=s*H := by
  simp only [numerator,Int.cast_mul,Int.cast_natCast]
  rw [← s.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' dv]

private theorem lst {K : Type} [CommRing K] [LinearOrder K] {g : Grid K}
    (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3 := hg.2.2.2.2 i j

private theorem row_window {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0<rowSlope g i ∧ rowSlope g i<1 := by
  have sm := hg.2.2.1 i
  have h₁ : g i 0<g i 1 := sm (by decide)
  have h₂ : g i 1<g i 2 := sm (by decide)
  have pos : 0<(g i 2:ℚ)-g i 0 := sub_pos.mpr (by exact_mod_cast h₁.trans h₂)
  have q : (g i 1:ℚ)<g i 2 := by exact_mod_cast h₂
  unfold rowSlope WholeSquareOuterSlopeDenominators.slope
  exact ⟨div_pos (sub_pos.mpr (by exact_mod_cast h₁)) pos,
    (div_lt_one pos).mpr (sub_lt_sub_right q _)⟩

private theorem row_strict {g : Grid ℤ} (hg : SortedRootGrid g) :
    rowSlope g 2<rowSlope g 0 := by
  let V := g 2 0^3-g 0 0^3
  have vp : 0<V := sub_pos.mpr
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.2.1 0 (by decide)))
  have l (j : Fin 3) : g 2 j^3=g 0 j^3+V := by dsimp [V]; linarith only [lst hg 2 j]
  exact WholeSquareOuterSlopeFibers.ordered_slopes (hg.2.2.1 0) (hg.2.2.1 2)
    (hg.2.1 0 0) (hg.2.1 2 0) vp l

theorem normalized_corners (a b c d : ℤ) (ha : 0<a) :
    ∃ m A B C D : ℤ, 0 < m ∧ m*A=a ∧ m*B=b ∧ m*C=c ∧ m*D=d ∧
      ∃ w x y z : ℤ, w*A+x*C+y*B+z*D=1 := by
  let l := Int.gcd a b
  let r := Int.gcd c d
  let m : ℤ := Int.gcd (l:ℤ) (r:ℤ)
  have lz : (l:ℤ)≠0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left b ha.ne').ne'
  have mp : 0 < m := by
    change (0:ℤ)<(Int.gcd (l:ℤ) (r:ℤ):ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (r:ℤ) lz
  have f {z : ℤ} (dz : m∣z) : m*(z/m)=z := by rw [mul_comm,Int.ediv_mul_cancel dz]
  have la : m∣(l:ℤ) := Int.gcd_dvd_left _ _
  have ra : m∣(r:ℤ) := Int.gcd_dvd_right _ _
  have ea := f (la.trans (Int.gcd_dvd_left a b))
  have eb := f (la.trans (Int.gcd_dvd_right a b))
  have ec := f (ra.trans (Int.gcd_dvd_left c d))
  have ed := f (ra.trans (Int.gcd_dvd_right c d))
  let x := Int.gcdA (l:ℤ) (r:ℤ)
  let y := Int.gcdB (l:ℤ) (r:ℤ)
  have bz : m = (x*Int.gcdA a b)*a + (y*Int.gcdA c d)*c +
      (x*Int.gcdB a b)*b+(y*Int.gcdB c d)*d := by
    calc m = (l:ℤ)*x+(r:ℤ)*y := Int.gcd_eq_gcd_ab _ _
      _ = _ := by dsimp [l,r]; rw [Int.gcd_eq_gcd_ab a b,Int.gcd_eq_gcd_ab c d]; ring
  refine ⟨m,a/m,b/m,c/m,d/m,mp,ea,eb,ec,ed,
    x*Int.gcdA a b,y*Int.gcdA c d,x*Int.gcdB a b,y*Int.gcdB c d,?_⟩
  apply mul_left_cancel₀ mp.ne'
  linear_combination -bz + (x*Int.gcdA a b)*ea+(y*Int.gcdA c d)*ec+
    (x*Int.gcdB a b)*eb+(y*Int.gcdB c d)*ed

theorem scaled_midpoint {m A B x z y : ℤ} {H : ℕ}
    (xz : x<z) (ex : m*A=x) (ez : m*B=z)
    (dv : (WholeSquareOuterSlopeDenominators.slope x y z).den∣H) :
    m*((H:ℤ)*A+numerator (WholeSquareOuterSlopeDenominators.slope x y z) H*(B-A))=(H:ℤ)*y := by
  let s := WholeSquareOuterSlopeDenominators.slope x y z
  have sz : (z:ℚ)-(x:ℚ)≠0 := by exact_mod_cast (sub_ne_zero.mpr xz.ne')
  have e : s*((z:ℚ)-(x:ℚ))=(y:ℚ)-x := div_mul_cancel₀ _ sz
  change m*((H:ℤ)*A+numerator s H*(B-A))=(H:ℤ)*y
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [num_eq dv]
  have hx : (m:ℚ)*A=x := by exact_mod_cast ex
  have hz : (m:ℚ)*B=z := by exact_mod_cast ez
  linear_combination (H:ℚ)*e+(H:ℚ)*(1-s)*hx+(H:ℚ)*s*hz

private theorem scale_dvd_primitive {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g)
    {m N : ℤ} (mp : 0 < m) (d : ∀ i j, m∣N*g i j) : m∣N := by
  let s : ℚ := (N:ℚ)/m
  have mn : (m:ℚ)≠0 := by exact_mod_cast mp.ne'
  have clear (i j : Fin 3) : (s.den:ℤ)∣g i j := by
    obtain ⟨k,e⟩ := d i j
    have gn : (g i j:ℚ)≠0 := by exact_mod_cast (hg.2.1 i j).ne'
    have h : s*(g i j:ℚ)=k := by
      have e' : (N:ℚ)*g i j=(m:ℚ)*k := by exact_mod_cast e
      dsimp [s]
      field_simp [mn]
      exact e'
    rw [show s=((k:ℤ):ℚ)/(g i j:ℚ) from (eq_div_iff gn).mpr h,← Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  have one : s.den=1 := by
    by_contra hn
    obtain ⟨p,hp',pd⟩ := Nat.exists_prime_and_dvd hn
    exact hp p hp' (fun i j => (Int.natCast_dvd_natCast.mpr pd).trans (clear i j))
  refine ⟨s.num,?_⟩
  have e : (s.num:ℚ)=s := (Rat.den_eq_one_iff _).mp one
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [e]
  dsimp [s]
  field_simp [mn]

/-- The normalized perimeter at common axis denominators, with integral scale bounded by their lcm. -/
structure Perimeter (H V N Z : ℤ) where
  A : ℤ
  C : ℤ
  u : ℤ
  v : ℤ
  p : ℤ
  r : ℤ
  a : ℤ
  c : ℤ
  Apos : 0<A
  AC : A<C
  upos : 0<u
  vpos : 0<v
  horiz : 0<r ∧ r<p ∧ p<H
  vert : 0<c ∧ c<a ∧ a<V
  prim : ∃ w x y z : ℤ, w*A+x*C+y*(A+u)+z*(C+v)=1
  o : outer A C u v=0
  h : p*u*scaledQuad p H A u-r*v*scaledQuad r H C v=0
  f : ((V-a)*A+a*C)^3-((V-c)*(A+u)+c*(C+v))^3 +
    V^3*((A+u)^3-A^3)=0
  scale : Z≤N*(C+v)

theorem normalized_perimeter {g : Grid ℤ} (hg : SortedRootGrid g) (hp : Primitive g) :
    Nonempty (Perimeter (horizontalDen g) (verticalDen g) (outerDen g) (g 2 2)) := by
  let H := horizontalDen g
  let V := verticalDen g
  let N := outerDen g
  let p := numerator (rowSlope g 0) H
  let r := numerator (rowSlope g 2) H
  let a := numerator (colSlope g 0) V
  let c := numerator (colSlope g 2) V
  have hgT := AxialSearch.transpose_grid hg
  have d0 : (rowSlope g 0).den∣H := Nat.dvd_lcm_left _ _
  have d2 : (rowSlope g 2).den∣H := Nat.dvd_lcm_right _ _
  have e0 : (colSlope g 0).den∣V := Nat.dvd_lcm_left _ _
  have e2 : (colSlope g 2).den∣V := Nat.dvd_lcm_right _ _
  have Hpos : 0<H := Nat.lcm_pos (rowSlope g 0).den_pos (rowSlope g 2).den_pos
  have Vpos : 0<V := Nat.lcm_pos (colSlope g 0).den_pos (colSlope g 2).den_pos
  have num_order {x y : ℚ} {T : ℕ} (dX : x.den∣T) (dY : y.den∣T)
      (tp : 0<T) (x0 : 0<x) (xy : x<y) (y1 : y<1) :
      0<numerator x T ∧ numerator x T<numerator y T ∧ numerator y T<(T:ℤ) := by
    have tq : (0:ℚ)<T := by exact_mod_cast tp
    constructor
    · exact_mod_cast (show (0:ℚ)<(numerator x T:ℚ) by rw [num_eq dX]; positivity)
    constructor
    · exact_mod_cast (show (numerator x T:ℚ)<(numerator y T:ℚ) by
        rw [num_eq dX,num_eq dY]; exact mul_lt_mul_of_pos_right xy tq)
    · exact_mod_cast (show (numerator y T:ℚ)<(T:ℚ) by
        rw [num_eq dY]; simpa using mul_lt_mul_of_pos_right y1 tq)
  have nh : 0<r ∧ r<p ∧ p<(H:ℤ) :=
    num_order d2 d0 Hpos (row_window hg 2).1 (row_strict hg) (row_window hg 0).2
  have nv : 0<c ∧ c<a ∧ a<(V:ℤ) :=
    num_order e2 e0 Vpos (row_window hgT 2).1 (row_strict hgT) (row_window hgT 0).2
  obtain ⟨m,A,B,C,D,mp,aa,bb,cc,dd,primitive⟩ :=
    normalized_corners (g 0 0) (g 0 2) (g 2 0) (g 2 2) (hg.2.1 0 0)
  let u := B-A
  let v := D-C
  have ap : 0<A := pos_of_mul_pos_right (aa ▸ hg.2.1 0 0) mp.le
  have ac : A<C := lt_of_mul_lt_mul_left (by rw [aa,cc]; exact hg.2.2.2.1 0 (by decide)) mp.le
  have up : 0<u := sub_pos.mpr (lt_of_mul_lt_mul_left (by rw [aa,bb]; exact hg.2.2.1 0 (by decide)) mp.le)
  have vp : 0<v := sub_pos.mpr (lt_of_mul_lt_mul_left (by rw [cc,dd]; exact hg.2.2.1 2 (by decide)) mp.le)
  have eu : A+u=B := by dsimp [u]; ring
  have ev : C+v=D := by dsimp [v]; ring
  have m01 : m*((H:ℤ)*A+p*u)=(H:ℤ)*g 0 1 :=
    scaled_midpoint (hg.2.2.1 0 (by decide)) aa bb d0
  have m21 : m*((H:ℤ)*C+r*v)=(H:ℤ)*g 2 1 :=
    scaled_midpoint (hg.2.2.1 2 (by decide)) cc dd d2
  have m10 : m*((V:ℤ)*A+a*(C-A))=(V:ℤ)*g 1 0 :=
    scaled_midpoint (hg.2.2.2.1 0 (by decide)) aa cc e0
  have m12 : m*((V:ℤ)*B+c*(D-B))=(V:ℤ)*g 1 2 :=
    scaled_midpoint (hg.2.2.2.1 2 (by decide)) bb dd e2
  have hm : m^3≠0 := pow_ne_zero _ mp.ne'
  have o : outer A C u v=0 := by
    apply (mul_eq_zero.mp (show m^3*outer A C u v=0 from ?_)).resolve_left hm
    calc _ = (m*B)^3-(m*A)^3-(m*D)^3+(m*C)^3 := by unfold outer quad; dsimp [u,v]; ring
      _ = _ := by rw [aa,bb,cc,dd]; linear_combination -lst hg 2 2
  have h : p*u*scaledQuad p H A u-r*v*scaledQuad r H C v=0 := by
    apply (mul_eq_zero.mp (show m^3*(p*u*scaledQuad p H A u-r*v*scaledQuad r H C v)=0 from ?_)).resolve_left hm
    calc _ = (m*((H:ℤ)*A+p*u))^3-(H:ℤ)^3*(m*A)^3 -
              (m*((H:ℤ)*C+r*v))^3+(H:ℤ)^3*(m*C)^3 := by unfold scaledQuad; ring
      _ = _ := by rw [m01,m21,aa,cc]; linear_combination -(H:ℤ)^3*lst hg 2 1
  have f : (((V:ℤ)-a)*A+a*C)^3-(((V:ℤ)-c)*(A+u)+c*(C+v))^3 +
      (V:ℤ)^3*((A+u)^3-A^3)=0 := by
    rw [eu,ev]
    apply (mul_eq_zero.mp (show m^3*((((V:ℤ)-a)*A+a*C)^3-(((V:ℤ)-c)*B+c*D)^3 +
        (V:ℤ)^3*(B^3-A^3))=0 from ?_)).resolve_left hm
    calc _ = (m*((V:ℤ)*A+a*(C-A)))^3-(m*((V:ℤ)*B+c*(D-B)))^3+
              (V:ℤ)^3*((m*B)^3-(m*A)^3) := by ring
      _ = _ := by rw [m10,m12,bb,aa]; linear_combination -(V:ℤ)^3*lst hg 1 2
  have hdH : (H:ℤ)∣(N:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left _ _)
  have hdV : (V:ℤ)∣(N:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right _ _)
  have lift {T x w : ℤ} (hT : T∣(N:ℤ)) (ex : m*w=T*x) : m∣(N:ℤ)*x := by
    obtain ⟨k,kp⟩ := hT
    exact ⟨k*w,by rw [kp]; linear_combination -k*ex⟩
  have center : m∣(N:ℤ)*g 1 1 := by
    have pp {y : ℤ} (h : m∣y) : m^3∣y^3 :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mpr h
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 3) (by decide)).mp
    rw [show ((N:ℤ)*g 1 1)^3=((N:ℤ)*g 1 0)^3+((N:ℤ)*g 0 1)^3-((N:ℤ)*g 0 0)^3 by
      linear_combination (N:ℤ)^3*lst hg 1 1]
    exact dvd_sub (dvd_add (pp (lift hdV m10)) (pp (lift hdH m01)))
      (pp (dvd_mul_of_dvd_right ⟨A,aa.symm⟩ _))
  have all (i j : Fin 3) : m∣(N:ℤ)*g i j := by
    fin_cases i <;> fin_cases j
    · exact dvd_mul_of_dvd_right ⟨A,aa.symm⟩ _
    · exact lift hdH m01
    · exact dvd_mul_of_dvd_right ⟨B,bb.symm⟩ _
    · exact lift hdV m10
    · exact center
    · exact lift hdV m12
    · exact dvd_mul_of_dvd_right ⟨C,cc.symm⟩ _
    · exact lift hdH m21
    · exact dvd_mul_of_dvd_right ⟨D,dd.symm⟩ _
  have Npos : 0<N := Nat.lcm_pos Hpos Vpos
  have mn : m≤(N:ℤ) := Int.le_of_dvd (by exact_mod_cast Npos) (scale_dvd_primitive hg hp mp all)
  refine ⟨⟨A,C,u,v,p,r,a,c,ap,ac,up,vp,nh,nv,?_,o,h,f,?_⟩⟩
  · simpa only [eu,ev] using primitive
  · rw [ev,←dd]
    exact mul_le_mul_of_nonneg_right mn (by linarith)

#print axioms normalized_perimeter

end OMA.SemiMagicCubes.WholeSquareOuterSlopeGrid
