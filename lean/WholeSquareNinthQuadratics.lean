import WholeSquareAdaptiveRectangle

/-! Quadratic eliminants from one southeast cube, with all four base spans retained. -/
namespace OMA.SemiMagicCubes.WholeSquareNinthQuadratics

open ResearchClaims

/-- The three constraints on the marked perimeter. The southeast entry is free. -/
def Perimeter {K : Type} [CommRing K] (g : Grid K) : Prop :=
  g 0 0^3+g 1 1^3=g 0 1^3+g 1 0^3 ∧
  g 2 1^3-g 2 0^3=g 0 1^3-g 0 0^3 ∧
  g 1 2^3-g 0 2^3=g 1 0^3-g 0 0^3

def target {K : Type} [CommRing K] (g : Grid K) :=
  g 0 2^3+g 2 0^3-g 0 0^3

def span {K : Type} [CommRing K] (g : Grid K) (i j : Fin 3) :=
  g i 2+g 2 j-g i j

theorem shared_target {K : Type} [CommRing K] {g : Grid K} (h : Perimeter g)
    {i j : Fin 3} (hi : i≠2) (hj : j≠2) :
    g i 2^3+g 2 j^3-g i j^3=target g := by
  obtain ⟨a,b,c⟩ := h
  have two (t : Fin 3) (e : t≠2) : t=0 ∨ t=1 := by fin_cases t <;> simp_all
  rcases two i hi with rfl|rfl <;> rcases two j hj with rfl|rfl
  · rfl
  · unfold target
    linear_combination b
  · unfold target
    linear_combination c
  · unfold target
    linear_combination b+c-a

def residual {K : Type*} [CommRing K] (N z : K) := z^3-N

def credit {K : Type*} [CommRing K] (N s : K) := s^3-N

def quadratic {K : Type*} [CommRing K] (N s z t : K) :=
  (s-z)*(t^2+s*t+s^2)-credit N s

/-- Polynomial division, valid even when the candidate ninth root is wrong. -/
theorem quotient_identity {K : Type*} [CommRing K] (N s z t : K) :
    quadratic N s z t=(s-z)*(t-z)*(t+s+z)-residual N z := by
  unfold quadratic credit residual
  ring

theorem divide_common_cubic {K : Type*} [CommRing K] (N s z t : K) :
    quadratic N s z t=(t-z)*(t^2+s*t+s^2)-(t^3-N) := by
  unfold quadratic credit
  ring

def qDisc {K : Type*} [CommRing K] (N s z : K) :=
  ((s-z)*s)^2-4*(s-z)*((s-z)*s^2-credit N s)

theorem discriminant_defect {K : Type*} [CommRing K] (N s z : K) :
    qDisc N s z=((s-z)*(s+2*z))^2 + 4*(s-z)*residual N z := by
  unfold qDisc credit residual
  ring

/-- The four prescribed square roots have one shared affine ordinate. -/
theorem four_physical_squares {g : Grid ℚ} (h : Perimeter g)
    (exact : g 2 2^3=target g) {i j : Fin 3} (hi : i≠2) (hj : j≠2) :
    let s := span g i j
    let z := g 2 2
    let C := s^3-(g i 2^3+g 2 j^3-g i j^3)
    ((s-z)*s)^2-4*(s-z)*((s-z)*s^2-C)=((s-z)*(s+2*z))^2 := by
  dsimp only
  rw [shared_target h hi hj]
  change qDisc (target g) (span g i j) (g 2 2)=_
  rw [discriminant_defect,residual,exact,sub_self,mul_zero,add_zero]

theorem prescribed_square_iff {N s z : ℚ} (hn : s≠z) :
    qDisc N s z=((s-z)*(s+2*z))^2 ↔ z^3=N := by
  rw [discriminant_defect]
  constructor
  · intro e
    have q : 4*(s-z)*residual N z=0 := by linarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)))
  · intro e
    simp [residual,e]

/-- The usual determinant formula for the resultant of two quadratics. -/
def res2 {K : Type*} [CommRing K] (a b c d e f : K) :=
  (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

def pairResultant {K : Type*} [CommRing K] (N s u z : K) :=
  res2 (s-z) ((s-z)*s) ((s-z)*s^2-credit N s)
       (u-z) ((u-z)*u) ((u-z)*u^2-credit N u)

def secantFactor {K : Type*} [CommRing K] (N s u z : K) :=
  (s^2+s*u+u^2)*(z-s)+credit N s

/-- The residual and the only secondary factor. The latter is linear in
the candidate ninth root even before the exact cube equation. -/
theorem resultant_factor {K : Type*} [CommRing K] (N s u z : K) :
    pairResultant N s u z=(s-u)^2*residual N z*secantFactor N s u z := by
  unfold pairResultant res2 residual secantFactor credit
  ring

theorem secant_from_defect {K : Type*} [CommRing K] (N s u z : K) :
    secantFactor N s u z=residual N z-(s-z)*(u-z)*(s+u+z) := by
  unfold secantFactor credit residual
  ring

theorem secant_difference {K : Type*} [CommRing K] (N s u v z : K) :
    secantFactor N s u z-secantFactor N s v z =
      (u-v)*(s+u+v)*(z-s) := by
  unfold secantFactor credit
  ring

/-- Three distinct positive spans eliminate the secondary factor without
any height or content hypothesis. -/
theorem two_resultants_iff {N s u v z : ℚ}
    (su : s≠u) (sv : s≠v) (uv : u≠v)
    (p : 0<s+u+v) :
    pairResultant N s u z=0 ∧ pairResultant N s v z=0 ↔ z^3=N := by
  constructor
  · rintro ⟨e,f⟩
    by_contra h
    have En : residual N z≠0 := sub_ne_zero.mpr h
    rw [resultant_factor] at e f
    have a := (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr su)) En)
    have b := (mul_eq_zero.mp f).resolve_left
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr sv)) En)
    by_cases zs : z=s
    · rw [zs] at En a
      simp only [secantFactor,sub_self,mul_zero,zero_add] at a
      exact En a
    have c := secant_difference N s u v z
    rw [a,b,sub_self] at c
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr uv) p.ne') (sub_ne_zero.mpr zs)) c.symm
  · intro e
    simp [resultant_factor,residual,e]

/-- The normalized pair eliminant retains the divided first factor, not
an extra derivative factor from the common cubic. -/
theorem secant_elimination {K : Type*} [CommRing K] (N s u v z : K) :
    (s^2+s*v+v^2)*secantFactor N s u z -
    (s^2+s*u+u^2)*secantFactor N s v z = -(u-v)*(s+u+v)*credit N s := by
  unfold secantFactor credit
  ring

/-- Resultant of the two monic linear cofactors after removing the shared
root and the two mixed factors. -/
def linearCofactorResultant {K : Type*} [CommRing K] (s u z : K) :=
  (u+z)-(s+z)

theorem linear_cofactor {K : Type*} [CommRing K] (s u z : K) :
    linearCofactorResultant s u z=u-s := by
  unfold linearCofactorResultant
  ring

/-- Resultant of T²+zT+z² and (s-z)(T+s+z). -/
def cubicCofactorResultant {K : Type*} [CommRing K] (s z : K) :=
  (s-z)^2*((s+z)^2-z*(s+z)+z^2)

theorem cubic_cofactor_specialization {K : Type*} [CommRing K] (s z : K) :
    cubicCofactorResultant s z=(s-z)*credit (z^3) s := by
  unfold cubicCofactorResultant credit
  ring

theorem cubic_cofactor_at_zero {K : Type*} [CommRing K] (s : K) :
    cubicCofactorResultant s 0=s^4 := by
  unfold cubicCofactorResultant
  ring

/-- At a prime of z, a unit span produces a unit reduced resultant.
This tests the quotient after removing the known common root. -/
theorem local_no_derivative_factor {K : Type*} [Field K] {b₀ b₁ c a₀ a₁ : K}
    (three : (3:K)≠0) (b0 : b₀≠0) (b1 : b₁≠0) (cn : c≠0) (ne : b₀≠b₁)
    (e₀ : a₀^3=b₀^3+c^3) (e₁ : a₁^3=b₁^3+c^3) :
    cubicCofactorResultant (b₀+c-a₀) 0≠0 ∨
    cubicCofactorResultant (b₁+c-a₁) 0≠0 := by
  have force {a b : K} (bn : b≠0) (e : a^3=b^3+c^3) (s : b+c-a=0) :
      b+c=0 := by
    have p : 3*b*c*(b+c)=0 := by
      have ae : a=b+c := (sub_eq_zero.mp s).symm
      rw [ae] at e
      linear_combination e
    exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero (mul_ne_zero three bn) cn)
  rw [cubic_cofactor_at_zero,cubic_cofactor_at_zero]
  by_contra! h
  have e0 : b₀+c-a₀=0 := by by_contra en; exact pow_ne_zero 4 en h.1
  have e1 : b₁+c-a₁=0 := by by_contra en; exact pow_ne_zero 4 en h.2
  exact ne (add_right_cancel ((force b0 e₀ e0).trans (force b1 e₁ e1).symm))

/-- Determinant of multiplication by a+bT+cT² in the monic cubic
algebra with T³=N. In particular it is its resultant with T³−N. -/
def cubicNorm {K : Type*} [CommRing K] (N a b c : K) :=
  a^3+N*b^3+N^2*c^3-3*N*a*b*c

theorem cubic_resultant_factor {K : Type*} [CommRing K] (N s z : K) :
    cubicNorm N ((s-z)*s^2-credit N s) ((s-z)*s) (s-z) =
      -(residual N z)*(credit N s)^2 := by
  unfold cubicNorm credit residual
  ring

/-- The version using the mixed difference as the fixed step. -/
def centeredDisc {K : Type*} [CommRing K] (N s z : K) :=
  (3*(s-z)^2)^2-4*(3*(s-z))*((s-z)^3-credit N s)

theorem centered_square_defect {K : Type*} [CommRing K] (N s z : K) :
    centeredDisc N s z=(3*(s-z)*(s+z))^2+12*(s-z)*residual N z := by
  unfold centeredDisc credit residual
  ring

theorem centered_physical_square {g : Grid ℚ} (e : g 2 2^3=target g) (i j : Fin 3) :
    centeredDisc (target g) (span g i j) (g 2 2) =
      (3*(span g i j-g 2 2)*(span g i j+g 2 2))^2 := by
  rw [centered_square_defect,residual,e,sub_self,mul_zero,add_zero]

private theorem positive_mixed {a b c d : ℚ} (pos : 0<a)
    (ab : a<b) (ac : a<c) (cube : a^3+d^3=b^3+c^3) :
    0<b+c-a-d := by
  have p := mul_pos
    (mul_pos (mul_pos (by decide : (0:ℚ)<3) (sub_pos.mpr ab)) (sub_pos.mpr ac))
    (add_pos (pos.trans ab) (pos.trans ac))
  have e : (b+c-a)^3-d^3=3*(b-a)*(c-a)*(b+c) := by
    linear_combination -cube
  have h : d^3<(b+c-a)^3 := sub_pos.mp (e ▸ p)
  linarith only [(Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp h]

/-- These comparisons use only the marked cubes. In particular the middle
spans may tie without destroying the three distinct spans needed. -/
theorem ordered_spans {g : Grid ℚ} (h : Perimeter g)
    (pos : ∀ i j, 0<g i j) (row : ∀ i, StrictMono (g i))
    (col : ∀ j, StrictMono (fun i => g i j)) :
    span g 0 1<span g 0 0 ∧ span g 1 1<span g 0 1 ∧
    span g 1 0<span g 0 0 ∧ span g 1 1<span g 1 0 := by
  obtain ⟨a,b,c⟩ := h
  have e₀ : g 0 0^3+g 2 1^3=g 0 1^3+g 2 0^3 := by linear_combination b
  have e₁ : g 0 1^3+g 1 2^3=g 0 2^3+g 1 1^3 := by linear_combination c-a
  have e₂ : g 0 0^3+g 1 2^3=g 0 2^3+g 1 0^3 := by linear_combination c
  have e₃ : g 1 0^3+g 2 1^3=g 1 1^3+g 2 0^3 := by linear_combination b-a
  have m₀ := positive_mixed (pos 0 0) (row 0 (by decide : (0:Fin 3)<1))
    (col 0 (by decide : (0:Fin 3)<2)) e₀
  have m₁ := positive_mixed (pos 0 1) (row 0 (by decide : (1:Fin 3)<2))
    (col 1 (by decide : (0:Fin 3)<1)) e₁
  have m₂ := positive_mixed (pos 0 0) (row 0 (by decide : (0:Fin 3)<2))
    (col 0 (by decide : (0:Fin 3)<1)) e₂
  have m₃ := positive_mixed (pos 1 0) (row 1 (by decide : (0:Fin 3)<1))
    (col 0 (by decide : (1:Fin 3)<2)) e₃
  unfold span
  exact ⟨by linarith only [m₀],by linarith only [m₁],by linarith only [m₂],by linarith only [m₃]⟩

/-- The secant's secondary zero is a rational number determined by the
eight known roots. -/
def secondaryZero (N s u : ℚ) : ℚ :=
  s-credit N s/(s^2+s*u+u^2)

theorem positive_secant_error {s u z : ℚ} (zp : 0<z) (hs : z<s) (hu : z<u) :
    0<secondaryZero (z^3) s u-z ∧
    z*(secondaryZero (z^3) s u-z)<(s-z)*(u-z) := by
  let A := s^2+s*u+u^2
  have sp := zp.trans hs
  have up := zp.trans hu
  have Ap : 0<A := add_pos (add_pos (sq_pos_of_pos sp) (mul_pos sp up)) (sq_pos_of_pos up)
  have ex : secondaryZero (z^3) s u-z=(s-z)*(u-z)*(s+u+z)/A := by
    unfold secondaryZero credit
    change s-(s^3-z^3)/A-z=(s-z)*(u-z)*(s+u+z)/A
    field_simp [Ap.ne']
    dsimp [A]
    ring
  have rp : 0<(s-z)*(u-z) := mul_pos (sub_pos.mpr hs) (sub_pos.mpr hu)
  have sm : 0<s+u+z := add_pos (add_pos sp up) zp
  constructor
  · rw [ex]
    exact div_pos (mul_pos rp sm) Ap
  · have bz : z*(s+u+z)<A := by
      dsimp [A]
      nlinarith only [mul_lt_mul_of_pos_right hs sp,mul_lt_mul_of_pos_right hu up,
        mul_lt_mul_of_pos_right hs zp,mul_lt_mul_of_pos_left hu sp]
    rw [ex,←mul_div_assoc]
    apply (div_lt_iff₀ Ap).mpr
    calc
      z*((s-z)*(u-z)*(s+u+z)) = (s-z)*(u-z)*(z*(s+u+z)) := by ring
      _ < (s-z)*(u-z)*A := mul_lt_mul_of_pos_left bz rp

/-- This is the numerical upper bound obtained by rational approximation
to the secondary zero. Its reduced denominator is part of the bound. -/
theorem approximation_bound {s u z : ℤ} (zp : 0<z) (hs : z<s) (hu : z<u) :
    let T := secondaryZero ((z:ℚ)^3) s u
    z < (T.den:ℤ)*(s-z)*(u-z) := by
  let T := secondaryZero ((z:ℚ)^3) s u
  let D : ℚ := T.den
  let E := T-(z:ℚ)
  have e := positive_secant_error (by exact_mod_cast zp : (0:ℚ)<z)
    (by exact_mod_cast hs : (z:ℚ)<s) (by exact_mod_cast hu : (z:ℚ)<u)
  have ep : 0<E := e.1
  have De : (E.den:ℚ)=D := by simp [E,D,Rat.sub_intCast_den]
  have dp : 0<D := by dsimp [D]; exact_mod_cast T.den_pos
  have num : (E.num:ℚ)=E*D := by
    have q := (Rat.mul_den_eq_num E).symm
    rw [De] at q
    exact q
  have numpos : 0<E.num := by exact_mod_cast (show (0:ℚ)<E.num by rw [num]; exact mul_pos ep dp)
  have size : (1:ℚ)≤E*D := by rw [←num]; exact_mod_cast (show (1:ℤ)≤E.num by omega)
  have zq : (0:ℚ)<z := by exact_mod_cast zp
  have ed : (z:ℚ)*E<((s:ℚ)-z)*((u:ℚ)-z) := e.2
  have bound : (z:ℚ)<(T.den:ℚ)*((s:ℚ)-z)*((u:ℚ)-z) := by
    change (z:ℚ)<D*((s:ℚ)-z)*((u:ℚ)-z)
    calc
      (z:ℚ) ≤ (z:ℚ)*(E*D) := by simpa using mul_le_mul_of_nonneg_left size zq.le
      _ = ((z:ℚ)*E)*D := by ring
      _ < (((s:ℚ)-z)*((u:ℚ)-z))*D := mul_lt_mul_of_pos_right ed dp
      _ = _ := by ring
  change z < (T.den:ℤ)*(s-z)*(u-z)
  exact_mod_cast bound

open WholeSquareLocalGapContent (Corners)
open WholeSquareRectangleWidth (Completion table)

/-- The fixed-corner product chart supplies the perimeter before checking
whether the freely assigned ninth coordinate is the common cube root. -/
theorem elliptic_perimeter (r : Corners) (p : Completion) (base : r.additive)
    (h : p.y^3-p.x^3=(r.b:ℚ)^3-(r.a:ℚ)^3)
    (v : p.v^3-p.u^3=(r.c:ℚ)^3-(r.a:ℚ)^3) :
    Perimeter (table r p) ∧ target (table r p)=p.x^3+p.u^3-(r.a:ℚ)^3 := by
  have b : (r.a:ℚ)^3+(r.d:ℚ)^3=(r.b:ℚ)^3+(r.c:ℚ)^3 := by
    exact_mod_cast (show r.a^3+r.d^3=r.b^3+r.c^3 from base)
  refine ⟨⟨b,h,v⟩,?_⟩
  change p.u^3+p.x^3-(r.a:ℚ)^3=p.x^3+p.u^3-(r.a:ℚ)^3
  ring

theorem ordered_perimeter_resultants {g : Grid ℚ} (h : Perimeter g)
    (pos : ∀ i j, 0<g i j) (row : ∀ i, StrictMono (g i))
    (col : ∀ j, StrictMono (fun i => g i j)) :
    pairResultant (target g) (span g 0 0) (span g 0 1) (g 2 2)=0 ∧
    pairResultant (target g) (span g 0 0) (span g 1 1) (g 2 2)=0 ↔
    g 2 2^3=target g := by
  obtain ⟨m,n,_,_⟩ := ordered_spans h pos row col
  have p (i j : Fin 3) (hj : j<2) : 0<span g i j := by
    unfold span
    linarith only [pos 2 j,row i hj]
  have sp := add_pos (add_pos (p 0 0 (by decide)) (p 0 1 (by decide))) (p 1 1 (by decide))
  exact two_resultants_iff m.ne' (n.trans m).ne' n.ne' sp

def local11 : Grid (ZMod 11) :=
  ![![10,8,6],![1,2,4],![9,10,0]]

/-- Exact specialization of the two cofactor resultants at a prime of z. -/
theorem local11_exact :
    Perimeter local11 ∧ local11 2 2^3=target local11 ∧
    cubicCofactorResultant (span local11 0 0) (local11 2 2)≠0 ∧
    linearCofactorResultant (span local11 0 0) (span local11 0 1) (local11 2 2)≠0 := by
  unfold Perimeter target cubicCofactorResultant linearCofactorResultant span local11
  decide +kernel

#print axioms elliptic_perimeter
#print axioms ordered_perimeter_resultants
#print axioms local11_exact
#print axioms cubic_resultant_factor
#print axioms centered_square_defect
#print axioms centered_physical_square
#print axioms ordered_spans
#print axioms positive_secant_error
#print axioms approximation_bound

private theorem homogeneous_gcd (n : ℕ) (f : ℤ → ℤ → ℤ)
    (hom : ∀ d a b : ℤ, f (d*a) (d*b)=d^n*f a b)
    (rem : ∀ a b : ℤ, ∃ L : ℤ, f a b=a^n+b*L)
    {s z : ℤ} (zn : z≠0) : Int.gcd (z^n) (f s z)=(Int.gcd s z)^n := by
  let d : ℤ := Int.gcd s z
  have dn : d≠0 := by
    dsimp [d]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_right s zn).ne'
  obtain ⟨a,hs⟩ := Int.gcd_dvd_left s z
  obtain ⟨b,hz⟩ := Int.gcd_dvd_right s z
  change s=d*a at hs
  change z=d*b at hz
  let A := Int.gcdA s z
  let B := Int.gcdB s z
  have bez : d=s*A+z*B := Int.gcd_eq_gcd_ab s z
  have cp : IsCoprime a b := by
    refine ⟨A,B,?_⟩
    rw [hs,hz] at bez
    apply mul_left_cancel₀ dn
    linear_combination -bez
  obtain ⟨u,v,h⟩ := (cp.pow_left : IsCoprime (a^n) b)
  obtain ⟨L,eq⟩ := rem a b
  have co : IsCoprime (f a b) b := by
    refine ⟨u,v-u*L,?_⟩
    rw [eq]
    linear_combination h
  have e1 : Int.gcd (b^n) (f a b)=1 :=
    Int.isCoprime_iff_gcd_eq_one.mp co.symm.pow_left
  have e2 : f s z=d^n*f a b := by rw [hs,hz,hom]
  have e3 : z^n=d^n*(b^n) := by rw [hz,mul_pow]
  rw [e2,e3]
  change ((d^n*(b^n)).natAbs).gcd ((d^n*f a b).natAbs)=(Int.gcd s z)^n
  rw [Int.natAbs_mul,Int.natAbs_mul,Nat.gcd_mul_left]
  change ((d^n).natAbs)*(Int.gcd (b^n) (f a b))=(Int.gcd s z)^n
  rw [e1,mul_one]
  simp [d,Int.natAbs_pow]

/-- Exact derivative-side content of a specialized cubic cofactor. -/
theorem cofactor_gcd {s z : ℤ} (zn : z≠0) :
    Int.gcd (z^4) (cubicCofactorResultant s z)=(Int.gcd s z)^4 := by
  apply homogeneous_gcd 4 cubicCofactorResultant _ _ zn
  · intro d a b
    unfold cubicCofactorResultant
    ring
  · intro a b
    refine ⟨-a^3-a*b^2+b^3,?_⟩
    unfold cubicCofactorResultant
    ring

/-- After making the linear factor monic, the local content is a square
of the common span content. -/
theorem monic_cofactor_gcd {s z : ℤ} (zn : z≠0) :
    Int.gcd (z^2) (s^2+s*z+z^2)=(Int.gcd s z)^2 := by
  apply homogeneous_gcd 2 (fun a b : ℤ => a^2+a*b+b^2) _ _ zn
  · intro d a b
    ring
  · intro a b
    exact ⟨a+b,by ring⟩

theorem monic_no_full_derivative {s z : ℤ} (zp : 0<z) (h : z<s) (hs : s<2*z) :
    ¬ (z^2) ∣ (s^2+s*z+z^2) := by
  intro dv
  have n : (z^2).natAbs ∣ (s^2+s*z+z^2).natAbs := Int.natAbs_dvd_natAbs.mpr dv
  have m : Int.gcd (z^2) (s^2+s*z+z^2) = (z^2).natAbs := Nat.gcd_eq_left n
  have e : (z^2).natAbs = (Int.gcd s z)^2 := m.symm.trans (monic_cofactor_gcd zp.ne')
  have ed : z^2 = (Int.gcd s z:ℤ)^2 := by
    have q := congrArg (fun a : ℕ => (a:ℤ)) e
    simpa only [Int.natAbs_of_nonneg (sq_nonneg z),Int.natCast_pow] using q
  have sd : (Int.gcd s z:ℤ)∣s-z := dvd_sub (Int.gcd_dvd_left s z) (Int.gcd_dvd_right s z)
  have st : (Int.gcd s z:ℤ)<z := (Int.le_of_dvd (sub_pos.mpr h) sd).trans_lt (by linarith only [hs])
  exact (not_lt_of_ge ed.le)
    (pow_lt_pow_left₀ st (Int.natCast_nonneg _) (by decide : 2≠0))

def gcdFour (a b c d : ℕ) := a.gcd (b.gcd (c.gcd d))

private theorem gcd_intersect (x a b : ℕ) :
    x.gcd (a.gcd b)=(x.gcd a).gcd (x.gcd b) := by
  apply Nat.dvd_antisymm
  · have h := Nat.gcd_dvd_right x (a.gcd b)
    have l := Nat.gcd_dvd_left x (a.gcd b)
    exact Nat.dvd_gcd (Nat.dvd_gcd l (h.trans (Nat.gcd_dvd_left a b)))
      (Nat.dvd_gcd l (h.trans (Nat.gcd_dvd_right a b)))
  · have h := Nat.gcd_dvd_left (x.gcd a) (x.gcd b)
    have l := Nat.gcd_dvd_right (x.gcd a) (x.gcd b)
    exact Nat.dvd_gcd (h.trans (Nat.gcd_dvd_left x a))
      (Nat.dvd_gcd (h.trans (Nat.gcd_dvd_right x a)) (l.trans (Nat.gcd_dvd_right x b)))

private theorem gcdFour_intersect (x a b c d : ℕ) :
    x.gcd (gcdFour a b c d)=gcdFour (x.gcd a) (x.gcd b) (x.gcd c) (x.gcd d) := by
  unfold gcdFour
  rw [gcd_intersect x a,gcd_intersect x b,gcd_intersect x c]

/-- At all four marks the common cofactor support below z⁴ is exactly
the fourth power of the joint span content. -/
theorem four_cofactor_gcd (s u v w : ℤ) {z : ℤ} (zn : z≠0) :
    (z.natAbs^4).gcd (gcdFour (cubicCofactorResultant s z).natAbs
      (cubicCofactorResultant u z).natAbs (cubicCofactorResultant v z).natAbs
      (cubicCofactorResultant w z).natAbs) =
    (z.natAbs.gcd (gcdFour s.natAbs u.natAbs v.natAbs w.natAbs))^4 := by
  have one (a : ℤ) : (z.natAbs^4).gcd (cubicCofactorResultant a z).natAbs =
      (z.natAbs.gcd a.natAbs)^4 := by
    simpa only [Int.gcd,Int.natAbs_pow,Nat.gcd_comm] using cofactor_gcd (s:=a) zn
  rw [gcdFour_intersect,gcdFour_intersect,one,one,one,one]
  unfold gcdFour
  simp [Nat.pow_gcd_pow]

#print axioms cofactor_gcd
#print axioms four_cofactor_gcd

theorem secondary_denominator {N s u : ℤ} (hn : s^2+s*u+u^2≠0) :
    (secondaryZero (N:ℚ) s u).den =
      (s^2+s*u+u^2).natAbs / Int.gcd (s^3-N) (s^2+s*u+u^2) := by
  let A := s^2+s*u+u^2
  have eq : secondaryZero (N:ℚ) s u =
      -((((s^3-N:ℤ):ℚ)/(A:ℚ))-(s:ℚ)) := by
    unfold secondaryZero credit
    dsimp [A]
    push_cast
    ring
  have az : A≠0 := hn
  rw [eq,Rat.den_neg_eq_den,Rat.sub_intCast_den,←Rat.divInt_eq_div,Rat.den_divInt,if_neg az]
  simp [A,Int.gcd_comm]

#print axioms secondary_denominator

/-- The denominator cancellation divides a quantity expressed entirely in the
two mixed differences. -/
theorem secant_content_dvd (z m n : ℤ) :
    (Int.gcd ((z+m)^3-z^3) ((z+m)^2+(z+m)*(z+n)+(z+n)^2):ℤ) ∣
      m*n*(m^2-m*n+n^2) := by
  let A := (z+m)^2+(z+m)*(z+n)+(z+n)^2
  let C := (z+m)^3-z^3
  let L := 3*z+m+n
  let G : ℤ := Int.gcd C A
  change G ∣ _
  have a : G ∣ A := Int.gcd_dvd_right C A
  have c : G ∣ C := Int.gcd_dvd_left C A
  have e : m*n*L=m*A-C := by
    dsimp [L,C,A]
    ring
  have b : G ∣ m*n*L := by
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right a m) c
  have f : 3*(m*n)*A-(L+m+n)*(m*n*L)=m*n*(m^2-m*n+n^2) := by
    dsimp [L,A]
    ring
  rw [←f]
  exact dvd_sub (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)

/-- When both mixed differences are bounded, the secondary denominator
has a quadratic lower bound in the common root. -/
theorem secondary_denominator_lower {s u z : ℤ} (zp : 0<z) (hs : z<s) (hu : z<u) :
    3*z^2 < ((secondaryZero ((z:ℚ)^3) s u).den:ℤ)*
      ((s-z)*(u-z)*((s-z)^2-(s-z)*(u-z)+(u-z)^2)) := by
  let m := s-z
  let n := u-z
  let A := s^2+s*u+u^2
  let C := s^3-z^3
  let G := Int.gcd C A
  let D := (secondaryZero ((z:ℚ)^3) s u).den
  have sp := zp.trans hs
  have up := zp.trans hu
  have As : 3*z^2<A := by
    dsimp [A]
    nlinarith only [mul_pos (sub_pos.mpr hs) (add_pos sp zp),
      mul_pos (sub_pos.mpr hu) (add_pos up zp), mul_pos (sub_pos.mpr hs) up,
      mul_pos zp (sub_pos.mpr hu)]
  have Ap : 0<A := (by positivity : 0<3*z^2).trans As
  have e := secondary_denominator (N:=z^3) Ap.ne'
  rw [Int.cast_pow] at e
  have de : D=A.natAbs/G := e
  have dv : G ∣ A.natAbs := Int.natCast_dvd.mp (Int.gcd_dvd_right C A)
  have f : (D:ℤ)*(G:ℤ)=A := by
    have eq : D*G=A.natAbs := by rw [de,Nat.div_mul_cancel dv]
    simpa only [Int.natCast_mul,Int.natAbs_of_nonneg Ap.le] using
      congrArg (fun a : ℕ => (a:ℤ)) eq
  have g : (G:ℤ) ∣ m*n*(m^2-m*n+n^2) := by
    have h := secant_content_dvd z m n
    rw [show z+m=s by dsimp [m]; omega,show z+n=u by dsimp [n]; omega] at h
    exact h
  have mp : 0 < m := sub_pos.mpr hs
  have np : 0 < n := sub_pos.mpr hu
  have H : 0 < m*n*(m^2-m*n+n^2) := mul_pos (mul_pos mp np) (by
    nlinarith only [sq_nonneg (m-n),mul_pos mp np])
  change 3*z^2 < (D:ℤ)*(m*n*(m^2-m*n+n^2))
  calc
    3*z^2 < A := As
    _ = (D:ℤ)*(G:ℤ) := f.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Int.le_of_dvd H g) (Int.natCast_nonneg D)

#print axioms secant_content_dvd
#print axioms secondary_denominator_lower
/-- Use the existing rational surface of positive distinct completions. -/
theorem completion_squares {r : Corners} {p : Completion} (add : r.additive)
    (hp : p∈WholeSquareRectangleWidth.surface r) {i j : Fin 3} (hi : i≠2) (hj : j≠2) :
    let g := table r p
    qDisc (target g) (span g i j) p.w =
      ((span g i j-p.w)*(span g i j+2*p.w))^2 := by
  let g := table r p
  have H := elliptic_perimeter r p add (by linarith only [hp.1])
    (by linarith only [hp.2.1])
  have w : p.w^3=target g := by
    change p.w^3=target (table r p)
    rw [H.2]
    linarith only [hp.2.2.1]
  have h := four_physical_squares H.1 (show (table r p) 2 2^3=target (table r p) from w) hi hj
  dsimp only at h
  rw [shared_target H.1 hi hj] at h
  exact h

/-- At every full grid each pair of rectangles meeting the southeast supplies the
numerical cutoff, with the denominator still retained explicitly. -/
theorem full_approximation {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j k l : Fin 3} (hi : i<2) (hj : j<2) (hk : k<2) (hl : l<2) :
    let D := (secondaryZero ((target g : ℤ) : ℚ) (span g i j : ℤ) (span g k l : ℤ)).den
    let m := span g i j-g 2 2
    let n := span g k l-g 2 2
    g 2 2 < (D:ℤ)*m*n ∧ 3*(g 2 2)^2 < (D:ℤ)*(m*n*(m^2-m*n+n^2)) := by
  have h (r c : Fin 3) (hr : r<2) (hc : c<2) : g 2 2<span g r c := by
    have e : g r c^3+g 2 2^3=g r 2^3+g 2 c^3 := by
      linarith only [AxialSearch.rectangle hg r 2 c 2]
    have m := mixed_difference_pos _ _ _ _ (hg.2.1 r c) (hg.2.2.1 r hc)
      (hg.2.2.2.1 c hr) e
    unfold span
    linarith only [m]
  have e : target g=g 2 2^3 := by
    unfold target
    linarith only [AxialSearch.rectangle hg 0 2 0 2]
  dsimp only
  rw [e,Int.cast_pow]
  exact ⟨approximation_bound (hg.2.1 2 2) (h i j hi hj) (h k l hk hl),
    secondary_denominator_lower (hg.2.1 2 2) (h i j hi hj) (h k l hk hl)⟩

/-- On a physical rectangle the monic cofactor already excludes divisibility
by the square of the shared root. -/
theorem full_monic_no_derivative {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : Fin 3} (hi : i<2) (hj : j<2) :
    let s := span g i j
    let Z := g 2 2
    ¬ (3*Z^2) ∣ (s^2+s*Z+Z^2) := by
  let Z := g 2 2
  let s := span g i j
  have e : g i j^3+Z^3=g i 2^3+g 2 j^3 := by
    linarith only [AxialSearch.rectangle hg i 2 j 2]
  have m := mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i hj)
    (hg.2.2.2.1 j hi) e
  have lo : Z<s := by dsimp [s,span]; linarith only [m]
  have up : s<2*Z := by
    dsimp [s,span,Z]
    linarith only [hg.2.2.2.1 2 hi,hg.2.2.1 2 hj,hg.2.1 i j]
  change ¬ (3*Z^2) ∣ (s^2+s*Z+Z^2)
  intro dv
  apply monic_no_full_derivative (hg.2.1 2 2) lo up
  exact (dvd_mul_left (Z^2) 3).trans dv

#print axioms monic_cofactor_gcd
#print axioms monic_no_full_derivative
#print axioms full_monic_no_derivative
#print axioms completion_squares
#print axioms full_approximation

#print axioms shared_target
#print axioms quotient_identity
#print axioms divide_common_cubic
#print axioms discriminant_defect
#print axioms four_physical_squares
#print axioms prescribed_square_iff
#print axioms resultant_factor
#print axioms secant_from_defect
#print axioms secant_difference
#print axioms two_resultants_iff
#print axioms secant_elimination
#print axioms linear_cofactor
#print axioms cubic_cofactor_specialization
#print axioms cubic_cofactor_at_zero
#print axioms local_no_derivative_factor
end OMA.SemiMagicCubes.WholeSquareNinthQuadratics
