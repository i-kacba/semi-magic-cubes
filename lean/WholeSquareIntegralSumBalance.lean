import WholeSquareDiscriminantPair
import Mathlib

/-! Primewise denominator budgets for the common normalized sum. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralSumBalance
open WholeSquareDiscriminantPair

/-- Rational-root divisibility for a cubic with integer coefficients. -/
theorem cubic_divisibility {a b c d : ℤ} {x : ℚ}
    (h : (a:ℚ)*x^3+(b:ℚ)*x^2+(c:ℚ)*x+(d:ℚ)=0) :
    (x.den:ℤ) ∣ a ∧ x.num ∣ d := by
  let m := x.num
  let n : ℤ := x.den
  have nq : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast x.den_ne_zero
  have e : a*m^3+b*m^2*n+c*m*n^2+d*n^3=0 := by
    have ee : x=(m:ℚ)/n := by simpa [m,n] using x.num_div_den.symm
    rw [ee] at h
    have eq : (a:ℚ)*(m:ℚ)^3+(b:ℚ)*(m:ℚ)^2*n+(c:ℚ)*(m:ℚ)*(n:ℚ)^2+(d:ℚ)*(n:ℚ)^3=0 := by
      field_simp [nq] at h
      linear_combination h
    exact_mod_cast eq
  have cp : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr (by simpa [m,n] using x.reduced)
  have dn : n∣a*m^3 := ⟨-(b*m^2+c*m*n+d*n^2),by linear_combination e⟩
  have nm : m∣d*n^3 := ⟨-(a*m^2+b*m*n+c*n^2),by linear_combination e⟩
  exact ⟨cp.symm.pow_right.dvd_of_dvd_mul_right dn,cp.pow_right.dvd_of_dvd_mul_right nm⟩

theorem integral_tie_parameter {t : ℚ} {s : ℤ} (tp : 0<t) (sp : (3:ℤ)<s)
    (h : 1+2*t^3=(s:ℚ)*t^2) : s=5 := by
  have ⟨hd,hn⟩ := cubic_divisibility (a:=2) (b:= -s) (c:=0) (d:=1)
    (x:=t) (by push_cast; linear_combination h)
  have mp : 0<t.num := Rat.num_pos.mpr tp
  have m : t.num=1 := Int.eq_one_of_dvd_one mp.le hn
  have dn : t.den∣2 := Int.natCast_dvd_natCast.mp hd
  have d : t.den=1 ∨ t.den=2 := (Nat.dvd_prime Nat.prime_two).mp dn
  have ex := t.num_div_den
  rw [m] at ex
  rcases d with d|d
  · rw [d] at ex
    norm_num at ex
    rw [← ex] at h
    norm_cast at h
    omega
  · rw [d] at ex
    rw [← ex] at h
    norm_num at h
    exact_mod_cast (show (s:ℚ)=5 by linarith)

theorem no_rational_root {x : ℚ} (xp : 0<x) :
    x^3-5*x^2+6*x-1≠0 := by
  intro h
  have ⟨hd,hn⟩ := cubic_divisibility (a:=1) (b:= -5) (c:=6) (d:= -1)
    (x:=x) (by norm_num; linear_combination h)
  have m : x.num=1 := Int.eq_one_of_dvd_one (Rat.num_pos.mpr xp).le (by simpa using hn)
  have n : x.den=1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
  have e := x.num_div_den
  rw [m,n] at e
  norm_num at e
  rw [← e] at h
  norm_num at h

private theorem multiple_num (x : ℚ) (D : ℕ) (h : x.den ∣ D) :
    ∃ z : ℤ, (z:ℚ)=(D:ℚ)*x := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(k:ℤ)*x.num,?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

def budget (u v : ℚ) : ℕ := Nat.lcm (u.den^2) v.den

/-- Denominator detection from a marked affine point of the normalized discriminant curve. -/
theorem point_denominator {s u v : ℚ} (curve : v^2=discriminant s 1 u) :
    s.den ∣ 4*budget u v := by
  let L := budget u v
  have lu : u.den∣L := (dvd_pow_self u.den (by decide : (2:ℕ)≠0)).trans (Nat.dvd_lcm_left ..)
  have lv : v.den∣L := Nat.dvd_lcm_right ..
  have lu2 : u.den^2∣L := Nat.dvd_lcm_left ..
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a:ℚ)=(L:ℚ)*u^2 := by
    obtain ⟨k,hk⟩ := lu2
    refine ⟨(k:ℤ)*u.num^2,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  obtain ⟨b,hb⟩ := multiple_num u L lu
  obtain ⟨c,hc⟩ := multiple_num v L lv
  let w : ℚ := (4*(L:ℚ))*s
  have monic : (1:ℚ)*w^3+(-a:ℤ)*w^2+((72*(L:ℤ)*b:ℤ):ℚ)*w+
      ((16*(L:ℤ)*c^2-64*b^3+432*(L:ℤ)^3:ℤ):ℚ)=0 := by
    dsimp [w]; push_cast
    rw [ha,hb,hc]
    unfold discriminant at curve
    linear_combination 16*(L:ℚ)^3*curve
  have wn : w.den=1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (cubic_divisibility monic).1)
  have wz : w=(w.num:ℚ) := (Rat.coe_int_num_of_den_eq_one wn).symm
  have dn : (4*L:ℚ)≠0 := by
    have lp : 0<L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero _ u.den_ne_zero) v.den_ne_zero)
    positivity
  have e : s=(w.num:ℚ)/(4*L:ℚ) := (eq_div_iff dn).2 (by simpa [w,mul_comm] using wz)
  rw [e]
  exact_mod_cast Rat.den_dvd w.num (4*(L:ℤ))

theorem common_point_denominator {s u v u' v' : ℚ}
    (c : v^2=discriminant s 1 u) (c' : v'^2=discriminant s 1 u') :
    s.den ∣ Nat.gcd (4*budget u v) (4*budget u' v') :=
  Nat.dvd_gcd (point_denominator c) (point_denominator c')

/-- Removing the content of a triple allocates a cubic divisor before the
parameter denominator can take any prime from the common product. -/
theorem primitive_triple_denominator (a b c G A B C : ℤ)
    (ha : a=G*A) (hb : b=G*B) (hc : c=G*C) (gn : G≠0) :
    (((a:ℚ)^3+(b:ℚ)^3+(c:ℚ)^3)/(a*b*c)).den ∣ (A*B*C).natAbs := by
  have e : ((a:ℚ)^3+(b:ℚ)^3+(c:ℚ)^3)/(a*b*c) =
      ((A:ℚ)^3+(B:ℚ)^3+(C:ℚ)^3)/(A*B*C) := by
    rw [ha,hb,hc]; push_cast
    rw [show ((G:ℚ)*A)^3+((G:ℚ)*B)^3+((G:ℚ)*C)^3 =
      (G:ℚ)^3*((A:ℚ)^3+B^3+C^3) by ring,
      show (G:ℚ)*A*((G:ℚ)*B)*((G:ℚ)*C)=(G:ℚ)^3*(A*B*C) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast gn))
  rw [e]
  have n : ((A^3+B^3+C^3:ℤ):ℚ)=(A:ℚ)^3+B^3+C^3 := by push_cast; ring
  have d : ((A*B*C:ℤ):ℚ)=(A:ℚ)*B*C := by push_cast; ring
  rw [←n,←d,←Rat.divInt_eq_div]
  exact Int.ofNat_dvd_left.mp (Rat.den_dvd _ _)

namespace UnitMask
abbrev I := Fin 3
abbrev Mask := I → I → Bool

def unitEven (f : Mask) (r : I) := f 0 r && f 1 (r+1) && f 2 (r+2)
def unitOdd (f : Mask) (r : I) := f 0 r && f 1 (r-1) && f 2 (r-2)
def total (f : Mask) := ∑ i : I, ∑ j : I, (if f i j then 1 else 0 : ℕ)
def nEven (f : Mask) := ∑ r : I, (if unitEven f r then 1 else 0 : ℕ)
def nOdd (f : Mask) := ∑ r : I, (if unitOdd f r then 1 else 0 : ℕ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem two_nonunits : ∀ f : Mask, total f=7 → nEven f=1 ∨ nOdd f=1 := by
  decide +kernel

/-- When just one of the three products on a parity is a unit, the
cubed sum has no cancellation at that prime. -/
theorem unique_unit_sum {K : Type*} [Field K] {a b c : K}
    (h : (a≠0 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b≠0 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c≠0)) :
    a^3+b^3+c^3≠0 := by
  rcases h with ⟨h,rfl,rfl⟩|⟨rfl,h,rfl⟩|⟨rfl,rfl,h⟩ <;> simpa using pow_ne_zero 3 h

#print axioms two_nonunits
#print axioms unique_unit_sum
end UnitMask

#print axioms cubic_divisibility
#print axioms integral_tie_parameter
#print axioms no_rational_root
#print axioms common_point_denominator
#print axioms primitive_triple_denominator

/-- For a signed chord triple the large positive normalized cube
forces a lower bound for its discriminant abscissa. -/
theorem signed_abscissa {a b c s : ℚ} (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (prod : a*b*c=1) (sum : c-a-b=s) (sp : 3<s) :
    let U := -second (-a) (-b) c
    0<U ∧ s<U^2 := by
  dsimp
  let W := c*(a+b)
  have wp : 0<W := mul_pos cp (add_pos ap bp)
  have cs : s<c := by linarith only [sum,ap,bp]
  have ww : 4*c≤W^2 := by
    have e := congrArg (fun z : ℚ => 4*c*z) prod
    dsimp [W]
    nlinarith only [sq_nonneg (c*(a-b)),e]
  have w2 : 2<W := by
    by_contra! h
    have le : W*W ≤ 2*2 := mul_le_mul h h wp.le (by norm_num)
    nlinarith only [ww,le,cs,sp]
  have ab : a*b<1 := by
    by_contra! h
    have le := mul_le_mul_of_nonneg_right h cp.le
    nlinarith only [le,prod,cs,sp]
  have half : W/2 < -second (-a) (-b) c := by
    unfold second
    dsimp [W] at w2 ⊢
    nlinarith only [w2,ab]
  refine ⟨(by positivity : 0<W/2).trans half,?_⟩
  have sq := (sq_lt_sq₀ (by positivity : 0≤W/2) ((by positivity : 0<W/2).trans half).le).2 half
  nlinarith only [sq,ww,cs]

open ResearchClaims WholeSquareProjectiveUniform
open WholeSquareTwistMenuDescent (H V)
open WholeSquareTwistMenuDescentHesse (S T sc pr col row A B hesse_points smooth_parameter)

def cubePoint (p : Fin 3 → ℚ) (i : Fin 3) := p i ^ 3 / pr p

def markU (p : Fin 3 → ℚ) := -second (cubePoint p 0) (cubePoint p 1) (cubePoint p 2)
def markV (p : Fin 3 → ℚ) := oriented (cubePoint p 0) (cubePoint p 1) (cubePoint p 2)

private theorem chord_coordinates {p : Fin 3 → ℚ} {s : ℚ}
    (p0 : 0<p 0) (p1 : p 1<0) (p2 : 0<p 2) (sp : 3<s)
    (h : sc p = s*pr p) :
    0 < markU p ∧ s < (markU p)^2 ∧ (markV p)^2=discriminant s 1 (markU p) := by
  let a := cubePoint p 0
  let b := cubePoint p 1
  let c := cubePoint p 2
  have pn : pr p<0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p0 p1) p2
  have pa : a<0 := div_neg_of_pos_of_neg (pow_pos p0 _) pn
  have pb : 0<b := div_pos_of_neg_of_neg
    (by simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) p1) pn
  have pc : c<0 := div_neg_of_pos_of_neg (pow_pos p2 _) pn
  have prod : a*b*c=1 := by
    change (p 0^3/pr p)*(p 1^3/pr p)*(p 2^3/pr p)=1
    field_simp [pn.ne]
    unfold pr
    ring
  have sum : a+b+c=s := by
    change p 0^3/pr p+p 1^3/pr p+p 2^3/pr p=s
    rw [←add_div,←add_div]
    exact (div_eq_iff pn.ne).2 h
  have hs : b-(-a)-(-c)=s := by linarith only [sum]
  have hp : (-a)*(-c)*b=1 := by linear_combination prod
  have hsigned := signed_abscissa (neg_pos.mpr pa) (neg_pos.mpr pc) pb hp hs sp
  have ueq : -second (-(-a)) (-(-c)) b=markU p := by
    change -second (-(-a)) (-(-c)) b = -second a b c
    unfold second
    ring
  have d := discriminant_coordinates a b c
  rw [sum,prod] at d
  dsimp only at hsigned
  rw [ueq] at hsigned
  exact ⟨hsigned.1,hsigned.2,d⟩

/-- The two columns of inequalities apply to the two physical chord triples.
Their interpretation as the sum and difference uses the tripling quotient. -/
theorem physical_chord_bounds {g : Grid ℚ} (hg : g∈normalized) :
    let s := S g/T g
    s < min ((markU (A g))^2) ((markU (B g))^2) ∧
    s.den∣Nat.gcd (4*budget (markU (A g)) (markV (A g)))
      (4*budget (markU (B g)) (markV (B g))) := by
  dsimp only
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have pos := hg.1.2.1
  have colp (j : Fin 3) : 0<col g j := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have rowp (i : Fin 3) : 0<row g i := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have h0 : 0<H g 0 := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (1:Fin 3)<2 by decide)))
  have h1 : H g 1<0 := sub_neg.mpr (mono (hg.1.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have h2 : 0<H g 2 := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (0:Fin 3)<1 by decide)))
  have v0 : 0<V g 0 := sub_pos.mpr (mono (hg.1.2.2.2.1 0 (show (1:Fin 3)<2 by decide)))
  have v1 : V g 1<0 := sub_neg.mpr (mono (hg.1.2.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have v2 : 0<V g 2 := sub_pos.mpr (mono (hg.1.2.2.2.1 0 (show (0:Fin 3)<1 by decide)))
  have hs := smooth_parameter hg
  have tn : T g≠0 := by intro e; rw [e,div_zero] at hs; norm_num at hs
  obtain ⟨_,_,ha,hb⟩ := hesse_points hg
  have mk (p : Fin 3 → ℚ) (eq : T g*sc p=S g*pr p) : sc p = (S g/T g)*pr p := by
    field_simp [tn]
    linear_combination eq
  have a := chord_coordinates
    (p:=A g) (mul_pos h0 (colp _)) (mul_neg_of_neg_of_pos h1 (colp _)) (mul_pos h2 (colp _))
    hs (mk _ ha)
  have b := chord_coordinates
    (p:=B g) (mul_pos v2 (rowp _)) (mul_neg_of_neg_of_pos v1 (rowp _)) (mul_pos v0 (rowp _))
    hs (mk _ hb)
  exact ⟨lt_min a.2.1 b.2.1,common_point_denominator a.2.2 b.2.2⟩

#print axioms signed_abscissa
#print axioms physical_chord_bounds

open WholeSquareTwistMenuDescentHesse (S T sc pr)
open WholeSquareTwistMenuDescent (evenP oddP)

private theorem sums_raw {g : Grid ℤ} (hg : SortedRootGrid g) : sc (oddP g)=S g := by
  have add (i j : Fin 3) : g i j^3=g i 0^3+g 0 j^3-g 0 0^3 := by
    linarith only [hg.2.2.2.2 i j]
  dsimp [sc,oddP,S,evenP]
  simp only [mul_pow]
  rw [add 1 1,add 1 2,add 2 1,add 2 2]
  ring

private theorem score_unit_count {K : Type*} [Field K] [DecidableEq K] {a b c : K}
    (h : (if a≠0 then 1 else 0 : ℕ)+(if b≠0 then 1 else 0)+(if c≠0 then 1 else 0)=1) :
    a^3+b^3+c^3≠0 := by
  by_cases az : a=0 <;> by_cases bz : b=0 <;> by_cases cz : c=0 <;>
    simp_all

/-- At a prime with exactly two nonunit physical cells, a parity has one
unit transversal. Consequently the entire product depth survives. -/
theorem two_nonunit_denominator {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (h : UnitMask.total (fun i j => decide ((g i j : ZMod p)≠0))=7) :
    padicValRat p (((S g:ℤ):ℚ)/((T g:ℤ):ℚ))= -(padicValInt p (T g):ℤ) := by
  let f : UnitMask.Mask := fun i j => decide ((g i j : ZMod p)≠0)
  let R : Grid (ZMod p) := fun i j => g i j
  have ev (r : Fin 3) : UnitMask.unitEven f r = decide (evenP R r≠0) := by
    by_cases a : (g 0 r:ZMod p)=0 <;> by_cases b : (g 1 (r+1):ZMod p)=0 <;>
      by_cases c : (g 2 (r+2):ZMod p)=0 <;> simp [UnitMask.unitEven,f,evenP,R,a,b,c]
  have od (r : Fin 3) : UnitMask.unitOdd f r = decide (oddP R r≠0) := by
    by_cases a : (g 0 r:ZMod p)=0 <;> by_cases b : (g 1 (r-1):ZMod p)=0 <;>
      by_cases c : (g 2 (r-2):ZMod p)=0 <;> simp [UnitMask.unitOdd,f,oddP,R,a,b,c]
  have est : ((S g : ℤ) : ZMod p)=S R := by
    simp [S,sc,evenP,R]
  have ost : ((sc (oddP g) : ℤ) : ZMod p)=sc (oddP R) := by
    simp [sc,oddP,R]
  have sun : ((S g : ℤ) : ZMod p)≠0 := by
    rcases UnitMask.two_nonunits f h with e|o
    · simp only [UnitMask.nEven,Fin.sum_univ_three,ev,decide_eq_true_eq] at e
      rw [est]
      exact score_unit_count e
    · simp only [UnitMask.nOdd,Fin.sum_univ_three,od,decide_eq_true_eq] at o
      rw [← sums_raw hg,ost]
      exact score_unit_count o
  have sn : S g≠0 := by intro e; exact sun (by rw [e,Int.cast_zero])
  have pos := hg.2.1
  have ep (i : Fin 3) : 0<evenP g i := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have tn : T g≠0 := (mul_pos (mul_pos (ep 0) (ep 1)) (ep 2)).ne'
  rw [padicValRat.div (by exact_mod_cast sn) (by exact_mod_cast tn),padicValRat.of_int,padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd (fun d => sun ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d))]
  simp

#print axioms two_nonunit_denominator

/-- A rational root of the normalized score cubic has both numerator
and denominator supported on the denominators of its coefficients. -/
theorem normalized_root_support {s u x : ℚ} (h : x^3-s*x^2-u*x-1=0) :
    let N := Nat.lcm s.den u.den
    x.den ∣ N ∧ x.num ∣ (N:ℤ) := by
  dsimp only
  let N := Nat.lcm s.den u.den
  obtain ⟨a,ha⟩ := multiple_num s N (Nat.dvd_lcm_left ..)
  obtain ⟨b,hb⟩ := multiple_num u N (Nat.dvd_lcm_right ..)
  have hc : ((N:ℤ):ℚ)*x^3+((-a:ℤ):ℚ)*x^2+((-b:ℤ):ℚ)*x+((-(N:ℤ)):ℚ)=0 := by
    push_cast
    rw [ha,hb]
    linear_combination (N:ℚ)*h
  have ⟨hn,hm⟩ := cubic_divisibility hc
  exact ⟨Int.natCast_dvd_natCast.mp hn, by simpa using hm⟩

theorem shared_root_abscissa {a b c d e : ℚ} (an : a≠0)
    (s : a+b+c=a+d+e) (p : a*b*c=a*d*e) : second a b c=second a d e := by
  have eq := mul_left_cancel₀ an (show a*(b*c)=a*(d*e) by linear_combination p)
  unfold second
  linear_combination a*s+eq

#print axioms normalized_root_support
#print axioms shared_root_abscissa

end OMA.SemiMagicCubes.WholeSquareIntegralSumBalance
