import SlopeQuarticIntegral
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A necessary test for a quartic cube class that uses only the slope and the ratio of gaps. -/

namespace OMA.SemiMagicCubes.SlopeQuarticLocalClasses

open SlopeQuarticFibers SlopeQuarticIntegral

def charAt (p : ℕ) (x : ℚ) : ZMod 3 := (padicValRat p x : ℤ)
def intChar (p : ℕ) (x : ℤ) := charAt p x

variable {p : ℕ} [Fact p.Prime]

private theorem char_mul {x y : ℚ} (hx : x≠0) (hy : y≠0) :
    charAt p (x*y)=charAt p x+charAt p y := by
  simp only [charAt,padicValRat.mul hx hy,Int.cast_add]

private theorem int_mul {a b : ℤ} (ha : a≠0) (hb : b≠0) :
    intChar p (a*b)=intChar p a+intChar p b := by
  simpa only [intChar,Int.cast_mul] using char_mul (p:=p)
    (show (a:ℚ)≠0 by exact_mod_cast ha) (show (b:ℚ)≠0 by exact_mod_cast hb)

private theorem cube_trivial (p : ℕ) [Fact p.Prime] (x : ℚ) : charAt p (x^3)=0 := by
  simp only [charAt,padicValRat.pow,Int.cast_mul]
  rw [show (((3:ℕ):ℤ):ZMod 3)=0 by decide,zero_mul]

private theorem unit_trivial {a : ℤ} (ha : (a : ZMod p)≠0) : intChar p a=0 := by
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mp ha
  simp [intChar,charAt,padicValInt.eq_zero_of_not_dvd nd]

private theorem cases_for_rep {u v m n Y : ℤ}
    (good : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (hn : norm m n≠0) (he : pole u v m n≠0) (hd : direction m n≠0)
    (ys : Y^2=radicand u v m n) :
    intChar p (representative u v m n Y)=intChar p (direction m n)+intChar p (pole u v m n) ∨
    intChar p (representative u v m n Y)=intChar p (direction m n)+intChar p (norm m n) := by
  let A := traceTerm u v m n+Y
  let B := traceTerm u v m n-Y
  let E := pole u v m n
  let N := norm m n
  have eq : A*B=4*E^2*N := norm_identity ys
  have nz : A*B≠0 := eq ▸ mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ he)) hn
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp nz
  have zys : (Y:ZMod p)^2=radicand (u:ZMod p) v m n := by
    have e := congrArg (Int.castRingHom (ZMod p)) ys
    simpa [radicand] using e
  have split : (A:ZMod p)≠0 ∨ (B:ZMod p)≠0 := by
    simpa [A,B,traceTerm] using factors_disjoint good prim zys
  have v0 : v≠0 := fun h => good.2.2.2.1 (by simp [h])
  have four : ((4:ℤ):ZMod p)≠0 := by
    push_cast
    rw [show (4:ZMod p)=2*2 by ring]
    exact mul_ne_zero good.1 good.1
  have sum := congrArg (intChar p) eq
  rw [int_mul an bn,int_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ he)) hn,
    int_mul (by norm_num) (pow_ne_zero _ he),unit_trivial four,sq,int_mul he he,zero_add] at sum
  have rep : intChar p (representative u v m n Y)=
      intChar p (direction m n)+intChar p E+intChar p A := by
    change intChar p (v*direction m n*E*A)=_
    rw [int_mul (mul_ne_zero (mul_ne_zero v0 hd) he) an,int_mul (mul_ne_zero v0 hd) he,
      int_mul v0 hd,unit_trivial good.2.2.2.1,zero_add]
  rcases split with h|h
  · left; simpa only [unit_trivial h,add_zero] using rep
  · right
    rw [unit_trivial h,add_zero] at sum
    rw [rep,sum]
    change _ = _ + intChar p N
    have zero (x : ZMod 3) : x+x+x=0 := by
      calc x+x+x = 3*x := by ring
           _ = 0 := by rw [show (3:ZMod 3)=0 by decide,zero_mul]
    linear_combination zero (intChar p E)

/-- Good primes leave at most two valuation residues of the target cube class for a
specified primitive slope. The test does not use a quartic ordinate or an elliptic group. -/
theorem class_test {u v m n : ℤ} {C : ℚ} (vp : 0<v) (np : 0<n)
    (good : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (row : (m:ℚ)/n ∈ slopesInClass ((u:ℚ)/v) C) :
    charAt p C=intChar p (direction m n)+intChar p (pole u v m n) ∨
    charAt p C=intChar p (direction m n)+intChar p (norm m n) := by
  obtain ⟨y,d,pt,dp,dc⟩ := row
  have vn : 0<(v:ℚ) := by exact_mod_cast vp
  have nn : 0<(n:ℚ) := by exact_mod_cast np
  have mp : 0 < m := by exact_mod_cast (div_pos_iff_of_pos_right nn).mp pt.1
  have mn : m < n := by exact_mod_cast (div_lt_one nn).mp pt.2.1
  have polePos : 0<pole u v m n := by
    have lo := pt.2.2.1
    rw [div_mul_div_comm,lt_div_iff₀ (mul_pos vn nn),one_mul] at lo
    exact sub_pos.mpr (by exact_mod_cast lo)
  have normPos : 0<norm m n := by
    have form : norm m n=(n-m)^2+m*n := by unfold SlopeQuarticIntegral.norm; ring
    rw [form]
    positivity
  have dirPos : 0<direction m n := mul_pos (mul_pos mp np) (sub_pos.mpr mn)
  obtain ⟨Y,_,ys,er⟩ := clear_denominators vp.ne' np.ne' pt.2.2.2.2.2.1
  have cp : 0<classPolynomial ((u:ℚ)/v) ((m:ℚ)/n) y := by
    rw [classPolynomial_eq pt]
    exact mul_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr pt.2.2.1) _)) (firstGap_pos pt)
  have eqc : charAt p C=intChar p (representative u v m n Y) := by
    dsimp only [intChar]
    rw [←dc,er,char_mul (pow_ne_zero _ dp.ne') cp.ne',
      char_mul (pow_ne_zero _ (mul_pos vn (pow_pos nn 2)).ne') cp.ne',cube_trivial,cube_trivial]
  rw [eqc]
  exact cases_for_rep good prim normPos.ne' polePos.ne' dirPos.ne' ys

/-- The valuation obstruction works in homogeneous coordinates, including n=0 in the residue field. -/
theorem projective_support {u v m n : ℤ} {C : ℚ} (vp : 0 < v) (np : 0 < n)
    (good : goodShape (u:ZMod p) v) (prim : (m:ZMod p)≠0 ∨ (n:ZMod p)≠0)
    (row : (m:ℚ)/n ∈ slopesInClass ((u:ℚ)/v) C) (hc : charAt p C≠0) :
    direction (m:ZMod p) n*pole (u:ZMod p) v m n*norm (m:ZMod p) n=0 := by
  by_contra h
  obtain ⟨de,nn⟩ := mul_ne_zero_iff.mp h
  obtain ⟨dd,ee⟩ := mul_ne_zero_iff.mp de
  have d : intChar p (direction m n)=0 := unit_trivial (by simpa [direction] using dd)
  have e : intChar p (pole u v m n)=0 := unit_trivial (by simpa [pole] using ee)
  have b : intChar p (norm m n)=0 := unit_trivial (by simpa [SlopeQuarticIntegral.norm] using nn)
  simpa only [d,e,b,add_zero,or_self,hc] using class_test vp np good prim row

theorem rat_primitive (p : ℕ) [hp : Fact p.Prime] (q : ℚ) :
    (q.num:ZMod p)≠0 ∨ ((q.den:ℤ):ZMod p)≠0 := by
  by_contra! h
  have cp : IsCoprime q.num (q.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have unit := cp.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
  rw [Int.isUnit_iff_abs_eq,abs_of_nonneg (Nat.cast_nonneg p)] at unit
  exact hp.out.ne_one (by exact_mod_cast unit)

/-- In the polynomial chart the class for rows with gaps H,Hk is represented by 2H. -/
theorem slopes_double_gap {H k q : ℚ} (hp : 0<H) (qp : 0<q) (q1 : q<1) :
    q ∈ slopesInClass k (2*H) ↔ RowSlopeSquare.HasRow H (H*k) q 1 := by
  rw [row_iff_quartic hp qp q1]
  constructor
  · rintro ⟨y,d,pt,dp,eq⟩
    rw [classPolynomial_eq pt] at eq
    refine ⟨y,d*(k*q-1),pt,mul_pos dp (sub_pos.mpr pt.2.2.1),?_⟩
    linear_combination eq/2
  · rintro ⟨y,d,pt,dp,eq⟩
    have ep := sub_pos.mpr pt.2.2.1
    refine ⟨y,d/(k*q-1),pt,div_pos dp ep,?_⟩
    rw [classPolynomial_eq pt,←eq]
    field_simp [ep.ne']

#print axioms projective_support
#print axioms rat_primitive
#print axioms slopes_double_gap
#print axioms class_test

end OMA.SemiMagicCubes.SlopeQuarticLocalClasses
