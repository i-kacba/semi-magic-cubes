import WholeSquareComplementSexticMarks
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FLT.Three

/-! Arithmetic obstructions for the positive marks on the minus quotient. -/
namespace OMA.SemiMagicCubes.WholeSquareComplementMinusTorsion

def K9 (t : ℚ) : ℚ := t^3-3*t^2+1
def firstNine (t : ℚ) : ℚ := 1-4*K9 t/(3*t*(t-1)^2)
def secondNine (t : ℚ) : ℚ := 1+4*K9 t/(3*(t-1))

/-- The order-nine inflection condition at the third Tate multiple. -/
theorem nine_inflection (c h : ℚ) :
    (c^3+c^2-3*c*h-h)^2-(h-c^2)^2*(1+6*c+c^2-4*h) =
      4*(h^3+c^3*h-c^5) := by ring

theorem nine_parameter {c h : ℚ} (cn : c ≠ 0) (hn : h ≠ 0)
    (e : h^3+c^3*h-c^5=0) :
    let t := c^2/h
    c=t^2*(t-1) ∧ h=t^3*(t-1)^2 := by
  dsimp only
  have hc : c=(c^2/h)^2*(c^2/h-1) := by
    field_simp [hn]
    linear_combination e
  refine ⟨hc,?_⟩
  let t := c^2/h
  have ht : t ≠ 0 := div_ne_zero (pow_ne_zero 2 cn) hn
  have rel : t*h=c^2 := div_mul_cancel₀ _ hn
  change c=t^2*(t-1) at hc
  change h=t^3*(t-1)^2
  apply mul_left_cancel₀ ht
  rw [rel,hc]
  ring

/-- Two abscissae transported from the first and second Tate multiples. -/
theorem nine_lifts {t : ℚ} (t0 : t ≠ 0) (t1 : t ≠ 1) (_kn : K9 t ≠ 0) :
    let lam := 6/K9 t
    let Q := (3*t*(t-1)/K9 t)^3
    let x := -lam^2*t^2*(t-1)
    let y := lam^2*t^3*(t-1)^2
    1+x/Q=firstNine t ∧ 1+y/Q=secondNine t := by
  have td : t-1 ≠ 0 := sub_ne_zero.mpr t1
  dsimp [firstNine,secondNine]
  constructor <;> field_simp [t0,td,_kn] <;> ring

private def kInt (m n : ℤ) := m^3-3*m^2*n+n^3
private def aInt (m n : ℤ) := 3*m*(m-n)^2-4*kInt m n
private def bInt (m n : ℤ) := 3*n^2*(m-n)+4*kInt m n

private theorem three_dvd_of_square_three {a : ℤ} (h : IsSquare (3*a)) : (3:ℤ) ∣ a := by
  obtain ⟨z,e⟩ := h
  have dvd : (3:ℤ) ∣ z*z := e ▸ dvd_mul_right (3:ℤ) a
  obtain ⟨k,hk⟩ := Int.Prime.dvd_mul' (by norm_num) dvd |>.elim id id
  refine ⟨k*k,?_⟩
  rw [hk] at e
  norm_num at e ⊢
  apply mul_left_cancel₀ (by norm_num : (3:ℤ)≠0)
  linear_combination e

private theorem cancel_square {a d : ℤ} (dn : d≠0) (h : IsSquare (d^2*a)) : IsSquare a := by
  apply Rat.isSquare_intCast_iff.mp
  obtain ⟨v,hv⟩ := h
  have eq : (d:ℚ)^2*(a:ℚ)=(v:ℚ)*(v:ℚ) := by exact_mod_cast hv
  refine ⟨(v:ℚ)/d,?_⟩
  have nc : (d:ℚ)≠0 := by exact_mod_cast dn
  field_simp [nc]
  linear_combination eq

private theorem three_dvd_of_square_twentyseven {a : ℤ} (h : IsSquare (27*a)) :
    (3:ℤ) ∣ a := by
  apply three_dvd_of_square_three
  apply Rat.isSquare_intCast_iff.mp
  obtain ⟨v,hv⟩ := h
  have eq : (27:ℚ)*(a:ℚ)=(v:ℚ)*(v:ℚ) := by exact_mod_cast hv
  refine ⟨(v:ℚ)/3,?_⟩
  push_cast
  linear_combination eq/9

private theorem initial_residues (m n : ZMod 3)
    (pr : m≠0 ∨ n≠0) (a : m*(m^3+n^3)=0) (b : (m-n)*(m^3+n^3)=0) :
    m≠0 ∧ n≠0 ∧ m-n≠0 ∧ m+n=0 := by
  rw [ZMod.pow_card, ZMod.pow_card] at a b
  have mn : m ≠ 0 := by
    intro e
    have nn := pr.resolve_left (fun f => f e)
    rw [e,zero_sub,zero_add] at b
    exact mul_ne_zero (neg_ne_zero.mpr nn) nn b
  have ms := (mul_eq_zero.mp a).resolve_left mn
  have nn : n ≠ 0 := by intro e; rw [e,add_zero] at ms; exact mn ms
  have nd : m-n ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq,←two_mul] at ms
    exact mul_ne_zero (by decide : (2:ZMod 3)≠0) nn ms
  exact ⟨mn,nn,nd,ms⟩

theorem int_nine_obstruction {m n : ℤ} (pr : ¬ ((3:ℤ)∣m ∧ (3:ℤ)∣n))
    (ha : IsSquare (3*(m*aInt m n))) (hb : IsSquare (3*((m-n)*bInt m n))) : False := by
  let M : ZMod 3 := m
  let N : ZMod 3 := n
  have z3 : (3:ZMod 3)=0 := by decide
  have z4 : (4:ZMod 3)=1 := by decide
  have z9 : (9:ZMod 3)=0 := by decide
  have z2 : (2:ZMod 3)≠0 := by decide
  have prim : M≠0 ∨ N≠0 := by
    by_contra! h
    exact pr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h.2⟩
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_three ha)
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_three hb)
  unfold aInt kInt at a
  unfold bInt kInt at b
  push_cast at a b
  have am : M*(M^3+N^3)=0 := by
    have e : -(M*(M^3+N^3))=0 := by
      simpa only [z3,z4,zero_mul,one_mul,sub_zero,zero_sub,mul_neg,M,N] using a
    exact neg_eq_zero.mp e
  obtain ⟨mn,nn,dd,mn0⟩ := initial_residues M N prim
    am (by simpa [z3,z4,M,N] using b)
  have sum0 : ((m+n:ℤ):ZMod 3)=0 := by push_cast; exact mn0
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (m+n) 3).mp sum0
  have hm : m= -n+3*k := by omega
  let U := -4*n^2*k+9*n*k^2-3*k^3
  let V := -2*n^3+13*n^2*k-24*n*k^2+12*k^3
  have aeq : 3*(m*aInt m n)=27*(m*U) := by
    unfold aInt kInt U
    rw [hm]
    ring
  have beq : 3*((m-n)*bInt m n)=27*((m-n)*V) := by
    unfold bInt kInt V
    rw [hm]
    ring
  rw [aeq] at ha
  rw [beq] at hb
  have aa := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_twentyseven ha)
  have bb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_twentyseven hb)
  push_cast at aa bb
  have uz := (mul_eq_zero.mp aa).resolve_left mn
  have vz := (mul_eq_zero.mp bb).resolve_left dd
  unfold U at uz
  unfold V at vz
  push_cast at uz vz
  have kk : (k:ZMod 3)=0 := by
    have e : N^2*(k:ZMod 3)=0 := by simpa [z3,z4,z9,N,mul_neg,neg_mul] using uz
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 nn)
  have e : -(2:ZMod 3)*N^3=0 := by simpa [kk,N] using vz
  exact mul_ne_zero (neg_ne_zero.mpr z2) (pow_ne_zero 3 nn) e

/-- No rational Tate parameter admits both positive-mark lift squares. -/
theorem nine_obstruction {t : ℚ} (t0 : t ≠ 0) (t1 : t ≠ 1)
    (ha : IsSquare (firstNine t)) (hb : IsSquare (secondNine t)) : False := by
  let m := t.num
  let n : ℤ := t.den
  have t_eq : t=(m:ℚ)/n := by simpa [m,n,Rat.divInt_eq_div] using t.num_divInt_den.symm
  have nn : (n:ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast t.den_ne_zero
  have mn : (m:ℚ) ≠ 0 := by intro e; exact t0 (by rw [t_eq,e,zero_div])
  have dn : (m:ℚ)-(n:ℚ) ≠ 0 := by
    intro e
    apply t1
    rw [t_eq,sub_eq_zero.mp e,div_self nn]
  have cp : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr (by simpa [m,n] using t.reduced)
  apply int_nine_obstruction (fun h => (by norm_num [Int.isUnit_iff] : ¬IsUnit (3:ℤ))
    (cp.isUnit_of_dvd' h.1 h.2))
  · apply Rat.isSquare_intCast_iff.mp
    obtain ⟨a,ea⟩ := ha
    have ec : ((3*(m*aInt m n):ℤ):ℚ) =
        (3*(m:ℚ)*((m:ℚ)-(n:ℚ)))^2 * firstNine t := by
      unfold firstNine K9 aInt kInt
      rw [t_eq]
      push_cast
      have ne : (m:ℚ)/(n:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (fun e => t1 (t_eq.trans e))
      field_simp [mn,nn,dn,ne]
    exact ⟨3*(m:ℚ)*((m:ℚ)-(n:ℚ))*a, by rw [ec,ea]; ring⟩
  · apply Rat.isSquare_intCast_iff.mp
    obtain ⟨b,eb⟩ := hb
    have ec : ((3*((m-n)*bInt m n):ℤ):ℚ) =
        (3*(n:ℚ)*((m:ℚ)-(n:ℚ)))^2 * secondNine t := by
      unfold secondNine K9 bInt kInt
      rw [t_eq]
      push_cast
      have ne : (m:ℚ)/(n:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (fun e => t1 (t_eq.trans e))
      field_simp [nn,dn,ne]
    exact ⟨3*(n:ℚ)*((m:ℚ)-(n:ℚ))*b, by rw [ec,eb]; ring⟩

def minusX (Q X : ℚ) := 4*Q*X/(X-1)^2

theorem minus_lift_square {Q X : ℚ} (qn : Q ≠ 0) (x1 : X ≠ 1) :
    IsSquare (1+minusX Q X/Q) := by
  refine ⟨(X+1)/(X-1),?_⟩
  unfold minusX
  field_simp [qn,sub_ne_zero.mpr x1]
  ring

theorem minus_abscissa_eq (Q X Y : ℚ) :
    (WholeSquareComplementSexticMarks.minusMap (4*Q-2) (X,Y)).1=minusX Q X := by
  change (-(4*Q-2)-2)*(-X)/(-X+1)^2 = 4*Q*X/(X-1)^2
  rw [show -X+1= -(X-1) by ring, neg_sq]
  rw [show (-(4*Q-2)-2)*(-X)=4*Q*X by ring]

theorem mark_lift_square {Q : ℚ} {p : ℚ × ℚ} (qn : Q≠0) (x1 : p.1≠1) :
    IsSquare (1+(WholeSquareComplementSexticMarks.minusMap (4*Q-2) p).1/Q) := by
  rcases p with ⟨X,Y⟩
  rw [minus_abscissa_eq]
  exact minus_lift_square qn x1

/-- Coordinates of the minus image in the flex-tangent descent function. -/
theorem minus_tangent {d u v : ℚ} (xn : 1-u/v ≠ 0) :
    let X := u/v
    let x := d*(-X)/(1-X)^2
    let y := d*(2*u^3-(X^3+1))/(1-X)^3
    y+3*x-d=2*d*(u^3-1)/(1-X)^3 := by
  dsimp only
  field_simp [xn]
  ring

private def cube (a : ℚ) := ∃ z : ℚ, a=z^3

private theorem cube_of_square_cube {a : ℚ} (an : a ≠ 0) (h : cube (a^2)) : cube a := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v^2/a,?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 3 an)).2
  linear_combination (a^2+v^3)*hv

private theorem cube_cancel {a c : ℚ} (cn : c ≠ 0) (h : cube (c^3*a)) : cube a := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v/c,?_⟩
  rw [div_pow]
  exact (eq_div_iff (pow_ne_zero 3 cn)).2 (by linear_combination hv)

theorem no_complement_cube {u : ℚ} (up : 0 < u) (u1 : u < 1) :
    ¬ cube (1-u^3) := by
  rintro ⟨v,e⟩
  have ub : u^3<1 := by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) u1
  have vn : v≠0 := by
    intro z
    rw [z] at e
    linarith
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    u v 1 up.ne' vn one_ne_zero (by linear_combination -e)

theorem no_six_certificate {Q u : ℚ} (qp : 0<Q) (up : 0<u) (u1 : u<1)
    (h : cube (Q^3*(1-u^3)^2)) : False := by
  have un : 1-u^3 ≠ 0 := (sub_pos.mpr (by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) u1)).ne'
  exact no_complement_cube up u1 (cube_of_square_cube un (cube_cancel qp.ne' h))

theorem no_twelve_certificate {Q u v : ℚ} (_up : 0<u) (u1 : u<1)
    (vp : 0<v) (v1 : v<1) (hQ : Q=(1-u^3)*(1-v^3))
    (h : cube (Q^2*(1-u^3))) : False := by
  have un : 1-u^3 ≠ 0 := (sub_pos.mpr (by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) u1)).ne'
  have vn : 1-v^3 ≠ 0 := (sub_pos.mpr (by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) v1)).ne'
  have ec : Q^2*(1-u^3)=(1-u^3)^3*(1-v^3)^2 := by rw [hQ]; ring
  rw [ec] at h
  exact no_complement_cube vp v1 (cube_of_square_cube vn (cube_cancel un h))

theorem no_tied_nine_certificate {Q u : ℚ} (up : 0<u) (u1 : u<1)
    (hQ : Q=(1-u^3)^2) (h : cube Q) : False := by
  have un : 1-u^3 ≠ 0 := (sub_pos.mpr (by
    simpa using (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) u1)).ne'
  exact no_complement_cube up u1 (cube_of_square_cube un (hQ ▸ h))

theorem four_model {w z : ℚ} (h : w*(z^2-3)=6) :
    let x := w^2*(z-1)
    (x+w^2)^2=3*w^3*(w+2) ∧
    (z^2-3)^2*(9+w^2*(2*z-3))=9*(z-1)^3*(z+3) := by
  dsimp only
  constructor
  · linear_combination w^3*h
  · have eq : w^2*(z^2-3)^2=36 := by rw [←mul_pow,h]; norm_num
    linear_combination (2*z-3)*eq

private theorem unit_square {a : ZMod 3} (h : a≠0) : a^2=1 := by
  apply mul_right_cancel₀ h
  have eq := ZMod.pow_card a
  simpa only [show (3:ℕ)=2+1 by decide, pow_succ, one_mul] using eq

private theorem no_mod3_square_two (a : ZMod 3) (e : a^2=2) : False := by
  have hn : a≠0 := by
    intro h
    exact (by decide : (0:ZMod 3) ≠ 2) (by simpa [h] using e)
  exact (by decide : (2:ZMod 3)≠1) (e.symm.trans (unit_square hn))

private theorem mod3_quadratic {x n : ZMod 3} (n0 : n≠0) :
    4*x^2+x*n-n^2≠0 := by
  intro eq
  have n2 := unit_square n0
  have z3 : (3:ZMod 3)=0 := by decide
  apply no_mod3_square_two (2*x+n)
  linear_combination eq+2*n2+(x*n)*z3

theorem int_four_obstruction {m n : ℤ} (pr : ¬ ((3:ℤ)∣m ∧ (3:ℤ)∣n)) (dn : m-n≠0)
    (hH : IsSquare ((m-n)*(m+3*n)))
    (hJ : IsSquare (3*((m^2-n^2)*(m^2-3*n^2))))
    (hL : IsSquare (3*(n*(m+n)*(4*m^2+3*m*n-9*n^2)))) : False := by
  let M : ZMod 3 := m
  let N : ZMod 3 := n
  have z3 : (3:ZMod 3)=0 := by decide
  have z2 : (2:ZMod 3)≠0 := by decide
  have prim : M≠0 ∨ N≠0 := by
    by_contra! h
    exact pr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h.2⟩
  have n0 : N≠0 := by
    intro hn
    have m0 := prim.resolve_right (fun k => k hn)
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_three hJ)
    push_cast at e
    change (M^2-N^2)*(M^2-3*N^2)=0 at e
    have ee : M^2*M^2=0 := by simpa [hn] using e
    exact mul_ne_zero (pow_ne_zero 2 m0) (pow_ne_zero 2 m0) ee
  have m0 : M≠0 := by
    intro hm
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp hm
    have eq : 3*(n*(m+n)*(4*m^2+3*m*n-9*n^2))=
        27*(n*(m+n)*(4*k^2+k*n-n^2)) := by rw [hk]; ring
    rw [eq] at hL
    have ee := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (three_dvd_of_square_twentyseven hL)
    push_cast at ee
    change N*(M+N)*(4*(k:ZMod 3)^2+(k:ZMod 3)*N-N^2)=0 at ee
    rw [hm,zero_add] at ee
    exact mul_ne_zero (mul_ne_zero n0 n0) (mod3_quadratic n0) ee
  have pm : (M-N)*(M+N)=0 := by
    linear_combination unit_square m0 - unit_square n0
  rcases mul_eq_zero.mp pm with me | pe
  · have same := sub_eq_zero.mp me
    have both := hH.mul hJ
    have ef : (m-n)*(m+3*n)*(3*((m^2-n^2)*(m^2-3*n^2))) =
        (m-n)^2*(3*((m+3*n)*(m+n)*(m^2-3*n^2))) := by ring
    rw [ef] at both
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
      (three_dvd_of_square_three (cancel_square dn both))
    push_cast at eq
    change (M+3*N)*(M+N)*(M^2-3*N^2)=0 at eq
    simp only [same,z3,zero_mul,add_zero,sub_zero,←two_mul] at eq
    exact mul_ne_zero (mul_ne_zero n0 (mul_ne_zero z2 n0)) (pow_ne_zero 2 n0) eq
  · obtain ⟨a,ha⟩ := hH
    have eq := congrArg (fun z : ℤ => (z:ZMod 3)) ha
    push_cast at eq
    change (M-N)*(M+3*N)=(a:ZMod 3)*(a:ZMod 3) at eq
    have e : M= -N := eq_neg_iff_add_eq_zero.mpr pe
    rw [e,z3,zero_mul,add_zero] at eq
    apply no_mod3_square_two (a:ZMod 3)
    linear_combination -eq+2*(unit_square n0)

def fourOrdinate (z : ℚ) := (z-1)*(z+3)
def fourLevel (z : ℚ) := 3*(z^2-1)/(z^2-3)
def fourLift (z : ℚ) := (4*z^2+3*z-9)/(3*(z+1))

private theorem transfer_square {a : ℤ} {q w : ℚ} (e : (a:ℚ)=w^2*q)
    (h : IsSquare q) : IsSquare a := by
  obtain ⟨r,hr⟩ := h
  exact Rat.isSquare_intCast_iff.mp ⟨w*r,by rw [e,hr]; ring⟩

theorem four_obstruction {z : ℚ} (zp : 3<z) (ha : IsSquare (fourOrdinate z))
    (hb : IsSquare (fourLevel z)) (hc : IsSquare (fourLift z)) : False := by
  let m := z.num
  let n : ℤ := z.den
  have ze : z=(m:ℚ)/n := by simpa [m,n,Rat.divInt_eq_div] using z.num_divInt_den.symm
  have nn : (n:ℚ)≠0 := by dsimp [n]; exact_mod_cast z.den_ne_zero
  have md : (m:ℚ)-(n:ℚ)≠0 := by
    intro e
    have eq : z=1 := by rw [ze,sub_eq_zero.mp e,div_self nn]
    linarith
  have dn : m-n≠0 := by exact_mod_cast md
  have mp : (m:ℚ)+(n:ℚ)≠0 := by
    intro e
    have eq : z= -1 := by
      rw [ze]
      apply (div_eq_iff nn).2
      linarith
    linarith
  have zz : (z^2-3) ≠ 0 := by nlinarith only [zp,sq_nonneg (z-3)]
  have cp : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr (by simpa [m,n] using z.reduced)
  apply int_four_obstruction (fun h => (by norm_num [Int.isUnit_iff] : ¬IsUnit (3:ℤ))
    (cp.isUnit_of_dvd' h.1 h.2)) dn
  · refine transfer_square (w:=(n:ℚ)) ?_ ha
    unfold fourOrdinate
    rw [ze]
    push_cast
    field_simp [nn]
  · refine transfer_square (w:=((m:ℚ)^2-3*(n:ℚ)^2)) ?_ hb
    unfold fourLevel
    rw [ze] at zz ⊢
    push_cast
    field_simp [nn,zz]
  · refine transfer_square (w:=(3*(n:ℚ)*((m:ℚ)+(n:ℚ)))) ?_ hc
    unfold fourLift
    rw [ze]
    push_cast
    have zs : (m:ℚ)/(n:ℚ)+1 ≠ 0 := by
      intro he
      apply mp
      field_simp [nn] at he
      linarith
    field_simp [nn,mp,zs]

/-- All the necessary rational certificates for a lifted order-four point
on a crossed tie are incompatible. -/
theorem no_tied_four {w z Q : ℚ} (wp : 0<w) (zp : 3<z) (h : w*(z^2-3)=6)
    (HQ : Q=w^2*(w+3)/4) (qSq : IsSquare Q)
    (ySq : IsSquare (9+w^2*(2*z-3))) (xSq : IsSquare (1+w^2*(z-1)/Q)) : False := by
  have d0 : z^2-3≠0 := by nlinarith only [zp,sq_nonneg (z-3)]
  have z1 : z-1≠0 := by linarith
  have z2 : z+1≠0 := by linarith
  have w3 : w+3≠0 := by linarith
  have we : w=6/(z^2-3) := (eq_div_iff d0).2 h
  apply four_obstruction zp
  · obtain ⟨a,ha⟩ := ySq
    have e := (four_model h).2
    rw [ha] at e
    refine ⟨a*(z^2-3)/(3*(z-1)),?_⟩
    unfold fourOrdinate
    field_simp [z1]
    linear_combination -e
  · obtain ⟨a,ha⟩ := qSq
    have lift : fourLevel z=w+3 := by rw [we]; unfold fourLevel; field_simp [d0]; ring
    refine ⟨2*a/w,?_⟩
    rw [HQ] at ha
    rw [lift]
    field_simp [wp.ne']
    linear_combination 4*ha
  · have e : 1+w^2*(z-1)/Q=(w-1+4*z)/(w+3) := by
      rw [HQ]
      field_simp [wp.ne',w3]
      ring
    have f : (w-1+4*z)/(w+3)=fourLift z := by
      unfold fourLift
      field_simp [w3,z2]
      linear_combination -4*h
    rwa [e,f] at xSq

/-- The square-root cases left by the two real arcs. -/
theorem off_tie_arc_cases {n a b : ℕ} (hn : n=3 ∨ n=6 ∨ n=9 ∨ n=12)
    (ab : 0<a ∧ a<b ∧ 3*b<n) :
    (n=9 ∧ a=1 ∧ b=2) ∨ (n=12 ∧ (a=1 ∨ a=2)) := by
  rcases hn with h | h | h | h <;> omega

theorem tie_arc_cases {n a : ℕ} (hn : n=3 ∨ n=6 ∨ n=9 ∨ n=12) (ha : 0<a ∧ 3*a<n) :
    n=6 ∧ a=1 ∨ n=9 ∧ (a=1 ∨ a=2) ∨ n=12 ∧ (a=1 ∨ a=2 ∨ a=3) := by
  rcases hn with h | h | h | h <;> omega

#print axioms nine_inflection
#print axioms nine_parameter
#print axioms nine_lifts
#print axioms int_nine_obstruction
#print axioms nine_obstruction
#print axioms minus_lift_square
#print axioms minus_abscissa_eq
#print axioms mark_lift_square
#print axioms minus_tangent
#print axioms no_complement_cube
#print axioms no_six_certificate
#print axioms no_twelve_certificate
#print axioms no_tied_nine_certificate
#print axioms four_model
#print axioms int_four_obstruction
#print axioms four_obstruction
#print axioms no_tied_four
#print axioms off_tie_arc_cases
#print axioms tie_arc_cases
end OMA.SemiMagicCubes.WholeSquareComplementMinusTorsion
