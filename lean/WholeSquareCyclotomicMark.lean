import WholeSquareCyclotomicCube
import WholeSquareMordellSquareTorsion

/-! The cyclotomic mark on the negative square twist, and its local root-number inputs. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicMark

open WeierstrassCurve WeierstrassCurve.Affine
open ResearchClaims WholeSquarePrimitiveFiniteness
open ExclusiveDiagonalMW (curve)
open WholeSquareMordellSquareTorsion (short_torsion_order_dvd_six)
open WholeSquareCyclotomicRectangleProduct (base phi form homogeneous integerValue integer_support)
open WholeSquareCyclotomicCube (level_ne_neg_one)
open WholeSquareAnyRectangleProduct (Chart value rectangle_regular level_ne_one)
open WholeSquareCornerComplementProduct (level)

abbrev model (d : ℚ) : WeierstrassCurve ℚ := curve (-(d^2))
abbrev RatPoint (d : ℚ) := (model d).toAffine.Point

theorem discriminant (d : ℚ) : (model d).Δ = -432*d^4 := by
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,curve]
  ring

theorem equation_iff (d x y : ℚ) :
    (model d).toAffine.Equation x y ↔ y^2=x^3-d^2 := by
  rw [Affine.equation_iff]
  change y^2+0*x*y+0*y = x^3+0*x^2+0*x+-(d^2) ↔ _
  simp [sub_eq_add_neg]

private theorem neg_y (d x y : ℚ) : (model d).toAffine.negY x y = -y := by
  change -y-0*x-0 = -y
  ring

theorem two_kills_iff {d x y : ℚ} (h : (model d).toAffine.Nonsingular x y) :
    (2:ℕ) • Point.some x y h=0 ↔ y=0 := by
  rw [two_nsmul]
  constructor
  · intro kill
    have eq := eq_neg_of_add_eq_zero_left kill
    rw [Point.neg_some] at eq
    have yy := (Point.some.inj eq).2
    rw [neg_y] at yy
    linarith
  · intro hy
    exact Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])

/-- The tangent equation for an affine point killed by three. -/
private theorem three_abscissa {d x y : ℚ} (h : (model d).toAffine.Nonsingular x y)
    (hp : (3:ℕ) • Point.some x y h=0) : x*(x^3-4*d^2)=0 := by
  let P : RatPoint d := .some x y h
  have sum : P+P+P=0 := by rw [←two_nsmul,←succ_nsmul]; exact hp
  have hy : y≠0 := by
    intro zy
    have h2 : P+P=0 := by simpa only [two_nsmul] using (two_kills_iff h).mpr zy
    rw [h2,zero_add] at sum
    exact Point.some_ne_zero h sum
  have ne : y≠(model d).toAffine.negY x y := by
    rw [neg_y]
    intro e
    apply hy
    linarith
  have twice : P+P = -P := eq_neg_of_add_eq_zero_left sum
  change Point.some x y h + Point.some x y h = -Point.some x y h at twice
  rw [Point.add_self_of_Y_ne ne,Point.neg_some] at twice
  have xeq := (Point.some.inj twice).1
  have sl : (model d).toAffine.slope x x y y=3*x^2/(2*y) := by
    rw [slope_of_Y_ne rfl ne,neg_y]
    change (3*x^2+2*0*x+0-0*y)/(y- -y)=3*x^2/(2*y)
    ring_nf
  change (model d).toAffine.addX x x ((model d).toAffine.slope x x y y)=x at xeq
  rw [sl] at xeq
  change (3*x^2/(2*y))^2+0*(3*x^2/(2*y))-0-x-x=x at xeq
  have closed : 9*x^4=12*x*y^2 := by
    field_simp [hy] at xeq
    linear_combination xeq
  have ey := (equation_iff d x y).mp h.1
  linear_combination -closed/3-4*x*ey

theorem three_torsion_trivial {d : ℚ} (dn : d≠0) (odd : padicValRat 2 d=0)
    (P : RatPoint d) (hp : (3:ℕ) • P=0) : P=0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    rcases mul_eq_zero.mp (three_abscissa h hp) with hx|ex
    · have eq := (equation_iff d x y).mp h.1
      rw [hx] at eq
      nlinarith only [eq,sq_pos_of_ne_zero dn,sq_nonneg y]
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have four : padicValRat 2 (4:ℚ)=2 := by decide +kernel
      have e := congrArg (padicValRat 2) (sub_eq_zero.mp ex)
      rw [padicValRat.pow,padicValRat.mul (by decide) (pow_ne_zero _ dn),
        padicValRat.pow,four,odd] at e
      omega

/-- All orders dividing six are covered by the two- and three-torsion tests.
The bound by six is the existing kernel proof for a short Weierstrass model. -/
theorem nontorsion_of_y_ne_zero {d x y : ℚ} (dn : d≠0) (odd : padicValRat 2 d=0)
    (yn : y≠0) (h : (model d).toAffine.Nonsingular x y) :
    ¬ IsOfFinAddOrder (Point.some x y h) := by
  let P : RatPoint d := .some x y h
  intro finite
  have six : (6:ℕ) • P=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (short_torsion_order_dvd_six (neg_ne_zero.mpr (pow_ne_zero 2 dn)) finite)
  have kill : (3:ℕ) • ((2:ℕ) • P)=0 := by rw [smul_smul]; exact six
  exact yn ((two_kills_iff h).mp (three_torsion_trivial dn odd ((2:ℕ) • P) kill))

theorem factor_congr_one {n m : ℕ} (nn : n≠0)
    (support : ∀ p : ℕ, p.Prime → p∣n → p≡1 [MOD m]) : n≡1 [MOD m] := by
  induction n using Nat.recOnMul with
  | zero => exact (nn rfl).elim
  | one => rfl
  | prime p hp => exact support p hp (dvd_refl _)
  | mul a b ha hb =>
    have ca := ha (left_ne_zero_of_mul nn)
      (fun p pp pd => support p pp (pd.trans (dvd_mul_right a b)))
    have cb := hb (right_ne_zero_of_mul nn)
      (fun p pp pd => support p pp (pd.trans (dvd_mul_left b a)))
    simpa only [one_mul] using ca.mul cb

theorem class_support {d : ℕ} {k : ℕ} {q : ℚ} {w : ℤ}
    (e : integerValue k q=(d:ℤ)*w^3) (p : ℕ) (pp : p.Prime) (pd : p∣d) :
    4*3^(k+2) ∣ p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have pd' : (p:ℤ) ∣ (d:ℤ) := by exact_mod_cast pd
  apply integer_support k q
  rw [e]
  exact dvd_mul_of_dvd_left pd' _

/-- All local inputs at 2 and 3 are fixed, including in the adaptive tower. -/
theorem class_congr_one {d : ℕ} (dn : d≠0) {k : ℕ} {q : ℚ} {w : ℤ}
    (e : integerValue k q=(d:ℤ)*w^3) : d≡1 [MOD 36] := by
  apply factor_congr_one dn
  intro p pp pd
  have dv : 36 ∣ 4*3^(k+2) := ⟨3^k,by rw [pow_add]; ring⟩
  obtain ⟨n,hn⟩ := dv.trans (class_support e p pp pd)
  have eq : p=36*n+1 := by have := pp.two_le; omega
  change p%36=1%36
  omega

def markX (k : ℕ) (d q w : ℚ) : ℚ := d*w/(q^(3^k))^2
def markY (k : ℕ) (d q : ℚ) : ℚ :=
  d*((q^(3^k))^6-1)/(q^(3^k))^3

theorem mark_nontorsion {k : ℕ} {d q w : ℚ} (dn : d≠0) (odd : padicValRat 2 d=0)
    (q0 : q≠0) (q1 : q≠1) (qm : q≠ -1) (e : phi k q=d*w^3) :
    ∃ hp : (model d).toAffine.Nonsingular (markX k d q w) (markY k d q),
      ¬ IsOfFinAddOrder (Point.some (markX k d q w) (markY k d q) hp) := by
  let t := q^(3^k)
  have tn : t≠0 := pow_ne_zero _ q0
  have ex : (markY k d q)^2=(markX k d q w)^3-d^2 := by
    change (t^2)^6-(t^2)^3+1=d*w^3 at e
    unfold markY markX
    change (d*(t^6-1)/t^3)^2=(d*w/t^2)^3-d^2
    field_simp [tn]
    linear_combination e
  have disc : (model d).Δ≠0 := by rw [discriminant]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ dn)
  have hp := (equation_iff_nonsingular_of_Δ_ne_zero disc).mp ((equation_iff _ _ _).mpr ex)
  refine ⟨hp,nontorsion_of_y_ne_zero dn odd ?_ hp⟩
  intro hy
  have z : t^6-1=0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (pow_ne_zero _ tn))).resolve_left dn
  have cube : StrictMono (fun a : ℚ => a^3) := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have t2 : t^2=(1:ℚ) := cube.injective (by rw [←pow_mul]; simpa only [one_pow] using sub_eq_zero.mp z)
  have q2 : q^2=(1:ℚ) := (Odd.strictMono_pow (R:=ℚ)
    ((by decide : Odd (3:ℕ)).pow : Odd (3^k))).injective (by
      rw [pow_right_comm q 2 (3^k),one_pow]
      exact t2)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using q2 : q^2=(1:ℚ)^2)).elim q1 qm

theorem grid_nontorsion {g : Grid ℤ} (hg : g∈candidates) (o p : Chart)
    {k d : ℕ} (dn : d≠0) {w : ℤ}
    (e : integerValue k (level (value g o) (value g p))=(d:ℤ)*w^3) :
    let q := level (value g o) (value g p)
    let c : ℚ := (w:ℚ)/((q.den:ℚ)^(3^k))^4
    ∃ hp : (model d).toAffine.Nonsingular (markX k d q c) (markY k d q),
      ¬ IsOfFinAddOrder (Point.some (markX k d q c) (markY k d q) hp) := by
  dsimp only
  let q := level (value g o) (value g p)
  obtain ⟨up,uo⟩ := rectangle_regular hg o
  obtain ⟨vp,vo⟩ := rectangle_regular hg p
  have nz (r : ℚ) (ro : r≠1) : 1-r^3≠0 := by
    intro h
    apply ro
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    simpa only [one_pow] using (sub_eq_zero.mp h).symm
  have q0 : q≠0 := mul_ne_zero (nz _ uo) (nz _ vo)
  have nod : ¬2∣d := by
    intro h
    have hs := class_support e 2 Nat.prime_two h
    exact (by decide : ¬(4:ℕ)∣1) ((dvd_mul_right 4 _).trans hs)
  have odd : padicValRat 2 (d:ℚ)=0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nod,Nat.cast_zero]
  let B : ℚ := ((q.den:ℚ)^(3^k))^4
  have bn : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have hom : (integerValue k q:ℚ)=phi k q*B^3 := by
    have h := homogeneous k (q.num:ℚ) (q.den:ℚ) bn
    rw [Rat.num_div_den] at h
    simpa [integerValue,form,B] using h
  have eQ : (integerValue k q:ℚ)=(d:ℚ)*(w:ℚ)^3 := by exact_mod_cast e
  have eq : phi k q=(d:ℚ)*((w:ℚ)/B)^3 := by
    calc
      _ = (integerValue k q:ℚ)/B^3 := (eq_div_iff (by dsimp [B]; positivity)).mpr hom.symm
      _ = _ := by rw [eQ,div_pow,mul_div_assoc]
  exact mark_nontorsion (by exact_mod_cast dn) odd q0 (level_ne_one up.ne' vp.ne')
    (level_ne_neg_one up.ne') eq

#print axioms discriminant
#print axioms three_torsion_trivial
#print axioms nontorsion_of_y_ne_zero
#print axioms class_congr_one
#print axioms mark_nontorsion
#print axioms grid_nontorsion

end OMA.SemiMagicCubes.WholeSquareCyclotomicMark
