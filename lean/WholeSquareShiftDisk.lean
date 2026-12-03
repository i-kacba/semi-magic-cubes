import WholeSquareShiftCurve
import LocalCubeBases
import SlopeQuarticReverseModuli
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The plus-infinity disk of the shifted cubic, including residue characteristic
two, its elliptic image, and the independence test on two abelian logarithms. -/
namespace OMA.SemiMagicCubes.WholeSquareShiftDisk

theorem plus_chart {F : Type*} [Field F] {h k t u : F} (un : u≠0)
    (cube : t*(t+h)=u^3*(t+k)) :
    let s := 1/u
    let T := t*s^3
    T^2+(h*s^3-1)*T-k*s^3=0 ∧
      (2*t+h-u^3)*s^3=2*T+h*s^3-1 := by
  dsimp only
  constructor
  · field_simp [un]; linear_combination cube
  · field_simp [un]

theorem plus_simple {R : Type*} [CommRing R] (h k : R) :
    (1:R)^2+(h*0-1)*1-k*0=0 ∧ 2*(1:R)+h*0-1=1 := by constructor <;> ring

/-- At the full cubical branch T tends to one, independently of root phases. -/
theorem full_branch {F : Type*} [Field F] {t h k u : F}
    (tn : t+h≠0) (un : u≠0) (eq : t*(t+h)=u^3*(t+k)) :
    t/u^3=(t+k)/(t+h) := by
  field_simp [tn,un]; linear_combination eq

theorem elliptic_coordinates {F : Type*} [Field F] {k a u v : F} (un : u≠0)
    (hn : u+a≠0) :
    let s := 1/u
    let W := v*s^3
    k*a*u/(u+a)^2=k*a*s/(1+a*s)^2 ∧ k*v/(u+a)^3=k*W/(1+a*s)^3 := by
  dsimp only
  have n : 1+a*(1/u)≠0 := by
    rw [show 1+a*(1/u)=(u+a)/u by field_simp]; exact div_ne_zero hn un
  constructor <;> field_simp [un,hn,n]

theorem translate_slope {F : Type*} [Field F] {k a s W : F}
    (kn : k≠0) (an : a≠0) (sn : s≠0) (hn : 1+a*s≠0) :
    (k*W/(1+a*s)^3+k)/(k*a*s/(1+a*s)^2)=
      (W+(1+a*s)^3)/(a*s*(1+a*s)) := by
  field_simp [kn,an,sn,hn]

/-- Points with unequal starts in the same infinity disk have different
abscissas even before using any global cube test: equality yields either
equal starts or the opposite branch. -/
theorem other_root {F : Type*} [Field F] {a b h k s : F}
    (u : a^2+(h*s-1)*a-k*s=0) (v : b^2+(h*s-1)*b-k*s=0) (ne : a≠b) :
    a+b+h*s=1 := by
  have z : (a-b)*(a+b+h*s-1)=0 := by linear_combination u-v
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))

/-- Denominators of the two termwise primitives cost at most 2n powers
against the 3n powers supplied by rescaling the disk. -/
theorem coefficient_cost {p n j : ℕ} (hp : p.Prime) (hn : 0<n) (jj : j≤2) :
    (3*n+j).factorization p≤2*n := by
  have bound : ∀ m : ℕ, 3*(m+1)+2 < 2^(2*(m+1)+1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2*(m+1+1)+1=(2*(m+1)+1)+2 by omega,pow_add]
      norm_num
      omega
  have big := bound (n-1)
  have cut : 3*n+j < p^(2*n+1) := by
    rw [Nat.sub_add_cancel hn] at big
    exact (by omega : 3*n+j < 2^(2*n+1)).trans_le (Nat.pow_le_pow_left hp.two_le _)
  by_contra! h
  have dv := (hp.pow_dvd_iff_le_factorization (by omega : 3*n+j≠0)).mpr
    (by omega : 2*n+1≤(3*n+j).factorization p)
  exact (not_le_of_gt cut) (Nat.le_of_dvd (by omega) dv)

theorem disk_isometry {p : ℕ} [Fact p.Prime] {a x y b c : ℚ_[p]}
    (small : ‖a‖<1) (lip : ‖b-c‖≤‖x-y‖) :
    ‖(x+a*b)-(y+a*c)‖=‖x-y‖ := by
  rw [show (x+a*b)-(y+a*c)=(x-y)+a*(b-c) by ring]
  by_cases eq : x=y
  · subst y
    have e : b=c := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using lip) (norm_nonneg _)))
    simp [e]
  have px : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  have h : ‖a*(b-c)‖<‖x-y‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left lip (norm_nonneg _)).trans_lt (by nlinarith)
  rw [Padic.add_eq_max_of_ne (ne_of_gt h),max_eq_left h.le]

theorem determinant {F : Type*} [Field F] {a b c d : F} (an : a≠0) (cn : c≠0)
    (ne : b/a≠d/c) : a*d-b*c≠0 := by
  intro eq
  apply ne
  exact (div_eq_div_iff an cn).mpr (by linear_combination -eq)

theorem independent_marks {A F : Type*} [AddCommGroup A] [Field F] [CharZero F]
    (l m : A →+ F) {p q : A} (nonzero : l p*m q-m p*l q≠0)
    {r s : ℤ} (rel : r • p+s • q=0) : r=0 ∧ s=0 := by
  have a := congrArg l rel
  have b := congrArg m rel
  simp only [map_add,map_zsmul,map_zero,zsmul_eq_mul] at a b
  have hz : (r:F)*(l p*m q-m p*l q)=0 := by linear_combination m q*a-l q*b
  have kz : (s:F)*(l p*m q-m p*l q)=0 := by linear_combination l p*b-m p*a
  exact ⟨by exact_mod_cast (mul_eq_zero.mp hz).resolve_right nonzero,
    by exact_mod_cast (mul_eq_zero.mp kz).resolve_right nonzero⟩

/-- When both reverse slopes vanish to order one with units a,b, the
squared cross-ratio invariant tends to one. Reflection gives the limit at one. -/
theorem reverse_limit {R : Type*} [CommRing R] (a b s : R) :
    let m := s^2*(a^4+b^4)-2*a*b*SlopeQuarticReverse.coeff (s*a)*SlopeQuarticReverse.coeff (s*b)
    let d := fun x => 4*x^2*(1-s*x)^2*((s*x)^2-s*x+1)
    SlopeQuarticReverse.mixed (s*a) (s*b)=s^2*m ∧
    SlopeQuarticReverse.radSq (s*a)=s^2*d a ∧
    ((-8*a*b)^2=4*(4*a^2)*(4*b^2)) := by
  dsimp [SlopeQuarticReverse.mixed,SlopeQuarticReverse.center,SlopeQuarticReverse.radSq]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

/-- Keep the marked row fixed. Both translated rows, including their common
grid center, have arbitrary prescribed nonintegral base roots locally. -/
theorem two_full_local {p : ℕ} [Fact p.Prime] (a : Fin 3 → ℤ_[p])
    (x : Fin 2 → ℚ_[p]) (large : ∀ i, 1<‖x i‖) :
    ∃ z : Fin 2 → Fin 3 → ℚ_[p], ∀ i j,
      (z i j)^3=(x i)^3+(a j : ℚ_[p])^3-(a 0 : ℚ_[p])^3 ∧ ‖z i j‖=‖x i‖ := by
  let d (j : Fin 3) := (a j)^3-(a 0)^3
  have lift (i : Fin 2) (j : Fin 3) := LocalCubeBases.translate_nonintegral_cube (large i) (d j)
  choose z hz using lift
  refine ⟨z,fun i j => ⟨?_,?_⟩⟩
  · simpa [d,add_sub_assoc] using hz i j
  · have big : 1<‖(x i)^3‖ := by rw [norm_pow]; exact one_lt_pow₀ (large i) (by decide)
    have small : ‖(d j : ℚ_[p])‖<‖(x i)^3‖ := (PadicInt.norm_le_one _).trans_lt big
    have e := congrArg norm (hz i j)
    rw [Padic.add_eq_max_of_ne (ne_of_gt small),max_eq_left small.le,norm_pow,norm_pow] at e
    exact (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective e

/-- a,b,c are the reciprocals of the three conjugates of 1+u/tau.
Their elementary symmetric functions clear the elliptic abscissa trace. -/
theorem coordinate_trace {R : Type*} [CommRing R] {a b c s : R}
    (one : s*(a+b+c)=3) (two : s*(a*b+a*c+b*c)=3) :
    s^2*(a*(1-a)+b*(1-b)+c*(1-c))=9*(s-1) := by
  linear_combination (s-s*(a+b+c)-3)*one+2*s*two

theorem trace_shape {F : Type*} [Field F] {t h k : F} (hn : h≠0) (tn : t+k≠0) :
    let b := t*(t+h)/(h*(t+k))
    9*(4*(k-h)/h)*b/(1+b)^2=36*(k-h)*t*(t+h)*(t+k)/(t^2+2*h*t+h*k)^2 := by
  dsimp only
  rw [show 1+t*(t+h)/(h*(t+k))=(t^2+2*h*t+h*k)/(h*(t+k)) by field_simp [hn,tn]; ring]
  field_simp [hn,tn]; ring

/-- After dividing out the marked gap, the abscissa trace has cubic
contact in the root parameter at every prime, including two and three. -/
theorem trace_unit {F : Type*} [Field F] {t h k : F} (tn : t≠0) :
    t*(t*(t+h)*(t+k)/(t^2+2*h*t+h*k)^2)=
      (1+h/t)*(1+k/t)/(1+2*h/t+h*k/t^2)^2 := by
  rw [show 1+2*h/t+h*k/t^2=(t^2+2*h*t+h*k)/t^2 by field_simp [tn]]
  field_simp [tn]

/-- The regulator is the product of the two first logarithms and the
difference of the doubled slopes, divided by two. -/
theorem regulator_identity {F : Type*} [Field F] [CharZero F] {a b c d : F}
    (an : a≠0) (cn : c≠0) :
    2*(a*d-b*c)=a*c*(2*d/c-2*b/a) := by
  field_simp [an,cn]

/-- All three coordinates use the actual line roots in a common scale. -/
theorem trace_squareclass {F : Type*} [Field F] {x y z t h k : F}
    (hx : t=x^3) (hy : t+h=y^3) (hz : t+k=z^3) :
    t*(t+h)*(t+k)/(t^2+2*h*t+h*k)^2=
      (x*y*z)*(x*y*z/(t^2+2*h*t+h*k))^2 := by
  rw [hy,hz,hx,div_pow]; ring

/-- The reciprocal normalized trace for the three cyclic presentations of a
line is an affine translate of its actual three cube values. This expression
extends through the possible poles of the affine trace. -/
def reciprocal {F : Type*} [Field F] (a b c : F) : F :=
  (a*b+a*c-b*c)^2/(a*b*c)

theorem reciprocal_trace {F : Type*} [Field F] {a b c : F} (an : a≠0) (bn : b≠0)
    (cn : c≠0) : reciprocal a b c =
      (a*b+a*c+b*c)^2/(a*b*c)-4*(a+b+c)+4*a := by
  unfold reciprocal
  field_simp [an,bn,cn]; ring

/-- Comparison with the scalar trace of the cyclic presentation (t,t+h,t+k):
the distinguished cell in that presentation is the second numerator. -/
theorem reciprocal_cycle {F : Type*} [Field F] (t h k : F) :
    reciprocal (t+h) t (t+k)=(t^2+2*h*t+h*k)^2/(t*(t+h)*(t+k)) := by
  unfold reciprocal
  rw [show (t+h)*t+(t+h)*(t+k)-t*(t+k)=t^2+2*h*t+h*k by ring,
    mul_comm (t+h) t]

/-- At the first cell the reciprocal trace is four times the
duplication abscissa on every twist of Y²=t(t+h)(t+k). -/
theorem legendre_double {F : Type*} [Field F] [CharZero F] {t h k : F}
    (tn : t≠0) (hn : t+h≠0) (kn : t+k≠0) :
    reciprocal t (t+h) (t+k)=4*((3*t^2+2*(h+k)*t+h*k)^2/
      (4*t*(t+h)*(t+k))-(h+k)-2*t) := by
  unfold reciprocal
  field_simp [tn,hn,kn]; ring

theorem twist_point {F : Type*} [Field F] (x y z : F) :
    (x*y*z)*(x*y*z)^2=x^3*y^3*z^3 := by ring

/-- Simultaneous row and column evaluations over the same nine cells. -/
theorem crossing {F I : Type*} [CommRing F] (v rh cv : I → I → F) (a b : I → F)
    (row : ∀ i j, rh i j=a i+4*v i j) (col : ∀ i j, cv i j=b j+4*v i j)
    (i j k l : I) :
    (rh i j-cv i j)+(rh k l-cv k l)=(rh i l-cv i l)+(rh k j-cv k j) := by
  simp only [row,col]; ring

/-- Distinct quadratic eigenspaces separate two nontorsion marks in the
Mordell--Weil group modulo torsion. -/
theorem signed_independent {A : Type*} [AddCommGroup A] (sigma : A →+ A)
    {p q : A} (pp : sigma p=p) (pq : sigma q= -q)
    (pt : ∀ n : ℤ, n • p=0 → n=0) (qt : ∀ n : ℤ, n • q=0 → n=0)
    {n m : ℤ} (rel : n • p+m • q=0) : n=0 ∧ m=0 := by
  have inv := congrArg sigma rel
  simp only [map_add,map_zsmul,map_zero,pp,pq,zsmul_neg] at inv
  have a : (n+n) • p=0 := calc
    _ = (n • p+m • q)+(n • p+ -(m • q)) := by rw [add_zsmul]; abel
    _ = 0 := by rw [rel,inv,add_zero]
  have b : (m+m) • q=0 := calc
    _ = (n • p+m • q)-(n • p+ -(m • q)) := by rw [add_zsmul]; abel
    _ = 0 := by rw [rel,inv,sub_zero]
  constructor
  · have := pt _ a; omega
  · have := qt _ b; omega

#print axioms reciprocal_trace
#print axioms reciprocal_cycle
#print axioms legendre_double
#print axioms twist_point
#print axioms crossing
#print axioms signed_independent
#print axioms regulator_identity
#print axioms trace_squareclass
#print axioms coordinate_trace
#print axioms trace_shape
#print axioms trace_unit
#print axioms two_full_local
#print axioms plus_chart
#print axioms plus_simple
#print axioms full_branch
#print axioms elliptic_coordinates
#print axioms translate_slope
#print axioms other_root
#print axioms coefficient_cost
#print axioms disk_isometry
#print axioms determinant
#print axioms independent_marks
#print axioms reverse_limit
end OMA.SemiMagicCubes.WholeSquareShiftDisk
