import WholeSquareSingleLineHeight
import WholeSquareSecantArea

/-! A common divisor of an entire row divides a cubic minor made from two
ordinary transverse step ratios, with no restriction on its prime factors. -/
namespace OMA.SemiMagicCubes.WholeSquareLineContentMinor
open ResearchClaims PrimitiveRoots WholeSquareRunge

def minor (a b A B : ℤ) := (a*B)^3-(A*b)^3

theorem row_divides_minor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r s t : I} (cover : ∀ i, i=r ∨ i=s ∨ i=t) {d : ℤ} (dp : 0<d)
    (row : ∀ l, d∣g r l) (j k : I) {a b c A B C : ℤ}
    (eqj : a*g s j+b*g t j+c*g r j=0) (eqk : A*g s k+B*g t k+C*g r k=0) :
    d ∣ minor a b A B := by
  let n := d.natAbs
  have zero (u : ℤ) : (u:ZMod n)=0 ↔ d∣u := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [n,abs_of_pos dp]
  let f (i l : I) : ZMod n := (g i l:ℤ)
  have zr (l : I) : f r l=0 := (zero _).mpr (row l)
  have same (i l : I) : f i l^3=f i j^3 := by
    have v := congrArg (fun z : ℤ => (z:ZMod n)) (AxialSearch.rectangle hg i r l j)
    push_cast at v
    change f i l^3 + f r j^3 = f r l^3+f i j^3 at v
    simpa only [zr,zero_pow (by decide : 3 ≠ 0),add_zero,zero_add] using v
  have linear (l : I) (x y z : ℤ) (eq : x*g s l+y*g t l+z*g r l=0) :
      (x:ZMod n)^3*f s j^3+(y:ZMod n)^3*f t j^3=0 := by
    have v := congrArg (fun w : ℤ => (w:ZMod n)) eq
    push_cast at v
    change (x:ZMod n)*f s l+(y:ZMod n)*f t l+(z:ZMod n)*f r l=0 at v
    rw [zr,mul_zero,add_zero] at v
    rw [←same s l,←same t l]
    linear_combination congrArg (fun w : ZMod n => w^3) (eq_neg_of_add_eq_zero_left v)
  let D := minor a b A B
  have v := linear j a b c eqj
  have u := linear k A B C eqk
  have first : d ∣ D*(g s j)^3 := by
    apply (zero _).mp
    change ((minor a b A B * (g s j)^3 : ℤ):ZMod n)=0
    unfold minor; push_cast
    change (((a:ZMod n)*B)^3-((A:ZMod n)*b)^3)*f s j^3=0
    linear_combination (B:ZMod n)^3*v-(b:ZMod n)^3*u
  have second : d ∣ D*(g t j)^3 := by
    apply (zero _).mp
    change ((minor a b A B * (g t j)^3 : ℤ):ZMod n)=0
    unfold minor; push_cast
    change (((a:ZMod n)*B)^3-((A:ZMod n)*b)^3)*f t j^3=0
    linear_combination (a:ZMod n)^3*u-(A:ZMod n)^3*v
  let U := (g s j)^3
  let V := (g t j)^3
  have cop : IsCoprime d (Int.gcd U V:ℤ) := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pd pg
    have pr := Nat.prime_iff_prime_int.mp hp
    have pU : (p:ℤ)∣U := pg.trans (Int.gcd_dvd_left U V)
    have pV : (p:ℤ)∣V := pg.trans (Int.gcd_dvd_right U V)
    apply prim p hp
    intro i l
    apply pr.dvd_of_dvd_pow (n:=3)
    have h := AxialSearch.rectangle hg i r l j
    have pcol : (p:ℤ)∣(g i j)^3 := by
      rcases cover i with h|h|h <;> subst i
      · exact dvd_pow (pd.trans (row j)) (by decide)
      · exact pU
      · exact pV
    rw [show (g i l)^3=(g r l)^3+(g i j)^3-(g r j)^3 by linarith only [h]]
    exact dvd_sub (dvd_add (dvd_pow (pd.trans (row l)) (by decide)) pcol)
      (dvd_pow (pd.trans (row j)) (by decide))
  apply cop.dvd_of_dvd_mul_right
  change d∣D*(Int.gcd U V:ℤ)
  rw [Int.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left first _) (dvd_mul_of_dvd_left second _)

/-- A transverse slope m/n is taken using the first step over the outer step. -/
def AtColumn (g : Grid ℤ) (j : I) (m n : ℤ) : Prop :=
  n*(g 1 j-g 0 j)=m*(g 2 j-g 0 j)

theorem far_divides {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d : ℤ} (dp : 0<d) (row : ∀ l, d∣g 2 l) {j k : I} {m n M N : ℤ}
    (v : AtColumn g j m n) (w : AtColumn g k M N) :
    d∣((N-M)*n)^3-((n-m)*N)^3 := by
  have e := row_divides_minor hg prim (r:=2) (s:=0) (t:=1)
    (by intro i; fin_cases i <;> decide) dp row j k
    (a:=m-n) (b:=n) (c:=-m) (A:=M-N) (B:=N) (C:=-M)
    (by unfold AtColumn at v; linear_combination v)
    (by unfold AtColumn at w; linear_combination w)
  rw [show ((N-M)*n)^3-((n-m)*N)^3=minor (m-n) n (M-N) N by unfold minor; ring]
  exact e

theorem slopes_ordered {g : Grid ℤ} (hg : SortedRootGrid g) {j k : I} (jk : j < k)
    {m n M N : ℤ} (np : 0 < n) (Np : 0 < N) (v : AtColumn g j m n) (w : AtColumn g k M N) :
    0 < m*N-M*n := by
  let x (i : I) := g i j
  let y (i : I) := g i k
  have rise := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.1 0 jk))
  have area := (WholeSquareSecantArea.secant_area (hg.2.2.2.1 j) (hg.2.2.2.1 k)
    (hg.2.1 0 j) (hg.2.1 0 k) rise (fun i => by linarith only [AxialSearch.rectangle hg i 0 k j])).1
  change 0 < WholeSquareSecantArea.area x y at area
  have sign := mul_pos (mul_pos np Np) area
  change n*(x 1-x 0)=m*(x 2-x 0) at v
  change N*(y 1-y 0)=M*(y 2-y 0) at w
  have id : (m*N-M*n)*((x 2-x 0)*(y 2-y 0))=n*N*WholeSquareSecantArea.area x y := by
    unfold WholeSquareSecantArea.area
    linear_combination -N*(y 2-y 0)*v + n*(x 2-x 0)*w
  have xg := hg.2.2.2.1 j (by decide : (0:I) < 2)
  have yg := hg.2.2.2.1 k (by decide : (0:I) < 2)
  rw [← id] at sign
  exact pos_of_mul_pos_left sign (mul_nonneg (sub_nonneg.mpr xg.le) (sub_nonneg.mpr yg.le))

/-- Height from a single far row and any two transverse slopes. All
denominator primes and all residue phases are allowed. -/
theorem far_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d X : ℤ} (dp : 0 < d) (row : ∀ l, d∣g 2 l) (pivot : g 2 2=d*X)
    {j k : I} (jk : j < k) {m n M N : ℤ} (mp : 0 < m) (mn : m < n) (Mp : 0 < M) (MN : M < N)
    (v : AtColumn g j m n) (w : AtColumn g k M N) :
    g 2 2 ≤ X*(((N-M)*n)^3-((n-m)*N)^3) ∧ g 2 2 < X*(n*N)^3 := by
  have xp := pos_of_mul_pos_right (pivot ▸ hg.2.1 2 2) dp.le
  have np := mp.trans mn
  have Np := Mp.trans MN
  have gap := slopes_ordered hg jk np Np v w
  have low : (n-m)*N < (N-M)*n := by linarith only [gap]
  have cube := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have pos := sub_pos.mpr (cube low)
  have div := far_divides hg prim dp row v w
  have h := mul_le_mul_of_nonneg_left (Int.le_of_dvd pos div) xp.le
  rw [pivot,mul_comm d X]
  refine ⟨h,h.trans_lt (mul_lt_mul_of_pos_left ?_ xp)⟩
  have near : (N-M)*n < n*N := by nlinarith only [mul_pos Mp np]
  linarith only [cube near,pow_pos (mul_pos (sub_pos.mpr mn) Np) 3]

#print axioms row_divides_minor
#print axioms far_divides
#print axioms slopes_ordered
#print axioms far_height
end OMA.SemiMagicCubes.WholeSquareLineContentMinor
