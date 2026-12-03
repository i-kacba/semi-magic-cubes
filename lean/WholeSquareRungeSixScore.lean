import WholeSquareRungeJointGrid
import WholeSquareCenterSlopeFilter

/-! The four Runge scores that vary with the center of a fixed perimeter.
Their exact reduced determinant residues have coprime periods across the axes. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.SixScore

open Joint

structure Point where
  x : ℤ
  y : ℤ
  primitive : IsCoprime x y

def minor (P Q : Point) : ℤ := P.x*Q.y-Q.x*P.y

theorem primitive_transfer (P Q R : Point) {k : ℤ} (pq : k∣minor P Q)
    (qr : k∣minor Q R) : k∣minor P R := by
  obtain ⟨a,b,e⟩ := Q.primitive
  obtain ⟨m,hm⟩ := pq
  obtain ⟨n,hn⟩ := qr
  refine ⟨(a*R.x+b*R.y)*m+(a*P.x+b*P.y)*n,?_⟩
  unfold minor at *
  linear_combination (a*R.x+b*R.y)*hm+(a*P.x+b*P.y)*hn-(P.x*R.y-R.x*P.y)*e

/-- All three pairwise gcds of the three reduced minors are equal. -/
theorem triangle_gcd (P Q R : Point) :
    Int.gcd (minor P Q) (minor Q R)=Int.gcd (minor P Q) (minor P R) := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd (Int.gcd_dvd_left _ _) (primitive_transfer P Q R
      (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))
  · have neg : minor Q P= -(minor P Q) := by unfold minor;ring
    exact Int.dvd_gcd (Int.gcd_dvd_left _ _) (primitive_transfer Q P R
      (neg ▸ dvd_neg.mpr (Int.gcd_dvd_left _ _)) (Int.gcd_dvd_right _ _))

theorem same_residual (P Q R : Point) {d : ℤ} (pq : d^3∣minor P Q) :
    Joint.residual d (minor P R)=Joint.residual d (minor Q R) := by
  have one (A B : Point) (ab : d^3∣minor A B) :
      Int.gcd (d^3) (minor B R)∣Int.gcd (d^3) (minor A R) :=
    Int.dvd_gcd (Int.gcd_dvd_left _ _) (primitive_transfer A B R
      ((Int.gcd_dvd_left _ _).trans ab) (Int.gcd_dvd_right _ _))
  have neg : minor Q P= -(minor P Q) := by unfold minor;ring
  unfold Joint.residual
  rw [Nat.dvd_antisymm (one Q P (neg ▸ dvd_neg.mpr pq)) (one P Q pq)]

private def ratPoint (q : ℚ) : Point where
  x := q.num
  y := q.den
  primitive := by
    have g : Int.gcd q.num (q.den : ℤ)=1 := by
      simpa [Int.gcd] using q.reduced
    have e := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
    rw [g] at e
    exact ⟨q.num.gcdA q.den,q.num.gcdB q.den,by linear_combination -e⟩

def fraction (a b : ℤ) := ratPoint ((a:ℚ)/b)

theorem fraction_eq (a b : ℤ) (nz : b≠0) :
    b*(fraction a b).x=a*(fraction a b).y := by
  let q : ℚ := (a:ℚ)/b
  have h := Rat.mul_den_eq_num q
  have qeq : (b:ℚ)*q=a := by dsimp [q];field_simp
  change b*q.num=a*(q.den:ℤ)
  exact_mod_cast (show (b:ℚ)*(q.num:ℚ)=(a:ℚ)*(q.den:ℚ) by
    rw [← h,←mul_assoc,qeq])

theorem lift_minor {a b k : ℤ} {P Q : Point}
    (l : b*P.x=a*P.y) (r : b*Q.x=k*Q.y) :
    b*minor P Q=P.y*Q.y*(a-k) := by
  unfold minor
  linear_combination Q.y*l-P.y*r

def productAt (x z t : ℤ) := (t-x)*(z-x)*(z-t)

/-- One exterior seed compares the moving middle row to the fixed other
exterior row. The same definition applies to columns. -/
def score (x z d B : ℤ) (E F : Point) (t : ℤ) :=
  B^9*Joint.residual d (minor (fraction (t-x) (z-x)) E)^3*
      Joint.residual d (minor (fraction (productAt x z t) (d^3)) F)

private theorem step_mod {x z t u d A C : ℤ} (wn : z-x≠0) (wnum : z-x=A*C)
    (cop : IsCoprime (d^3) C) (shift : d^3*A∣t-u) :
    d^3∣minor (fraction (t-x) (z-x)) (fraction (u-x) (z-x)) := by
  let P := fraction (t-x) (z-x)
  let Q := fraction (u-x) (z-x)
  have e := lift_minor (fraction_eq (t-x) (z-x) wn) (fraction_eq (u-x) (z-x) wn)
  change (z-x)*minor P Q=P.y*Q.y*((t-x)-(u-x)) at e
  obtain ⟨k,hk⟩ := shift
  have an : A≠0 := by intro h;rw [h,zero_mul] at wnum;exact wn wnum
  apply cop.dvd_of_dvd_mul_left
  refine ⟨P.y*Q.y*k,?_⟩
  apply mul_left_cancel₀ an
  rw [wnum] at e
  linear_combination e+P.y*Q.y*hk

private theorem product_mod {x z t u d : ℤ} (dn : d≠0) (shift : d^6∣t-u) :
    d^3∣minor (fraction (productAt x z t) (d^3)) (fraction (productAt x z u) (d^3)) := by
  let P := fraction (productAt x z t) (d^3)
  let Q := fraction (productAt x z u) (d^3)
  have nz := pow_ne_zero 3 dn
  have e := lift_minor (fraction_eq (productAt x z t) (d^3) nz)
    (fraction_eq (productAt x z u) (d^3) nz)
  change d^3*minor P Q=P.y*Q.y*(productAt x z t-productAt x z u) at e
  obtain ⟨k,hk⟩ := shift
  refine ⟨P.y*Q.y*k*(z-x)*(z+x-t-u),?_⟩
  apply mul_left_cancel₀ nz
  unfold productAt at e
  linear_combination e+P.y*Q.y*(z-x)*(z+x-t-u)*hk

theorem score_period (E F : Point) {x z d A C t u B : ℤ} (wn : z-x≠0) (dn : d≠0)
    (width : z-x=A*C) (cop : IsCoprime (d^3) C) (shift : d^6*A∣t-u) :
    score x z d B E F t=score x z d B E F u := by
  have ds : d^3*A∣d^6*A := ⟨d^3,by ring⟩
  unfold score
  rw [same_residual _ _ E (step_mod wn width cop (ds.trans shift)),
    same_residual _ _ F (product_mod dn ((dvd_mul_right _ _).trans shift))]

/-- Split the width into its part supported on d and its part prime to d. -/
theorem supported_width {w : ℕ} (d : ℤ) (wp : 0<w) :
    ∃ (A C : ℤ) (n : ℕ), (w:ℤ)=A*C ∧ A∣d^n ∧ IsCoprime d C := by
  induction w using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1,1,0,by norm_num,by simp,0,1,by ring⟩
  | prime p hp =>
    by_cases h : (p:ℤ)∣d
    · exact ⟨p,1,1,by simp,by simpa using h,0,1,by ring⟩
    · exact ⟨1,p,0,by simp,by simp,((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h).symm⟩
  | mul a b ha hb =>
    obtain ⟨A,C,n,e,v,c⟩ := ha (Nat.pos_of_mul_pos_right wp)
    obtain ⟨A',C',n',e',v',c'⟩ := hb (Nat.pos_of_mul_pos_left wp)
    exact ⟨A*A',C*C',n+n',by push_cast;rw [e,e'];ring,
      by rw [pow_add];exact mul_dvd_mul v v',c.mul_right c'⟩

structure Seed where
  d : ℤ
  B : ℤ
  slope : Point
  value : Point
  dn : d≠0

def Seed.atCenter (s : Seed) (x z t : ℤ) := score x z s.d s.B s.slope s.value t

/-- A single power of the exterior contents' product periods both scores
of an axis, including all gcd reductions, for every integer candidate. -/
theorem axis_period (s e : Seed) {x z : ℤ} (ord : x<z) :
    ∃ n : ℕ, ∀ t u : ℤ, (s.d*e.d)^n∣t-u →
      s.atCenter x z t=s.atCenter x z u ∧ e.atCenter x z t=e.atCenter x z u := by
  let d := s.d*e.d
  have pos := sub_pos.mpr ord
  obtain ⟨A,C,n,w,h,c⟩ := supported_width d (w:=(z-x).toNat) (by omega)
  rw [Int.toNat_of_nonneg pos.le] at w
  refine ⟨6+n,fun t u shift => ?_⟩
  have one (S : Seed) (div : S.d∣d) : S.atCenter x z t=S.atCenter x z u := by
    have dd : S.d^6*A∣d^(6+n) := by rw [pow_add];exact mul_dvd_mul (pow_dvd_pow_of_dvd div 6) h
    exact score_period _ _ pos.ne' S.dn w
      (c.of_isCoprime_of_dvd_left div).pow_left (dd.trans shift)
  exact ⟨one s (dvd_mul_right _ _),one e (dvd_mul_left _ _)⟩

/-- The two row scores and the two column scores, all evaluated at the
same integer candidate, have Cartesian-product image at finite places. -/
theorem four_score_gluing (r₀ r₂ c₀ c₂ : Seed) {x z y w : ℤ} (h : x<z) (v : y<w)
    (cop : IsCoprime (r₀.d*r₂.d) (c₀.d*c₂.d)) (a b : ℤ) :
    ∃ t : ℤ, r₀.atCenter x z t=r₀.atCenter x z a ∧ r₂.atCenter x z t=r₂.atCenter x z a ∧
      c₀.atCenter y w t=c₀.atCenter y w b ∧ c₂.atCenter y w t=c₂.atCenter y w b := by
  obtain ⟨m,hm⟩ := axis_period r₀ r₂ h
  obtain ⟨n,hn⟩ := axis_period c₀ c₂ v
  obtain ⟨i,j,e⟩ := (show IsCoprime ((r₀.d*r₂.d)^m) ((c₀.d*c₂.d)^n) from cop.pow)
  let t := b*i*(r₀.d*r₂.d)^m+a*j*(c₀.d*c₂.d)^n
  have ha : (r₀.d*r₂.d)^m∣t-a := ⟨(b-a)*i,by dsimp [t];linear_combination a*e⟩
  have hb : (c₀.d*c₂.d)^n∣t-b := ⟨(a-b)*j,by dsimp [t];linear_combination b*e⟩
  exact ⟨t,(hm t a ha).1,(hm t a ha).2,(hn t b hb).1,(hn t b hb).2⟩

#print axioms fraction_eq
#print axioms lift_minor
#print axioms primitive_transfer
#print axioms triangle_gcd
#print axioms same_residual
#print axioms score_period
#print axioms supported_width
#print axioms axis_period
#print axioms four_score_gluing

end OMA.SemiMagicCubes.WholeSquareRunge.SixScore

