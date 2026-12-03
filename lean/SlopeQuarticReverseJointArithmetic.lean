import SlopeQuarticReverseArithmetic
import SlopeQuarticReverseArithmeticMenu
import WholeSquareUncreditedGapNormBudget

/-! Exact slope determinants and rational numerator bounds for the marked invariants. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverseJointArithmetic

open SlopeQuarticReverse SlopeQuarticReverseArithmetic
open ResearchClaims
open WholeSquareUncreditedGapNorm

def secant {R : Type*} [CommRing R] (a b t : R) : R :=
  2*(a^2+a*b+b^2)-3*(a+b)*t+2*t^2

def lastSecant {R : Type*} [CommRing R] (a b : R) : R := (a+b)*(a^2+b^2)

def slopeDet {R : Type*} [CommRing R] (x y u v : R) : R := x*v-u*y

def complementFactor {R : Type*} [CommRing R] (x y u v : R) : R :=
  4*(y*v)*(x*u)*secant (x*v) (u*y) (y*v)*secant (x*v) (u*y) (x*u) -
    lastSecant (x*v) (u*y)^2

/-- The diagonal contribution to the complementary numerator is an exact square. -/
theorem complement_identity {R : Type*} [CommRing R] (x y u v : R) :
    4*discH x y*discH u v-(numH x y u v)^2 =
      (slopeDet x y u v)^2*complementFactor x y u v := by
  unfold discH dirH normH numH centerH slopeDet complementFactor secant lastSecant
  ring

theorem diagonal_numerator {R : Type*} [CommRing R] (x y : R) :
    numH x y x y = -2 * discH x y := by
  unfold numH centerH discH dirH normH
  ring

/-- Exact separation of diagonal and residual common factors. -/
theorem gcd_factor (a b c : ℕ) (hc : 0<c) :
    Nat.gcd (a*b) c=Nat.gcd a c * Nat.gcd b (c/Nat.gcd a c) := by
  let d := Nat.gcd a c
  have h1 : d*(a/d)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have h2 : d*(c/d)=c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have cp : Nat.Coprime (a/d) (c/d) := Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_right a hc)
  calc
    _ = Nat.gcd (d*((a/d)*b)) (d*(c/d)) :=
      congrArg₂ Nat.gcd (by rw [← Nat.mul_assoc,h1]) h2.symm
    _ = d*Nat.gcd ((a/d)*b) (c/d) := Nat.gcd_mul_left _ _ _
    _ = _ := congrArg (d*·) (cp.gcd_mul_left_cancel b)

/-- A slope determinant prime away from the raw denominator divides the reduced
complementary numerator to twice its depth. The integer divisor can be composite. -/
theorem complement_num_dvd {x y u v t : ℤ}
    (ht : t∣slopeDet x y u v) (hd : IsCoprime t (4*discH x y*discH u v)) :
    t^2 ∣ (1-markH (x : ℚ) (y : ℚ) (u : ℚ) (v : ℚ)).num := by
  let D := 4*discH x y*discH u v
  let F := numH x y u v
  let c := (1-markH (x : ℚ) (y : ℚ) (u : ℚ) (v : ℚ))
  by_cases dz : D=0
  · have h : IsUnit t := isCoprime_zero_right.mp (dz ▸ hd)
    exact (h.pow 2).dvd
  have dc : (D : ℚ) ≠ 0 := by exact_mod_cast dz
  have eq : c*(D:ℚ) = (D-F^2 : ℤ) := by
    have e : markH (x:ℚ) (y:ℚ) (u:ℚ) (v:ℚ)=((F:ℚ)^2)/(D:ℚ) := by
      push_cast [markH,F,D,numH,centerH,discH,dirH,normH]
      rfl
    rw [show c=1-markH (x:ℚ) (y:ℚ) (u:ℚ) (v:ℚ) from rfl, e, sub_mul, one_mul,
      div_mul_cancel₀ _ dc]
    push_cast
    ring
  have cross : c.num*D=(D-F^2)*(c.den:ℤ) := by
    have v := congrArg (fun z : ℚ => z*(c.den:ℚ)) eq
    rw [mul_right_comm,c.mul_den_eq_num] at v
    exact_mod_cast v
  apply (hd.pow_left).dvd_of_dvd_mul_right
  rw [cross,show D-F^2=(slopeDet x y u v)^2*complementFactor x y u v from complement_identity x y u v]
  exact ((pow_dvd_pow_of_dvd ht 2).mul_right _).mul_right _

/-- The three invariants on an axis have square product. -/
theorem axis_product_square {F : Type*} [Field F] (m n : Fin 3 → F) :
    markH (m 0) (n 0) (m 1) (n 1) *
      markH (m 0) (n 0) (m 2) (n 2) *
        markH (m 1) (n 1) (m 2) (n 2) =
      (numH (m 0) (n 0) (m 1) (n 1) *
        numH (m 0) (n 0) (m 2) (n 2) * numH (m 1) (n 1) (m 2) (n 2) /
        (8*discH (m 0) (n 0)*discH (m 1) (n 1)*discH (m 2) (n 2)))^2 := by
  unfold markH
  rw [div_mul_div_comm,div_mul_div_comm,div_pow]
  congr 1 <;> ring

/-- The three complements also retain the square of the slope Vandermonde. -/
theorem axis_complement_product {F : Type*} [Field F] (m n : Fin 3 → F)
    (hd : ∀ i, discH (m i) (n i) ≠ 0) (h2 : (2:F)≠0) :
    (1-markH (m 0) (n 0) (m 1) (n 1)) *
      (1-markH (m 0) (n 0) (m 2) (n 2)) *
        (1-markH (m 1) (n 1) (m 2) (n 2)) =
      (slopeDet (m 0) (n 0) (m 1) (n 1) *
        slopeDet (m 0) (n 0) (m 2) (n 2) * slopeDet (m 1) (n 1) (m 2) (n 2) /
        (8*discH (m 0) (n 0)*discH (m 1) (n 1)*discH (m 2) (n 2)))^2 *
          (complementFactor (m 0) (n 0) (m 1) (n 1) *
            complementFactor (m 0) (n 0) (m 2) (n 2) *
            complementFactor (m 1) (n 1) (m 2) (n 2)) := by
  have h4 : (4:F)≠0 := by simpa [show (4:F)=2^2 by ring] using pow_ne_zero 2 h2
  have one_pair (i j : Fin 3) :
      1-markH (m i) (n i) (m j) (n j) =
        (slopeDet (m i) (n i) (m j) (n j))^2*complementFactor (m i) (n i) (m j) (n j) /
          (4*discH (m i) (n i)*discH (m j) (n j)) := by
    rw [markH,← complement_identity,sub_div,div_self (mul_ne_zero (mul_ne_zero h4 (hd i)) (hd j))]
  rw [one_pair,one_pair,one_pair,div_mul_div_comm,div_mul_div_comm,div_pow,div_mul_eq_mul_div]
  congr 1 <;> ring

def pencilDet {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

private theorem gram_factor {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    let D (i : Fin 3) := (b i)^2-a i*c i
    let F (i j : Fin 3) := a i*c j+a j*c i-2*b i*b j
    D 0*(F 1 2)^2+D 1*(F 0 2)^2+D 2*(F 0 1)^2+F 0 1*F 0 2*F 1 2-
      4*D 0*D 1*D 2=(pencilDet a b c)^2 := by
  dsimp only [pencilDet]
  ring

/-- The triangular relation of the three marked invariants, before division. -/
theorem axis_gram_identity {R : Type*} [CommRing R] (m n : Fin 3 → R) :
    let D (i : Fin 3) := discH (m i) (n i)
    let F (i j : Fin 3) := numH (m i) (n i) (m j) (n j)
    D 0*(F 1 2)^2+D 1*(F 0 2)^2+D 2*(F 0 1)^2+F 0 1*F 0 2*F 1 2-
      4*D 0*D 1*D 2 =
        (pencilDet (fun i => (n i)^4) (fun i => centerH (m i) (n i)) (fun i => (m i)^4))^2 := by
  have d (i : Fin 3) : discH (m i) (n i)=(centerH (m i) (n i))^2-(n i)^4*(m i)^4 := by
    unfold discH dirH normH centerH
    ring
  have f (i j : Fin 3) : numH (m i) (n i) (m j) (n j) =
      (n i)^4*(m j)^4+(n j)^4*(m i)^4-2*centerH (m i) (n i)*centerH (m j) (n j) := by
    unfold numH
    ring
  simpa only [d,f] using
    gram_factor (fun i => (n i)^4) (fun i => centerH (m i) (n i)) (fun i => (m i)^4)

theorem pencil_vandermonde {R : Type*} [CommRing R] (q r s : R) :
    let e := q+r+s
    let f := q*r+q*s+r*s
    let h := q*r*s
    pencilDet (fun _ => 1) (fun i => center (![q,r,s] i)) (fun i => (![q,r,s] i)^4) =
      (r-q)*(s-q)*(s-r)*(2*(e^2-f)-3*(e*f-h)+2*(f^2-e*h)) := by
  simp [pencilDet,center,coeff]
  ring

theorem complement_den (j : ℚ) : (1-j).den=j.den := by
  have d0 : (0:ℤ)<j.den := by exact_mod_cast j.den_pos
  have dq : (0:ℚ)<j.den := by exact_mod_cast j.den_pos
  have cop : IsCoprime j.num (j.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using j.reduced)
  obtain ⟨a,b,c⟩ := cop
  have co : IsCoprime ((j.den:ℤ)-j.num) (j.den:ℤ) :=
    ⟨-a,b+a,by linear_combination c⟩
  have e : (1-j)=(((j.den:ℤ)-j.num:ℤ):ℚ)/(j.den:ℚ) := by
    push_cast
    apply (eq_div_iff dq.ne').mpr
    rw [sub_mul,one_mul,j.mul_den_eq_num]
  have h := Rat.den_div_eq_of_coprime (a := (j.den:ℤ)-j.num) (b := (j.den:ℤ)) d0
    (Int.isCoprime_iff_nat_coprime.mp co)
  rw [Int.cast_natCast,← e] at h
  exact_mod_cast h

/-- Determinant divisibility and archimedean closeness to one both force large
denominators in the same direction. -/
theorem den_lower_of_complement {j : ℚ} {t : ℤ}
    (j1 : j<1) (h : t^2∣(1-j).num) :
    (t:ℚ)^2 ≤ (1-j)*(j.den:ℚ) := by
  have e := Int.le_of_dvd ((Rat.num_pos).mpr (sub_pos.mpr j1)) h
  rw [← complement_den j, Rat.mul_den_eq_num]
  exact_mod_cast e

private theorem mixed_over {q r : ℝ} (q0 : q≠0) (r0 : r≠0) :
    mixed q r/(q*r)=(r-q)^4/(q*r)+4*(1-coeff r)*q^2+
      6*(coeff r-r)*q+4*r^2-4*coeff r := by
  unfold mixed center coeff
  field_simp [q0,r0]
  ring

/-- Quantitative version of the negativity in a common positive window. -/
theorem mixed_upper {q r : ℝ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    mixed q r/(q*r) ≤ -(3/4)*(1-q)*(1-r) := by
  have rp := q0.trans qr
  have q1 := qr.trans r1
  have rsub := sub_pos.mpr r1
  have qsub := sub_pos.mpr q1
  by_cases small : r≤1/2
  · have c (x : ℝ) (xs : x≤1/2) : 1≤coeff x := by
      unfold coeff
      nlinarith only [mul_nonneg (show 0≤1-x by linarith) (show 0≤1-2*x by linarith)]
    have prod := mul_le_mul (c q (qr.le.trans small)) (c r small)
      (by norm_num : (0:ℝ)≤1) (by linarith only [c q (qr.le.trans small)])
    have F : mixed q r/(q*r)=q^3/r+r^3/q-2*(coeff q*coeff r) := by
      unfold mixed center
      field_simp [q0.ne',rp.ne']
    have a : q^3/r ≤ r^2 := (div_le_iff₀ rp).mpr (by
      rw [← pow_succ]
      exact pow_le_pow_left₀ q0.le qr.le 3)
    have b : r^3/q < 1 := (div_lt_one q0).mpr win
    have h : r^2≤1/4 := by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr small),small]
    have K : (1-q)*(1-r)≤1 := calc
      _ ≤ 1*(1-r) := mul_le_mul_of_nonneg_right (by linarith) rsub.le
      _ ≤ _ := by linarith
    rw [F]
    nlinarith only [a,b,h,prod,K]
  · have c1 : 0≤1-coeff r := by
      unfold coeff
      nlinarith only [mul_nonneg (show 0≤2*r-1 by linarith) rsub.le]
    let a := r^3
    let w := (r-q)/(r-a)
    have a0 : 0<a := pow_pos rp 3
    have aq : a<q := win
    have ar : a<r := aq.trans qr
    have w0 : 0<w := div_pos (sub_pos.mpr qr) (sub_pos.mpr ar)
    have w1 : w<1 := (div_lt_one (sub_pos.mpr ar)).mpr (by linarith only [aq])
    have w4 : w^4≤w := by
      simpa using (pow_lt_pow_right_of_lt_one₀ w0 w1 (by decide : 1<4)).le
    have term : r-q=w*(r-a) := ((div_mul_cancel₀ _ (sub_pos.mpr ar).ne') : w*(r-a)=_).symm
    have aff : w*a+(1-w)*r=q := by linarith only [term]
    have v : (r-q)^4/(q*r)≤w*((r-a)^4/(a*r)) := by
      calc
        _ ≤ (r-q)^4/(a*r) := div_le_div_of_nonneg_left (by positivity) (mul_pos a0 rp)
          (mul_le_mul_of_nonneg_right aq.le rp.le)
        _ = w^4*((r-a)^4/(a*r)) := by rw [term,mul_pow,mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right w4 (by positivity)
    have sq : q^2≤w*a^2+(1-w)*r^2 := by
      calc
        _ ≤ (a+r)*q-a*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr aq.le) (sub_nonneg.mpr qr.le)]
        _ = _ := by linear_combination -(a+r)*aff
    have caff := congrArg (fun x => 6*(coeff r-r)*x) aff
    have cv : mixed q r/(q*r)≤w*(mixed a r/(a*r))+(1-w)*(mixed r r/(r*r)) := by
      rw [mixed_over q0.ne' rp.ne',mixed_over a0.ne' rp.ne',mixed_over rp.ne' rp.ne']
      simp only [sub_self,zero_pow (by decide : 4≠0),zero_div,zero_add]
      have sq' := mul_le_mul_of_nonneg_left sq (show 0≤4*(1-coeff r) by positivity)
      nlinarith only [v,sq',caff]
    have ma : mixed a r/(a*r) ≤ -(3/4)*(1-a)*(1-r) := by
      dsimp [a]
      rw [mixed_at_boundary]
      have e : 1-r^3=(1-r)*(1+r+r^2) := by ring
      rw [e]
      have h : 0<5-4*r := by linarith
      have g : (3/4)*(1+r+r^2) ≤ 7+2*r+r^2*(5-4*r)+5*r^4+2*r^5+7*r^6 := by
        have hsq := pow_le_pow_left₀ rp.le r1.le 2
        nlinarith only [r1,hsq, mul_nonneg (sq_nonneg r) h.le, pow_nonneg rp.le 4,
          pow_nonneg rp.le 5, pow_nonneg rp.le 6, rp]
      apply (div_le_iff₀ (mul_pos (pow_pos rp 3) rp)).mpr
      have hprod := mul_le_mul_of_nonneg_left g (show 0≤r^4*(1-r)^2 by positivity)
      nlinarith only [hprod]
    have mr : mixed r r/(r*r) ≤ -(3/4)*(1-r)*(1-r) := by
      apply (div_le_iff₀ (mul_pos rp rp)).mpr
      rw [mixed_center]
      unfold radSq
      have g : (3/4:ℝ)≤8*(r^2-r+1) := by nlinarith only [sq_nonneg (r-1/2)]
      have hprod := mul_le_mul_of_nonneg_left g (show 0≤r^2*(1-r)^2 by positivity)
      nlinarith only [hprod]
    refine cv.trans ?_
    have h := add_le_add (mul_le_mul_of_nonneg_left ma w0.le)
      (mul_le_mul_of_nonneg_left mr (sub_nonneg.mpr w1.le))
    have e := congrArg (fun x : ℝ => (3/4)*x*(1-r)) aff
    nlinarith only [h,e]

/-- Every compatible pair has an archimedean lower bound independent of its gaps. -/
theorem marked_lower {q r : ℚ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    (9/1024 : ℚ) ≤ jMark q r := by
  have Q : 0<(q:ℝ) := by exact_mod_cast q0
  have U : (q:ℝ)<r := by exact_mod_cast qr
  have V : (r:ℝ)<1 := by exact_mod_cast r1
  have W : (r:ℝ)^3<q := by exact_mod_cast win
  have h := (div_le_iff₀ (mul_pos Q (Q.trans U))).mp (mixed_upper Q U V W)
  have fcast : ((mixed q r : ℚ):ℝ)=mixed (q:ℝ) (r:ℝ) := by simp [mixed,center,coeff]
  have hf : -mixed q r ≥ (3/4)*q*r*(1-q)*(1-r) := by
    have b : -mixed (q:ℝ) (r:ℝ) ≥ (3/4)*(q:ℝ)*r*(1-q)*(1-r) := by
      nlinarith only [h]
    have bcast : (((3/4)*q*r*(1-q)*(1-r):ℚ):ℝ) ≤ ((-mixed q r:ℚ):ℝ) := by
      push_cast
      rw [fcast]
      exact b
    exact_mod_cast bcast
  let A := q*r*(1-q)*(1-r)
  have hr := q0.trans qr
  have q1 := qr.trans r1
  have Apos : 0<A := by dsimp [A]; positivity
  have f : (3/4)*A ≤ -mixed q r := by dsimp [A]; linarith only [hf]
  have Fsq := pow_le_pow_left₀ (show 0 ≤ (3/4)*A by positivity) f 2
  have nr (t : ℚ) (t0 : 0<t) (t1 : t<1) : 0<t^2-t+1 ∧ t^2-t+1≤1 := by
    constructor
    · nlinarith only [sq_nonneg (t-1/2)]
    · nlinarith only [mul_nonneg t0.le (sub_nonneg.mpr t1.le)]
  obtain ⟨pq,bq⟩ := nr q q0 q1
  obtain ⟨pr,br⟩ := nr r hr r1
  have den : 0<4*radSq q*radSq r := by unfold radSq; positivity
  unfold jMark
  apply (le_div_iff₀ den).mpr
  have hnorm := mul_le_mul bq br pr.le (by norm_num : (0:ℚ)≤1)
  have hden := mul_le_mul_of_nonneg_left hnorm (show 0≤64*A^2 by positivity)
  unfold radSq
  dsimp [A] at Fsq hden
  nlinarith only [Fsq,hden]

/-- Apply the uniform slope-window bound directly to any ordered row pair. -/
theorem grid_marked_lower {g : Grid ℚ} (hg : SortedRootGrid g) {i j : Fin 3}
    (h : slope g i<slope g j) : (9/1024 : ℚ) ≤ jMark (slope g i) (slope g j) := by
  obtain ⟨p,o,b,w⟩ := compatible_slope_pair hg h
  exact marked_lower p o b w

/-- A positive real lower bound turns a rational numerator into a denominator bound. -/
theorem den_le_num {j : ℚ} (h : (9/1024 : ℚ)≤j) :
    9*j.den ≤ 1024*j.num.natAbs := by
  have d0 : (0:ℚ)<j.den := by exact_mod_cast j.den_pos
  have hi : 0<j := (by norm_num : (0:ℚ)<9/1024).trans_le h
  have hn := Rat.num_pos.mpr hi
  have e := (le_div_iff₀ d0).mp (j.num_div_den.symm ▸ h)
  have n : (9:ℤ)*(j.den:ℤ)≤1024*j.num := by
    exact_mod_cast (show (9:ℚ)*(j.den:ℚ)≤1024*(j.num:ℚ) by linarith only [e])
  rw [← Int.natAbs_of_nonneg hn.le] at n
  exact_mod_cast n

/-- The true primitive reduced fractions satisfy this product bound for any roster
of marked pairs. It applies to the six pairs across both axes. -/
theorem denominator_product {ι : Type*} [Fintype ι] (J : ι → ℚ)
    (h : ∀ i, (9/1024 : ℚ) ≤ J i) :
    9^(Fintype.card ι)*(∏ i, (J i).den) ≤
      1024^(Fintype.card ι)*(∏ i, (J i).num.natAbs) := by
  classical
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] using
    Finset.prod_le_prod' (s := Finset.univ) (fun i _ => den_le_num (h i))

open SixGapSharpness (indexPair)

private theorem index_ne (i : Fin 3) : (indexPair i).1 ≠ (indexPair i).2 := by
  fin_cases i <;> decide

private theorem j_symm (q r : ℚ) : jMark q r=jMark r q := by
  have f : mixed q r=mixed r q := by unfold mixed; ring
  unfold jMark
  rw [f,show 4*radSq q*radSq r=4*radSq r*radSq q by ring]

private def axisMark (g : Grid ℚ) (i : Fin 3) : ℚ :=
  jMark (slope g (indexPair i).1) (slope g (indexPair i).2)

def sixMark (g : Grid ℚ) (i : Bool × Fin 3) : ℚ :=
  axisMark (if i.1 then WholeSquareProjectiveUniform.tr g else g) i.2

private theorem axis_lower {g : Grid ℚ} (hg : SortedRootGrid g) (i : Fin 3) :
    (9/1024 : ℚ) ≤ axisMark g i := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  have ne : slope g a ≠ slope g b := (slopes_injective hg).ne (index_ne i)
  change (9/1024 : ℚ) ≤ jMark (slope g a) (slope g b)
  rcases ne.lt_or_gt with h|h
  · exact grid_marked_lower hg h
  · rw [j_symm]
    exact grid_marked_lower hg h

theorem six_denominator_product {g : Grid ℚ} (hg : g ∈ WholeSquareProjectiveUniform.normalized) :
    9^6*(∏ i, (sixMark g i).den) ≤ 1024^6*(∏ i, (sixMark g i).num.natAbs) := by
  have h (i : Bool × Fin 3) : (9/1024 : ℚ)≤ sixMark g i := by
    rcases i with ⟨b,i⟩
    cases b
    · exact axis_lower hg.1 i
    · exact axis_lower (WholeSquareProjectiveUniform.tr_normalized hg).1 i
  simpa using denominator_product (sixMark g) h

/-- A sixth-root budget on the reduced numerator product controls the best pair. -/
theorem small_den_of_numerator_product {g : Grid ℚ} (hg : g ∈ WholeSquareProjectiveUniform.normalized)
    {B : ℕ} (h : (∏ i, (sixMark g i).num.natAbs) ≤ B^6) :
    ∃ i, 9*(sixMark g i).den ≤ 1024*B := by
  have small : ∃ i, (sixMark g i).num.natAbs ≤ B := by
    by_contra! fail
    have e := Finset.prod_le_prod' (s := (Finset.univ : Finset (Bool × Fin 3)))
      (fun i _ => Nat.succ_le_of_lt (fail i))
    have z : (B+1)^6 ≤ ∏ i, (sixMark g i).num.natAbs := by simpa using e
    exact ((pow_lt_pow_left₀ (by omega : B<B+1) (Nat.zero_le B) (by decide : 6≠0)).not_ge
      (z.trans h))
  obtain ⟨⟨b,i⟩,hi⟩ := small
  refine ⟨⟨b,i⟩, (den_le_num ?_).trans (Nat.mul_le_mul_left _ hi)⟩
  cases b
  · exact axis_lower hg.1 i
  · exact axis_lower (WholeSquareProjectiveUniform.tr_normalized hg).1 i

private def rowM (g : Grid ℤ) (i : Fin 3) : ℤ := g i 1-g i 0
private def rowN (g : Grid ℤ) (i : Fin 3) : ℤ := g i 2-g i 0

def rawComplement (g : Grid ℤ) (k : Fin 3) : ℤ :=
  let i := (indexPair k).1
  let j := (indexPair k).2
  4*discH (rowM g i) (rowN g i)*discH (rowM g j) (rowN g j)-
    (numH (rowM g i) (rowN g i) (rowM g j) (rowN g j))^2

def rawComplementFactor (g : Grid ℤ) (k : Fin 3) : ℤ :=
  complementFactor (rowM g (indexPair k).1) (rowN g (indexPair k).1)
    (rowM g (indexPair k).2) (rowN g (indexPair k).2)

private theorem row_slopeDet (g : Grid ℤ) (k : Fin 3) :
    slopeDet (rowM g (indexPair k).1) (rowN g (indexPair k).1)
      (rowM g (indexPair k).2) (rowN g (indexPair k).2)=rowAffine g k := by
  change _=(g (indexPair k).1 1-g (indexPair k).1 0)*(g (indexPair k).2 2-g (indexPair k).2 1)-
    (g (indexPair k).2 1-g (indexPair k).2 0)*(g (indexPair k).1 2-g (indexPair k).1 1)
  unfold slopeDet rowM rowN
  ring

theorem row_raw_complement_product (g : Grid ℤ) :
    (∏ k, rawComplement g k)=(rowAffineProduct g)^2*(∏ k, rawComplementFactor g k) := by
  have e (k : Fin 3) : rawComplement g k=(rowAffine g k)^2*rawComplementFactor g k := by
    unfold rawComplement rawComplementFactor
    rw [complement_identity,row_slopeDet]
  simp only [e, rowAffineProduct, Finset.prod_mul_distrib, Finset.prod_pow]

/-- Joint budget for the six unreduced complementary numerators on an integral grid. -/
theorem six_raw_complement_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    (pos : 0 < (∏ k, rawComplementFactor g k)*(∏ k, rawComplementFactor (SixGaps.transpose g) k)) :
    16*((∏ k, rawComplement g k)*(∏ k, rawComplement (SixGaps.transpose g) k)) <
      ((Matrix.of g).det*rectDelta g 1 1)^6*
        ((∏ k, rawComplementFactor g k)*(∏ k, rawComplementFactor (SixGaps.transpose g) k)) := by
  have h := (mul_lt_mul_of_pos_left (affine_products_bound hg) (by norm_num : (0:ℤ)<4)).trans_le
    (affine_bound_amgm hg)
  have pd (q : Grid ℤ) (hq : SortedRootGrid q) : 0 < rowAffineProduct q :=
    Finset.prod_pos fun i _ => rowAffine_pos hq i
  have ce : rowAffineProduct (SixGaps.transpose g)=colAffineProduct g := rfl
  have p : 0 < colAffineProduct g*rowAffineProduct g :=
    mul_pos (ce ▸ pd (SixGaps.transpose g) (AxialSearch.transpose_grid hg)) (pd g hg)
  have hs : (4*(colAffineProduct g*rowAffineProduct g))^2 <
      (((Matrix.of g).det)^3*(rectDelta g 1 1)^3)^2 :=
    pow_lt_pow_left₀ h (mul_pos (by decide : (0:ℤ)<4) p).le (by decide)
  rw [row_raw_complement_product,row_raw_complement_product,ce]
  nlinarith only [mul_lt_mul_of_pos_right hs pos]

open WholeSquarePrimitiveFiniteness WholeSquareProjectiveUniform

private theorem axis_hit {g : Grid ℚ} (hg : SortedRootGrid g) {i : Fin 3} {B : ℕ}
    (h : (axisMark g i).den ≤ B) : hitsMenu g {j : ℚ | j.den ≤ B} := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  have ne : slope g a ≠ slope g b := (slopes_injective hg).ne (index_ne i)
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨a,b,lt,h⟩
  · exact ⟨b,a,lt,by rw [j_symm]; exact h⟩

/-- All geometric inputs of the finite-menu implication remain explicit. -/
theorem finite_of_numerator_cap (F : PairFiniteness) (S : ShiftFiniteness)
    (L : LevelFiniteness) (W : MarkedWindow) {B : ℕ}
    (cap : ∀ g ∈ candidates, (∏ i, (sixMark (normalize g) i).num.natAbs) ≤ B^6) :
    candidates.Finite := by
  apply finite_of_den_cap F S L W (B:=1024*B)
  intro g hg
  have n := normalize_mem hg
  obtain ⟨⟨b,i⟩,s⟩ := small_den_of_numerator_product n (cap g hg)
  have bd : (sixMark (normalize g) (b,i)).den ≤ 1024*B := by omega
  refine ⟨hg,?_⟩
  cases b
  · exact Or.inl (axis_hit n.1 bd)
  · exact Or.inr (axis_hit (tr_normalized n).1 bd)

#print axioms complement_identity
#print axioms diagonal_numerator
#print axioms gcd_factor
#print axioms complement_num_dvd
#print axioms axis_product_square
#print axioms axis_complement_product
#print axioms axis_gram_identity
#print axioms pencil_vandermonde
#print axioms complement_den
#print axioms den_lower_of_complement
#print axioms mixed_upper
#print axioms marked_lower
#print axioms grid_marked_lower
#print axioms den_le_num
#print axioms denominator_product
#print axioms six_denominator_product
#print axioms small_den_of_numerator_product
#print axioms row_raw_complement_product
#print axioms six_raw_complement_bound
#print axioms finite_of_numerator_cap

end OMA.SemiMagicCubes.SlopeQuarticReverseJointArithmetic
