import Mathlib

/-! Effective integral Runge bound for the quartic obtained from the two positive triples. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCuspQuartic

private theorem remainder_nonzero {a b c d : ℤ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) :
    let e := a^3
    let j := e*b-2*d^2*a^2
    let h := e*c-2*d^4+2*a*b*d^2
    ¬ (2*e^2*b*c-2*j*h=0 ∧ e^2*c^2-h^2=0) := by
  dsimp only
  set h := a^3*c-2*d^4+2*a*b*d^2 with hh
  set j := a^3*b-2*d^2*a^2 with hj
  rintro ⟨eq1,eq0⟩
  have prod : (a^3*c-h)*(a^3*c+h)=0 := by linear_combination eq0
  have pos : 0<a^6*b*c := by positivity
  rcases mul_eq_zero.mp prod with plus|minus
  · have f : (2*d^2)*(d^2-a*b)=0 := by linear_combination plus + hh
    have ed := (mul_eq_zero.mp f).resolve_left (by positivity)
    have ej : j= -(a^3*b) := by linear_combination hj - 2*a^2*ed
    rw [ej,show h=a^3*c by linarith only [plus]] at eq1
    nlinarith only [eq1,pos]
  · have eh : h= -(a^3*c) := by linarith only [minus]
    rw [eh] at eq1
    have f : (2*a^3*c)*(a^3*b+j)=0 := by linear_combination eq1
    have ej := (mul_eq_zero.mp f).resolve_left (by positivity)
    have f2 : (2*a^2)*(a*b-d^2)=0 := by linear_combination ej - hj
    have ed := (mul_eq_zero.mp f2).resolve_left (by positivity)
    have hpos : h=a^3*c := by linear_combination hh + 2*d^2*ed
    linarith only [hpos,eh,show 0<a^3*c by positivity]

private theorem integral_cutoff {x W i j h m n : ℤ} (xp : 0<x) (wp : 0≤W) (ip : 1 ≤ i)
    (nz : ¬ (m=0 ∧ n=0))
    (eq : (W-(i*x^2+j*x+h))*(W+(i*x^2+j*x+h))=m*x+n) :
    x ≤ 2+|j|+|h|+|m|+|n| := by
  by_contra! big
  have one : 1≤x := by omega
  have hh : |h| ≤ |h| * x := by simpa using mul_le_mul_of_nonneg_left one (abs_nonneg h)
  have hn : |n| ≤ |n| * x := by simpa using mul_le_mul_of_nonneg_left one (abs_nonneg n)
  have zj := mul_le_mul_of_nonneg_right (neg_abs_le j) xp.le
  have zi : x^2 ≤ i*x^2 := by simpa using mul_le_mul_of_nonneg_right ip (sq_nonneg x)
  set Z := i*x^2+j*x+h with ze
  have re : |m*x+n| ≤ (|m|+|n|)*x := by
    calc _ ≤ |m*x|+|n| := abs_add_le _ _
         _ ≤ _ := by rw [abs_mul,abs_of_pos xp]; linarith only [hn]
  have zbig : (|m|+|n|)*x < Z := by
    nlinarith only [ze, mul_lt_mul_of_pos_right big xp, zj, zi, hh, neg_abs_le h, xp]
  have zp : 0 < Z := (mul_nonneg (add_nonneg (abs_nonneg m) (abs_nonneg n)) xp.le).trans_lt zbig
  have forced : W=Z := by
    by_contra diff
    have one' : 1 ≤ |W-Z| := by
      have := abs_pos.mpr (sub_ne_zero.mpr diff); omega
    have mag := congrArg abs eq
    rw [abs_mul,abs_of_pos (show 0<W+Z by omega)] at mag
    have lo := mul_le_mul_of_nonneg_right one' (show 0≤W+Z by omega)
    simp only [one_mul] at lo
    omega
  rw [forced,sub_self,zero_mul] at eq
  have mn : m≠0 := by intro me; exact nz ⟨me,by simpa [me] using eq.symm⟩
  have mm : 1≤|m| := by have := abs_pos.mpr mn; omega
  have e : m*x= -n := by omega
  have absEq := congrArg abs e
  rw [abs_mul,abs_of_pos xp,abs_neg] at absEq
  have lo : x≤|m| * x := by simpa using mul_le_mul_of_nonneg_right mm xp.le
  have := abs_nonneg j; have := abs_nonneg h; have := abs_nonneg m
  omega

/-- Two rational branches at infinity give an integer bound, including singular quartics. -/
theorem quartic_bound {a b c d x Y B : ℤ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (xp : 0<x) (yp : 0≤Y)
    (eq : Y^2=(a*x^2+b*x+c)^2-4*d^2*x^3)
    (ba : a≤B) (bb : b≤B) (bc : c≤B) (bd : d≤B) : x≤100*B^8 := by
  let e := a^3
  let j := e*b-2*d^2*a^2
  let h := e*c-2*d^4+2*a*b*d^2
  let m := 2*e^2*b*c-2*j*h
  let n := e^2*c^2-h^2
  have nz : ¬(m=0 ∧ n=0) := remainder_nonzero ha hb hc hd
  have cut := integral_cutoff (i:=e*a) (W:=e*Y) (j:=j) (h:=h) (m:=m) (n:=n) xp (by dsimp [e]; positivity)
    (by have he : 0<e*a := by dsimp [e]; positivity
        omega) nz (by dsimp [m,n,h,j,e]; linear_combination a^6 * eq)
  have bp : 0<B := ha.trans_le ba
  have mono {s t : ℕ} (ht : s≤t) : B^s ≤ B^t :=
    pow_le_pow_right₀ (by omega) ht
  have eb : e≤B^3 := pow_le_pow_left₀ ha.le ba 3
  have ep : 0≤e := (pow_pos ha 3).le
  have e4 (v : ℤ) (vp : 0≤v) (hv : v≤B) : e*v≤B^4 := by
    calc _ ≤ B^3*B := mul_le_mul eb hv vp (by positivity)
         _ = _ := by ring
  have da : d^2*a^2≤B^4 := by calc
    _ ≤ B^2*B^2 := by gcongr
    _ = _ := by ring
  have dab : a*b*d^2≤B^4 := by calc
    _ ≤ B*B*B^2 := by gcongr
    _ = _ := by ring
  have d4 : d^4≤B^4 := pow_le_pow_left₀ hd.le bd 4
  have jb : |j|≤3*B^4 := by
    apply abs_le.mpr; dsimp [j]; constructor <;>
      linarith only [da,e4 b hb.le bb,show 0≤e*b by positivity,show 0≤d^2*a^2 by positivity,
        show 0≤B^4 by positivity]
  have hbound : |h|≤5*B^4 := by
    apply abs_le.mpr; dsimp [h]; constructor <;>
      linarith only [dab,d4,e4 c hc.le bc,show 0≤e*c by positivity,show 0≤d^4 by positivity,
        show 0≤a*b*d^2 by positivity,show 0≤B^4 by positivity]
  have e8 (v w : ℤ) (vp : 0≤v) (wp : 0≤w) (vb : v≤B) (wb : w≤B) :
      e^2*v*w≤B^8 := by
    calc _ ≤ (B^3)^2*B*B := by gcongr
         _ = _ := by ring
  have jh : |j*h|≤15*B^8 := by
    rw [abs_mul]
    calc _ ≤ (3*B^4)*(5*B^4) := by gcongr
         _ = _ := by ring
  have h2 : h^2≤25*B^8 := by
    calc _ = |h|^2 := (sq_abs h).symm
         _ ≤ (5*B^4)^2 := by gcongr
         _ = _ := by ring
  have mb : |m|≤32*B^8 := by
    apply abs_le.mpr; dsimp [m]; constructor <;>
      linarith only [e8 b c hb.le hc.le bb bc,show 0≤e^2*b*c by positivity,
        (abs_le.mp jh).1,(abs_le.mp jh).2,show 0≤B^8 by positivity]
  have nb : |n|≤26*B^8 := by
    have eec : e^2*c^2≤B^8 := by linear_combination (e8 c c hc.le hc.le bc bc)
    apply abs_le.mpr; dsimp [n]; constructor <;>
      linarith only [eec,h2,sq_nonneg h,show 0≤e^2*c^2 by positivity,show 0≤B^8 by positivity]
  linarith only [cut,jb,hbound,mb,nb,mono (show 4≤8 by decide),
    show (1:ℤ)≤B^8 by simpa using mono (show 0≤8 by decide)]

#print axioms quartic_bound
end OMA.SemiMagicCubes.WholeSquareHesseCuspQuartic
