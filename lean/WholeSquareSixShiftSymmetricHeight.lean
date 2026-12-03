import WholeSquareSixShiftArithmetic
import WholeSquareReverseRowConjugate

/-! A primitive quadratic bounds the product of the heights of the two elliptic abscissae. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftSymmetricHeight

open WholeSquareSixShiftArithmetic
open WholeSquareReverseRowConjugate (product_content quadraticContent)
open ExclusiveDiagonalHeight (H)

theorem root_height {u v : ℚ} {S T U : ℤ} (uz : U≠0)
    (prod : (U:ℚ)*u*v=S) (sum : (U:ℚ)*(u+v)=T) :
    (H u:ℤ)*H v≤2*max |S| (max |T| |U|) := by
  let a := u.num
  let b := (u.den:ℤ)
  let c := v.num
  let d := (v.den:ℤ)
  let q := (U:ℚ)/((b:ℚ)*d)
  have bd : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have dd : (d:ℚ)≠0 := by dsimp [d]; exact_mod_cast v.den_ne_zero
  have ax : (a:ℚ)=u*b := u.mul_den_eq_num.symm
  have cy : (c:ℚ)=v*d := v.mul_den_eq_num.symm
  have qu : q*((b*d:ℤ):ℚ)=U := by dsimp [q]; push_cast; field_simp
  have qs : q*((a*c:ℤ):ℚ)=S := by push_cast; rw [ax,cy,←prod]; dsimp [q]; field_simp
  have qt : q*((b*c+a*d:ℤ):ℚ)=T := by push_cast; rw [ax,cy,←sum]; dsimp [q]; field_simp; ring
  have integral {A B : ℤ} (e : q*(A:ℚ)=B) : (q.den:ℤ)∣A := by
    apply (Rat.isCoprime_num_den q).symm.dvd_of_dvd_mul_left
    refine ⟨B,?_⟩
    exact_mod_cast (show (q.num:ℚ)*A=q.den*B by rw [←q.mul_den_eq_num,←e]; ring)
  have cont := product_content (z:=a) (t:=b) (u:=d) (v:=c) (Rat.isCoprime_num_den u)
  have vc : Int.gcd d c=1 := Int.isCoprime_iff_gcd_eq_one.mp (Rat.isCoprime_num_den v).symm
  rw [vc] at cont
  have div : (q.den:ℤ)∣quadraticContent (b*d) (b*c+a*d) (a*c) :=
    Int.dvd_coe_gcd (integral qu) (Int.dvd_coe_gcd (integral qt) (integral qs))
  rw [cont] at div
  have di : q.den=1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) div
  have qs0 : q=(q.num:ℚ) := by simpa [di] using q.num_div_den.symm
  rw [qs0] at qu qt qs
  have zero : q.num≠0 := by intro z; rw [z] at qu; norm_num at qu; exact uz (by exact_mod_cast qu.symm)
  have mag : (1:ℤ)≤ |q.num| := by have := abs_pos.mpr zero; omega
  let M := max |S| (max |T| |U|)
  have lift {A B : ℤ} (mul : (q.num:ℚ)*(A:ℚ)=B) (small : |B|≤M) : |A|≤M := by
    have eq : q.num*A=B := by exact_mod_cast mul
    have cap := mul_le_mul_of_nonneg_right mag (abs_nonneg A)
    rw [←abs_mul,eq,one_mul] at cap
    exact cap.trans small
  have sac := lift qs (le_max_left ..)
  have tad := lift qt ((le_max_left ..).trans (le_max_right ..))
  have ubd := lift qu ((le_max_right ..).trans (le_max_right ..))
  have mp : 0≤M := (abs_nonneg _).trans sac
  have mixed (A B : ℤ) (e : A+B=b*c+a*d) (f : A*B=(a*c)*(b*d)) : |A|≤2*M := by
    by_contra! h
    have aa := abs_add_le (A+B) (-B)
    rw [show A+B+ -B=A by abel,abs_neg,e] at aa
    have bl : M< |B| := by linarith
    have mul := mul_lt_mul_of_pos_left bl (show 0< |A| by linarith)
    have cap := mul_le_mul sac ubd (abs_nonneg _) mp
    have ident : |A| * |B|=|a*c| * |b*d| := by rw [←abs_mul,←abs_mul,f]
    nlinarith [mul_nonneg (by linarith : 0≤ |A|-M) mp]
  have ad := mixed (a*d) (b*c) (by ring) (by ring)
  have bc := mixed (b*c) (a*d) rfl (by ring)
  have mu : (H u:ℤ)=max |a| |b| := by dsimp [H,a,b]; push_cast; simp
  have mv : (H v:ℤ)=max |c| |d| := by dsimp [H,c,d]; push_cast; simp
  rw [mu,mv,max_mul_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (abs_nonneg _),
    mul_max_of_nonneg _ _ (abs_nonneg _)]
  simp only [←abs_mul]
  exact max_le (max_le (by linarith) ad) (max_le bc (by linarith))

theorem forms_bound {s t u M : ℤ} (nonneg : 0≤M) (hs : |s|≤M) (ht : |t|≤2*M) (hu : |u|≤M) :
    max |s^2-36*t*u| (max |2*t*s+36*u^2| |t^2-4*s*u|)≤73*M^2 := by
  have s2 := pow_le_pow_left₀ (abs_nonneg s) hs 2
  have t2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have u2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  have tu := mul_le_mul ht hu (abs_nonneg u) (by linarith : 0≤2*M)
  have ts := mul_le_mul ht hs (abs_nonneg s) (by linarith : 0≤2*M)
  have su := mul_le_mul hs hu (abs_nonneg u) nonneg
  rw [sq_abs] at s2 t2 u2
  have ea := abs_sub_le (s^2) 0 (36*t*u)
  have eb := abs_add_le (2*t*s) (36*u^2)
  have ec := abs_sub_le (t^2) 0 (4*s*u)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_pow] at ea eb ec
  norm_num at ea eb ec
  exact max_le (by nlinarith [sq_nonneg M]) (max_le (by nlinarith [sq_nonneg M]) (by nlinarith [sq_nonneg M]))

/-- Symmetric abscissae of the sum and difference, including both slope signs. -/
theorem sum_product {x y a b : ℚ} (e : y^2=x^3+9) (f : b^2=a^3+9) (ne : x≠a) :
    let V := X (point x y e+point a b f)
    let W := X (point x y e-point a b f)
    (x-a)^2*V*W=(x*a)^2-36*(x+a) ∧ (x-a)^2*(V+W)=2*(x+a)*(x*a)+36 := by
  obtain ⟨_,i⟩ := chord_chart e f ne
  obtain ⟨_,j⟩ := chord_chart e (b:= -b) (by simpa using f) ne
  dsimp only; rw [sub_eq_add_neg (point x y e) (point a b f),neg_chart,i,j]
  change (x-a)^2*(((b-y)/(a-x))^2-x-a)*(((-b-y)/(a-x))^2-x-a)=_ ∧
    (x-a)^2*((((b-y)/(a-x))^2-x-a)+(((-b-y)/(a-x))^2-x-a))=_
  have d : a-x≠0 := sub_ne_zero.mpr ne.symm
  let A := x*a*(x+a)+18
  have v : (a-x)^2*(((b-y)/(a-x))^2-x-a)=A-2*y*b := by
    rw [div_pow]; dsimp [A]; field_simp [d]; linear_combination e+f
  have w : (a-x)^2*(((-b-y)/(a-x))^2-x-a)=A+2*y*b := by
    rw [div_pow]; dsimp [A]; field_simp [d]; linear_combination e+f
  have id : (A-2*y*b)*(A+2*y*b)=(a-x)^2*((x*a)^2-36*(x+a)) := by
    calc _ = A^2-4*y^2*b^2 := by ring
         _ = _ := by rw [e,f]; dsimp [A]; ring
  rw [show (x-a)^2=(a-x)^2 by ring]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 d)
    calc _ = ((a-x)^2*(((b-y)/(a-x))^2-x-a))*((a-x)^2*(((-b-y)/(a-x))^2-x-a)) := by ring
         _ = _ := by rw [v,w,id]
  · rw [mul_add,v,w]; dsimp [A]; ring

theorem height_product {x y a b : ℚ} (e : y^2=x^3+9) (f : b^2=a^3+9) (ne : x≠a) :
    let V := X (point x y e+point a b f)
    let W := X (point x y e-point a b f)
    H V*H W≤146*(H x*H a)^2 := by
  let V := X (point x y e+point a b f)
  let W := X (point x y e-point a b f)
  let S := x.num*a.num
  let T := x.num*(a.den:ℤ)+(x.den:ℤ)*a.num
  let U := (x.den:ℤ)*a.den
  let M := (H x:ℤ)*H a
  have us : (U:ℚ)≠0 := by dsimp [U]; push_cast; positivity
  have sx : (S:ℚ)=U*(x*a) := by dsimp [S,U]; push_cast; rw [←x.mul_den_eq_num,←a.mul_den_eq_num]; ring
  have tx : (T:ℚ)=U*(x+a) := by dsimp [T,U]; push_cast; rw [←x.mul_den_eq_num,←a.mul_den_eq_num]; ring
  have ux : ((T^2-4*S*U:ℤ):ℚ)=(U:ℚ)^2*(x-a)^2 := by push_cast; rw [sx,tx]; ring
  have nz : T^2-4*S*U≠0 := by
    intro z; rw [z] at ux
    exact mul_ne_zero (pow_ne_zero 2 us) (pow_ne_zero 2 (sub_ne_zero.mpr ne)) (by simpa using ux.symm)
  obtain ⟨prod,sum⟩ := sum_product e f ne
  change (x-a)^2*V*W=_ at prod; change (x-a)^2*(V+W)=_ at sum
  have bound := root_height (u:=V) (v:=W) (S:=S^2-36*T*U) (T:=2*T*S+36*U^2) nz
    (by rw [ux]; push_cast; rw [sx,tx]; linear_combination (U:ℚ)^2*prod)
    (by rw [ux]; push_cast; rw [sx,tx]; linear_combination (U:ℚ)^2*sum)
  have ab (z : ℚ) : |z.num|≤(H z:ℤ) ∧ |(z.den:ℤ)|≤(H z:ℤ) := by
    unfold H; push_cast
    exact ⟨le_max_left ..,by rw [abs_of_nonneg (by positivity)]; exact le_max_right ..⟩
  have pq {v w : ℤ} (hv : |v|≤(H x:ℤ)) (hw : |w|≤(H a:ℤ)) : |v*w|≤M := by
    rw [abs_mul]; exact mul_le_mul hv hw (abs_nonneg _) (by positivity)
  have total := forms_bound (M:=M) (s:=S) (t:=T) (u:=U) (by dsimp [M]; positivity)
    (pq (ab x).1 (ab a).1) (by
      have := abs_add_le (x.num*(a.den:ℤ)) ((x.den:ℤ)*a.num)
      dsimp [T]; linarith [pq (ab x).1 (ab a).2,pq (ab x).2 (ab a).1])
    (pq (ab x).2 (ab a).2)
  change H V*H W≤146*(H x*H a)^2
  have eq : (H V:ℤ)*H W≤146*M^2 := by linarith only [bound,total]
  dsimp only [M] at eq
  exact_mod_cast eq

theorem naive_zero : naive 0=0 := by norm_num [naive,X,WeierstrassCurve.Affine.Point.zero_def,H]

theorem naive_neg (P : E.Point) : naive (-P)=naive P := by
  by_cases z : P=0
  · simp [z]
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero z
  rw [neg_chart]; rfl

theorem naive_parallelogram (P Q : E.Point) :
    naive (P+Q)+naive (P-Q)≤2*(naive P+naive Q)+4 := by
  by_cases pz : P=0
  · simp [pz,naive_neg,naive_zero]; linarith
  by_cases qz : Q=0
  · simp [qz,naive_zero]; linarith
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero pz
  obtain ⟨a,b,f,rfl⟩ := affine_of_nonzero qz
  by_cases eq : x=a
  · subst a
    have fiber : y=b ∨ y= -b := by
      have z : (y-b)*(y+b)=0 := by linear_combination e-f
      rcases mul_eq_zero.mp z with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have dbl := (abs_le.mp (double_defect (point x y e))).2
    rw [show (2:ℤ) • point x y e=point x y e+point x y e by exact two_zsmul _] at dbl
    rcases fiber with f1|f1
    · subst b; rw [sub_self,naive_zero]; linarith
    · have nb : point x b f= -point x y e := by
        rw [neg_chart]; have eq : b= -y := by linarith
        subst b; rfl
      rw [nb,add_neg_cancel,sub_neg_eq_add,naive_neg,naive_zero]; linarith
  let V := X (point x y e+point a b f)
  let W := X (point x y e-point a b f)
  have bound : H V*H W≤2^8*(H x*H a)^2 :=
    (height_product e f eq).trans (Nat.mul_le_mul_right _ (by decide : 146≤2^8))
  have pos (q : ℚ) : (0:ℝ)<H q := by exact_mod_cast (show 0<H q from ExclusiveDiagonalHeight.one_le_H q)
  have log := Real.logb_le_logb_of_le (b:=2) (by norm_num) (mul_pos (pos V) (pos W))
    (show (H V:ℝ)*H W≤2^8*((H x:ℝ)*H a)^2 by exact_mod_cast bound)
  rw [Real.logb_mul (pos V).ne' (pos W).ne',Real.logb_mul (by norm_num)
    (pow_pos (mul_pos (pos x) (pos a)) 2).ne',Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),Real.logb_mul (pos x).ne' (pos a).ne'] at log
  change Real.logb 2 (H V)/2+Real.logb 2 (H W)/2≤2*(Real.logb 2 (H x)/2+Real.logb 2 (H a)/2)+4
  norm_num at log; linarith only [log]


#print axioms root_height
#print axioms forms_bound
#print axioms sum_product
#print axioms height_product
#print axioms naive_zero
#print axioms naive_neg
#print axioms naive_parallelogram

end OMA.SemiMagicCubes.WholeSquareSixShiftSymmetricHeight
