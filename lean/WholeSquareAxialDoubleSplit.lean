import WholeSquareAxialDenominatorHeight
import WholeSquareBlackboard
import WholeSquareIntegralTwistContent

/-! Split prime factors in the denominator of a positive rational double. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialDoubleSplit

open WholeSquareAxialHeightBridge
open WholeSquareAxialSecantHeight (form)
open ThreeRationalTranslates (CubeFree)

def minusNorm (a b : ℤ) := a^2-a*b+b^2

theorem double_norms {a b k x y : ℤ} (fx : form b a = k*x) (fy : form a b = k*y) :
    k*(y-x) = (a-b)*(a+b)^3 ∧
    k^2*(x^2+x*y+y^2) = (a^2+a*b+b^2)*(minusNorm a b)^3 := by
  constructor
  · rw [mul_sub, ←fy, ←fx]
    unfold form
    ring
  · calc
      _ = (k*x)^2+(k*x)*(k*y)+(k*y)^2 := by ring
      _ = _ := by rw [←fx, ←fy]; unfold form minusNorm; ring

theorem large_norm {a b k x y : ℤ} (xp : 0 < x) (xy : x < y) (kn : k ≠ 0)
    (fx : form b a = k*x) (fy : form a b = k*y) : 3 < minusNorm a b := by
  have prod : 0 < form b a * form a b := by
    rw [fx,fy]
    nlinarith only [mul_pos (sq_pos_of_ne_zero kn) (mul_pos xp (xp.trans xy))]
  have diff : form a b ≠ form b a := by rw [fx,fy]; exact fun h => xy.ne (mul_left_cancel₀ kn h).symm
  by_contra! h
  unfold minusNorm at h
  have ha : a^2 ≤ 4 := by nlinarith [sq_nonneg (a-2*b)]
  have hb : b^2 ≤ 4 := by nlinarith [sq_nonneg (2*a-b)]
  have bounds (n : ℤ) (e : n^2 ≤ 4) : -2 ≤ n ∧ n ≤ 2 := by
    constructor <;> by_contra! z <;> nlinarith
  obtain ⟨al,au⟩ := bounds a ha
  obtain ⟨bl,bu⟩ := bounds b hb
  interval_cases a <;> interval_cases b <;> norm_num [form] at *

theorem norm_nine {a b : ℤ} (cp : IsCoprime a b) : ¬ (9:ℤ) ∣ minusNorm a b := by
  intro dv
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr dv
  unfold minusNorm at z
  push_cast at z
  have finite : ∀ u v : ZMod 9, u^2-u*v+v^2=0 → 3*u=0 ∧ 3*v=0 := by decide +kernel
  obtain ⟨az,bz⟩ := finite _ _ z
  obtain ⟨u,v,e⟩ := cp
  have e' : (u:ZMod 9)*a+(v:ZMod 9)*b=1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod 9)) e
  have bad : (3:ZMod 9)=0 := calc
    _ = 3*((u:ZMod 9)*a+(v:ZMod 9)*b) := by rw [e',mul_one]
    _ = u*(3*(a:ZMod 9))+v*(3*(b:ZMod 9)) := by ring
    _ = 0 := by rw [az,bz]; simp
  exact (by decide : (3:ZMod 9)≠0) bad

theorem norm_not_inert {a b : ℤ} (cp : IsCoprime a b) {p : ℕ} (hp : p.Prime)
    (res : p%3=2) : ¬ (p:ℤ) ∣ minusNorm a b := by
  intro dv
  let _ : Fact p.Prime := ⟨hp⟩
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv
  unfold minusNorm at z
  push_cast at z
  have n : (a:ZMod p)^2 + (a:ZMod p)*(-(b:ZMod p))+(-(b:ZMod p))^2 = 0 := by
    linear_combination z
  obtain ⟨az,bz⟩ := WholeSquareBlackboard.inert_norm_zero res n
  obtain ⟨u,v,e⟩ := cp
  have e' : (u:ZMod p)*a+(v:ZMod p)*b=1 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod p)) e
  have bz' : (b:ZMod p)=0 := neg_eq_zero.mp bz
  simp [az,bz'] at e'

theorem split_part {a b : ℤ} (cp : IsCoprime a b) (large : 3 < minusNorm a b) :
    ∃ B : ℕ, 1 < B ∧ (B:ℤ) ∣ minusNorm a b ∧ minusNorm a b ≤ 3*(B:ℤ) ∧
      ¬ (3:ℕ) ∣ B ∧ ∀ p : ℕ, p.Prime → p ∣ B → p%3=1 := by
  let l := (minusNorm a b).toNat
  have el : (l:ℤ) = minusNorm a b := Int.toNat_of_nonneg (by omega)
  have hl : 3 < l := by omega
  have hn : ¬9 ∣ l := by
    intro e
    apply norm_nine cp
    rw [←el]
    exact_mod_cast e
  have parts : ∃ B : ℕ, 1 < B ∧ B ∣ l ∧ l ≤ 3*B ∧ ¬3 ∣ B := by
    by_cases h : 3 ∣ l
    · obtain ⟨B,hB⟩ := h
      exact ⟨B,by omega,⟨3,by omega⟩,by omega,by omega⟩
    · exact ⟨l,by omega,dvd_refl _,by omega,h⟩
  obtain ⟨B,bl,dv,cap,n3⟩ := parts
  refine ⟨B,bl,by rw [←el]; exact_mod_cast dv,by rw [←el]; exact_mod_cast cap,n3,?_⟩
  intro p hp pb
  have n0 : p%3 ≠ 0 := by
    intro h
    have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    exact n3 (pe ▸ pb)
  have n2 : p%3 ≠ 2 := by
    intro h
    apply norm_not_inert cp hp h
    rw [←el]
    exact_mod_cast pb.trans dv
  omega

theorem primitive_double_forms {D : ℚ} (dn : D≠0) (Q : Point D) {x y : ℤ}
    (cp : IsCoprime x y) (rep : Rep (Q+Q) x y) :
    ∃ k : ℤ, k ≠ 0 ∧ k ∣ 3 ∧ form (primitive Q).2 (primitive Q).1 = k*x ∧
      form (primitive Q).1 (primitive Q).2 = k*y := by
  let a := (primitive Q).1
  let b := (primitive Q).2
  obtain ⟨s,sn,es⟩ := primitive_double_rep dn Q
  obtain ⟨t,tn,et⟩ := rep
  obtain ⟨ex,ey⟩ := Prod.mk.inj (es.symm.trans et)
  change s*(form b a : ℤ)=t*x at ex
  change s*(form a b : ℤ)=t*y at ey
  obtain ⟨u,v,bez⟩ := cp
  let k := u*form b a+v*form a b
  have bz : (u:ℚ)*x+(v:ℚ)*y=1 := by exact_mod_cast bez
  have sk : s*(k:ℚ)=t := by
    dsimp [k]; push_cast
    linear_combination (u:ℚ)*ex+(v:ℚ)*ey+t*bz
  have kn : k ≠ 0 := by rintro h; rw [h] at sk; simp at sk; exact tn sk.symm
  have cf {f z : ℤ} (e : s*(f:ℚ)=t*z) : f=k*z := by
    have e' : (f:ℚ)=(k:ℚ)*z := by apply mul_left_cancel₀ sn; rw [←mul_assoc,sk,e]
    exact_mod_cast e'
  have fx := cf ex
  have fy := cf ey
  exact ⟨k,kn,WholeSquareAxialSecantHeight.common_dvd_three (primitive_coprime Q) ⟨_,fy⟩ ⟨_,fx⟩,fx,fy⟩

theorem double_height {a b k y : ℤ} {B : ℕ} (kn : k ≠ 0) (yp : 0 < y)
    (fy : form a b = k*y) (cap : minusNorm a b ≤ 3*(B:ℤ)) : y ≤ 48*(B:ℤ)^2 := by
  have ca : 3*a^2 ≤ 4*minusNorm a b := by unfold minusNorm; nlinarith [sq_nonneg (a-2*b)]
  have cb : 3*b^2 ≤ 4*minusNorm a b := by unfold minusNorm; nlinarith [sq_nonneg (2*a-b)]
  have ar : (a:ℝ)^2 ≤ 4*(B:ℝ) := by exact_mod_cast (show a^2 ≤ 4*(B:ℤ) by omega)
  have br : (b:ℝ)^2 ≤ 4*(B:ℝ) := by exact_mod_cast (show b^2 ≤ 4*(B:ℤ) by omega)
  have bound : (max |(a:ℝ)| |(b:ℝ)|)^2 ≤ 4*(B:ℝ) := by
    rcases le_total |(a:ℝ)| |(b:ℝ)| with h|h
    · simpa [max_eq_right h,sq_abs] using br
    · simpa [max_eq_left h,sq_abs] using ar
  have e : form (a:ℝ) b = (k:ℝ)*y := by unfold form at fy ⊢; exact_mod_cast fy
  have kmin : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|k| by have := abs_pos.mpr kn; omega)
  have dy : (y:ℝ) ≤ |form (a:ℝ) b| := by
    rw [e,abs_mul,abs_of_pos (by exact_mod_cast yp : (0:ℝ)<y)]
    simpa using mul_le_mul_of_nonneg_right kmin (by exact_mod_cast yp.le : (0:ℝ)≤y)
  have h := dy.trans ((le_max_left _ _).trans (WholeSquareAxialSecantHeight.arch_bounds (a:ℝ) b).2)
  have hh := pow_le_pow_left₀ (sq_nonneg _) bound 2
  exact_mod_cast (show (y:ℝ) ≤ 48*(B:ℝ)^2 by nlinarith only [h,hh])

/-- Here q is the common denominator of the two coordinates on the reduced twist:
the numerators x,y are positive, ordered and coprime. -/
theorem reduced_rep_double {d q : ℕ} (dp : 0<d) (qp : 0<q) (df : CubeFree d) {x y : ℤ}
    (xp : 0<x) (xy : x<y) (cp : IsCoprime x y)
    (gap : y^3-x^3=(d:ℤ)*(q:ℤ)^3) {Q : Point d} (rep : Rep (Q+Q) x y) :
    ∃ B : ℕ, 1 < B ∧ B ∣ q ∧ (B:ℤ)^3 ∣ x^2+x*y+y^2 ∧ y ≤ 48*(B:ℤ)^2 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → p%3=1 := by
  obtain ⟨k,kn,k3,fx,fy⟩ := primitive_double_forms (by positivity) Q cp rep
  have ab := primitive_coprime Q
  obtain ⟨B,bl,bv,cap,n3,split⟩ := split_part ab (large_norm xp xy kn fx fy)
  have cop : IsCoprime (B:ℤ) 3 := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using (Nat.prime_three.coprime_iff_not_dvd.mpr n3).symm)
  have bk : IsCoprime (B:ℤ) k := cop.of_isCoprime_of_dvd_right k3
  have eq := (double_norms fx fy).2
  have bd : (B:ℤ)^3 ∣ x^2+x*y+y^2 := by
    apply (bk.pow_left.pow_right : IsCoprime ((B:ℤ)^3) (k^2)).dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd bv 3) _
  have dg : (B:ℤ)^3 ∣ (d:ℤ)*(q:ℤ)^3 := by
    rw [←gap,show y^3-x^3=(y-x)*(x^2+x*y+y^2) by ring]
    exact dvd_mul_of_dvd_right bd _
  exact ⟨B,bl,WholeSquareIntegralTwistContent.cube_div qp dp df (by exact_mod_cast dg),bd,
    double_height kn (xp.trans xy) fy cap,split⟩

/-- A raw pair in an integer grid. Its gcd divides the cube-part scale m.
The split divisor divides the remaining scale, which is the common denominator. -/
theorem physical_double {d m X Y : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (xp : 0 < X) (xy : X < Y) (gap : (Y:ℤ)^3-(X:ℤ)^3=(d:ℤ)*(m:ℤ)^3)
    {Q : Point d} (half : scaledMark dp mp gap = Q+Q) :
    let g := X.gcd Y
    ∃ B : ℕ, 1 < B ∧ g*B ∣ m ∧ B^3 ∣ X^2+X*Y+Y^2 ∧ Y ≤ 48*g*B^2 ∧
      ∀ p : ℕ, p.Prime → p ∣ B → p%3=1 := by
  let g := X.gcd Y
  let x := X/g
  let y := Y/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ xp
  have ex : x*g=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ey : y*g=Y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have x0 : 0<x := Nat.div_gcd_pos_of_pos_left _ xp
  have xl : x<y := by
    by_contra! h
    have v := Nat.mul_le_mul_right g h
    exact xy.not_ge (by simpa only [ey,ex] using v)
  have cp : IsCoprime (x:ℤ) (y:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using Nat.coprime_div_gcd_div_gcd gp)
  have exi : (x:ℤ)*g=X := by exact_mod_cast ex
  have eyi : (y:ℤ)*g=Y := by exact_mod_cast ey
  have e : (g:ℤ)^3*((y:ℤ)^3-(x:ℤ)^3)=(d:ℤ)*(m:ℤ)^3 := by
    rw [←gap,←exi,←eyi]; ring
  have gd : g^3 ∣ d*m^3 := by
    exact_mod_cast (show (g:ℤ)^3 ∣ (d:ℤ)*(m:ℤ)^3 from ⟨_,e.symm⟩)
  obtain ⟨q,mq⟩ := WholeSquareIntegralTwistContent.cube_div mp dp df gd
  have qp : 0 < q := by
    by_contra! h
    have z : q=0 := by omega
    simp [mq,z] at mp
  have mq' : (m:ℤ)=(g:ℤ)*q := by exact_mod_cast mq
  have redGap : (y:ℤ)^3-(x:ℤ)^3=(d:ℤ)*(q:ℤ)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (by exact_mod_cast gp.ne' : (g:ℤ)≠0))
    rw [e,mq']; ring
  have rep := scaled_mark_rep dp mp gap
  rw [half] at rep
  obtain ⟨s,sn,sr⟩ := rep
  have exq : (x:ℚ)*g=X := by exact_mod_cast ex
  have eyq : (y:ℚ)*g=Y := by exact_mod_cast ey
  have smaller : Rep (Q+Q) x y := by
    refine ⟨s*g,mul_ne_zero sn (by positivity),?_⟩
    rw [sr]; push_cast; rw [←exq,←eyq]; congr 1 <;> ring
  obtain ⟨B,hB,bq,bn,bh,supp⟩ := reduced_rep_double dp qp df
    (by exact_mod_cast x0) (by exact_mod_cast xl) cp redGap smaller
  have norm : B^3 ∣ x^2+x*y+y^2 := by exact_mod_cast bn
  have height : y ≤ 48*B^2 := by exact_mod_cast bh
  refine ⟨B,hB,mq ▸ Nat.mul_dvd_mul_left g bq,?_,?_,supp⟩
  · rw [←ex,←ey,show (x*g)^2+x*g*(y*g)+(y*g)^2=(x^2+x*y+y^2)*g^2 by ring]
    exact dvd_mul_of_dvd_left norm _
  · calc
      Y = y*g := ey.symm
      _ ≤ (48*B^2)*g := Nat.mul_le_mul_right _ height
      _ = _ := by ring

theorem split_prime {B q : ℕ} (bl : 1<B) (bq : B∣q)
    (sup : ∀ p : ℕ, p.Prime → p∣B → p%3=1) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ 7≤p ∧ p∣q := by
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show B≠1 by omega)
  have s := sup p hp pd
  refine ⟨p,hp,s,?_,pd.trans bq⟩
  by_contra! h
  interval_cases p <;> norm_num at *

open WholeSquareAxialDenominatorHeight (gamma gamma_exact jointDen_eq_lcm)
open WholeSquareAxialRelationGrid (stripMark start finish ordered_endpoints physical_gap)
open WholeSquareIntegralTwist (Models)
open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis jointDen)

theorem exact_denominator {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    {x y : ℤ} (xp : 0<x) (xy : x<y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    {Q : Point d} (half : scaledMark dp mp gap = Q+Q) :
    ∃ B : ℕ, 1 < B ∧ B ∣ gamma m x y ∧
      y ≤ 48*(Int.gcd x y:ℤ)*(B:ℤ)^2 ∧ ∀ p : ℕ, p.Prime → p∣B → p%3=1 := by
  have yp := xp.trans xy
  lift x to ℕ using xp.le
  lift y to ℕ using yp.le
  obtain ⟨B,hB,bm,_,cap,sup⟩ :=
    physical_double dp mp df (by exact_mod_cast xp) (by exact_mod_cast xy) gap half
  have g : Int.gcd (x:ℤ) (y:ℤ) = Nat.gcd x y := by simp [Int.gcd]
  obtain ⟨_,_,eq⟩ := gamma_exact dp mp df xp xy gap
  rw [g] at eq ⊢
  refine ⟨B,hB,Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left y (show 0 < x by exact_mod_cast xp)) ?_,
    by exact_mod_cast cap,sup⟩
  rwa [eq]

/-- Every occurrence of the exceptional middle relation on a physical strip
forces a split prime in the exact strip denominator. -/
theorem exceptional_strip {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    (rel : stripMark hg M s 0 + 2 • stripMark hg M s 2 = 2 • stripMark hg M s 1) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ 7≤p ∧ p∣jointDen g s (M.m s) := by
  let P := stripMark hg M s
  have half : P 0 = (P 1-P 2)+(P 1-P 2) := by
    change P 0 + 2 • P 2 = 2 • P 1 at rel
    calc P 0 = (P 0+2 • P 2)-2 • P 2 := by abel
         _ = _ := by rw [rel]; abel
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s 0
  obtain ⟨B,hB,bm,_,sup⟩ := exact_denominator (M.dp s) (M.mp s) (M.free s) xp xy
    ((physical_gap hg s 0).trans (M.gap s)) half
  apply split_prime hB (bq := bm.trans ?_) sup
  rw [jointDen_eq_lcm hg M s]
  exact Finset.dvd_lcm (Finset.mem_univ (0 : Fin 3))

/-- The two pairs can have different gcds in their common physical scale. -/
theorem shared_endpoint {u v w B C : ℕ}
    (h : B^3 ∣ u^2+u*v+v^2) (k : C^3 ∣ u^2+u*w+w^2) :
    ((B.gcd C : ℕ):ℤ)^3 ∣ ((w:ℤ)-v)*((u:ℤ)+v+w) := by
  have a : ((B.gcd C : ℕ):ℤ)^3 ∣ (u:ℤ)^2+u*v+v^2 := by
    exact_mod_cast (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left B C) 3).trans h
  have b : ((B.gcd C : ℕ):ℤ)^3 ∣ (u:ℤ)^2+u*w+w^2 := by
    exact_mod_cast (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right B C) 3).trans k
  have e : ((w:ℤ)-v)*((u:ℤ)+v+w) =
      ((u:ℤ)^2+u*w+w^2)-((u:ℤ)^2+u*v+v^2) := by ring
  rw [e]
  exact dvd_sub b a

theorem seven_example :
    (marked (D:=9) (x:= -2) (y:=1) (by norm_num) (by norm_num)) +
      (marked (D:=9) (x:= -2) (y:=1) (by norm_num) (by norm_num)) =
      marked (D:=9) (x:=17/7) (y:=20/7) (by norm_num) (by norm_num) ∧
      (20:ℤ)^3-17^3=9*7^3 ∧ (17:ℤ)^2+17*20+20^2=3*7^3 := by
  refine ⟨?_,by norm_num,by norm_num⟩
  dsimp only [marked]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (by
    rw [ExclusiveDiagonalReduction.negY_c]; norm_num [markedY])]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
    rw [ExclusiveDiagonalReduction.negY_c]; norm_num [markedY])]
  norm_num [ExclusiveDiagonalReduction.negY_c, ExclusiveDiagonalReduction.addX_c,
    ExclusiveDiagonalReduction.addY_c, ExclusiveDiagonalMW.curve_a₁,
    ExclusiveDiagonalMW.curve_a₂, ExclusiveDiagonalMW.curve_a₄, markedX, markedY]

#print axioms double_norms
#print axioms large_norm
#print axioms norm_nine
#print axioms norm_not_inert
#print axioms split_part
#print axioms primitive_double_forms
#print axioms double_height
#print axioms reduced_rep_double
#print axioms physical_double
#print axioms split_prime
#print axioms exact_denominator
#print axioms exceptional_strip
#print axioms shared_endpoint
#print axioms seven_example

end OMA.SemiMagicCubes.WholeSquareAxialDoubleSplit
