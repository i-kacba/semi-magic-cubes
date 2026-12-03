import WholeSquareScoreSumDenominator
import WholeSquareRectangleTorus
import WholeSquareScoreSumRatio

/-! The positive sum-ratio denominator may grow simultaneously at every
marking of a balanced profile. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreSumProfile

open WholeSquareScoreSumDenominator
open WholeSquareRectangleTorus (difference_shapes product_order Ordered determinant)

def Balanced (P : Fin 6 → ℚ) : Prop :=
  P 0+P 3+P 4=P 1+P 2+P 5 ∧ P 0*P 3*P 4=P 1*P 2*P 5 ∧
  0<P 0*P 3+P 0*P 4+P 3*P 4-(P 1*P 2+P 1*P 5+P 2*P 5)

def translated (T : ℚ) (i : Fin 6) : ℚ :=
  T^3+54*T^2+504*T+(match i.val with
    | 0 => 0
    | 1 => 20*T+840
    | 2 => 125*T
    | 3 => 195*T+1190
    | 4 => 195*T+2590
    | _ => 245*T+2940)

theorem translated_products (T : ℚ) :
    translated T 0=T*(T+12)*(T+42) ∧ translated T 1=(T+2)*(T+10)*(T+42) ∧
    translated T 2=T*(T+17)*(T+37) ∧ translated T 3=(T+2)*(T+17)*(T+35) ∧
    translated T 4=(T+7)*(T+10)*(T+37) ∧ translated T 5=(T+7)*(T+12)*(T+35) := by
  norm_num [translated]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem translated_balance (T : ℚ) : Balanced (translated T) := by
  unfold Balanced
  obtain ⟨a,x,y,b,c,z⟩ := translated_products T
  rw [a,x,y,b,c,z]
  refine ⟨by ring,by ring,?_⟩
  ring_nf
  norm_num

theorem translated_discriminant (T : ℚ) :
    translated T 0*translated T 3+translated T 0*translated T 4+translated T 3*translated T 4-
      (translated T 1*translated T 2+translated T 1*translated T 5+translated T 2*translated T 5)=612500 := by
  obtain ⟨a,x,y,b,c,z⟩ := translated_products T
  rw [a,x,y,b,c,z]
  ring

theorem translated_order {T : ℚ} (tp : 8<T) : StrictMono (translated T) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [translated] <;> linarith only [tp]

theorem translated_denominators {T a : ℚ} (tp : 84≤T) (ap : 0<a)
    {i j : Fin 6} (ij : i≠j) :
    T^2≤840*((ratio a (translated T i) (translated T j)).den:ℚ) := by
  have pos : 0<T := by linarith only [tp]
  have mono := translated_order (by linarith only [tp] : 8<T)
  have bot (i : Fin 6) : translated T 0≤translated T i := mono.monotone (Fin.zero_le i)
  have top (i : Fin 6) : translated T i≤translated T 5 := mono.monotone (Fin.le_last i)
  have base : T^3≤translated T 0 := by
    norm_num [translated]
    nlinarith only [sq_nonneg T,pos]
  have low (i : Fin 6) : 0<translated T i := (pow_pos pos 3).trans_le (base.trans (bot i))
  have gap : |translated T i-translated T j| ≤280*T := by
    have span : translated T 5-translated T 0≤280*T := by
      norm_num [translated]
      linarith only [tp]
    exact abs_le.mpr ⟨by linarith only [span,bot i,top j],by linarith only [span,bot j,top i]⟩
  have h := denominator_lower ap (low i) (low j) (fun e => ij (mono.injective e))
  let d : ℚ := ((ratio a (translated T i) (translated T j)).den:ℚ)
  have dp : 0<d := by dsimp [d]; exact_mod_cast (ratio a (translated T i) (translated T j)).den_pos
  have h' := mul_le_mul_of_nonneg_right gap (mul_nonneg (by norm_num : (0:ℚ)≤3) dp.le)
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    T*T^2=T^3 := by ring
    _≤translated T j := base.trans (bot j)
    _≤3*|translated T i-translated T j| *d := h
    _≤T*(840*d) := by nlinarith only [h']

private theorem spectral_floor {T h : ℚ} (tp : 0<T) (hl : 120*T≤h) :
    T^2≤840*(((-2450000:ℚ)/h^2).den:ℚ) := by
  have hp : 0<h := (mul_pos (by norm_num : (0:ℚ)<120) tp).trans_le hl
  let q : ℚ := 2450000/h^2
  have qp : 0<q := div_pos (by norm_num) (sq_pos_of_pos hp)
  have dp : 0<(q.den:ℚ) := by exact_mod_cast q.den_pos
  have np : (1:ℤ)≤q.num := by have hi := Rat.num_pos.mpr qp; omega
  have nr : (1:ℚ)≤q.num := by exact_mod_cast np
  rw [(div_eq_iff dp.ne').mp (Rat.num_div_den q)] at nr
  have a := mul_le_mul_of_nonneg_right nr (sq_nonneg h)
  have e : (q*(q.den:ℚ))*h^2=2450000*(q.den:ℚ) := by
    dsimp [q]
    field_simp [hp.ne']
  rw [one_mul,e] at a
  have b := pow_le_pow_left₀ (show 0≤120*T by positivity) hl 2
  have res : T^2≤840*(q.den:ℚ) := by nlinarith only [a,b,dp.le]
  rw [neg_div]
  simpa [q] using res

/-- The two earlier physical spectral denominators also diverge on the
same additive cube-value table. -/
theorem translated_spectral_denominators {T : ℚ} (tp : 84≤T) :
    T^2≤840*(((-2450000:ℚ)/(translated T 5-translated T 1)^2).den:ℚ) ∧
      T^2≤840*(((-2450000:ℚ)/(translated T 5-translated T 2)^2).den:ℚ) := by
  have p : 0<T := by linarith only [tp]
  constructor <;> apply spectral_floor p <;> norm_num [translated] <;> linarith only [tp]

private theorem rational_cube_integer {q : ℚ} {n : ℤ} (e : q^3=(n:ℚ)) :
    q=(q.num:ℚ) := by
  have h := congrArg Rat.den e
  rw [Rat.den_pow] at h
  have d : q.den^3=1 := by simpa using h
  have dv : q.den∣1 := d ▸ dvd_pow_self q.den (by decide : 3≠0)
  exact (Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.mp dv)).symm

theorem translated_no_rational_pair {T : ℤ} (_tp : 0<T) :
    ¬∃ r s : ℚ, 0<r ∧ r^3=(T:ℚ) ∧ s^3=(T:ℚ)+2 := by
  rintro ⟨r,s,rp,er,es⟩
  have ir := rational_cube_integer er
  have is := rational_cube_integer (n:=T+2) (by exact_mod_cast es)
  have sp : r<s := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [er,es]
    linarith
  rw [ir,is] at sp
  have step : r.num + 1 ≤ s.num := by
    have e : r.num<s.num := by exact_mod_cast sp
    omega
  have eq : s.num^3-r.num^3=2 := by
    rw [ir] at er
    rw [is] at es
    exact_mod_cast (show (s.num:ℚ)^3-(r.num:ℚ)^3=2 by linarith only [er,es])
  have r1 : 1≤r.num := by have p := Rat.num_pos.mpr rp; omega
  have pow := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone step
  nlinarith only [pow,eq,r1,mul_nonneg (sub_nonneg.mpr r1) (show 0≤r.num+1 by omega)]

/-- On the subsequence T = n³ even a common rescaling cannot make both
roots rational, since their ratio would give the second root over Q. -/
theorem translated_no_rational_ratio {n : ℤ} (np : 0<n) :
    ¬∃ r : ℚ, r^3=((n:ℚ)^3+2)/(n:ℚ)^3 := by
  intro ⟨r,hr⟩
  have nq : 0<(n:ℚ) := by exact_mod_cast np
  apply translated_no_rational_pair (T:=n^3) (pow_pos np 3)
  refine ⟨(n:ℚ),(n:ℚ)*r,nq,by norm_cast,?_⟩
  have e := (eq_div_iff (pow_ne_zero 3 nq.ne')).mp hr
  rw [mul_pow,mul_comm]
  exact_mod_cast e

/-- Local density at the known gap-seven point (2,1) of the real cubic.
The application below separates this arithmetic input from the profile algebra. -/
def GapSevenDensity : Prop :=
  ∀ l h : ℚ, 0<l → l<h → h≤1 → ∃ w t : ℚ, l<t^3 ∧ t^3<h ∧ w^3-t^3=7

def rationalScores (w b v d : ℚ) : Fin 6 → ℚ :=
  ![(w/2)*d,b*(v/2),d,b,v/2,w/2]

theorem gap_seven_profile {e w b v d : ℚ} (ep : 0<e) (eh : e≤1/4)
    (low : 1-e<d^3) (bd : d^3<b^3) (bh : b^3<1)
    (hx : w^3-b^3=7) (hy : v^3-d^3=7)
    (se : 8*b^3-7<d^3) (so : 7*b^3/(8-b^3)<d^3) :
    let P := fun i => (rationalScores w b v d i)^3
    Balanced P ∧ StrictMono P ∧ (∀ i, 1-2*e<P i ∧ P i<1) := by
  let U := (w/2)^3
  let B := b^3
  let W := (v/2)^3
  let D := d^3
  let P : Fin 6 → ℚ := ![U*D,B*W,D,B,W,U]
  have dif : (fun i => (rationalScores w b v d i)^3)=P := by
    funext i
    fin_cases i <;> simp [rationalScores,P,U,B,W,D,mul_pow]
  dsimp only
  rw [dif]
  have dp : 0<D := by dsimp [D]; linarith only [low,eh]
  have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
  have dp' : 0<d := mono.lt_iff_lt.mp (by simpa [D] using dp)
  have bd' : d<b := mono.lt_iff_lt.mp bd
  have b1 : b<1 := mono.lt_iff_lt.mp (by simpa using bh)
  obtain ⟨order,det⟩ := difference_shapes dp' bd' b1 hx hy
  change Ordered U B W D at order
  change determinant U B W D at det
  have aw : U*D<B*W := product_order order det
  obtain ⟨_,db,dw,bu,wu,u1⟩ := order
  have wf : W=(7+D)/8 := by dsimp [W,D]; ring_nf at hy ⊢; linarith only [hy]
  have uf : U=(7+B)/8 := by dsimp [U,B]; ring_nf at hx ⊢; linarith only [hx]
  have bw : B<W := by dsimp [B,D] at wf ⊢; linarith only [wf,se]
  have wd : B*W<D := by
    have h : 7*B<D*(8-B) := (div_lt_iff₀ (by dsimp [B]; linarith only [bh])).mp so
    rw [wf]
    nlinarith only [h]
  have sep : StrictMono P := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact aw
    · exact wd
    · exact db
    · exact bw
    · exact wu
  have bb : Balanced P := by
    unfold Balanced
    rw [show P 0=U*D from rfl,show P 1=B*W from rfl,show P 2=D from rfl,
      show P 3=B from rfl,show P 4=W from rfl,show P 5=U from rfl]
    unfold determinant at det
    refine ⟨by linear_combination det,by ring,?_⟩
    have h : U*D*B+U*D*W+B*W-(B*W*D+B*W*U+D*U)=
      (B*W-U*D)*(1-U)*(1-D) := by
      linear_combination U*D*det
    rw [h]
    exact mul_pos (mul_pos (sub_pos.mpr aw) (sub_pos.mpr u1)) (sub_pos.mpr ((db.trans bu).trans u1))
  have lp : 1-2*e<P 0 := by
    change 1-2*e<U*D
    have al : 1-e<U := (show 1-e<D from low).trans (db.trans bu)
    have l0 : 0≤1-e := by linarith only [eh]
    have h := mul_le_mul al.le (show 1-e≤D from low.le) l0 (l0.trans al.le)
    nlinarith only [h,sq_pos_of_pos ep]
  refine ⟨bb,sep,?_⟩
  intro i
  rw [show (rationalScores w b v d i)^3=P i from congrFun dif i]
  exact ⟨lp.trans_le (sep.monotone (Fin.zero_le i)),(sep.monotone (Fin.le_last i)).trans_lt u1⟩

/-- All positive choices of pivot and both orientations have large
denominator, even with six rational root products. -/
theorem rational_profile_escape (dense : GapSevenDensity) (M : ℕ) :
    ∃ S : Fin 6 → ℚ, (∀ i, 0<S i) ∧ Balanced (fun i => (S i)^3) ∧ StrictMono S ∧
      ∀ (a : ℚ), 0<a → ∀ i j : Fin 6, i≠j →
        M<(ratio a ((S i)^3) ((S j)^3)).den := by
  let e : ℚ := 1/(12*((M:ℚ)+1))
  have ep : 0<e := by dsimp [e]; positivity
  have em : e*(12*((M:ℚ)+1))=1 := div_mul_cancel₀ _ (by positivity)
  have eh : e≤1/12 := by
    dsimp [e]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℚ)<12)
    nlinarith only [show (0:ℚ)≤M by positivity]
  have le : 0<1-e := by linarith only [eh]
  obtain ⟨w,b,blo,bhi,hx⟩ := dense (1-e) 1 le (by linarith only [ep]) le_rfl
  let B := b^3
  let L := max (1-e) (max (8*B-7) (7*B/(8-B)))
  have lpos : 0<L := le.trans_le (le_max_left _ _)
  have lB : L<B := by
    apply max_lt blo
    apply max_lt (by dsimp [B]; linarith only [bhi])
    apply (div_lt_iff₀ (by dsimp [B]; linarith only [bhi])).mpr
    have h := mul_pos (le.trans blo) (sub_pos.mpr bhi)
    change 7*B<B*(8-B)
    nlinarith only [h]
  obtain ⟨v,d,dlo,dhi,hy⟩ := dense L B lpos lB bhi.le
  obtain ⟨balance,order,box⟩ := gap_seven_profile ep (eh.trans (by norm_num))
    ((le_max_left _ _).trans_lt dlo) dhi bhi hx hy
    ((le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt dlo)
    ((le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt dlo)
  let S := rationalScores w b v d
  have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3))
  have pos (i : Fin 6) : 0<S i := mono.lt_iff_lt.mp (by
    simpa using (show 0<1-2*e by linarith only [eh]).trans (box i).1)
  refine ⟨S,pos,balance,fun i j h => mono.lt_iff_lt.mp (order h),?_⟩
  intro a ap i j ij
  let X := (S i)^3
  let Z := (S j)^3
  let q := ratio a X Z
  have dn : 0<(q.den:ℚ) := by exact_mod_cast q.den_pos
  have low := denominator_lower ap (pow_pos (pos i) _) (pow_pos (pos j) _)
    (fun h => ij (order.injective h))
  have short : |X-Z| <2*e := abs_lt.mpr ⟨by linarith only [(box i).1,(box j).2],
    by linarith only [(box i).2,(box j).1]⟩
  by_contra! h
  have cap : (q.den:ℚ)≤M := by exact_mod_cast h
  have b₁ := mul_lt_mul_of_pos_right short dn
  have b₂ := mul_le_mul_of_nonneg_left cap (show 0≤2*e by positivity)
  nlinarith only [low,b₁,b₂,em,(box j).1,eh,ep]

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a x z)
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareScoreSumRatio (parameterOf grid_pair)

def transversalCube (g : Grid ℤ) (s : Equiv.Perm (Fin 3)) : ℚ := (transProd g s:ℚ)^3

/-- Every nontrivial marking on a full grid has this floor in terms of
the smallest and largest roots. The pivot may vary freely. -/
theorem grid_global_floor {g : Grid ℤ} (hg : g∈candidates) {A : ℚ} (ap : 0<A)
    {s t : Equiv.Perm (Fin 3)} (ne : transversalCube g s≠transversalCube g t) :
    (g 0 0:ℚ)^9≤3*((g 2 2:ℚ)^9-(g 0 0:ℚ)^9)*
      ((ratio A (transversalCube g s) (transversalCube g t)).den:ℚ) := by
  have pos (i j : Fin 3) : (0:ℚ)<g i j := by exact_mod_cast hg.1.2.1 i j
  have lo (i j : Fin 3) : (g 0 0:ℚ)≤g i j := by
    have h := (hg.1.2.2.1 0).monotone (Fin.zero_le j)
    have k := (hg.1.2.2.2.1 j).monotone (Fin.zero_le i)
    exact_mod_cast h.trans k
  have hi (i j : Fin 3) : (g i j:ℚ)≤g 2 2 := by
    have h := (hg.1.2.2.1 i).monotone (Fin.le_last j)
    have k := (hg.1.2.2.2.1 2).monotone (Fin.le_last i)
    exact_mod_cast h.trans k
  have hbox (s : Equiv.Perm (Fin 3)) :
      (g 0 0:ℚ)^9≤transversalCube g s ∧ transversalCube g s≤(g 2 2:ℚ)^9 := by
    have l : (g 0 0:ℚ)^3≤(transProd g s:ℚ) := by
      simp only [transProd,Int.cast_mul,pow_succ,pow_zero,one_mul]
      exact mul_le_mul (mul_le_mul (lo 0 (s 0)) (lo 1 (s 1)) (pos 0 0).le (pos 0 (s 0)).le)
        (lo 2 (s 2)) (pos 0 0).le (mul_pos (pos 0 (s 0)) (pos 1 (s 1))).le
    have h : (transProd g s:ℚ)≤(g 2 2:ℚ)^3 := by
      simp only [transProd,Int.cast_mul,pow_succ,pow_zero,one_mul]
      exact mul_le_mul (mul_le_mul (hi 0 (s 0)) (hi 1 (s 1)) (pos 1 (s 1)).le (pos 2 2).le)
        (hi 2 (s 2)) (pos 2 (s 2)).le (mul_pos (pos 2 2) (pos 2 2)).le
    have mono := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).monotone
    exact ⟨by simpa only [transversalCube,←pow_mul] using mono l,
      by simpa only [transversalCube,←pow_mul] using mono h⟩
  have gp (s : Equiv.Perm (Fin 3)) : 0<transversalCube g s :=
    (pow_pos (pos 0 0) 9).trans_le (hbox s).1
  have dif : |transversalCube g s-transversalCube g t| ≤ (g 2 2:ℚ)^9-(g 0 0:ℚ)^9 :=
    abs_le.mpr ⟨by linarith only [(hbox s).1,(hbox t).2],
      by linarith only [(hbox s).2,(hbox t).1]⟩
  have h := denominator_lower ap (gp s) (gp t) ne
  refine (hbox t).1.trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dif (by norm_num)) (by positivity)

theorem grid_parameter_eq {g : Grid ℤ} (hg : g∈candidates) :
    parameterOf g=ratio ((a g:ℚ)^3) ((x g:ℚ)^3) ((z g:ℚ)^3) := by
  obtain ⟨px,pz⟩ := grid_pair hg
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have aq : (0:ℚ)<a g := by exact_mod_cast ap
  have zq : (0:ℚ)<z g := by exact_mod_cast ((ap.trans ax).trans xb).trans bz
  unfold parameterOf WholeSquareScoreSumRatio.weight ratio
  rw [px,pz]
  field_simp [aq.ne',zq.ne',show (a g:ℚ)^3+(z g:ℚ)^3≠0 by positivity]

theorem grid_parameter_lower {g : Grid ℤ} (hg : g∈candidates) :
    (z g:ℚ)^3≤2*((z g:ℚ)^3-(x g:ℚ)^3)*((parameterOf g).den:ℚ) := by
  rw [grid_parameter_eq hg]
  exact grid_lower hg

theorem grid_parameter_content {g : Grid ℤ} (hg : g∈candidates) :
    let a₀ := (a g).natAbs
    let x₀ := (x g).natAbs
    let z₀ := (z g).natAbs
    let h := Nat.gcd (Nat.gcd a₀ z₀) x₀
    (Nat.gcd a₀ z₀/h)^6∣(parameterOf g).den ∧
      (Nat.gcd a₀ x₀/h)^6∣(parameterOf g).num.natAbs := by
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have xp := ap.trans ax
  have zp := (xp.trans xb).trans bz
  have a0 : 0<(a g).natAbs := Int.natAbs_pos.mpr ap.ne'
  have x0 : 0<(x g).natAbs := Int.natAbs_pos.mpr xp.ne'
  have z0 : 0<(z g).natAbs := Int.natAbs_pos.mpr zp.ne'
  have ac : ((a g).natAbs:ℚ)=(a g:ℚ) := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg ap.le]
  have xc : ((x g).natAbs:ℚ)=(x g:ℚ) := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg xp.le]
  have zc : ((z g).natAbs:ℚ)=(z g:ℚ) := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg zp.le]
  have q₁ := raw_shared_sixth a0 x0 z0
  have q₂ := raw_shared_sixth a0 z0 x0
  dsimp only at q₁ q₂ ⊢
  rw [ac,xc,zc,←grid_parameter_eq hg] at q₁
  rw [ac,xc,zc,reciprocal_denominator
    (pow_pos (by exact_mod_cast ap) 3) (pow_pos (by exact_mod_cast xp) 3)
    (pow_pos (by exact_mod_cast zp) 3),←grid_parameter_eq hg] at q₂
  refine ⟨q₁,?_⟩
  simpa only [Nat.gcd_assoc,Nat.gcd_comm (x g).natAbs (z g).natAbs] using q₂

#print axioms translated_products
#print axioms translated_balance
#print axioms translated_discriminant
#print axioms translated_order
#print axioms translated_denominators
#print axioms translated_spectral_denominators
#print axioms translated_no_rational_pair
#print axioms translated_no_rational_ratio
#print axioms gap_seven_profile
#print axioms rational_profile_escape
#print axioms grid_global_floor
#print axioms grid_parameter_eq
#print axioms grid_parameter_lower
#print axioms grid_parameter_content
end OMA.SemiMagicCubes.WholeSquareScoreSumProfile
