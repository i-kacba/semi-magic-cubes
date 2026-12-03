import WholeSquareHeronLineScales
import WholeSquareHeronTwoLineHeight
import WholeSquareHeronPairCriterion
import RowUnitFiniteness

/-! Projective collision exceptions for pairs of physical Heron lines. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronProjectivePairs

open WholeSquareUnitaryCubes (I Table cubes pairProduct)
open WholeSquareHeronSixShapes (signedHeron signedHeron_perm signedHeron_scale)
open WholeSquareHeronPairCriterion (Triple radicand compatible assemble balanced opposite
  physical_radicands physical_roundtrip)

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem perm_cases : ∀ σ : Equiv.Perm I,
    (∃ i, σ i=i) ∨ (σ 0=1 ∧ σ 1=2 ∧ σ 2=0) ∨ (σ 0=2 ∧ σ 1=0 ∧ σ 2=1) := by
  decide +kernel

theorem permuted_completion_repeats (a t : Triple) (σ : Equiv.Perm I)
    (h : compatible a (a ∘ σ) t) : ¬ Function.Injective2 (assemble a (a ∘ σ) t) := by
  intro inj
  rcases perm_cases σ with ⟨i,hi⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · have eq : assemble a (a ∘ σ) t 1 i = assemble a (a ∘ σ) t 2 i := by
      change a i*t i = a (σ i)*t i
      rw [hi]
    exact (by decide : (1:I) ≠ 2) (inj eq).1
  · have e := h 2
    simp only [radicand,Fin.sum_univ_three,Function.comp_apply,h0,h1,h2] at e
    have v : t 2=a 1 := cube_mono.injective (by linarith only [e])
    have eq : assemble a (a ∘ σ) t 0 0 = assemble a (a ∘ σ) t 1 1 := by
      change t 1*t 2 = a 1*t 1
      rw [v,mul_comm]
    exact (by decide : (0:I) ≠ 1) (inj eq).1
  · have e := h 1
    simp only [radicand,Fin.sum_univ_three,Function.comp_apply,h0,h1,h2] at e
    have v : t 1=a 2 := cube_mono.injective (by linarith only [e])
    have eq : assemble a (a ∘ σ) t 0 0 = assemble a (a ∘ σ) t 1 2 := by
      change t 1*t 2 = a 2*t 2
      rw [v]
    exact (by decide : (0:I) ≠ 1) (inj eq).1

/-- A positive common-scale completion cannot come from projectively
permuted input triples, including the two fixed-point-free alignments. -/
theorem no_projectively_permuted_completion {a b t : Triple} {s : ℚ}
    (sp : 0 < s) (nz : signedHeron a ≠ 0) (same : signedHeron a = signedHeron b)
    (c : compatible a b t) (inj : Function.Injective2 (assemble a b t))
    (σ : Equiv.Perm I) (e : b = fun j => s*a (σ j)) : False := by
  have eF : signedHeron a=s^6*signedHeron a := by
    calc
      _ = signedHeron b := same
      _ = s^6*signedHeron (a ∘ σ) := by rw [e]; exact signedHeron_scale (a ∘ σ) s
      _ = _ := by rw [signedHeron_perm]
  have pw : s^6=(1:ℚ)^6 := by
    apply mul_right_cancel₀ nz
    simpa using eF.symm
  have so : s=1 := (pow_left_inj₀ sp.le zero_le_one (by decide : (6:ℕ) ≠ 0)).mp pw
  have bp : b=a ∘ σ := by simp [e,so,Function.comp_def]
  rw [bp] at c inj
  exact permuted_completion_repeats a t σ c inj

/-- The positive relative content is unique at any nonzero signed Heron value. -/
theorem unique_ratio {a b : ℚ} (bn : b ≠ 0) {r s : ℚ} (rp : 0 < r) (sp : 0 < s)
    (er : a=r^6*b) (es : a=s^6*b) : r=s := by
  exact (pow_left_inj₀ rp.le sp.le (by decide : (6:ℕ) ≠ 0)).mp
    (mul_right_cancel₀ bn (er.symm.trans es))

def hyp (p : ℚ) : ℚ := (253/15625)/p
def v (p : ℚ) : ℚ := (p+hyp p)/2
def w (p : ℚ) : ℚ := (hyp p-p)/(2*(4/5))
def A (p : ℚ) : ℚ := (1+v p)/2
def B (p : ℚ) : ℚ := (1-v p)/2
def C (p : ℚ) : ℚ := ((32/25)+w p)/2
def D (p : ℚ) : ℚ := ((32/25)-w p)/2
def left (p : ℚ) : Triple := ![A p,B p,C p]
def right (p : ℚ) : Triple := ![D p,A p,B p]

private theorem reflection (p : ℚ) (pp : p ≠ 0) :
    C p^3 + D p^3 = 2*(A p^3+B p^3) := by
  unfold A B C D v w hyp
  field_simp
  ring

private theorem left_param (p : ℚ) :
    p = left p 0-left p 1-(4/5)*(2*left p 2-32/25) := by
  simp [left,A,B,C,v,w]
  ring

private theorem right_param (p : ℚ) :
    p = right p 1-right p 2-(4/5)*(32/25-2*right p 0) := by
  simp [right,D,A,B,v,w]
  ring

theorem left_projective_injective {p q s : ℚ} (e : ∀ j, left q j = s*left p j) : p=q := by
  have so : s=1 := by
    have e₀ := e 0
    have e₁ := e 1
    simp only [left, Matrix.cons_val_zero, Matrix.cons_val_one,A,B] at e₀ e₁
    linear_combination -(e₀+e₁)
  have f : left p=left q := by funext j; simpa [so] using (e j).symm
  rw [left_param p, f, ←left_param q]

theorem right_projective_injective {p q s : ℚ} (e : ∀ j, right q j = s*right p j) : p=q := by
  have so : s=1 := by
    have e₁ := e 1
    have e₂ := e 2
    change A q=s*A p at e₁
    change B q=s*B p at e₂
    unfold A at e₁
    unfold B at e₂
    linear_combination -(e₁+e₂)
  have f : right p=right q := by funext j; simpa [so] using (e j).symm
  rw [right_param p, f, ←right_param q]

private theorem sizes {p : ℚ} (lo : 1/8 ≤ p) (hi : p ≤ 63/500) :
    56/100 < A p ∧ A p < 57/100 ∧ 43/100 < B p ∧ B p < 44/100 ∧
      63/100 < D p ∧ D p < C p ∧ C p < 65/100 := by
  have pp : 0 < p := by linarith only [lo]
  have low : p < hyp p := by
    apply (lt_div_iff₀ pp).2
    have e := mul_le_mul hi hi pp.le (by norm_num : (0:ℚ) ≤ 63/500)
    nlinarith only [e]
  have high : hyp p ≤ 13/100 := by
    apply (div_le_iff₀ pp).2
    linarith only [lo]
  have vlow : 1/8 < v p := by unfold v; linarith only [lo,low]
  have vhigh : v p < 13/100 := by unfold v; linarith only [high,hi]
  have wlow : 0 < w p := by unfold w; apply div_pos (sub_pos.mpr low); norm_num
  have whigh : w p < 1/250 := by unfold w; apply (div_lt_iff₀ (by norm_num)).2; linarith only [high,lo]
  unfold A B C D
  exact ⟨by linarith only [vlow],by linarith only [vhigh],by linarith only [vhigh],
    by linarith only [vlow],by linarith only [whigh],by linarith only [wlow],by linarith only [whigh]⟩

/-- An exact arc of nonpermuted equal-value pairs on the relaxed data.
The middle radicand is a sum of two positive rational cubes. -/
theorem relaxed_family {p : ℚ} (lo : 1/8 ≤ p) (hi : p ≤ 63/500) :
    signedHeron (left p) = signedHeron (right p) ∧ signedHeron (left p) < 0 ∧
    (∀ i, 0<left p i ∧ 0<right p i ∧ left p i ≠ right p i ∧
      0<radicand (left p) (right p) i) ∧
    (∀ (s : ℚ) (σ : Equiv.Perm I), right p ≠ fun i => s*left p (σ i)) ∧
    ¬ ∃ t : Triple, compatible (left p) (right p) t := by
  obtain ⟨al,au,bl,bu,dl,dc,cu⟩ := sizes lo hi
  have r := reflection p (by linarith only [lo])
  have ap : 0 < A p := by linarith only [al]
  have bp : 0 < B p := by linarith only [bl]
  have dp : 0 < D p := by linarith only [dl]
  have cp := dp.trans dc
  let E := (C p^3-D p^3)/2
  have ep : 0 < E := by dsimp [E]; linarith only [cube_mono dc]
  have eu : E < 1/50 := by
    dsimp [E]
    linarith only [cube_mono cu,cube_mono dl]
  have ac : 1/50 < A p^3 := by linarith only [cube_mono al]
  have bc : 1/50 < B p^3 := by linarith only [cube_mono bl]
  have neg : signedHeron (left p) < 0 := by
    unfold signedHeron
    simp only [Fin.sum_univ_three]
    change 2*(A p^6+B p^6+C p^6)-(A p^3+B p^3+C p^3)^2 < 0
    have en : E^2 < A p^3*B p^3 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right (eu.trans ac) ep |>.trans
        (mul_lt_mul_of_pos_left (eu.trans bc) (pow_pos ap 3))
    have re : A p^3+B p^3-C p^3 = -E := by dsimp [E]; linarith only [r]
    have re₂ := congrArg (·^2) re
    nlinarith only [re₂,en,mul_pos (pow_pos ap 3) (pow_pos bp 3)]
  have same : signedHeron (left p)=signedHeron (right p) := by
    unfold signedHeron
    simp only [Fin.sum_univ_three]
    change 2*(A p^6+B p^6+C p^6)-(A p^3+B p^3+C p^3)^2 =
      2*(D p^6+A p^6+B p^6)-(D p^3+A p^3+B p^3)^2
    linear_combination (C p^3-D p^3)*r
  have r0 : radicand (left p) (right p) 0 = B p^3+E := by
    unfold radicand
    simp only [Fin.sum_univ_three]
    change (A p^3+D p^3+(B p^3+A p^3)+(C p^3+B p^3))/2-(A p^3+D p^3) = _
    dsimp [E]; ring
  have r1 : radicand (left p) (right p) 1 = A p^3+B p^3 := by
    unfold radicand
    simp only [Fin.sum_univ_three]
    change (A p^3+D p^3+(B p^3+A p^3)+(C p^3+B p^3))/2-(B p^3+A p^3) = _
    linarith only [r]
  have r2 : radicand (left p) (right p) 2 = A p^3-E := by
    unfold radicand
    simp only [Fin.sum_univ_three]
    change (A p^3+D p^3+(B p^3+A p^3)+(C p^3+B p^3))/2-(C p^3+B p^3) = _
    dsimp [E]; ring
  refine ⟨same,neg,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change 0<A p ∧ 0<D p ∧ A p≠D p ∧ 0<radicand (left p) (right p) 0
      exact ⟨ap,dp,by linarith only [au,dl],by rw [r0]; positivity⟩
    · change 0<B p ∧ 0<A p ∧ B p≠A p ∧ 0<radicand (left p) (right p) 1
      exact ⟨bp,ap,by linarith only [al,bu],by rw [r1]; positivity⟩
    · change 0<C p ∧ 0<B p ∧ C p≠B p ∧ 0<radicand (left p) (right p) 2
      exact ⟨cp,bp,by linarith only [bu,dl,dc],by rw [r2]; linarith only [ac,eu]⟩
  · intro s σ eq
    have b : 0 < left p (σ 0) := by
      generalize σ (0:I) = j
      fin_cases j <;> first | exact ap | exact bp | exact cp
    have sp : 0 < s := pos_of_mul_pos_left (show 0<s*left p (σ 0) by rw [←congrFun eq 0]; exact dp) b.le
    have heron := same
    rw [eq,show (fun i => s*left p (σ i)) = (fun i => s*(left p ∘ σ) i) from rfl,
      signedHeron_scale,signedHeron_perm] at heron
    have sone := unique_ratio neg.ne sp (by norm_num : (0:ℚ)<1) heron (by ring)
    have e := congrFun eq 0
    rw [sone,one_mul] at e
    generalize σ (0:I) = j at e
    fin_cases j
    · change D p=A p at e; linarith only [e,au,dl]
    · change D p=B p at e; linarith only [e,bu,dl]
    · change D p=C p at e; linarith only [e,dc]
  · rintro ⟨t,ht⟩
    have e := ht 1
    rw [r1] at e
    have tn : t 1 ≠ 0 := by
      intro z
      rw [z] at e
      linarith only [e,pow_pos ap 3,pow_pos bp 3]
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
      (A p) (B p) (t 1) ap.ne' bp.ne' tn e.symm

/-- The cube values of the real completion are strictly ordered
throughout the parameter interval. -/
theorem real_cube_values_ordered {p : ℚ} (lo : 1/8 ≤ p) (hi : p ≤ 63/500) :
    let X := A p^3
    let Y := B p^3
    let V := (C p^3-D p^3)/2
    let S := X+Y
    StrictMono (![Y*(X-V), (Y+V)*(X-V), X*(Y+V), Y*S, (S-V)*(Y+V),
      S*(Y+V), S*(X-V), (S+V)*(X-V), X*S] : Fin 9 → ℚ) := by
  dsimp only
  obtain ⟨al,au,bl,bu,dl,dc,cu⟩ := sizes lo hi
  let X := A p^3
  let Y := B p^3
  let V := (C p^3-D p^3)/2
  let S := X+Y
  have vp : 0 < V := by dsimp [V]; linarith only [cube_mono dc]
  have vu : V < 1/50 := by dsimp [V]; linarith only [cube_mono cu,cube_mono dl]
  have xl : 17/100 < X := by dsimp [X]; linarith only [cube_mono al]
  have xu : X < 19/100 := by dsimp [X]; linarith only [cube_mono au]
  have yl : 79/1000 < Y := by dsimp [Y]; linarith only [cube_mono bl]
  have yu : Y < 9/100 := by dsimp [Y]; linarith only [cube_mono bu]
  have yz : Y+2*V < X := by linarith only [xl,yu,vu]
  have xy : X*V < Y^2 := by
    have v := mul_lt_mul_of_pos_right xu vp
    have u := pow_lt_pow_left₀ yl (by norm_num : (0:ℚ) ≤ 79/1000) (by decide : (2:ℕ) ≠ 0)
    linarith only [v,u,vu]
  have Q : 0 < V*(X-V) := mul_pos vp (by linarith only [yz,yl,vp])
  have R : 0 < V*(Y+V) := mul_pos vp (by linarith only [yl,vp])
  have T : 0 < S*(X-Y-2*V) := mul_pos (by dsimp [S]; linarith only [xl,yl]) (by linarith only [yz])
  have h0 : Y*(X-V) < (Y+V)*(X-V) := by nlinarith only [Q]
  have h1 : (Y+V)*(X-V) < X*(Y+V) := by nlinarith only [R]
  have h2 : X*(Y+V) < Y*S := by dsimp [S]; nlinarith only [xy]
  have h3 : Y*S < (S-V)*(Y+V) := by dsimp [S]; nlinarith only [Q]
  have h4 : (S-V)*(Y+V) < S*(Y+V) := by nlinarith only [R]
  have h5 : S*(Y+V) < S*(X-V) := by nlinarith only [T]
  have h6 : S*(X-V) < (S+V)*(X-V) := by nlinarith only [Q]
  have h7 : (S+V)*(X-V) < X*S := by dsimp [S]; nlinarith only [R]
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

#print axioms real_cube_values_ordered

private theorem relative_content {g : Table} (bg : balanced g) {a b : Triple} {r s : ℚ}
    (rp : 0 < r) (ha : ∀ j, g 0 j*g 1 j=r*a j) (hb : ∀ j, g 0 j*g 2 j=s*b j) :
    signedHeron a=(s/r)^6*signedHeron b := by
  obtain ⟨S,hr,hc⟩ := bg
  have e₀ : WholeSquareHeronSixShapes.packet g (.inl 0) = fun j => r*a j := by
    funext j; exact ha j
  have e₁ : WholeSquareHeronSixShapes.packet g (.inl 1) = fun j => s*b j := by
    funext j; exact hb j
  have eq := (WholeSquareHeronSixShapes.packet_discriminant g S hr hc (.inl 0)).trans
    (WholeSquareHeronSixShapes.packet_discriminant g S hr hc (.inl 1)).symm
  rw [e₀,e₁,signedHeron_scale,signedHeron_scale] at eq
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 6 rp.ne')]
  simpa only [mul_comm] using eq

private theorem rational_proportion {g h : Table} (bg : balanced g) (bh : balanced h)
    (gp : ∀ i j, 0<g i j) (hp : ∀ i j, 0<h i j) {k : ℚ} (kp : 0<k)
    (a : ∀ j, g 0 j*g 1 j=k*(h 0 j*h 1 j))
    (b : ∀ j, g 0 j*g 2 j=k*(h 0 j*h 2 j)) :
    ∃ c : ℚ, 0<c ∧ ∀ i j, g i j=c*h i j := by
  have e (j : I) : opposite (g 0) j=k*opposite (h 0) j := by
    have u := physical_radicands g bg j
    have v := physical_radicands h bh j
    apply cube_mono.injective
    simp only [radicand, a,b,Fin.sum_univ_three,mul_pow] at u v
    change (opposite (g 0) j)^3=(k*opposite (h 0) j)^3
    linear_combination u-k^3*v
  have sc (i j : I) : (g 0 0*g 0 1*g 0 2)*g i j =
      k^2*((h 0 0*h 0 1*h 0 2)*h i j) := by
    rw [←physical_roundtrip g i j, ←physical_roundtrip h i j,funext a,funext b,funext e]
    fin_cases i <;> fin_cases j <;> simp [assemble,opposite] <;> ring
  have G := mul_pos (mul_pos (gp 0 0) (gp 0 1)) (gp 0 2)
  have H := mul_pos (mul_pos (hp 0 0) (hp 0 1)) (hp 0 2)
  refine ⟨k^2*(h 0 0*h 0 1*h 0 2)/(g 0 0*g 0 1*g 0 2), div_pos (mul_pos (pow_pos kp 2) H) G, ?_⟩
  intro i j
  rw [div_mul_eq_mul_div,eq_div_iff G.ne']
  linear_combination sc i j

open WholeSquareUnitaryScale (rationalRoots)
open WholeSquareHeronGlobalMenu (Square)

private theorem physical_read (G : Square) :
    balanced (rationalRoots G.val) ∧ ∀ i j, 0 < rationalRoots G.val i j := by
  obtain ⟨S,h⟩ := G.property.2
  refine ⟨⟨(S:ℚ),fun i => ?_,fun j => ?_⟩,fun i j => ?_⟩
  · simpa only [cubes,rationalRoots,Int.cast_sum,Int.cast_pow] using congrArg (Int.cast : ℤ → ℚ) (h.rows i)
  · simpa only [cubes,rationalRoots,Int.cast_sum,Int.cast_pow] using congrArg (Int.cast : ℤ → ℚ) (h.cols j)
  · change (0:ℚ) < (G.val i j:ℚ)
    exact_mod_cast h.pos i j

/-- Two fixed ordered projective line triples have at most one primitive
grid with those lines in the standard labels, even if the contents vary. -/
theorem projective_pair_injective (G H : Square) {a b : Triple} (nz : signedHeron b ≠ 0)
    {r s R S : ℚ} (rp : 0<r) (sp : 0<s) (Rp : 0<R) (Sp : 0<S)
    (ga : ∀ j, rationalRoots G.val 0 j*rationalRoots G.val 1 j=r*a j)
    (gb : ∀ j, rationalRoots G.val 0 j*rationalRoots G.val 2 j=s*b j)
    (ha : ∀ j, rationalRoots H.val 0 j*rationalRoots H.val 1 j=R*a j)
    (hb : ∀ j, rationalRoots H.val 0 j*rationalRoots H.val 2 j=S*b j) : G=H := by
  obtain ⟨bg,gp⟩ := physical_read G
  obtain ⟨bh,hp⟩ := physical_read H
  have scale := unique_ratio nz (div_pos sp rp) (div_pos Sp Rp)
    (relative_content bg rp ga gb) (relative_content bh Rp ha hb)
  have sb : s=(r/R)*S := by
    rw [div_mul_eq_mul_div,eq_div_iff Rp.ne']
    linear_combination (div_eq_div_iff rp.ne' Rp.ne').mp scale
  have ra (j : I) : rationalRoots G.val 0 j*rationalRoots G.val 1 j =
      (r/R)*(rationalRoots H.val 0 j*rationalRoots H.val 1 j) := by
    rw [ga,ha]
    field_simp
  have rb (j : I) : rationalRoots G.val 0 j*rationalRoots G.val 2 j =
      (r/R)*(rationalRoots H.val 0 j*rationalRoots H.val 2 j) := by
    rw [gb,hb,sb,mul_assoc]
  obtain ⟨L,Lp,e⟩ := rational_proportion bg bh gp hp (div_pos rp Rp) ra rb
  apply Subtype.ext
  apply RowUnitFiniteness.eq_of_proportional G.property.1 H.property.1
    (Rat.num_pos.mpr Lp) (p:=L.num) (q:=(L.den:ℤ)) (by exact_mod_cast L.den_pos)
  intro i j
  have eq := e i j
  nth_rw 1 [←Rat.num_div_den L] at eq
  have dn : (L.den:ℚ) ≠ 0 := by positivity
  simp only [div_mul_eq_mul_div] at eq
  have cl := (eq_div_iff dn).mp eq
  exact_mod_cast (show (L.den:ℚ)*(G.val i j:ℚ)=(L.num:ℚ)*(H.val i j:ℚ) by
    simpa only [mul_comm,rationalRoots] using cl)

/-- The nonzero evaluations needed for the squarefree polynomial in the
third coordinate over the function field of the first two. -/
theorem simple_heron_root {K : Type*} [Field K] [CharZero K] {x y z : K}
    (xn : x≠0) (yn : y≠0) (xy : x^3≠y^3)
    (hz : (x^3+y^3-z^3)^2-4*x^3*y^3=0) : z≠0 ∧ z^3≠x^3+y^3 := by
  refine ⟨?_,?_⟩
  · intro E
    have t : (x^3-y^3)^2=0 := by
      rw [E,zero_pow (by decide : (3:ℕ)≠0),sub_zero] at hz
      linear_combination hz
    exact (pow_ne_zero 2 (sub_ne_zero.mpr xy)) t
  · intro E
    rw [E,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_sub,neg_eq_zero] at hz
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4:K)≠0) (pow_ne_zero 3 xn)) (pow_ne_zero 3 yn) hz

/-- In cube coordinates the fixed raw-value slice is the compositum of
the two cubic radicals over their difference. -/
theorem raw_slice_identity {R : Type*} [CommRing R] {x y z d : R}
    (eq : (x+y-z)^2-4*x*y = d) :
    (y-z+x)^2-d = 4*x*y ∧ (y-z-x)^2-d = 4*x*z := by
  rw [←eq]
  constructor <;> ring

#print axioms raw_slice_identity

#print axioms projective_pair_injective
#print axioms simple_heron_root

#print axioms permuted_completion_repeats
#print axioms no_projectively_permuted_completion
#print axioms unique_ratio
#print axioms left_projective_injective
#print axioms right_projective_injective
#print axioms relaxed_family

end OMA.SemiMagicCubes.WholeSquareHeronProjectivePairs
