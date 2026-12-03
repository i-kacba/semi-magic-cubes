import WholeSquareShapeQuotients
import WholeSquareProductShapeLocalSample
import WholeSquareProductShape97

/-! Marked-boundary controls for the two elliptic rank tests. -/
namespace OMA.SemiMagicCubes.WholeSquareShapeQuotientTest

open CubeProgressions WholeSquareProductShape WholeSquareShapeQuotients

/-- Three positive pairs with a common difference give an ordered shape marked
at h=1. The quotient parameter depends only on the ratio q of the larger roots
of the second and third pairs, here normalized to 1 and q. -/
theorem marked_from_pairs {a b A B q : ℚ} (ha : 0<a) (haA : a<A) (hA : A<1)
    (hq : 1<q) (hb : 0<b) (hB : 0<B)
    (gap₀ : b^3-a^3=1-A^3) (gap₂ : q^3-B^3=1-A^3) :
    let k := 1-(a/b)^3
    let v := 1-(a/A)^3
    let w := 1-(a/B)^3
    Ordered k v w ∧ Interior k v w ∧ CubeValue (1-k) ∧ parameter k v w = q^3-1 := by
  let k := 1-(a/b)^3
  let v := 1-(a/A)^3
  let w := 1-(a/B)^3
  change Ordered k v w ∧ Interior k v w ∧ CubeValue (1-k) ∧ parameter k v w = q^3-1
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have Ap := ha.trans haA
  have b_gt : a<b := mono.lt_iff_lt.mp (by linarith [mono hA])
  have B_gt : A<B := mono.lt_iff_lt.mp (by linarith [mono hq])
  have comp_pos {x : ℚ} (xp : 0<x) (ax : a<x) : 0<1-(a/x)^3 := by
    have := mono ((div_lt_one xp).2 ax)
    linarith
  have comp_lt {x : ℚ} (xp : 0<x) : 1-(a/x)^3<1 := by
    linarith [pow_pos (div_pos ha xp) 3]
  have vw : v<w := by
    have := mono (div_lt_div_of_pos_left ha Ap B_gt)
    dsimp [v,w]
    linarith
  have ck : (a/b)^3=1-k := by dsimp [k]; ring
  have cv : (a/A)^3=1-v := by dsimp [v]; ring
  have cw : (a/B)^3=1-w := by dsimp [w]; ring
  have ckv : (a/(b*A))^3=1-k*v := by
    dsimp [k,v]
    field_simp [hb.ne',Ap.ne']
    linear_combination -a^3*gap₀
  have ckw : (a*q/(b*B))^3=1-k*w := by
    dsimp [k,w]
    field_simp [hb.ne',hB.ne']
    linear_combination a^3*gap₂-a^3*gap₀
  have nw : 1-w≠0 := by rw [← cw]; positivity
  have nkv : 1-k*v≠0 := by rw [← ckv]; positivity
  refine ⟨⟨comp_pos hb b_gt,comp_lt hb,comp_pos Ap haA,vw,comp_lt hB⟩,
    ⟨⟨_,cv⟩,⟨_,cw⟩,⟨_,ckv⟩,⟨_,ckw⟩⟩,⟨_,ck⟩,?_⟩
  have cross : 1+parameter k v w = (1-v)*(1-k*w)/((1-w)*(1-k*v)) := by
    let N := (1-w)*(1-k*v)
    have nn : N≠0 := mul_ne_zero nw nkv
    change 1+(w-v)*(1-k)/N=(1-v)*(1-k*w)/N
    apply (eq_div_iff nn).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ nn]
    dsimp [N]
    ring
  rw [← cv,← cw,← ckv,← ckw] at cross
  have ratio : (a/A)^3*(a*q/(b*B))^3/((a/B)^3*(a/(b*A))^3)=q^3 := by
    field_simp [ha.ne',hb.ne',Ap.ne',hB.ne'] <;> ring
  linarith [cross.trans ratio]

/-- Positive-pair density on each populated difference curve is enough to
realize every rational q>1 at a marked boundary. -/
theorem all_parameters_of_density
    (density : ∀ {x y : ℚ}, 0<y → y<x → ∀ {ε : ℚ}, 0<ε →
      ∃ s t : ℚ, 0<t ∧ t<ε ∧ 0<s ∧ s^3-t^3=x^3-y^3)
    {q : ℚ} (hq : 1<q) :
    ∃ k v w : ℚ, Ordered k v w ∧ Interior k v w ∧ CubeValue (1-k) ∧
      parameter k v w = q^3-1 := by
  obtain ⟨B,A,hAp,hA,hB,g₂⟩ := density (by norm_num : (0:ℚ)<1) hq
    (by norm_num : (0:ℚ)<1)
  obtain ⟨b,a,ha,haA,hb,g₀⟩ := density hAp hA hAp
  exact ⟨_,_,_,marked_from_pairs ha haA hA hq hb hB (by linarith) (by linarith)⟩

theorem example97_parameter : parameter Example97.k Example97.v Example97.w=(118/9)^3-1 := by
  norm_num [parameter,Example97.k,Example97.v,Example97.w]

theorem control_parameter :
    parameter Local.Sample.k Local.Sample.v Local.Sample.w=(389010439/171951012)^3-1 := by
  norm_num [parameter,Local.Sample.k,Local.Sample.v,Local.Sample.w]

/-- The three pairs at gap 7 give a marked control with quotient root 1265/366. -/
theorem marked_1265 :
    ∃ k v w : ℚ, Ordered k v w ∧ Interior k v w ∧ CubeValue (1-k) ∧
      parameter k v w=(1265/366)^3-1 :=
  ⟨_,_,_,marked_from_pairs (a:=17/76) (b:=73/76) (A:=1/2) (B:=628/183) (q:=1265/366)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

namespace Small

def a : ℚ := 80551736470297 / (5359515389346 * 38)
def b : ℚ := 201766020386113 / (5359515389346 * 38)
def k : ℚ := 1-(a/b)^3
def v : ℚ := 1-(a/(17/38))^3
def w : ℚ := 1-(a/(73/38))^3

/-- This control has both a marked boundary and the small quotient parameter 7. -/
theorem marked : Ordered k v w ∧ Interior k v w ∧ CubeValue (1-k) ∧ parameter k v w=7 := by
  have h := marked_from_pairs (a:=a) (b:=b) (A:=17/38) (B:=73/38) (q:=2)
    (by norm_num [a]) (by norm_num [a]) (by norm_num) (by norm_num)
    (by norm_num [b]) (by norm_num) (by norm_num [a,b]) (by norm_num)
  simpa only [k,v,w,show (2:ℚ)^3-1=7 by norm_num] using h

theorem finite_scales (S : Finset Nat.Primes) : ∃ h, InRange v w h ∧ Local.Passes S k v w h := by
  obtain ⟨_,_,_,range,localCubes⟩ :=
    Local.finite_lifts marked.1 marked.2.2.1 marked.2.1.1 marked.2.1.2.1 S
  exact ⟨_,range,localCubes⟩

end Small

/-- An arithmetic certificate that the affine abscissas of either curve all
vanish suffices to exclude a lift. Its input is suitable for a rank and torsion
computation outside Lean. -/
theorem no_lift_of_zero_abscissas {k v w : ℚ} (ord : Ordered k v w)
    (inside : Interior k v w)
    (zeros : (∀ X Y, Minus (parameter k v w) X Y → X=0) ∨
      (∀ X Y, Plus (parameter k v w) X Y → X=0)) :
    ¬ ∃ h, InRange v w h ∧ Boundary k v w h := by
  rintro ⟨h,admissible,bd⟩
  have dp := (parameter_cube ord inside).1
  obtain ⟨u,Y₁,Y₂,hu,minus,plus⟩ := required_by_shape ⟨ord,inside,admissible,bd⟩
  rcases zeros with mz | pz
  · have neg : -4*parameter k v w/(u-2)<0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact neg.ne (mz _ _ minus)
  · have neg : -4*(parameter k v w+1)/(u+2)<0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact neg.ne (pz _ _ plus)

#print axioms marked_from_pairs
#print axioms all_parameters_of_density
#print axioms example97_parameter
#print axioms control_parameter
#print axioms marked_1265
#print axioms Small.marked
#print axioms Small.finite_scales
#print axioms no_lift_of_zero_abscissas

end OMA.SemiMagicCubes.WholeSquareShapeQuotientTest
