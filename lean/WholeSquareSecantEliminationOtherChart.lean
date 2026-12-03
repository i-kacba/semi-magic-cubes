import WholeSquareSecantEliminationSaturation

/-! Simultaneous denominator constraints for the two seven-cell charts.
Their overlap consists of the middle row and middle column. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open ResearchClaims PrimitiveRoots WholeSquareMixedDistortion WholeSquareSecantClosure

def OtherKept (i j : Fin 3) : Prop := (i,j)≠(0,0) ∧ (i,j)≠(2,2)

instance (i j : Fin 3) : Decidable (OtherKept i j) := by
  unfold OtherKept
  infer_instance

def CenteredScale (g : Grid ℤ) (K : Fin 3 → Fin 3 → Prop) (s : ℤ) : Prop :=
  ∀ i j, K i j → s∣g i j-g 1 1

theorem other_diagonal_primitive {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∀ p : ℕ, p.Prime → ¬ ∀ i j, OtherKept i j → (p:ℤ)∣g i j := by
  intro p hp all
  apply prim p hp
  have cub (i j : Fin 3) (mem : OtherKept i j) : (p:ℤ)∣g i j^3 :=
    dvd_pow (all i j mem) (by decide)
  have nw : (p:ℤ)∣g 0 0 := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show g 0 0^3=g 0 1^3+g 1 0^3-g 1 1^3 by linarith only [hg.2.2.2.2 1 1]]
    exact dvd_sub (dvd_add (cub 0 1 (by decide)) (cub 1 0 (by decide))) (cub 1 1 (by decide))
  have se : (p:ℤ)∣g 2 2 := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    rw [show g 2 2^3=g 1 2^3+g 2 1^3-g 1 1^3 by linarith only [AxialSearch.rectangle hg 1 2 1 2]]
    exact dvd_sub (dvd_add (cub 1 2 (by decide)) (cub 2 1 (by decide))) (cub 1 1 (by decide))
  intro i j
  by_cases e : (i,j)=(0,0)
  · rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
    exact nw
  by_cases e' : (i,j)=(2,2)
  · rw [(Prod.mk.inj e').1,(Prod.mk.inj e').2]
    exact se
  exact all i j ⟨e,e'⟩

/-- For maximal chart scales, their gcd is exactly the global
root-difference content. The overlap absorbs their lcm. -/
theorem chart_gcd {g : Grid ℤ} {s t : ℤ} (hs : CenteredScale g Kept s)
    (ht : CenteredScale g OtherKept t)
    (smax : ∀ d, CenteredScale g Kept d → d∣s)
    (tmax : ∀ d, CenteredScale g OtherKept d → d∣t) (d : ℤ) :
    (∀ i j, d∣g i j-g 1 1) ↔ d∣(Int.gcd s t:ℤ) := by
  constructor
  · intro all
    exact Int.dvd_coe_gcd (smax d (fun i j _ => all i j)) (tmax d (fun i j _ => all i j))
  · intro gcd i j
    have cover : ∀ i j : Fin 3, Kept i j ∨ OtherKept i j := by decide +kernel
    rcases cover i j with mem | mem
    · exact gcd.trans ((Int.gcd_dvd_left s t).trans (hs i j mem))
    · exact gcd.trans ((Int.gcd_dvd_right s t).trans (ht i j mem))

theorem overlap_lcm {g : Grid ℤ} {s t : ℤ} (hs : CenteredScale g Kept s)
    (ht : CenteredScale g OtherKept t) {i j : Fin 3} (cross : i=1 ∨ j=1) :
    lcm s t ∣ g i j-g 1 1 := by
  have both : ∀ i j : Fin 3, i=1 ∨ j=1 → Kept i j ∧ OtherKept i j := by
    decide +kernel
  obtain ⟨m,n⟩ := both i j cross
  exact lcm_dvd (hs i j m) (ht i j n)

private theorem chart_rectangle_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    {K : Fin 3 → Fin 3 → Prop} {s : ℤ}
    (sat : ∀ p : ℕ, p.Prime → ¬ ∀ i j, K i j → (p:ℤ)∣g i j)
    (hs : CenteredScale g K s) (i j : Fin 2)
    (k₀ : K i.castSucc j.castSucc) (k₁ : K i.castSucc j.succ)
    (k₂ : K i.succ j.castSucc) (k₃ : K i.succ j.succ) :
    s^2∣mixed g i j := by
  have divs (r u v w : Fin 3) (ru : K r u) (vw : K v w) : s∣g r u-g v w := by
    have d := dvd_sub (hs r u ru) (hs v w vw)
    rw [show (g r u-g 1 1)-(g v w-g 1 1)=g r u-g v w by ring] at d
    exact d
  have cop : IsCoprime (Int.gcd s s:ℤ) (g i.succ j.succ) := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp ps pd
    have ps' := ps.trans (Int.gcd_dvd_left s s)
    apply sat p hp
    intro r u m
    simpa only [sub_add_cancel] using dvd_add (ps'.trans (divs r u _ _ m k₃)) pd
  have r := WholeSquareRootStepProduct.rectangle_product
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
    (divs _ _ _ _ k₁ k₀) (divs _ _ _ _ k₃ k₂)
    (divs _ _ _ _ k₂ k₀) (divs _ _ _ _ k₃ k₁) cop
  simpa only [sq,mixed] using r

theorem joint_square_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {s t : ℤ} (hs : CenteredScale g Kept s) (ht : CenteredScale g OtherKept t) :
    (s^2∣mixed g 0 0) ∧ (s^2∣mixed g 1 1) ∧
      (t^2∣mixed g 0 1) ∧ (t^2∣mixed g 1 0) := by
  have f := chart_rectangle_credit hg (diagonal_primitive hg prim) hs
  have j := chart_rectangle_credit hg (other_diagonal_primitive hg prim) ht
  exact ⟨f 0 0 (by decide) (by decide) (by decide) (by decide),
    f 1 1 (by decide) (by decide) (by decide) (by decide),
    j 0 1 (by decide) (by decide) (by decide) (by decide),
    j 1 0 (by decide) (by decide) (by decide) (by decide)⟩

private theorem rectangle_height {a b c d s Y : ℤ}
    (ap : 0 < a) (ab : a < b) (ac : a < c) (bd : b < d) (cd : c < d)
    (cube : a^3+d^3 = b^3+c^3)
    (hs : 0 < s) (width : d-a ≤ s*Y) (credit : s^2 ∣ b+c-a-d) :
    d < 2*Y^2 := by
  have m := mixed_difference_pos a b c d ap ab ac cube
  have low := mul_le_mul_of_nonneg_left (Int.le_of_dvd m credit) ((ap.trans ab).trans bd).le
  have high := WholeSquareCoupledSecants.rectangle_mixed_upper ap ab ac bd cube
  have u : b-a ≤ s*Y := (by linarith only [bd] : b-a ≤ d-a).trans width
  have v : c-a ≤ s*Y := (by linarith only [cd] : c-a ≤ d-a).trans width
  have uv := mul_le_mul u v (sub_pos.mpr ac).le ((sub_pos.mpr ab).le.trans u)
  apply (mul_lt_mul_iff_right₀ (pow_pos hs 2)).mp
  nlinarith only [low,high,uv]

/-- One may also normalize the seven-cell chart omitting the least and
greatest roots. Its own width bounds even the omitted greatest root. -/
theorem height_of_other_chart {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {t Y : ℤ} (ht : 0<t) (scale : CenteredScale g OtherKept t)
    (width : max (g 1 2) (g 2 1)-min (g 0 1) (g 1 0) ≤ t*Y) :
    g 2 2<3*Y^2 := by
  have f := chart_rectangle_credit hg (other_diagonal_primitive hg prim) scale
  have p := f 0 1 (by decide) (by decide) (by decide) (by decide)
  have q := f 1 0 (by decide) (by decide) (by decide) (by decide)
  have e₁ : g 1 2-g 0 1 ≤ t*Y := by
    linarith only [width,le_max_left (g 1 2) (g 2 1),min_le_left (g 0 1) (g 1 0)]
  have e₂ : g 2 1-g 1 0 ≤ t*Y := by
    linarith only [width,le_max_right (g 1 2) (g 2 1),min_le_right (g 0 1) (g 1 0)]
  have lo := rectangle_height (hg.2.1 0 1) (hg.2.2.1 0 (by decide)) (hg.2.2.2.1 1 (by decide))
    (hg.2.2.2.1 2 (by decide)) (hg.2.2.1 1 (by decide))
    (by linarith only [AxialSearch.rectangle hg 0 1 1 2]) ht e₁ p
  have hi := rectangle_height (hg.2.1 1 0) (hg.2.2.1 1 (by decide)) (hg.2.2.2.1 0 (by decide))
    (hg.2.2.2.1 1 (by decide)) (hg.2.2.1 2 (by decide))
    (by linarith only [AxialSearch.rectangle hg 1 2 0 1]) ht e₂ q
  have cube : StrictMono (fun u : ℤ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have add := AxialSearch.rectangle hg 1 2 1 2
  have b : (g 2 2)^3<(3*Y^2)^3 := by
    nlinarith only [cube lo,cube hi,add,pow_pos (hg.2.1 1 1) 3,pow_nonneg (sq_nonneg Y) 3]
  exact cube.lt_iff_lt.mp b

/-- An increasing positive cube rectangle has at most one translate
within its fixed root-difference shape. -/
theorem rectangle_translation_rigid {a b c d e : ℤ}
    (ap : 0 < a) (aep : 0 < a+e) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d)
    (cube : a^3+d^3 = b^3+c^3)
    (shift : (a+e)^3+(d+e)^3 = (b+e)^3+(c+e)^3) : e=0 := by
  have square (a b c d : ℤ) (ap : 0 < a) (ab : a < b) (ac : a < c)
      (bd : b < d) (cd : c < d) (cube : a^3+d^3 = b^3+c^3) :
      0 < b^2+c^2-a^2-d^2 := by
    rcases le_total b c with bc | cb
    · exact mixed_square_difference_pos a b c d ap ab bc cd cube
    · have h := mixed_square_difference_pos a c b d ap ac cb bd (by linarith only [cube])
      linarith only [h]
  let Q := b^2+c^2-a^2-d^2
  let Q' := (b+e)^2+(c+e)^2-(a+e)^2-(d+e)^2
  have hp : 0 < Q := square a b c d ap ab ac bd cd cube
  have hp' : 0 < Q' := square (a+e) (b+e) (c+e) (d+e) aep (by omega)
    (by omega) (by omega) (by omega) shift
  have eq : 3*e*(Q+Q')=0 := by
    dsimp [Q,Q']
    linear_combination 2*cube - 2*shift
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (add_pos hp hp').ne')).resolve_left (by decide)

/-- Sharing the seven-cell normalized shape fixes the primitive scale and
anchor. Both omitted cubic equations then fix their roots as well. -/
theorem same_seven_shape {g k h : Grid ℤ} {s t : ℤ}
    (hg : SortedRootGrid g) (pg : Primitive g)
    (hk : SortedRootGrid k) (pk : Primitive k) (hs : 0<s) (ht : 0<t)
    (left : ∀ i j, Kept i j → g i j=g 0 0+s*h i j)
    (right : ∀ i j, Kept i j → k i j=k 0 0+t*h i j) :
    g=k := by
  obtain ⟨d,sg,ag⟩ := diagonal_scale hg pg hs left
  obtain ⟨_,sk,ak⟩ := diagonal_scale hk pk ht right
  let C : ℤ := Int.gcd (diagDen h) (diagNum h)
  have cn : C≠0 := by
    change C*s=diagDen h at sg
    intro z
    rw [z,zero_mul] at sg
    exact d.ne' sg.symm
  have st : s=t := mul_left_cancel₀ cn (sg.trans sk.symm)
  have at0 : g 0 0=k 0 0 := mul_left_cancel₀ cn (ag.trans ak.symm)
  have eq (i j : Fin 3) (mem : Kept i j) : g i j=k i j := by
    rw [left i j mem,right i j mem,st,at0]
  have gc := adjacency_iff_anchor.mpr hg.2.2.2.2
  have kc := adjacency_iff_anchor.mpr hk.2.2.2.2
  have cube : StrictMono (fun u : ℤ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ne : g 0 2=k 0 2 := by
    apply cube.injective
    have a := gc 0 1
    have b := kc 0 1
    change g 0 2^3+g 1 1^3-g 0 1^3-g 1 2^3=0 at a
    change k 0 2^3+k 1 1^3-k 0 1^3-k 1 2^3=0 at b
    rw [eq 1 1 (by decide),eq 0 1 (by decide),eq 1 2 (by decide)] at a
    linarith only [a,b]
  have sw : g 2 0=k 2 0 := by
    apply cube.injective
    have a := gc 1 0
    have b := kc 1 0
    change g 1 1^3+g 2 0^3-g 1 0^3-g 2 1^3=0 at a
    change k 1 1^3+k 2 0^3-k 1 0^3-k 2 1^3=0 at b
    rw [eq 1 1 (by decide),eq 1 0 (by decide),eq 2 1 (by decide)] at a
    linarith only [a,b]
  funext i j
  by_cases e : (i,j)=(0,2)
  · rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
    exact ne
  by_cases e' : (i,j)=(2,0)
  · rw [(Prod.mk.inj e').1,(Prod.mk.inj e').2]
    exact sw
  exact eq i j ⟨e,e'⟩

def crossSum (g : Grid ℤ) (i j : Fin 3) : ℤ := g i 1+g 1 j
def crossFill (g : Grid ℤ) (i j : Fin 3) : ℤ := crossSum g i j-g 1 1
def cubeError (g : Grid ℤ) (i j : Fin 3) : ℤ := g i j^3-(crossFill g i j)^3

/-- All four corner corrections factor through the same two middle-arm
differences. The normalized cube errors have rank one. -/
theorem cross_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    cubeError g i j=
      -3*(g i 1-g 1 1)*(g 1 j-g 1 1)*crossSum g i j := by
  unfold cubeError crossFill crossSum
  linear_combination AxialSearch.rectangle hg 1 i 1 j

theorem cross_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    cubeError g 0 0*cubeError g 2 2*crossSum g 0 2*crossSum g 2 0 =
      cubeError g 0 2*cubeError g 2 0*crossSum g 0 0*crossSum g 2 2 := by
  simp only [cross_factor hg]
  ring

theorem cross_square_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    {s t : ℤ} (hs : CenteredScale g Kept s) (ht : CenteredScale g OtherKept t)
    (i j : Fin 3) : (lcm s t)^2∣cubeError g i j := by
  rw [cross_factor hg,sq]
  have v := mul_dvd_mul (overlap_lcm hs ht (i:=i) (j:=1) (.inr rfl))
    (overlap_lcm hs ht (i:=1) (j:=j) (.inl rfl))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (v.mul_left (-3)).mul_right (crossSum g i j)

def crossNorm (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  (g i j)^2+g i j*crossFill g i j+(crossFill g i j)^2

/-- Every overlap factor coprime to a corner's linear displacement must
enter that corner's quadratic norm at twice the exponent. -/
theorem cross_norm_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    {s t e : ℤ} (hs : CenteredScale g Kept s) (ht : CenteredScale g OtherKept t)
    (factor : e∣lcm s t) (i j : Fin 3)
    (ordinary : IsCoprime e (g i j-crossFill g i j)) : e^2∣crossNorm g i j := by
  have f : cubeError g i j=(g i j-crossFill g i j)*crossNorm g i j := by
    unfold cubeError crossNorm
    ring
  have d := (pow_dvd_pow_of_dvd factor 2).trans (cross_square_credit hg hs ht i j)
  rw [f] at d
  exact ordinary.pow_left.dvd_of_dvd_mul_left d

/-- The two omitted corners yield a joint quadratic phase constraint
where an overlap divisor cancels from neither norm. -/
theorem omitted_norm_elimination {g : Grid ℤ} (hg : SortedRootGrid g)
    {s t e : ℤ} (hs : CenteredScale g Kept s) (ht : CenteredScale g OtherKept t)
    (factor : e∣lcm s t)
    (one : IsCoprime e (g 0 2-crossFill g 0 2))
    (two : IsCoprime e (g 2 0-crossFill g 2 0)) :
    let a := g 0 2*crossFill g 2 0
    let b := g 2 0*crossFill g 0 2
    e^2∣(a-b)*(a+b+crossFill g 0 2*crossFill g 2 0) := by
  dsimp only
  have d := dvd_sub ((cross_norm_credit hg hs ht factor 0 2 one).mul_left ((crossFill g 2 0)^2))
    ((cross_norm_credit hg hs ht factor 2 0 two).mul_left ((crossFill g 0 2)^2))
  have eq : (crossFill g 2 0)^2*crossNorm g 0 2-(crossFill g 0 2)^2*crossNorm g 2 0 =
      (g 0 2*crossFill g 2 0-g 2 0*crossFill g 0 2)*
        (g 0 2*crossFill g 2 0+g 2 0*crossFill g 0 2+crossFill g 0 2*crossFill g 2 0) := by
    unfold crossNorm
    ring
  rw [← eq]
  exact d

#print axioms other_diagonal_primitive
#print axioms chart_gcd
#print axioms overlap_lcm
#print axioms joint_square_credit
#print axioms height_of_other_chart
#print axioms rectangle_translation_rigid
#print axioms same_seven_shape
#print axioms cross_factor
#print axioms cross_product
#print axioms cross_square_credit
#print axioms cross_norm_credit
#print axioms omitted_norm_elimination

end OMA.SemiMagicCubes.WholeSquareSecantElimination
