import WholeSquarePolarChart

/-! Exact substitution of the nine integer roots into the inverse-polar chart. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarGrid

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquarePolarChart WholeSquarePolarSharpness WholeSquarePolarHeight
open WholeSquarePolarRemainder RootDeterminantUpper WholeSquareReverseRowConjugate

def rowPrimitive (g : Grid ℤ) (i j : Fin 3) : ℤ := rowRoot g i j
def colPrimitive (g : Grid ℤ) (j i : Fin 3) : ℤ := colRoot g i j

def polarV (h : Fin 3 → ℤ) : ℤ := polarLast (h 0) (h 1) (h 2)
def polarD (h : Fin 3 → ℤ) : ℤ := 2*polarV h + polar (h 0) (h 1) (h 2)/polarContent (h 0) (h 1) (h 2)
def polarTail (h : Fin 3 → ℤ) : ℤ := polarV h - polar (h 1) (h 2) (h 0)/polarContent (h 0) (h 1) (h 2)

private theorem line_scaled {s : ℤ} {h p : Fin 3 → ℤ} (s0 : 0 < s) (eq : ∀ b, h b=s*p b)
    (pos : ∀ b, 0 < h b) (mono : StrictMono h) (gcd : content (h 0) (h 1) (h 2)=s) :
    (∀ b, 0 < p b) ∧ StrictMono p ∧ content (p 0) (p 1) (p 2)=1 := by
  refine ⟨fun b => pos_of_mul_pos_right (eq b ▸ pos b) s0.le, ?_, ?_⟩
  · intro a b lt
    have le := mono lt
    rw [eq a,eq b] at le
    exact (mul_lt_mul_iff_right₀ s0).mp le
  · have e : content (s*p 0) (s*p 1) (s*p 2)=s*content (p 0) (p 1) (p 2) := by
      simp [content,Int.natAbs_mul,Nat.gcd_mul_left,Int.natAbs_of_nonneg s0.le]
    rw [eq 0,eq 1,eq 2,e] at gcd
    exact mul_left_cancel₀ s0.ne' (gcd.trans (mul_one s).symm)

theorem grid_lines {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    let h := rowPrimitive g i
    let k := colPrimitive g j
    let s : ℤ := rowScale g i
    let t : ℤ := colScale g j
    let w : ℤ := crossGcd g i j
    (0 < s ∧ 0 < t ∧ 0 < w) ∧
    (∀ b, g i b=s*h b) ∧ (∀ a, g a j=t*k a) ∧
    g i j=s*t*w ∧ h j=t*w ∧ k i=s*w ∧
    ((∀ b, 0 < h b) ∧ StrictMono h ∧ content (h 0) (h 1) (h 2)=1) ∧
    ((∀ a, 0 < k a) ∧ StrictMono k ∧ content (k 0) (k 1) (k 2)=1) := by
  dsimp only
  let h := rowPrimitive g i
  let k := colPrimitive g j
  let s : ℤ := rowScale g i
  let t : ℤ := colScale g j
  let w : ℤ := crossGcd g i j
  have eq (a b : Fin 3) : g a b=(rowScale g a:ℤ)*(colScale g b:ℤ)*(crossGcd g a b:ℤ) := by
    exact_mod_cast (show (g a b) = ((rowScale g a * colScale g b * crossGcd g a b : ℕ):ℤ) by
      rw [←cell_factors hg prim,Int.natAbs_of_nonneg (hg.2.1 a b).le])
  have rh (b : Fin 3) : h b=(colScale g b:ℤ)*(crossGcd g i b:ℤ) := by
    change (rowRoot g i b:ℤ)=_
    exact_mod_cast (cell_reconstruction hg prim i b).2.1
  have ck (a : Fin 3) : k a=(rowScale g a:ℤ)*(crossGcd g a j:ℤ) := by
    change (colRoot g a j:ℤ)=_
    exact_mod_cast (cell_reconstruction hg prim a j).2.2
  have sp : 0 ≤ s := by dsimp [s]; positivity
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have wp : 0 ≤ w := by dsimp [w]; positivity
  have hit : g i j=s*t*w := eq i j
  have p : 0 < (s*t)*w := by rw [←hit]; exact hg.2.1 i j
  have st := pos_of_mul_pos_left p wp
  have s0 := pos_of_mul_pos_left st tp
  have t0 := pos_of_mul_pos_right st sp
  have w0 := pos_of_mul_pos_right p (mul_nonneg sp tp)
  have ex (b : Fin 3) : g i b=s*h b := by rw [rh,eq]; dsimp [s]; ring
  have ey (a : Fin 3) : g a j=t*k a := by rw [ck,eq]; dsimp [t]; ring
  exact ⟨⟨s0,t0,w0⟩,ex,ey,hit,rh j,ck i,
    line_scaled s0 ex (hg.2.1 i) (hg.2.2.1 i) rfl,
    line_scaled t0 ey (fun a => hg.2.1 a j) (hg.2.2.2.1 j) rfl⟩

theorem polar_signs {h : Fin 3 → ℤ} (hp : ∀ b, 0 < h b) (ho : StrictMono h) :
    0 < polarV h ∧ 0 < polarTail h ∧ 0 < polarD h-polarTail h ∧ polarD h < 2*polarV h := by
  let x := h 0
  let y := h 1
  let z := h 2
  let k := polarContent x y z
  let a := polar x y z/k
  let b := polar y z x/k
  let c := polarV h
  have xp : 0 < x := hp 0
  have yp : 0 < y := hp 1
  have zp : 0 < z := hp 2
  have xy : x < y := ho (by decide : (0:Fin 3)<1)
  have yz : y < z := ho (by decide : (1:Fin 3)<2)
  have ax : polar x y z < 0 := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_left xy xp,mul_lt_mul_of_pos_left (xy.trans yz) yp]
  have kp : 0 < k := by
    dsimp [k,polarContent,content]
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ax.ne)
  have kg : k=(Int.gcd (polar x y z) (Int.gcd (polar y z x) (polar z x y):ℤ):ℤ) := rfl
  have ka : k*a=polar x y z := Int.mul_ediv_cancel' (kg ▸ Int.gcd_dvd_left ..)
  have kb : k*b=polar y z x := Int.mul_ediv_cancel'
    (kg ▸ (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..))
  have kc : k*c=polar z x y := Int.mul_ediv_cancel'
    (kg ▸ (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..))
  have cp := (inverse_height xp xy yz).1
  have an : a < 0 := by
    apply (mul_lt_mul_iff_right₀ kp).mp
    rwa [mul_zero,ka]
  have vb : 0 < k*(c-b) := by
    rw [mul_sub,kc,kb]
    unfold polar
    nlinarith only [mul_pos (sub_pos.mpr yz) (show 0 < x+y+z by positivity)]
  have rr : 0 < k*(c+a+b) := by
    rw [mul_add,mul_add,kc,ka,kb]
    unfold polar
    nlinarith only [sq_pos_of_pos (sub_pos.mpr xy),sq_nonneg (z-y),sq_nonneg (z-x)]
  change 0<c ∧ 0<c-b ∧ 0<2*c+a-(c-b) ∧ 2*c+a<2*c
  exact ⟨cp,pos_of_mul_pos_right vb kp.le,by linarith only [pos_of_mul_pos_right rr kp.le],by linarith only [an]⟩

private theorem near_chart {h : Fin 3 → ℤ} (hp : ∀ b, 0 < h b) (ho : StrictMono h)
    (hc : content (h 0) (h 1) (h 2)=1) (near : 3*(polarV h)^2 < 2*h 2) :
    (fun b => (h b:ℝ))=inverseLine (polarV h:ℝ) (polarD h:ℝ) (polarTail h:ℝ) := by
  have t := near_inverse (hp 0) (ho (by decide : (0:Fin 3)<1))
    (ho (by decide : (1:Fin 3)<2)) hc near
  obtain ⟨x,y,z⟩ := t
  change h 0=inverseFirst (polarV h) (polarD h) (polarTail h) at x
  change h 1=inverseMiddle (polarV h) (polarD h) (polarTail h) at y
  change h 2=inverseLast (polarV h) (polarD h) (polarTail h) at z
  funext b
  fin_cases b <;> simp only [inverseLine,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    push_cast [inverseFirst,inverseMiddle,inverseLast] <;> exact_mod_cast (by first | exact x | exact y | exact z)

private theorem cube_substitution {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3)
    {h k : Fin 3 → ℝ} {s t : ℝ} (s0 : 0 < s) (t0 : 0 < t)
    (ex : ∀ b, (g i b:ℝ)=s*h b) (ey : ∀ a, (g a j:ℝ)=t*k a) :
    let A : Fin 3 → ℝ := fun a => (axis k i a)^3
    let B : Fin 3 → ℝ := fun b => (axis h j b)^3-1
    ∀ a b, (g a b:ℝ)=(g i j:ℝ)*Φ 0 (A a+B b) := by
  dsimp only
  intro a b
  let u : ℝ := g i j
  have u0 : 0 < u := Int.cast_pos.mpr (hg.2.1 i j)
  have gu : 0 < (g a b:ℝ) := by exact_mod_cast hg.2.1 a b
  have R : (g a b:ℝ)^3+u^3=(g a j:ℝ)^3+(g i b:ℝ)^3 := by
    dsimp [u]
    exact_mod_cast (by linarith only [AxialSearch.rectangle hg a i b j] :
      g a b^3+g i j^3=g a j^3+g i b^3)
  have H (b : Fin 3) : axis h j b=(g i b:ℝ)/u := by
    unfold axis
    change h b/h j=(g i b:ℝ)/(g i j:ℝ)
    rw [ex b,ex j,mul_div_mul_left _ _ s0.ne']
  have K (a : Fin 3) : axis k i a=(g a j:ℝ)/u := by
    unfold axis
    change k a/k i=(g a j:ℝ)/(g i j:ℝ)
    rw [ey a,ey i,mul_div_mul_left _ _ t0.ne']
  rw [H,K,show ((g a j:ℝ)/u)^3+(((g i b:ℝ)/u)^3-1)=((g a b:ℝ)/u)^3 by
    field_simp [u0.ne']; linarith only [R],
    cube_root_eq (div_pos gu u0)]
  field_simp [u0.ne'] <;> rfl

private theorem det_scale (g : Grid ℤ) {u : ℝ} {F : Grid ℝ}
    (eq : ∀ a b, (g a b:ℝ)=u*F a b) :
    ((Matrix.of g).det:ℝ)=u^3*(Matrix.of F).det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  push_cast
  simp only [Matrix.of_apply,eq]
  ring

private theorem cube_vand (H : Fin 3 → ℝ) (e : ℝ) :
    vand (fun b => H b^3-e)=27*vand H*qgap H 0 1*qgap H 0 2*qgap H 1 2 := by
  unfold vand qgap
  ring

private theorem il0 (V d v : ℝ) : inverseLine V d v 0=inverseFirst V d v := rfl
private theorem il1 (V d v : ℝ) : inverseLine V d v 1=inverseMiddle V d v := rfl
private theorem il2 (V d v : ℝ) : inverseLine V d v 2=inverseLast V d v := rfl

private theorem norm_vand {V d v : ℝ} (V0 : 0 < V) (j : Fin 3)
    (hj : inverseLine V d v j ≠ 0) :
    let h := inverseLine V d v
    let H := axis h j
    let r := d-v
    h j^2*vand H=3*v*r^3*vandFactor (r/V) (v/V) j := by
  dsimp only
  have F : f ((d-v)/V) (v/V) j = inverseLine V d v j/(3*V^2) := by
    fin_cases j <;> norm_num [inverseLine,inverseFirst,inverseMiddle,inverseLast,f] <;>
      field_simp [V0.ne'] <;> ring
  have ⟨a,b,c,_⟩ := inverse_steps V d v
  have dif (a b : Fin 3) : axis (inverseLine V d v) j b-axis (inverseLine V d v) j a =
      (inverseLine V d v b-inverseLine V d v a)/inverseLine V d v j := by
    unfold axis
    ring
  rw [vand,dif,dif,dif]
  simp only [il0,il1,il2]
  rw [a,b,c]
  unfold vandFactor
  rw [F]
  field_simp [V0.ne',hj] <;> ring

private theorem norm_tail {V d v : ℝ} (j : Fin 3)
    (hj : inverseLine V d v j ≠ 0) (e : ℝ) :
    let h := inverseLine V d v
    let H := axis h j
    h j*((H 2^3-e)-(H 1^3-e))=3*v*(d-v)*qgap H 1 2 := by
  dsimp only
  have diff : axis (inverseLine V d v) j 2-axis (inverseLine V d v) j 1 =
      (v*(d-v))/inverseLine V d v j := by
    unfold axis
    simp only [il1,il2]
    rw [←sub_div,(inverse_steps V d v).2.1]
  rw [show (axis (inverseLine V d v) j 2^3-e)-(axis (inverseLine V d v) j 1^3-e)=
    3*(axis (inverseLine V d v) j 2-axis (inverseLine V d v) j 1)*
      qgap (axis (inverseLine V d v) j) 1 2 by unfold qgap; ring,diff]
  field_simp [hj] <;> ring

private theorem mixed_tail (A B : Fin 3 → ℝ) (ε : ℝ)
    (a : A 2-A 1 ≠ 0) (b : B 2-B 1 ≠ 0) :
    Φ 0 (A 1+B 2)+Φ 0 (A 2+B 1)-Φ 0 (A 1+B 1)-Φ 0 (A 2+B 2) =
      -(A 2-A 1)*(B 2-B 1)*E (tail A ε) (tail B ε) 1 1 := by
  simp [E,dd,RootDeterminantUpper.inner,dd1,tail]
  field_simp [a,b] <;> ring

/-- The selected primitive row and column of a full grid obey the
absolute defect estimate when both heights pass the near-sharp threshold. -/
theorem crossing_defect {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3)
    (hn : 3*(polarV (rowPrimitive g i))^2 < 2*rowPrimitive g i 2)
    (kn : 3*(polarV (colPrimitive g j))^2 < 2*colPrimitive g j 2) :
    min (polarV (rowPrimitive g i)) (polarV (colPrimitive g j)) ≤
      20000000000000*(max (polarD (rowPrimitive g i)) (polarD (colPrimitive g j)))^9 := by
  let h := rowPrimitive g i
  let k := colPrimitive g j
  let s : ℤ := rowScale g i
  let t : ℤ := colScale g j
  let w : ℤ := crossGcd g i j
  obtain ⟨⟨sp,tp,wp⟩,ex,ey,hit,hj,ki,⟨hp,ho,hc⟩,⟨kp,ko,kc⟩⟩ := grid_lines hg prim i j
  obtain ⟨Vhp,vhp,rhp,dhp⟩ := polar_signs hp ho
  obtain ⟨Vvp,vvp,rvp,dvp⟩ := polar_signs kp ko
  let Vh : ℝ := polarV h
  let Vv : ℝ := polarV k
  let dh : ℝ := polarD h
  let dv : ℝ := polarD k
  let vh : ℝ := polarTail h
  let vv : ℝ := polarTail k
  let rh := dh-vh
  let rv := dv-vv
  let X := rh/Vh
  let W := vh/Vh
  let Y := rv/Vv
  let U := vv/Vv
  let η := X+W+Y+U
  let m := min Vh Vv
  let d := max dh dv
  let L := vh*rh^3*(vv*rv^3)
  have Vh0 : 0 < Vh := Int.cast_pos.mpr Vhp
  have Vv0 : 0 < Vv := Int.cast_pos.mpr Vvp
  have vh0 : 0 < vh := Int.cast_pos.mpr vhp
  have vv0 : 0 < vv := Int.cast_pos.mpr vvp
  have rh1 : 1 ≤ rh := by
    dsimp [rh,dh,vh,h]
    exact_mod_cast (show 1 ≤ polarD (rowPrimitive g i)-polarTail (rowPrimitive g i) by omega)
  have rv1 : 1 ≤ rv := by
    dsimp [rv,dv,vv,k]
    exact_mod_cast (show 1 ≤ polarD (colPrimitive g j)-polarTail (colPrimitive g j) by omega)
  have rh0 : 0 < rh := zero_lt_one.trans_le rh1
  have rv0 : 0 < rv := zero_lt_one.trans_le rv1
  have dh1 : 1 ≤ dh := by
    dsimp [dh,h]
    exact_mod_cast (show 1 ≤ polarD (rowPrimitive g i) by omega)
  have dv1 : 1 ≤ dv := by
    dsimp [dv,k]
    exact_mod_cast (show 1 ≤ polarD (colPrimitive g j) by omega)
  have d1 : 1 ≤ d := dh1.trans (le_max_left ..)
  have m0 : 0 < m := lt_min Vh0 Vv0
  have L0 : 0 < L := by dsimp [L]; positivity
  have Ld : L ≤ d^8 := by
    have ch := le_max_left dh dv
    have cv := le_max_right dh dv
    have vh' : vh ≤ d := by linarith only [ch,rh0,show rh=dh-vh from rfl]
    have vv' : vv ≤ d := by linarith only [cv,rv0,show rv=dv-vv from rfl]
    have rh' : rh ≤ d := by linarith only [ch,vh0,show rh=dh-vh from rfl]
    have rv' : rv ≤ d := by linarith only [cv,vv0,show rv=dv-vv from rfl]
    have hd := mul_le_mul vh' (pow_le_pow_left₀ rh0.le rh' 3) (pow_nonneg rh0.le _) (by positivity)
    have vd := mul_le_mul vv' (pow_le_pow_left₀ rv0.le rv' 3) (pow_nonneg rv0.le _) (by positivity)
    exact (mul_le_mul hd vd (by positivity) (by positivity)).trans_eq (by ring)
  have hy : 1/m ≤ X+Y := by
    rcases le_total Vh Vv with le|le
    · change 1/min Vh Vv ≤ X+Y
      rw [min_eq_left le]
      exact (div_le_div_of_nonneg_right rh1 Vh0.le).trans (le_add_of_nonneg_right (by dsimp [Y]; positivity))
    · change 1/min Vh Vv ≤ X+Y
      rw [min_eq_right le]
      exact (div_le_div_of_nonneg_right rv1 Vv0.le).trans (le_add_of_nonneg_left (by dsimp [X]; positivity))
  have ye : X+Y ≤ η := by
    have wh : 0 ≤ W := by dsimp [W]; positivity
    have wv : 0 ≤ U := by dsimp [U]; positivity
    dsimp [η]
    linarith only [wh,wv]
  have eη : η ≤ 2*d/m := by
    have hη : η=dh/Vh+dv/Vv := by
      dsimp [η,X,W,Y,U,rh,rv]
      ring
    rw [hη]
    have compare {x y : ℝ} (xd : x ≤ d) (my : m ≤ y) : x/y ≤ d/m := calc
      _ ≤ d/y := div_le_div_of_nonneg_right xd (m0.trans_le my).le
      _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans d1) m0 my
    have l := compare (le_max_left dh dv) (min_le_left Vh Vv)
    have r := compare (le_max_right dh dv) (min_le_right Vh Vv)
    rw [show 2*d/m=d/m+d/m by ring]
    exact add_le_add l r
  let rhI := polarD h-polarTail h
  let rvI := polarD k-polarTail k
  let LI := polarTail h*rhI^3*(polarTail k*rvI^3)
  let DI : ℤ := w*((Matrix.of g).det/(s*t))
  let TI : ℤ := w*(g 1 2+g 2 1-g 1 1-g 2 2)
  let EI : ℤ := DI-324*rhI^2*rvI^2*TI+405*LI
  have result : m ≤ 20000000000000*d^9 := by
    apply defect_cutoff EI m0 d1 L0 Ld hy ye eη
    intro small
    have ep : 0 < η := (one_div_pos.mpr m0).trans_le (hy.trans ye)
    have invH : (fun b => (h b:ℝ))=inverseLine Vh dh vh := near_chart hp ho hc hn
    have invK : (fun a => (k a:ℝ))=inverseLine Vv dv vv := near_chart kp ko kc kn
    let H := axis (inverseLine Vh dh vh) j
    let K := axis (inverseLine Vv dv vv) i
    have hnode : H=node X W j := normalized_line Vh0.ne' j
    have knode : K=node Y U i := normalized_line Vv0.ne' i
    have nH (b : Fin 3) : inverseLine Vh dh vh b=(h b:ℝ) :=
      (congrFun invH b).symm
    have nK (a : Fin 3) : inverseLine Vv dv vv a=(k a:ℝ) :=
      (congrFun invK a).symm
    have hj0 : 0 < (h j:ℝ) := by exact_mod_cast hp j
    have ki0 : 0 < (k i:ℝ) := by exact_mod_cast kp i
    have oH : StrictMono H := by
      intro a b ab
      change inverseLine Vh dh vh a / inverseLine Vh dh vh j <
        inverseLine Vh dh vh b / inverseLine Vh dh vh j
      rw [nH a,nH b,nH j]
      exact div_lt_div_of_pos_right (by exact_mod_cast ho ab) hj0
    have oK : StrictMono K := by
      intro a b ab
      change inverseLine Vv dv vv a / inverseLine Vv dv vv i <
        inverseLine Vv dv vv b / inverseLine Vv dv vv i
      rw [nK a,nK b,nK i]
      exact div_lt_div_of_pos_right (by exact_mod_cast ko ab) ki0
    have re := chart_bounds (show 0≤X by dsimp [X]; positivity) (show 0≤W by dsimp [W]; positivity)
      (show 0≤Y by dsimp [Y]; positivity) (show 0≤U by dsimp [U]; positivity)
      ep (le_refl η) small i j (hnode ▸ oH) (knode ▸ oK)
    rw [←hnode,←knode] at re
    let A : Fin 3 → ℝ := fun a => K a^3
    let B : Fin 3 → ℝ := fun b => H b^3-1
    let F : Grid ℝ := fun a b => Φ 0 (A a+B b)
    have ac : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide)
    have oa : StrictMono A := ac.comp oK
    have ob : StrictMono B := fun a b l => sub_lt_sub_right (ac (oH l)) _
    have cex (b : Fin 3) : (g i b:ℝ)=(s:ℝ)*inverseLine Vh dh vh b := by rw [nH]; exact_mod_cast ex b
    have cey (a : Fin 3) : (g a j:ℝ)=(t:ℝ)*inverseLine Vv dv vv a := by rw [nK]; exact_mod_cast ey a
    have sub : ∀ a b, (g a b:ℝ)=(g i j:ℝ)*F a b :=
      cube_substitution hg i j (Int.cast_pos.mpr sp) (Int.cast_pos.mpr tp) cex cey
    have det := det_scale g sub
    have newt : (Matrix.of F).det=vand A*vand B*(Matrix.of (E A B)).det :=
      det_newton A B (oa (by decide : (0:Fin 3)<1)).ne (oa (by decide : (0:Fin 3)<2)).ne
        (oa (by decide : (1:Fin 3)<2)).ne (ob (by decide : (0:Fin 3)<1)).ne
        (ob (by decide : (0:Fin 3)<2)).ne (ob (by decide : (1:Fin 3)<2)).ne
    let Fh := vandFactor X W j*qgap H 0 1*qgap H 0 2*qgap H 1 2
    let Fv := vandFactor Y U i*qgap K 0 1*qgap K 0 2*qgap K 1 2
    have vhEq : (h j:ℝ)^2*vand B=81*vh*rh^3*Fh := by
      have nv := norm_vand Vh0 j (by rw [nH]; exact hj0.ne')
      dsimp only at nv
      rw [nH j] at nv
      change (h j:ℝ)^2*vand H=3*vh*rh^3*vandFactor X W j at nv
      unfold B Fh
      rw [cube_vand]
      linear_combination (27*qgap H 0 1*qgap H 0 2*qgap H 1 2)*nv
    have vvEq : (k i:ℝ)^2*vand A=81*vv*rv^3*Fv := by
      have nv := norm_vand Vv0 i (by rw [nK]; exact ki0.ne')
      dsimp only at nv
      rw [nK i] at nv
      change (k i:ℝ)^2*vand K=3*vv*rv^3*vandFactor Y U i at nv
      unfold Fv
      rw [show A=(fun a => K a^3-0) by funext a; simp [A],cube_vand]
      linear_combination (27*qgap K 0 1*qgap K 0 2*qgap K 1 2)*nv
    have ut : (g i j:ℝ)=(s:ℝ)*(t:ℝ)*(w:ℝ) := by exact_mod_cast hit
    have st0 : (s:ℝ)*(t:ℝ) ≠ 0 := (mul_pos (Int.cast_pos.mpr sp) (Int.cast_pos.mpr tp)).ne'
    have hw : (h j:ℝ)=(t:ℝ)*(w:ℝ) := by exact_mod_cast hj
    have kw : (k i:ℝ)=(s:ℝ)*(w:ℝ) := by exact_mod_cast ki
    have Hcross : (h j:ℝ)*(k i:ℝ)=(g i j:ℝ)*(w:ℝ) := by rw [hw,kw,ut]; ring
    have DIeq : (DI:ℝ)*((s:ℝ)*(t:ℝ)) = (w:ℝ)*((Matrix.of g).det:ℝ) := by
      have dI := Int.ediv_mul_cancel (primitive_cross_det_dvd hg prim i j)
      exact_mod_cast (by dsimp [DI,s,t,w]; rw [mul_assoc,dI] :
        DI*(s*t)=w*(Matrix.of g).det)
    have Dreal : (DI:ℝ)=((h j:ℝ)*(k i:ℝ))^2*(Matrix.of F).det := by
      apply mul_right_cancel₀ st0
      rw [DIeq,det,hw,kw,ut]
      ring
    have DX : (DI:ℝ)/L = 243*(Fh*Fv*(27*(Matrix.of (E A B)).det)) := by
      rw [Dreal,newt]
      apply (div_eq_iff L0.ne').2
      calc
        _ = ((h j:ℝ)^2*vand B)*((k i:ℝ)^2*vand A)*(Matrix.of (E A B)).det := by ring
        _ = _ := by rw [vhEq,vvEq]; dsimp [L]; ring
    have Htail : (h j:ℝ)*(B 2-B 1)=3*vh*rh*qgap H 1 2 := by
      have e := norm_tail j (show inverseLine Vh dh vh j≠0 by rw [nH]; exact hj0.ne') 1
      simpa only [nH j] using e
    have Ktail : (k i:ℝ)*(A 2-A 1)=3*vv*rv*qgap K 1 2 := by
      have e := norm_tail i (show inverseLine Vv dv vv i≠0 by rw [nK]; exact ki0.ne') 0
      simpa only [nK i,sub_zero] using e
    have mt := mixed_tail A B η (sub_ne_zero.mpr (oa (by decide : (1:Fin 3)<2)).ne')
      (sub_ne_zero.mpr (ob (by decide : (1:Fin 3)<2)).ne')
    have Te : (TI:ℝ)=(w:ℝ)*(g i j:ℝ)*
        (Φ 0 (A 1+B 2)+Φ 0 (A 2+B 1)-Φ 0 (A 1+B 1)-Φ 0 (A 2+B 2)) := by
      push_cast [TI]
      rw [sub 1 2,sub 2 1,sub 1 1,sub 2 2]
      dsimp [F]
      ring
    let Q := 2*(vh*rh)*(vv*rv)
    have Q0 : 0 < Q := by dsimp [Q]; positivity
    have TX : (TI:ℝ)/Q=qgap H 1 2*qgap K 1 2*((-(9/2))*E (tail A η) (tail B η) 1 1) := by
      apply (div_eq_iff Q0.ne').2
      rw [Te,mt,show (w:ℝ)*(g i j:ℝ)=(h j:ℝ)*(k i:ℝ) by rw [Hcross]; ring]
      calc
        _ = -((h j:ℝ)*(B 2-B 1))*((k i:ℝ)*(A 2-A 1))*E (tail A η) (tail B η) 1 1 := by ring
        _ = _ := by rw [Htail,Ktail]; dsimp [Q]; ring
    have Eeq : (EI:ℝ)/L=(DI:ℝ)/L-648*((TI:ℝ)/Q)+405 := by
      push_cast [EI,LI,rhI,rvI]
      change ((DI:ℝ)-324*rh^2*rv^2*(TI:ℝ)+405*L)/L=(DI:ℝ)/L-648*((TI:ℝ)/Q)+405
      dsimp [L,Q]
      field_simp [vh0.ne',vv0.ne',rh0.ne',rv0.ne'] <;> ring
    have hD : |(DI:ℝ)/L-243*(1-(8/3)*(axisLin X j+axisLin Y i))| ≤ 2000000000000*η^2 := by
      rw [DX]
      exact re.1
    have hT : |(TI:ℝ)/Q-(1-3*(tailLin X j+tailLin Y i))| ≤ 4100000*η^2 := by
      rw [TX]
      exact re.2
    apply combine_remainder (I:=firstIndex j) (J:=firstIndex i) Eeq ?_ hT
    convert hD using 1 <;> unfold axisLin <;> ring
  dsimp [m,d,Vh,Vv,dh,dv,h,k] at result
  exact_mod_cast result

#print axioms cube_substitution
#print axioms norm_vand
#print axioms norm_tail
#print axioms mixed_tail
#print axioms crossing_defect

end OMA.SemiMagicCubes.WholeSquarePolarGrid
