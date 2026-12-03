import WholeSquareSimultaneousPell
import WholeSquareMixedHeight
import WholeSquareThirdStarts

/-! Scale and cyclic-product restrictions for the genuine Pell data of
all six axial cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquarePellCycle

open ResearchClaims AxialSearch
open WholeSquarePrimitiveFiniteness (Axial)
open scoped BigOperators

/-- All six positive axial cube gaps have the same cubic lower scale. -/
def CubicInterior (g : Grid ℤ) (C : ℤ) : Prop :=
  ∀ H, Axial g H → g 2 2^3 ≤ C*H

private theorem max_root {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (show j ≤ 2 by omega)).trans
    ((hg.2.2.2.1 2).monotone (show i ≤ 2 by omega))

private theorem chord_step_floor {x y X C : ℤ} (xp : 0 < x) (xy : x < y)
    (yX : y ≤ X) (c : 0 < C) (bound : X^3 ≤ C*(y^3-x^3)) :
    X ≤ 3*C*(y-x) := by
  have yp := xp.trans xy
  have Xp := yp.trans_le yX
  have h := (WholeSquareFarArmSteps.gap_bounds xp xy).2
  have h' := mul_le_mul_of_nonneg_left h c.le
  have s := pow_le_pow_left₀ yp.le yX 2
  have ss := mul_le_mul_of_nonneg_left s (show 0 ≤ 3*C*(y-x) by positivity)
  have f : X*X^2 ≤ (3*C*(y-x))*X^2 := by linarith only [bound,h',ss]
  exact le_of_mul_le_mul_right f (pow_pos Xp 2)

private theorem horizontal_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (c : 0 < C) (interior : CubicInterior g C)
    (i : Fin 3) {j l : Fin 3} (jl : j < l) :
    g 2 2 ≤ 3*C*(g i l-g i j) := by
  apply chord_step_floor (hg.2.1 i j) (hg.2.2.1 i jl) (max_root hg i l) c
  have h := interior _ ⟨j,l,jl,Or.inl rfl⟩
  have e := rectangle hg i 0 l j
  have eq : g 0 l^3-g 0 j^3=g i l^3-g i j^3 := by linarith only [e]
  rwa [←eq]

private theorem vertical_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (c : 0 < C) (interior : CubicInterior g C)
    (j : Fin 3) {i k : Fin 3} (ik : i < k) :
    g 2 2 ≤ 3*C*(g k j-g i j) := by
  apply chord_step_floor (hg.2.1 i j) (hg.2.2.2.1 j ik) (max_root hg k j) c
  have h := interior _ ⟨i,k,ik,Or.inr rfl⟩
  have e := rectangle hg k i j 0
  have eq : g k 0^3-g i 0^3=g k j^3-g i j^3 := by linarith only [e]
  rwa [←eq]

/-- Every pair of representations in the comparable interior has both
ordinary steps and their difference at the full root scale. -/
theorem step_and_spread_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (c : 0 < C) (interior : CubicInterior g C)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    let a := g k l-g k j
    let b := g i l-g i j
    g 2 2 ≤ 3*C*a ∧ g 2 2 ≤ 3*C*b ∧ g 2 2 < 18*C^2*(b-a) := by
  dsimp only
  let X := g 2 2
  let x := g i j
  let y := g i l
  let z := g k j
  let w := g k l
  let m := y+z-x-w
  have xp : 0 < x := hg.2.1 i j
  have xy : x < y := hg.2.2.1 i jl
  have xz : x < z := hg.2.2.2.1 j ik
  have zw : z < w := hg.2.2.1 k jl
  have ap : 0 < w-z := sub_pos.mpr zw
  have bp : 0 < y-x := sub_pos.mpr xy
  have dp : 0 < z-x := sub_pos.mpr xz
  have zp : 0 < X := hg.2.1 2 2
  have e : x^3+w^3=y^3+z^3 := by
    dsimp [x,y,z,w]
    linarith only [rectangle hg i k j l]
  have mp : 0 < m := mixed_difference_pos x y z w xp xy xz e
  have a : X ≤ 3*C*(w-z) := horizontal_floor hg c interior k jl
  have b : X ≤ 3*C*(y-x) := horizontal_floor hg c interior i jl
  have d : X ≤ 3*C*(z-x) := vertical_floor hg c interior j ik
  refine ⟨a,b,?_⟩
  have mix := WholeSquareMixedHeight.area_upper xp xy xz zw e
  have s : y+z-x ≤ 2*X := by
    have vy : y ≤ X := max_root hg i l
    have vz : z ≤ X := max_root hg k j
    linarith only [vy,vz,xp]
  have geom : (y-x)*(z-x) < 2*X*m := by
    have rr := mul_le_mul_of_nonneg_right s mp.le
    dsimp [m] at rr ⊢
    linarith only [mix,rr]
  have square := mul_le_mul b d zp.le (show 0 ≤ 3*C*(y-x) by positivity)
  have weight := mul_lt_mul_of_pos_left geom (show 0 < 9*C^2 by positivity)
  have h : X*X < X*(18*C^2*m) := by linarith only [square,weight]
  have close := lt_of_mul_lt_mul_left h zp.le
  change X < 18*C^2*((y-x)-(w-z))
  have eq : m=(y-x)-(w-z) := by unfold m; ring
  rwa [eq] at close

/-- Multiplication of the difference of the two Pell forms recovers the
same cube rectangle. -/
theorem norm_residual {R : Type*} [CommRing R] (x y z w : R) :
    let a := w-z
    let b := y-x
    3*((a*(z+w))^2-a*b*(x+y)^2)-a*(b^3-a^3) =
      4*a*((w^3-z^3)-(y^3-x^3)) := by
  dsimp only
  ring

theorem norm_iff_same_gap {x y z w : ℤ} (a : w-z≠0) :
    (3*(((w-z)*(z+w))^2-(w-z)*(y-x)*(x+y)^2)-
        (w-z)*((y-x)^3-(w-z)^3)=0) ↔
      w^3-z^3=y^3-x^3 := by
  rw [norm_residual]
  have m : (4:ℤ)*(w-z)≠0 := mul_ne_zero (by decide) a
  exact ⟨fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left m),
    fun h => by rw [h,sub_self,mul_zero]⟩

/-- For consecutive intervals from x to y and from y to z the midpoint
quadratic contributions differ from the outside interval by exactly abc. -/
theorem adjacent_variance {R : Type*} [CommRing R] (x y z : R) :
    (y-x)*(x+y)^2+(z-y)*(y+z)^2-(z-x)*(x+z)^2 =
      (y-x)*(z-y)*(z-x) := by ring

/-- The three local Pell radicands make a square around their triangle. -/
theorem triangle_product {R : Type*} [CommRing R] (a b c : R) :
    (a*b)*(b*c)*(a*c)=(a*b*c)^2 := by ring

/-- The norm right side is at the fourth-power scale and occupies a
positive proportion of the squared trace. -/
theorem norm_floors {X C a b u v H : ℤ}
    (Xp : 0 < X) (c : 0 < C) (ap : 0 < a) (ab : a < b)
    (aX : X ≤ 3*C*a) (bX : X ≤ 3*C*b) (spread : X < 18*C^2*(b-a))
    (cap : H ≤ X^3) (ha : 3*a*u^2+a^3=4*H) (hb : 3*b*v^2+b^3=4*H) :
    let N := (a*u)^2-a*b*v^2
    X^4 < 1458*C^5*N ∧ (a*u)^2 < 648*C^4*N := by
  dsimp only
  let N := (a*u)^2-a*b*v^2
  have bp := ap.trans ab
  have eq : 3*N=a*(b^3-a^3) := by dsimp [N]; linear_combination a*(ha-hb)
  have hle : (b-a)*b^2≤b^3-a^3 := by
    have r := mul_pos (mul_pos ap (sub_pos.mpr ab)) (show 0 < a+b by positivity)
    linarith only [r]
  have xb := pow_le_pow_left₀ Xp.le bX 2
  have xx := mul_lt_mul_of_pos_right spread (pow_pos Xp 2)
  have up := mul_le_mul_of_nonneg_left xb (show 0≤18*C^2*(b-a) by positivity)
  have h : X^3<162*C^4*(b^3-a^3) := by
    have m := mul_le_mul_of_nonneg_left hle (show 0≤162*C^4 by positivity)
    linarith only [xx,up,m]
  have g : a*X^3<486*C^4*N := by
    have h' := mul_lt_mul_of_pos_left h ap
    have e := congrArg (fun t : ℤ => 162*C^4*t) eq
    linarith only [h',e]
  have x4 := mul_le_mul_of_nonneg_right aX (pow_nonneg Xp.le 3)
  have big := mul_lt_mul_of_pos_left g (show 0<3*C by positivity)
  have ah := mul_le_mul_of_nonneg_left cap (show 0≤4*a by positivity)
  have e3 := congrArg (fun t : ℤ => a*t) ha
  change X^4<1458*C^5*N ∧ (a*u)^2<648*C^4*N
  constructor
  · linarith only [x4,big]
  · linarith only [ah,e3,g,pow_pos ap 4]

/-- Balanced positive conjugates give only a bounded window for a
norm-one ratio, whether the radical splits or does not split. -/
theorem conjugate_window {q r C : ℝ} (qp : 0 < q) (rp : 0 ≤ r) (rq : r < q)
    (cp : 0 < C) (budget : q^2 ≤ C*(q^2-r^2)) :
    q ≤ q+r ∧ q+r ≤ 2*q ∧ q ≤ 2*C*(q-r) ∧ (q+r)/(q-r) ≤ 4*C := by
  have qplus : q≤q+r := by linarith
  have upper : q+r≤2*q := by linarith
  have rpos : 0<q-r := sub_pos.mpr rq
  have n := mul_le_mul_of_nonneg_left upper (show 0≤C*(q-r) by positivity)
  have qlo : q*q ≤ q*(2*C*(q-r)) := by linarith only [n,budget]
  have lo := le_of_mul_le_mul_left qlo qp
  refine ⟨qplus,upper,lo,(div_le_iff₀ rpos).mpr ?_⟩
  linarith only [upper,lo]

theorem ratio_trace {q r : ℝ} (rp : 0 ≤ r) (rq : r < q) :
    (q+r)/(q-r)+(q-r)/(q+r) = 4*q^2/(q^2-r^2)-2 := by
  have qnr := (sub_pos.mpr rq).ne'
  have qp := rp.trans_lt rq
  have qpr := (add_pos_of_pos_of_nonneg qp rp).ne'
  have n : q^2-r^2≠0 := by
    have e : q^2-r^2=(q-r)*(q+r) := by ring
    rw [e]
    exact mul_ne_zero qnr qpr
  field_simp
  ring

theorem ratio_edges {a b c : ℝ} (ap : 0 < a) (ab : a < b) (bc : b < c) :
    (a+c)/(c-a)<(a+b)/(b-a) ∧ (a+c)/(c-a)<(b+c)/(c-b) := by
  have ac := ab.trans bc
  constructor
  · apply (div_lt_div_iff₀ (sub_pos.mpr ac) (sub_pos.mpr ab)).mpr
    nlinarith only [mul_pos (show 0 < 2*a by positivity) (sub_pos.mpr bc)]
  · apply (div_lt_div_iff₀ (sub_pos.mpr ac) (sub_pos.mpr bc)).mpr
    have cp := ap.trans ac
    nlinarith only [mul_pos (show 0 < 2*c by positivity) (sub_pos.mpr ab)]

/-- The natural once-around product of the three positive norm ratios
is strictly greater than one, even for split radicals. -/
theorem ratio_triangle {a b c : ℝ} (ap : 0 < a) (ab : a < b) (bc : b < c) :
    ((a+b)/(b-a))*((b+c)/(c-b)) > (a+c)/(c-a) := by
  have second : 1<(b+c)/(c-b) := by
    apply (lt_div_iff₀ (sub_pos.mpr bc)).mpr
    linarith only [ap.trans ab]
  exact (ratio_edges ap ab bc).1.trans (lt_mul_of_one_lt_right
    (div_pos (add_pos ap (ap.trans ab)) (sub_pos.mpr ab)) second)

/-- The constants and traces used here are those of any actual horizontal
strip and any two of its three representations. Transposition gives the
same result on all three vertical strips. -/
theorem physical_norm_floors {g : Grid ℤ} (hg : SortedRootGrid g)
    {C : ℤ} (c : 0 < C) (interior : CubicInterior g C)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    let a := g k l-g k j
    let b := g i l-g i j
    let u := g k j+g k l
    let v := g i j+g i l
    let N := (a*u)^2-a*b*v^2
    N=WholeSquareSimultaneousPell.normRhs a b ∧
      g 2 2^4<1458*C^5*N ∧ (a*u)^2<648*C^4*N := by
  dsimp only
  let H := g k l^3-g k j^3
  have ha : 3*(g k l-g k j)*(g k j+g k l)^2+(g k l-g k j)^3=4*H := by
    dsimp [H]
    ring
  have hb : 3*(g i l-g i j)*(g i j+g i l)^2+(g i l-g i j)^3=4*H := by
    dsimp [H]
    linear_combination -4*rectangle hg i k j l
  obtain ⟨aX,bX,spread⟩ := step_and_spread_floor hg c interior ik jl
  have hC : 0 < 18*C^2 := by positivity
  have Xp := hg.2.1 2 2
  have sm := pos_of_mul_pos_right (Xp.trans spread) hC.le
  have ap : 0 < g k l-g k j := sub_pos.mpr (hg.2.2.1 k jl)
  have cap : H≤g 2 2^3 := by
    have e := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone (max_root hg k l)
    dsimp [H]
    linarith only [e,pow_pos (hg.2.1 k j) 3]
  exact ⟨(WholeSquareSimultaneousPell.norm_equation ha hb).2,
    norm_floors Xp c ap (sub_pos.mp sm) aX bX spread cap ha hb⟩

private theorem nonnegative_shift_zero {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    {t : ℤ} (tp : 0≤t) (shift : ∀ i j, h i j=g i j+t) : t=0 := by
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  have ap : 0<a := hg.2.1 0 0
  have ab : a<b := hg.2.2.1 0 (by decide)
  have ac : a<c := hg.2.2.2.1 0 (by decide)
  have bd : b<d := hg.2.2.2.1 1 (by decide)
  have cd : c<d := hg.2.2.1 1 (by decide)
  have cube : a^3+d^3=b^3+c^3 := by
    dsimp [a,b,c,d]
    linarith only [rectangle hg 0 1 0 1]
  have first := mixed_difference_pos a b c d ap ab ac cube
  have second : 0 < b^2+c^2-a^2-d^2 := by
    rcases le_total b c with bc | cb
    · exact mixed_square_difference_pos a b c d ap ab bc cd cube
    · simpa only [add_comm (c^2) (b^2)] using mixed_square_difference_pos a c b d ap ac cb bd
        (by linarith only [cube] : a^3+d^3=c^3+b^3)
  have shifted : (a+t)^3+(d+t)^3=(b+t)^3+(c+t)^3 := by
    have e := rectangle hh 0 1 0 1
    simp only [shift] at e
    dsimp [a,b,c,d]
    linarith only [e]
  have ee : 3*t*((b^2+c^2-a^2-d^2)+t*(b+c-a-d))=0 := by
    linear_combination cube-shifted
  have p := add_pos_of_pos_of_nonneg second (mul_nonneg tp first.le)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ee).resolve_right p.ne')).resolve_left (by decide)

/-- Fixing the actual ordinary steps leaves at most one positive additive
cube grid, even before imposing primitivity. -/
theorem steps_unique {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (hor : ∀ i j, g i j-g i 0=h i j-h i 0)
    (ver : ∀ i, g i 0-g 0 0=h i 0-h 0 0) : g=h := by
  let t := h 0 0-g 0 0
  have shift (i j : Fin 3) : h i j=g i j+t := by
    dsimp [t]
    linarith only [hor i j,ver i]
  have eq : t=0 := by
    by_cases ht : 0≤t
    · exact nonnegative_shift_zero hg hh ht shift
    · have r := nonnegative_shift_zero hh hg (show 0≤ -t by omega) (fun i j => by
        have e := shift i j
        omega)
      omega
  funext i j
  simpa only [eq,add_zero] using (shift i j).symm

/-- A common proportional change of all genuine steps gives the same
primitive grid after clearing the two positive scales. -/
theorem primitive_steps_unique {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (pg : PrimitiveRoots.Primitive g) (ph : PrimitiveRoots.Primitive h)
    {r s : ℤ} (rp : 0 < r) (sp : 0 < s)
    (hor : ∀ i j, r*(g i j-g i 0)=s*(h i j-h i 0))
    (ver : ∀ i, r*(g i 0-g 0 0)=s*(h i 0-h 0 0)) : g=h := by
  have e := steps_unique ((PrimitiveRoots.sorted_scale_iff rp).mpr hg)
    ((PrimitiveRoots.sorted_scale_iff sp).mpr hh)
      (fun i j => by simpa only [mul_sub] using hor i j)
      (fun i => by simpa only [mul_sub] using ver i)
  exact (WholeSquareThirdStarts.primitive_scale_unique hg hh pg ph rp sp
    (fun i j => congrFun (congrFun e i) j)).2

private theorem character_sum {G : Type*} [Group G] [Fintype G] (χ : G →* ℝ)
    (nt : ∃ h, χ h≠1) : ∑ g, χ g=0 := by
  obtain ⟨h,hh⟩ := nt
  have shift := Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => χ g)
  change (∑ g : G, χ (h*g))=∑ g : G, χ g at shift
  simp only [map_mul,←Finset.mul_sum] at shift
  have eq : (χ h-1)*(∑ g : G, χ g)=0 := by linear_combination shift
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hh)

/-- Orthogonal sign characters isolate each nonsquare block of a positive
Pell product after taking real logarithms. A constant function of the
sign automorphism can carry no nontrivial block. -/
theorem character_blocks {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (χ : I → G →* ℝ) (inj : Function.Injective χ)
    (signs : ∀ i g, χ i g=1 ∨ χ i g= -1) (nontrivial : ∀ i, ∃ g, χ i g≠1)
    (L : I → ℝ) (B : ℝ) (fixed : ∀ g, (∑ i, χ i g*L i)=B) :
    ∀ j, L j=0 := by
  classical
  have orth (i j : I) :
      ∑ g, χ j g*χ i g = if i=j then (Fintype.card G:ℝ) else 0 := by
    by_cases same : i=j
    · subst i
      have square (g : G) : χ j g*χ j g=1 := by
        rcases signs j g with h | h <;> rw [h] <;> norm_num
      simp [square]
    · have diff : ∃ g, χ j g≠χ i g := by
        by_contra! h
        exact same (inj (MonoidHom.ext (fun g => (h g).symm)))
      obtain ⟨g,hg⟩ := diff
      let ρ := χ j * χ i
      have neq : ρ g≠1 := by
        change χ j g*χ i g≠1
        rcases signs j g with h | h
        · rcases signs i g with t | t
          · exact (hg (h.trans t.symm)).elim
          · norm_num [h,t]
        · rcases signs i g with t | t
          · norm_num [h,t]
          · exact (hg (h.trans t.symm)).elim
      simpa only [ρ,MonoidHom.mul_apply,if_neg same] using character_sum ρ ⟨g,neq⟩
  intro j
  have expand : (∑ g, χ j g*(∑ i, χ i g*L i)) =
      ∑ i, (∑ g, χ j g*χ i g)*L i := by
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have lhs : (∑ g, χ j g*(∑ i, χ i g*L i)) = (Fintype.card G:ℝ)*L j := by
    rw [expand]
    simp [orth]
  have rhs : (∑ g, χ j g*(∑ i, χ i g*L i))=0 := by
    simp only [fixed]
    rw [← Finset.sum_mul,character_sum _ (nontrivial j),zero_mul]
  exact (mul_eq_zero.mp (lhs.symm.trans rhs)).resolve_left (by positivity)

/-- Once the ordinary step classes are independent, their three pair
products have precisely the triangle relation in each strip. -/
theorem triangle_parity (p q r : ZMod 2) :
    (p+r=0 ∧ p+q=0 ∧ q+r=0) ↔ p=q ∧ q=r := by
  have zero (s : ZMod 2) : s+s=0 := by
    rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
  constructor
  · intro h
    exact ⟨add_right_cancel (h.2.1.trans (zero q).symm),
      add_right_cancel (h.2.2.trans (zero r).symm)⟩
  · rintro ⟨hp,hq⟩
    rw [hp,hq]
    exact ⟨zero r,zero r,zero r⟩

#print axioms step_and_spread_floor
#print axioms norm_iff_same_gap
#print axioms adjacent_variance
#print axioms triangle_product
#print axioms norm_floors
#print axioms conjugate_window
#print axioms ratio_trace
#print axioms ratio_edges
#print axioms ratio_triangle
#print axioms physical_norm_floors
#print axioms steps_unique
#print axioms primitive_steps_unique
#print axioms character_blocks
#print axioms triangle_parity

end OMA.SemiMagicCubes.WholeSquarePellCycle
