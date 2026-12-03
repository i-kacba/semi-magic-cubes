import WholeSquareRungeRatio
import WholeSquareSecantArea

/-! A quadratic cap on the entire Runge budget suffices for bounded height.
The middle column supplies a secant constraint after the far column charges
the product of the two strip contents it retains. -/
namespace OMA.SemiMagicCubes.WholeSquareRungeJointBudget

open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareTwistMenuDescentStrip

abbrev I := Fin 3

def stripProduct (c : I → ℤ) : ℤ := c 0*c 1*c 2

def verticalOuter (g : Grid ℤ) : ℤ := g 2 2^3-g 0 2^3

private theorem outer_bounds {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2-g 0 2)*(g 2 2)^2 < verticalOuter g ∧
    verticalOuter g ≤ 3*(g 2 2-g 0 2)*(g 2 2)^2 := by
  let x := g 0 2
  let z := g 2 2
  have xp : 0<x := hg.2.1 0 2
  have xz : x<z := hg.2.2.2.1 2 (by decide)
  have p := mul_pos (sub_pos.mpr xz) (mul_pos xp (add_pos xp (xp.trans xz)))
  have q := mul_nonneg (sub_pos.mpr xz).le (mul_pos (sub_pos.mpr xz)
    (show 0<2*z+x by linarith only [xp,xz])).le
  change (z-x)*z^2 < z^3-x^3 ∧ z^3-x^3 ≤ 3*(z-x)*z^2
  constructor <;> nlinarith only [p,q]

/-- After clearing the parallel strip product, the entire normalized budget
is within a factor three of the far outer root span times the ratio cube. -/
theorem score_bounds {g : Grid ℤ} (hg : SortedRootGrid g) {N T : ℤ} (Np : 0<N)
    (c : I → ℤ) (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    (g 2 2-g 0 2)*(g 2 2)^2*N^3 < T*(stripProduct c)^3 ∧
    T*(stripProduct c)^3 ≤ 3*(g 2 2-g 0 2)*(g 2 2)^2*N^3 := by
  rw [← eq]
  exact ⟨mul_lt_mul_of_pos_right (outer_bounds hg).1 (pow_pos Np 3),
    mul_le_mul_of_nonneg_right (outer_bounds hg).2 (pow_nonneg Np.le 3)⟩

private theorem middle_area {g : Grid ℤ} (hg : SortedRootGrid g) :
    let A := WholeSquareSecantArea.area (fun i => g i 1) (fun i => g i 2)
    0<A ∧ 6∣A ∧ 2*A*g 2 2 < (g 2 1-g 0 1)^3 := by
  let x (i : I) := g i 1
  let y (i : I) := g i 2
  let H := g 0 2^3-g 0 1^3
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have Hpos : 0<H := sub_pos.mpr (cube (hg.2.2.1 0 (by decide)))
  have level (i : I) : y i^3=x i^3+H := by
    dsimp [x,y,H]
    linarith only [AxialSearch.rectangle hg i 0 1 2]
  let A := WholeSquareSecantArea.area x y
  obtain ⟨ap, ad, area⟩ := WholeSquareSecantArea.secant_area (hg.2.2.2.1 1) (hg.2.2.2.1 2)
    (hg.2.1 0 1) (hg.2.1 0 2) Hpos level
  have h : g 0 1+g 2 1≤2*g 2 2 := by
    have e := hg.2.2.2.1 1 (by decide : (0:I)<2)
    change g 0 1 < g 2 1 at e
    have f := hg.2.2.1 2 (by decide : (1:I)<2)
    omega
  have k := sub_pos.mpr (hg.2.2.2.1 1 (by decide : (0:I)<2))
  have norm : 0≤(g 2 1)^2-(g 0 1)^2 := by
    nlinarith only [mul_nonneg k.le (add_pos (hg.2.1 2 1) (hg.2.1 0 1)).le]
  have amgm : 4*((g 1 1-g 0 1)*(g 2 1-g 1 1))≤(g 2 1-g 0 1)^2 := by
    nlinarith only [sq_nonneg ((g 1 1-g 0 1)-(g 2 1-g 1 1))]
  have top := mul_le_mul_of_nonneg_right h (pow_nonneg k.le 3)
  change A*(g 2 2)^2 < (g 1 1-g 0 1)*(g 2 1-g 1 1)*((g 2 1)^2-(g 0 1)^2) at area
  refine ⟨ap,ad,?_⟩
  apply (mul_lt_mul_iff_right₀ (hg.2.1 2 2)).mp
  change g 2 2*(2*A*g 2 2)<g 2 2*(g 2 1-g 0 1)^3
  nlinarith only [area,top,mul_le_mul_of_nonneg_right amgm norm]

private theorem middle_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    12*g 2 2 < (g 2 1-g 0 1)^3 := by
  obtain ⟨ap,ad,cap⟩ := middle_area hg
  have six := Int.le_of_dvd ap ad
  nlinarith only [cap,mul_le_mul_of_nonneg_right six (hg.2.1 2 2).le]

private theorem strip_product_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N) :
    (stripProduct c)^3≤(N-M)*N*M := by
  have d0 : c 0^3≤N-M := Int.le_of_dvd (sub_pos.mpr MN) (content_edge hg prim (ret 0) ratio)
  have d1 : c 1^3≤N := Int.le_of_dvd (Mp.trans MN) (content_edge hg prim (ret 1) ratio)
  have d2 : c 2^3≤M := Int.le_of_dvd Mp (content_edge hg prim (ret 2) ratio)
  unfold stripProduct
  rw [mul_pow,mul_pow]
  exact mul_le_mul (mul_le_mul d0 d1 (pow_nonneg (cp 1).le 3) (sub_nonneg.mpr MN.le))
    d2 (pow_nonneg (cp 2).le 3) (mul_nonneg (sub_nonneg.mpr MN.le) (Mp.trans MN).le)

/-- The numerator, first gap, and last gap each pay their own strip
content. The remaining product and the ratio imbalance appear explicitly
in the whole budget, together with the far root span. -/
theorem edge_cofactor_score {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N T : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    ∃ Q : ℤ, 0<Q ∧ (stripProduct c)^3*Q=M*(N-M)*N ∧
      (g 2 2-g 0 2)*(g 2 2)^2*N^2*Q < T*M*(N-M) ∧
      T*M*(N-M) ≤ 3*(g 2 2-g 0 2)*(g 2 2)^2*N^2*Q := by
  have np := Mp.trans MN
  have dv : (stripProduct c)^3∣M*(N-M)*N := by
    have a : c 0^3∣N-M := content_edge hg prim (ret 0) ratio
    have b : c 1^3∣N := content_edge hg prim (ret 1) ratio
    have z : c 2^3∣M := content_edge hg prim (ret 2) ratio
    unfold stripProduct
    rw [mul_pow,mul_pow,show M*(N-M)*N=(N-M)*N*M by ring]
    exact mul_dvd_mul (mul_dvd_mul a b) z
  obtain ⟨Q, hQ⟩ := dv
  have full : 0<(stripProduct c)^3*Q := by
    rw [←hQ]
    exact mul_pos (mul_pos Mp (sub_pos.mpr MN)) np
  have qp : 0<Q := pos_of_mul_pos_right full
    (pow_nonneg (mul_nonneg (mul_nonneg (cp 0).le (cp 1).le) (cp 2).le) 3)
  obtain ⟨low, high⟩ := score_bounds hg np c eq
  refine ⟨Q,qp,hQ.symm,(mul_lt_mul_iff_right₀ np).mp ?_,(mul_le_mul_iff_right₀ np).mp ?_⟩
  · nlinarith only [mul_lt_mul_of_pos_right low qp,congrArg (fun x : ℤ => T*x) hQ]
  · nlinarith only [mul_le_mul_of_nonneg_right high qp.le,congrArg (fun x : ℤ => T*x) hQ]

private theorem middle_geometry {g : Grid ℤ} (hg : SortedRootGrid g)
    {h M N : ℤ} (MN : M<N) (ratio : Horizontal g h M N) :
    (g 2 1-g 0 1)*(g 2 1)^2 < verticalOuter g ∧ M*(g 2 2)^3<N*(g 2 1)^3 := by
  have vEq : verticalOuter g=g 2 1^3-g 0 1^3 := by
    unfold verticalOuter
    linarith only [AxialSearch.rectangle hg 0 2 1 2]
  constructor
  · rw [vEq]
    nlinarith only [mul_pos (sub_pos.mpr (hg.2.2.2.1 1 (by decide : (0:I)<2)))
      (mul_pos (hg.2.1 0 1) (add_pos (hg.2.1 2 1) (hg.2.1 0 1)))]
  · have form : N*g 2 1^3-M*g 2 2^3=(N-M)*g 2 0^3 := by
      linear_combination N*ratio.1-M*ratio.2
    nlinarith only [form,mul_pos (sub_pos.mpr MN) (pow_pos (hg.2.1 2 0) 3)]

private theorem budget_pos {g : Grid ℤ} (hg : SortedRootGrid g) {N T : ℤ} (Np : 0<N)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    0<T := by
  have v := (mul_pos (sub_pos.mpr (hg.2.2.2.1 2 (by decide))) (pow_pos (hg.2.1 2 2) 2)).trans
      (outer_bounds hg).1
  have t : 0<T*(stripProduct c)^3 := by
    rw [←eq]
    exact mul_pos v (pow_pos Np 3)
  exact pos_of_mul_pos_left t (pow_nonneg (mul_nonneg (mul_nonneg (cp 0).le (cp 1).le) (cp 2).le) 3)

/-- The factor on the opposite axis can use the full strip product, but
that product also divides the far transverse increment at two sites. -/
theorem whole_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N T : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    12288*M*N*(g 2 2)^13 < T^6 := by
  let Z := g 2 2
  let e := c 0*c 1
  let V := verticalOuter g
  let w := g 2 1
  let s := w-g 0 1
  have zp : 0<Z := hg.2.1 2 2
  have sp : 0<s := sub_pos.mpr (hg.2.2.2.1 1 (by decide))
  have ep : 0<e := mul_pos (cp 0) (cp 1)
  have np := Mp.trans MN
  have eD (i : I) : e∣g i 2 := by
    have cop : IsCoprime (c 0) (c 1) :=
      strip_contents_coprime (a:=.inr 0) (b:=.inr 1) hg prim (by decide) (ret 0) (ret 1)
    exact cop.mul_dvd (ret 0 i 2 (by decide)) (ret 1 i 2 (by decide))
  have far : Z^2*e<V := by
    have h := Int.le_of_dvd (sub_pos.mpr (hg.2.2.2.1 2 (by decide))) (dvd_sub (eD 2) (eD 0))
    nlinarith only [(outer_bounds hg).1,mul_le_mul_of_nonneg_right h (sq_nonneg Z)]
  have vp : 0<V := (mul_pos (pow_pos zp 2) ep).trans far
  have d2 : c 2^3≤M := Int.le_of_dvd Mp (content_edge hg prim (ret 2) ratio)
  have all := strip_product_bound hg prim c cp ret Mp MN ratio
  have amgm : 4*((N-M)*M)≤N^2 := by nlinarith only [sq_nonneg (N-2*M)]
  have prod : 4*(stripProduct c)^3≤N^3 := by
    nlinarith only [all,mul_le_mul_of_nonneg_right amgm np.le]
  have capV : 4*V≤T := by
    apply (mul_le_mul_iff_right₀ (show 0<(stripProduct c)^3 from
      pow_pos (mul_pos ep (cp 2)) 3)).mp
    calc
      (stripProduct c)^3*(4*V) = V*(4*(stripProduct c)^3) := by ring
      _ ≤ V*N^3 := mul_le_mul_of_nonneg_left prod vp.le
      _ = T*(stripProduct c)^3 := eq
      _ = (stripProduct c)^3*T := mul_comm _ _
  have tp : 0<T := (mul_pos (by decide : (0:ℤ)<4) vp).trans_le capV
  have ec : 4*(Z^2*e)<T := (mul_lt_mul_of_pos_left far (by decide : (0:ℤ)<4)).trans_le capV
  have esc := pow_lt_pow_left₀ ec (mul_nonneg (by decide) (mul_nonneg (sq_nonneg Z) ep.le))
    (by decide : 2≠0)
  have tstep : Z^2*N^3<T*e^2*M := by
    apply (mul_lt_mul_iff_right₀ ep).mp
    calc
      e*(Z^2*N^3) = (Z^2*e)*N^3 := by ring
      _ < V*N^3 := mul_lt_mul_of_pos_right far (pow_pos np 3)
      _ = T*(stripProduct c)^3 := eq
      _ = e*(T*e^2*(c 2)^3) := by unfold stripProduct e; ring
      _ ≤ e*(T*e^2*M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left d2 (mul_nonneg tp.le (sq_nonneg e))) ep.le
  have large : 16*Z^6*N^3<T^3*M := by
    nlinarith only [mul_lt_mul_of_pos_left tstep (show 0<16*Z^4 from mul_pos (by decide) (pow_pos zp 4)),
      mul_lt_mul_of_pos_right esc (mul_pos tp Mp)]
  obtain ⟨step, ratio_strict⟩ : s*w^2<V ∧ M*Z^3<N*w^3 := middle_geometry hg MN ratio
  have stepT : 4*(s*w^2)<T :=
    (mul_lt_mul_of_pos_left step (by decide : (0:ℤ)<4)).trans_le capV
  have step3 := pow_lt_pow_left₀ stepT
    (mul_nonneg (by decide) (mul_nonneg sp.le (sq_nonneg w))) (by decide : 3≠0)
  have ratio2 := pow_lt_pow_left₀ ratio_strict (mul_nonneg Mp.le (pow_nonneg zp.le 3))
    (by decide : 2≠0)
  have part : 64*M^2*s^3*Z^6<N^2*T^3 := by
    nlinarith only [mul_lt_mul_of_pos_left ratio2 (show 0<64*s^3 from mul_pos (by decide) (pow_pos sp 3)),
      mul_lt_mul_of_pos_left step3 (pow_pos np 2)]
  have step_power : 1024*M*N*s^3*Z^12<T^6 := by
    apply (mul_lt_mul_iff_right₀ Mp).mp
    nlinarith only [mul_lt_mul_of_pos_left part (show 0<16*N*Z^6 from
      mul_pos (mul_pos (by decide) np) (pow_pos zp 6)),mul_lt_mul_of_pos_right large (pow_pos tp 3)]
  change 12288*M*N*Z^13<T^6
  nlinarith only [step_power,mul_lt_mul_of_pos_right (middle_bound hg) (show 0<1024*M*N*Z^12 from
    mul_pos (mul_pos (mul_pos (by decide) Mp) np) (pow_pos zp 12))]

/-- Thus each branch of a uniform quadratic cap gives an effective bound.
Use the shorter of the two entire budgets and transpose for the other branch. -/
theorem weighted_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N T C : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) (cap : T≤C*(g 2 2)^2) :
    12288*M*N*g 2 2<C^6 := by
  have zp := hg.2.1 2 2
  have tp := budget_pos hg (Mp.trans MN) c cp eq
  have high := pow_le_pow_left₀ tp.le cap 6
  rw [mul_pow,← pow_mul] at high
  change T^6≤C^6*(g 2 2)^12 at high
  have bound := (whole_budget hg prim c cp ret Mp MN ratio eq).trans_le high
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 12)).mp
  nlinarith only [bound]

private theorem cubic_budget_step {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N T : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    256*(g 2 1-g 0 1)^3*(g 2 2)^6 < 27*T^3 := by
  let Z := g 2 2
  let V := verticalOuter g
  let w := g 2 1
  let s := w-g 0 1
  have zp : 0<Z := hg.2.1 2 2
  have sp : 0<s := sub_pos.mpr (hg.2.2.2.1 1 (by decide))
  have np := Mp.trans MN
  have tp := budget_pos hg np c cp eq
  obtain ⟨step, ratio_strict⟩ : s*w^2<V ∧ M*Z^3<N*w^3 := middle_geometry hg MN ratio
  have left : M^2*s^3*Z^6<N^2*V^3 := by
    have a := pow_lt_pow_left₀ ratio_strict (mul_nonneg Mp.le (pow_nonneg zp.le 3)) (by decide : 2≠0)
    have b := pow_lt_pow_left₀ step (mul_nonneg sp.le (sq_nonneg w)) (by decide : 3≠0)
    nlinarith only [mul_lt_mul_of_pos_left a (pow_pos sp 3),mul_lt_mul_of_pos_left b (pow_pos np 2)]
  have right : N^2*V≤T*M*(N-M) := by
    apply (mul_le_mul_iff_left₀ np).mp
    have h := mul_le_mul_of_nonneg_left (strip_product_bound hg prim c cp ret Mp MN ratio) tp.le
    change V*N^3=T*(stripProduct c)^3 at eq
    nlinarith only [h,eq]
  have mid : N^4*s^3*Z^6<T^3*M*(N-M)^3 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos Mp 2)).mp
    have a := mul_lt_mul_of_pos_left left (pow_pos np 4)
    have b := pow_le_pow_left₀ (mul_nonneg (sq_nonneg N) ((mul_nonneg sp.le (sq_nonneg w)).trans step.le))
      right 3
    nlinarith only [a,b]
  have balance : 256*M*(N-M)^3≤27*N^4 := by
    have p : 0≤(N-M-3*M)^2*(3*M^2+14*M*(N-M)+27*(N-M)^2) := by
      apply mul_nonneg (sq_nonneg _)
      exact add_nonneg (add_nonneg (mul_nonneg (by decide) (sq_nonneg M))
        (mul_nonneg (mul_nonneg (by decide) Mp.le) (sub_nonneg.mpr MN.le)))
        (mul_nonneg (by decide) (sq_nonneg (N-M)))
    nlinarith only [p]
  change 256*s^3*Z^6<27*T^3
  apply (mul_lt_mul_iff_left₀ (pow_pos np 4)).mp
  nlinarith only [mul_lt_mul_of_pos_left mid (by decide : (0:ℤ)<256),
    mul_le_mul_of_nonneg_left balance (pow_nonneg tp.le 3)]

/-- The middle-column secant improves the entire budget's height exponent
from two to seven thirds, uniformly in the ratio and the strip contents. -/
theorem cubic_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c : I → ℤ) (cp : ∀ j, 0<c j) (ret : ∀ j i l : I, l≠j → c j∣g i l)
    {h M N T : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    1024*(g 2 2)^7 < 9*T^3 := by
  nlinarith only [cubic_budget_step hg prim c cp ret Mp MN ratio eq,
    mul_lt_mul_of_pos_right (middle_bound hg)
      (show 0<256*(g 2 2)^6 from mul_pos (by decide) (pow_pos (hg.2.1 2 2) 6))]

private theorem area_strip_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c r : I → ℤ) (retC : ∀ j i l : I, l≠j → c j∣g i l)
    (retR : ∀ i j k : I, k≠i → r i∣g k j) :
    c 0*stripProduct c*stripProduct r ∣
      WholeSquareSecantArea.area (fun i => g i 1) (fun i => g i 2) := by
  let x (i : I) := g i 1
  let y (i : I) := g i 2
  let A := WholeSquareSecantArea.area x y
  have copC (i j : I) (ne : i≠j) : IsCoprime (c i) (c j) :=
    strip_contents_coprime (a:=.inr i) (b:=.inr j) hg prim (by simpa using ne) (retC i) (retC j)
  have copR (i j : I) (ne : i≠j) : IsCoprime (r i) (r j) :=
    strip_contents_coprime (a:=.inl i) (b:=.inl j) hg prim (by simpa using ne)
      (fun k l h => retR i l k h) (fun k l h => retR j l k h)
  have cross (i j : I) : IsCoprime (c i) (r j) :=
    strip_contents_coprime (a:=.inr i) (b:=.inl j) hg prim (by simp)
      (retC i) (fun k l h => retR j l k h)
  have xd (i : I) : c 0*c 2∣x i :=
    (copC 0 2 (by decide)).mul_dvd (retC 0 i 1 (by decide)) (retC 2 i 1 (by decide))
  have yd (i : I) : c 0*c 1∣y i :=
    (copC 0 1 (by decide)).mul_dvd (retC 0 i 2 (by decide)) (retC 1 i 2 (by decide))
  have col : (c 0*c 2)*(c 0*c 1)∣A :=
    dvd_sub (mul_dvd_mul (dvd_sub (xd 1) (xd 0)) (dvd_sub (yd 2) (yd 1)))
      (mul_dvd_mul (dvd_sub (xd 2) (xd 1)) (dvd_sub (yd 1) (yd 0)))
  let D (j k : I) := x j*y k-x k*y j
  have pair (i j k : I) (ne : j≠k) : r i∣D j k := by
    by_cases h : j=i
    · have h' : k≠i := fun e => ne (h.trans e.symm)
      exact dvd_sub (dvd_mul_of_dvd_right (retR i 2 k h') _) (dvd_mul_of_dvd_left (retR i 1 k h') _)
    · exact dvd_sub (dvd_mul_of_dvd_left (retR i 1 j h) _) (dvd_mul_of_dvd_right (retR i 2 j h) _)
  have each (i : I) : r i∣A := by
    rw [show A=D 0 1+D 1 2-D 0 2 by unfold A D WholeSquareSecantArea.area; ring]
    exact dvd_sub (dvd_add (pair i 0 1 (by decide)) (pair i 1 2 (by decide))) (pair i 0 2 (by decide))
  have row : stripProduct r∣A :=
    ((copR 0 2 (by decide)).mul_left (copR 1 2 (by decide))).mul_dvd
      ((copR 0 1 (by decide)).mul_dvd (each 0) (each 1)) (each 2)
  have cross' (i : I) : IsCoprime (c i) (stripProduct r) :=
    ((cross i 0).mul_right (cross i 1)).mul_right (cross i 2)
  have total : (c 0*c 2)*(c 0*c 1)*stripProduct r∣A := (((cross' 0).mul_left (cross' 2)).mul_left
    ((cross' 0).mul_left (cross' 1))).mul_dvd col row
  change c 0*stripProduct c*stripProduct r∣A
  rw [show c 0*stripProduct c=(c 0*c 2)*(c 0*c 1) by unfold stripProduct; ring]
  exact total

/-- Every row strip contributes to the same secant area. Its product
combines with both column scales because distinct strips have coprime contents. -/
theorem strip_weighted_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c r : I → ℤ) (cp : ∀ j, 0<c j)
    (retC : ∀ j i l : I, l≠j → c j∣g i l)
    (retR : ∀ i j k : I, k≠i → r i∣g k j)
    {h M N T : ℤ} (Mp : 0<M) (MN : M<N) (ratio : Horizontal g h M N)
    (eq : verticalOuter g*N^3=T*(stripProduct c)^3) :
    512*c 0*stripProduct c*stripProduct r*(g 2 2)^7 < 27*T^3 := by
  obtain ⟨ap,_,low⟩ := middle_area hg
  have area := Int.le_of_dvd ap (area_strip_dvd hg prim c r retC retR)
  have step : 2*(c 0*stripProduct c*stripProduct r)*g 2 2 < (g 2 1-g 0 1)^3 := by
    nlinarith only [low,mul_le_mul_of_nonneg_right area (hg.2.1 2 2).le]
  nlinarith only [cubic_budget_step hg prim c cp retC Mp MN ratio eq,
    mul_lt_mul_of_pos_right step (show 0<256*(g 2 2)^6 from mul_pos (by decide) (pow_pos (hg.2.1 2 2) 6))]

/-- A cap on either cube of the full budget can use the strip weight
of that orientation. -/
theorem strip_weighted_cutoff {Z T₁ T₂ D₁ D₂ C : ℤ} (Zp : 0<Z) (D₁p : 0<D₁) (D₂p : 0<D₂)
    (v : 512*D₁*Z^7<27*T₁^3) (h : 512*D₂*Z^7<27*T₂^3)
    (cap : T₁^3≤C*D₁*Z^6 ∨ T₂^3≤C*D₂*Z^6) : 512*Z<27*C := by
  have one (D T : ℤ) (Dp : 0<D) (lower : 512*D*Z^7<27*T^3)
      (upper : T^3≤C*D*Z^6) : 512*Z<27*C := by
    apply (mul_lt_mul_iff_right₀ (mul_pos Dp (pow_pos Zp 6))).mp
    nlinarith only [lower,upper]
  exact cap.elim (one D₁ T₁ D₁p v) (one D₂ T₂ D₂p h)

/-- The cap is needed on just the smaller of the two entire budgets. -/
theorem min_quadratic_cutoff {Z T₁ T₂ C : ℤ} (Zp : 0<Z)
    (v : 1024*Z^7<9*T₁^3) (h : 1024*Z^7<9*T₂^3)
    (cap : min T₁ T₂≤C*Z^2) : 1024*Z<9*C^3 := by
  have low : 1024*Z^7<9*(min T₁ T₂)^3 := by
    rcases le_total T₁ T₂ with l|l
    · simpa only [min_eq_left l] using v
    · simpa only [min_eq_right l] using h
  have high := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone cap
  rw [mul_pow,←pow_mul] at high
  change (min T₁ T₂)^3≤C^3*Z^6 at high
  apply (mul_lt_mul_iff_left₀ (pow_pos Zp 6)).mp
  nlinarith only [low,high]

/-- On the two reduced axes, a quadratic cap on their smaller entire
residual budget gives an explicit bound on the largest integral root. -/
theorem residual_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c r : I → ℤ) (cp : ∀ j, 0<c j) (rp : ∀ i, 0<r i)
    (retC : ∀ j i l : I, l≠j → c j∣g i l)
    (retR : ∀ i j k : I, k≠i → r i∣g k j)
    {δh δv Mh Nh Mv Nv C : ℤ} (Mhp : 0<Mh) (Mhn : Mh<Nh) (Mvp : 0<Mv) (Mvn : Mv<Nv)
    (ratioH : Horizontal g (δh*(stripProduct r)^3) Mh Nh)
    (ratioV : Horizontal (fun i j => g j i) (δv*(stripProduct c)^3) Mv Nv)
    (cap : min (δv*Nv*Nh^3) (δh*Nh*Nv^3)≤C*(g 2 2)^2) :
    1024*g 2 2<9*C^3 := by
  have ht := AxialSearch.transpose_grid hg
  have primT : Primitive (fun i j => g j i) := by
    intro p hp dp
    exact prim p hp (fun i j => dp j i)
  have v : verticalOuter g*Nh^3=(δv*Nv*Nh^3)*(stripProduct c)^3 := by
    have eq := ratioV.2
    change verticalOuter g=δv*(stripProduct c)^3*Nv at eq
    rw [eq]
    ring
  have h : verticalOuter (fun i j => g j i)*Nv^3=(δh*Nh*Nv^3)*(stripProduct r)^3 := by
    have eq := ratioH.2
    change verticalOuter (fun i j => g j i)=δh*(stripProduct r)^3*Nh at eq
    rw [eq]
    ring
  exact min_quadratic_cutoff (hg.2.1 2 2) (cubic_budget hg prim c cp retC Mhp Mhn ratioH v)
    (cubic_budget ht primT r rp retR Mvp Mvn ratioV h) cap

private theorem strip_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {j : I} {d h M N : ℤ} (ret : ∀ i l, l≠j → d∣g i l) (ratio : Horizontal g h M N) :
    IsCoprime d h := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pd ph
  have pr := Nat.prime_iff_prime_int.mp hp
  let l := leftCol j
  have lj : l≠j := by fin_cases j <;> decide
  have across (k : I) : (p:ℤ)∣g 2 k^3-g 2 0^3 := by
    fin_cases k
    · simp
    · exact ratio.1 ▸ dvd_mul_of_dvd_left ph _
    · exact ratio.2 ▸ dvd_mul_of_dvd_left ph _
  have diff : (p:ℤ)∣g 2 j^3-g 2 l^3 := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (across j) (across l)
  have dl := pd.trans (ret 2 l lj)
  have dj : (p:ℤ)∣g 2 j^3 := by simpa using dvd_add diff (dvd_pow dl (by decide : 3 ≠ 0))
  exact pr.not_isUnit ((omitted_coprime hg prim ret 2).isUnit_of_dvd' (pr.dvd_of_dvd_pow dj) pd)

/-- Stripping two-column and two-row contents preserves the common divisor
of the two raw cube-gap contents. Each strip removes only exclusive factors. -/
theorem common_residual_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (c r : I → ℤ) (retC : ∀ j i l : I, l≠j → c j∣g i l)
    (retR : ∀ i j k : I, k≠i → r i∣g k j)
    {δh δv h v Mh Nh Mv Nv : ℤ}
    (ratioH : Horizontal g h Mh Nh) (ratioV : Horizontal (fun i j => g j i) v Mv Nv)
    (rawH : h=δh*(stripProduct r)^3) (rawV : v=δv*(stripProduct c)^3) :
    Int.gcd δh δv=Int.gcd h v := by
  have ht := AxialSearch.transpose_grid hg
  have primT : Primitive (fun i j => g j i) := by
    intro p hp dp
    exact prim p hp (fun i j => dp j i)
  have copC : IsCoprime (stripProduct c) h :=
    ((strip_coprime hg prim (retC 0) ratioH).mul_left (strip_coprime hg prim (retC 1) ratioH)).mul_left
      (strip_coprime hg prim (retC 2) ratioH)
  have copR : IsCoprime (stripProduct r) v :=
    ((strip_coprime ht primT (retR 0) ratioV).mul_left (strip_coprime ht primT (retR 1) ratioV)).mul_left
      (strip_coprime ht primT (retR 2) ratioV)
  have hd : (Int.gcd h v : ℤ)∣h := Int.gcd_dvd_left _ _
  have vd : (Int.gcd h v : ℤ)∣v := Int.gcd_dvd_right _ _
  have gC : IsCoprime ((stripProduct c)^3) (Int.gcd h v : ℤ) :=
    (copC.of_isCoprime_of_dvd_right hd).pow_left
  have gR : IsCoprime ((stripProduct r)^3) (Int.gcd h v : ℤ) :=
    (copR.of_isCoprime_of_dvd_right vd).pow_left
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd ((Int.gcd_dvd_left δh δv).trans ⟨_,rawH⟩)
      ((Int.gcd_dvd_right δh δv).trans ⟨_,rawV⟩)
  · have H : (Int.gcd h v : ℤ)∣δh*(stripProduct r)^3 := by
      calc
        (Int.gcd h v : ℤ) ∣ h := hd
        _ = δh*(stripProduct r)^3 := rawH
    have V : (Int.gcd h v : ℤ)∣δv*(stripProduct c)^3 := by
      calc
        (Int.gcd h v : ℤ) ∣ v := vd
        _ = δv*(stripProduct c)^3 := rawV
    exact Int.dvd_gcd (gR.symm.dvd_of_dvd_mul_right H) (gC.symm.dvd_of_dvd_mul_right V)

#print axioms score_bounds
#print axioms edge_cofactor_score
#print axioms whole_budget
#print axioms weighted_cutoff
#print axioms cubic_budget
#print axioms strip_weighted_budget
#print axioms strip_weighted_cutoff
#print axioms min_quadratic_cutoff
#print axioms residual_cutoff
#print axioms common_residual_gcd

end OMA.SemiMagicCubes.WholeSquareRungeJointBudget
