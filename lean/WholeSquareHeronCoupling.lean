import WholeSquareCriticalHeronZero
import WholeSquareCriticalHeronNonzeroBounds
import WholeSquareWideEndpoint

/-! Simultaneous Heron bounds from the thinner transverse cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCoupling

open ResearchClaims
open scoped BigOperators
abbrev I := Fin 3

def disc {R : Type*} [CommRing R] (a b c u w : R) : R :=
  WholeSquareCriticalHeronNonzero.heron (u^2*(b*c)^3)
    ((u+w)^2*(a*c)^3) (w^2*(a*b)^3)

theorem disc_flip {R : Type*} [CommRing R] (a b c u w : R) :
    disc a b c u w = disc c b a w u := by
  unfold disc WholeSquareCriticalHeronNonzero.heron
  ring

theorem disc_scale {R : Type*} [CommRing R] (S K a b c u w : R) :
    disc (S*a) (S*b) (S*c) (K*u) (K*w) = S^12*K^4*disc a b c u w := by
  unfold disc WholeSquareCriticalHeronNonzero.heron
  ring

def axisDisc {R : Type} [CommRing R] (g : Grid R) (j l p : I) : R :=
  disc (g 0 l-g 0 j) (g 1 l-g 1 j) (g 2 l-g 2 j) (g 2 p-g 1 p) (g 1 p-g 0 p)

theorem first_disc (g : Grid ℤ) :
    axisDisc g 0 1 2 = WholeSquareCriticalHeron.gridDisc g := by
  unfold axisDisc disc WholeSquareCriticalHeronNonzero.heron
    WholeSquareCriticalHeron.gridDisc WholeSquareCriticalHeron.disc
  rw [show (g 2 2-g 1 2)+(g 1 2-g 0 2)=g 2 2-g 0 2 by ring]

theorem axis_scale {R : Type} [CommRing R] (g : Grid R) (s : R) (j l p : I) :
    axisDisc (fun i j => s*g i j) j l p = s^16*axisDisc g j l p := by
  unfold axisDisc
  simp_rw [← mul_sub]
  rw [disc_scale, ← pow_add]

/-- Removing the repeated coordinate along a thin transverse gap leaves a
    first-order difference, and Heron's quadratic squares that loss. -/
theorem disc_thin_normal {a b c u w L : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (u0 : 0 ≤ u) (w0 : 0 ≤ w) (span : u+w ≤ 1) (L0 : 0 ≤ L)
    (ul : u ≤ L) (bc : |b-c| ≤ L) : |disc a b c u w| ≤ 40*L^2 := by
  let X := u^2*(b*c)^3
  let Y := (u+w)^2*(a*c)^3
  let W := w^2*(a*b)^3
  have wu : w ≤ 1 := by linarith only [span,u0]
  have uu : u ≤ 1 := by linarith only [span,w0]
  have den (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
      0 ≤ (p*q)^3 ∧ (p*q)^3 ≤ 1 := by
    have h := mul_nonneg hp.1 hq.1
    exact ⟨pow_nonneg h _, pow_le_one₀ h (mul_le_one₀ hp.2 hq.1 hq.2)⟩
  have x0 : 0 ≤ X := by dsimp [X]; exact mul_nonneg (sq_nonneg u) (den b c hb hc).1
  have x1 : X ≤ u^2 := by
    dsimp [X]
    exact mul_le_of_le_one_right (sq_nonneg _) (den b c hb hc).2
  have xl : X ≤ L := x1.trans (by nlinarith only [mul_le_of_le_one_right u0 uu,ul])
  have xll := x1.trans (pow_le_pow_left₀ u0 ul 2)
  have y0 : 0 ≤ Y := by dsimp [Y]; exact mul_nonneg (sq_nonneg _) (den a c ha hc).1
  have y1 : Y ≤ 1 := by
    dsimp [Y]
    exact (mul_le_of_le_one_right (sq_nonneg _) (den a c ha hc).2).trans
      (pow_le_one₀ (add_nonneg u0 w0) span)
  have chord : 0 ≤ b^2+b*c+c^2 ∧ b^2+b*c+c^2 ≤ 3 := by
    have e := mul_le_mul hb.2 hc.2 hc.1 (by norm_num : (0:ℝ) ≤ 1)
    have b2 := pow_le_one₀ hb.1 hb.2 (n:=2)
    have c2 := pow_le_one₀ hc.1 hc.2 (n:=2)
    exact ⟨add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hb.1 hc.1)) (sq_nonneg _),
      by linarith only [e,b2,c2]⟩
  have cb : |b^3-c^3| ≤ 3*L := calc
    _ = |b-c| * (b^2+b*c+c^2) := by
      rw [show b^3-c^3=(b-c)*(b^2+b*c+c^2) by ring, abs_mul, abs_of_nonneg chord.1]
    _ ≤ L*3 := mul_le_mul bc chord.2 chord.1 L0
    _ = _ := by ring
  have f : a^3*w^2 ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ ha.1 ha.2) (sq_nonneg _) (pow_le_one₀ w0 wu)
  have b1 : |a^3*w^2*(b^3-c^3)| ≤ 3*L := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg ha.1 _) (sq_nonneg w))]
    exact (mul_le_of_le_one_left (abs_nonneg _) f).trans cb
  have b2 : |u*(u+2*w)*(a*c)^3| ≤ 2*L := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg u0 (by linarith only [u0,w0])) (den a c ha hc).1)]
    calc
      _ ≤ u*(u+2*w) := mul_le_of_le_one_right (mul_nonneg u0 (by linarith only [u0,w0]))
        (den a c ha hc).2
      _ ≤ L*2 := mul_le_mul ul (by linarith only [span,u0]) (by linarith only [u0,w0]) L0
      _ = _ := by ring
  have d : |W-Y| ≤ 5*L := by
    rw [show W-Y=a^3*w^2*(b^3-c^3) - u*(u+2*w)*(a*c)^3 by dsimp [W,Y]; ring]
    have h := abs_add_le (a^3*w^2*(b^3-c^3)) (-(u*(u+2*w)*(a*c)^3))
    rw [← sub_eq_add_neg, abs_neg] at h
    linarith only [h,b1,b2]
  have e : |W-X-Y| ≤ 6*L := by
    have h := abs_add_le (W-Y) (-X)
    rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg x0] at h
    rw [show W-X-Y=W-Y-X by ring]
    exact h.trans (by linarith only [d,xl])
  have e2 := pow_le_pow_left₀ (abs_nonneg _) e 2
  have xy : 0 ≤ X*Y ∧ X*Y ≤ L^2 :=
    ⟨mul_nonneg x0 y0, (mul_le_of_le_one_right x0 y1).trans xll⟩
  change |(W-X-Y)^2-4*X*Y| ≤ _
  rw [sq_abs] at e2
  exact abs_le.mpr ⟨by nlinarith only [xy.2,sq_nonneg (W-X-Y),sq_nonneg L],
    by nlinarith only [xy.1,e2,sq_nonneg L]⟩

theorem disc_thin {a b c u w S K L : ℝ} (sp : 0 < S) (kp : 0 < K)
    (ha : a ∈ Set.Icc 0 S) (hb : b ∈ Set.Icc 0 S) (hc : c ∈ Set.Icc 0 S)
    (u0 : 0 ≤ u) (w0 : 0 ≤ w) (span : u+w ≤ K) (L0 : 0 ≤ L)
    (ul : u ≤ L*K) (bc : |b-c| ≤ L*S) : |disc a b c u w| ≤ 40*L^2*S^12*K^4 := by
  have st {x : ℝ} (hx : x ∈ Set.Icc 0 S) : x/S ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 sp.le, (div_le_iff₀ sp).mpr (by simpa using hx.2)⟩
  have span' : u/K+w/K ≤ 1 := by rw [← add_div]; exact (div_le_iff₀ kp).mpr (by simpa using span)
  have bc' : |b/S-c/S| ≤ L := by
    rw [← sub_div, abs_div, abs_of_pos sp]
    exact (div_le_iff₀ sp).mpr bc
  have h := disc_thin_normal (st ha) (st hb) (st hc) (div_nonneg u0 kp.le)
    (div_nonneg w0 kp.le) span' L0 ((div_le_iff₀ kp).mpr ul) bc'
  have e := disc_scale S K (a/S) (b/S) (c/S) (u/K) (w/K)
  have restore (x y : ℝ) (yp : y ≠ 0) : y*(x/y)=x := by rw [mul_comm,div_mul_cancel₀ _ yp]
  rw [restore a S sp.ne',restore b S sp.ne',restore c S sp.ne',restore u K kp.ne',restore w K kp.ne'] at e
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S^12*K^4)]
  have t := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ S^12*K^4)
  linarith only [t]

private theorem box {g : Grid ℝ} (hg : SortedRootGrid g) (i k j l : I) :
    g i j^3+g k l^3=g i l^3+g k j^3 := by
  have e := hg.2.2.2.2
  linear_combination e i j+e k l-e i l-e k j

private theorem edge_bound {m x y : ℝ} (mp : 0 < m) (mx : m ≤ x) (xy : x ≤ y) :
    y-x ≤ (y^3-x^3)/(3*m^2) := by
  have mm : 3*m^2 ≤ y^2+x*y+x^2 := by
    have h : m ≤ y := mx.trans xy
    have a := pow_le_pow_left₀ mp.le mx 2
    have b := pow_le_pow_left₀ mp.le h 2
    have c := mul_le_mul mx h mp.le (mp.le.trans mx)
    nlinarith only [a,b,c]
  apply (le_div_iff₀ (by positivity : 0 < 3*m^2)).mpr
  calc
    _ ≤ (y-x)*(y^2+x*y+x^2) := mul_le_mul_of_nonneg_left mm (sub_nonneg.mpr xy)
    _ = _ := by ring

/-- All columns can use the same thin row pair, including when its span is
    comparable to the full span. The marked column can be any physical line. -/
theorem cross_axis_bound {g : Grid ℝ} (hg : SortedRootGrid g)
    {m Z : ℝ} (mp : 0 < m) (lo : ∀ i j, m ≤ g i j) (hi : ∀ i j, g i j ≤ Z)
    {j l : I} (jl : j < l) (p : I) :
    let H := g 0 l^3-g 0 j^3
    let T := g 2 0^3-g 0 0^3
    let V := min (g 1 0^3-g 0 0^3) (g 2 0^3-g 1 0^3)
    let L := V/T + 2*Z*V/(3*m^4)
    |axisDisc g j l p| ≤ 40*L^2*(H/(3*m^2))^12*(T/(3*m^2))^4 := by
  let H := g 0 l^3-g 0 j^3
  let T := g 2 0^3-g 0 0^3
  let S := H/(3*m^2)
  let K := T/(3*m^2)
  let V₀ := g 1 0^3-g 0 0^3
  let V₁ := g 2 0^3-g 1 0^3
  let V := min V₀ V₁
  let L := V/T + 2*Z*V/(3*m^4)
  let a := g 0 l-g 0 j
  let b := g 1 l-g 1 j
  let c := g 2 l-g 2 j
  let u := g 2 p-g 1 p
  let w := g 1 p-g 0 p
  change |disc a b c u w| ≤ 40*L^2*S^12*K^4
  have cubes : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have hp : 0 < H := sub_pos.mpr (cubes (hg.2.2.1 0 jl))
  have tp : 0 < T := sub_pos.mpr (cubes (hg.2.2.2.1 0 (by decide)))
  have sp : 0 < S := by dsimp [S]; positivity
  have kp : 0 < K := by dsimp [K]; positivity
  have v0 : 0 ≤ V := le_min (sub_nonneg.mpr (cubes (hg.2.2.2.1 0 (by decide))).le)
    (sub_nonneg.mpr (cubes (hg.2.2.2.1 0 (by decide))).le)
  have zp : 0 < Z := mp.trans_le ((lo 2 2).trans (hi 2 2))
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have pair (i : I) : g i l-g i j ∈ Set.Icc 0 S := by
    have ord := hg.2.2.1 i jl
    have d := edge_bound mp (lo i j) ord.le
    have e : g i l^3-g i j^3 = H := by dsimp [H]; linear_combination box hg 0 i j l
    rw [e] at d
    exact ⟨sub_nonneg.mpr ord.le,d⟩
  have edge {i k : I} (ik : i < k) : g k p-g i p ≤ (g k 0^3-g i 0^3)/(3*m^2) := by
    have h := edge_bound mp (lo i p) (hg.2.2.2.1 p ik).le
    have e : g k p^3-g i p^3=g k 0^3-g i 0^3 := by linear_combination box hg i k 0 p
    exact e ▸ h
  have weight {d : ℝ} (h : d ≤ V/(3*m^2)) : d ≤ L*K := by
    have e : V/(3*m^2) = (V/T)*K := by dsimp [K]; field_simp [tp.ne']
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) kp.le)
  have contrast {i k : I} (ik : i < k) (v : g k 0^3-g i 0^3 = V) :
      |(g i l-g i j)-(g k l-g k j)| ≤ L*S := by
    let E := (g i l-g i j)-(g k l-g k j)
    have h := WholeSquareWideEndpoint.contrast_band (hg.2.1 i j)
      (hg.2.2.1 i jl) (hg.2.2.2.1 j ik) (hg.2.2.2.1 l ik) (hg.2.2.1 k jl)
      (box hg i k j l)
    have eh : g i l^3-g i j^3 = H := by dsimp [H]; linear_combination box hg 0 i j l
    have ev : g k j^3-g i j^3 = V := by rw [← v]; linear_combination box hg i k 0 j
    dsimp at h
    rw [eh,ev] at h
    have gp := hg.2.1 i j
    have dp := hg.2.1 k l
    have e0 : 0 ≤ E := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*g i j*H*V).trans h.1)
      (by positivity)
    have n : (9*m^6)*E ≤ 2*Z*H*V := calc
      _ ≤ 9*(g i j)^6*E := by gcongr; exact lo i j
      _ ≤ 2*(g k l)*H*V := h.2
      _ ≤ _ := by gcongr; exact hi k l
    have n' : E ≤ (2*Z*V/(3*m^4))*S := calc
      _ ≤ (2*Z*H*V)/(9*m^6) := (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm E] using n)
      _ = _ := by dsimp [S]; field_simp [mp.ne']; ring
    change |E| ≤ _
    rw [abs_of_nonneg e0]
    exact n'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) sp.le)
  have uw : u+w ≤ K := by
    have e := edge (show (0:I)<2 by decide)
    dsimp [u,w,K,T]
    linarith only [e]
  have u0 : 0 ≤ u := sub_nonneg.mpr (hg.2.2.2.1 p (show (1:I)<2 by decide)).le
  have w0 : 0 ≤ w := sub_nonneg.mpr (hg.2.2.2.1 p (show (0:I)<1 by decide)).le
  rcases le_total V₀ V₁ with f | f
  · have eq : V₀ = V := (min_eq_left f).symm
    rw [disc_flip]
    have el := edge (show (0:I)<1 by decide)
    change w ≤ V₀/(3*m^2) at el
    rw [eq] at el
    exact disc_thin sp kp (pair 2) (pair 1) (pair 0) w0 u0 (by simpa only [add_comm] using uw) L0
      (weight el)
      (by rw [abs_sub_comm]; exact contrast (show (0:I)<1 by decide) eq)
  · have eq : V₁ = V := (min_eq_right f).symm
    exact disc_thin sp kp (pair 0) (pair 1) (pair 2) u0 w0 uw L0
      (weight (by have el := edge (show (1:I)<2 by decide); change u ≤ V₁/(3*m^2) at el; rwa [eq] at el))
      (contrast (show (1:I)<2 by decide) eq)

#print axioms first_disc
#print axioms disc_scale
#print axioms axis_scale
#print axioms disc_thin
#print axioms cross_axis_bound

private theorem transpose_sorted {g : Grid ℝ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => g j i) := by
  obtain ⟨inj,pos,row,col,add⟩ := hg
  refine ⟨fun _ _ _ _ e => ⟨(inj e).2,(inj e).1⟩,fun i j => pos j i,col,row,?_⟩
  intro i j
  simpa only [add_comm (g 0 i^3) (g j 0^3)] using add j i

/-- Both axes use the scale of the opposite axis's thinner gap. The menu may
    take all three pairs, or repeat pairs with all possible marked lines. -/
theorem coupled_product {n : ℕ} {g : Grid ℝ} (hg : SortedRootGrid g)
    {m Z : ℝ} (mp : 0 < m) (lo : ∀ i j, m ≤ g i j) (hi : ∀ i j, g i j ≤ Z)
    (j l p i k q : Fin n → I) (jl : ∀ t, j t < l t) (ik : ∀ t, i t < k t) :
    let f := fun a b => g b a
    let H := g 0 2^3-g 0 0^3
    let V := g 2 0^3-g 0 0^3
    let h := min (g 0 1^3-g 0 0^3) (g 0 2^3-g 0 1^3)
    let v := min (g 1 0^3-g 0 0^3) (g 2 0^3-g 1 0^3)
    let Lh := h/H+2*Z*h/(3*m^4)
    let Lv := v/V+2*Z*v/(3*m^4)
    let S := H/(3*m^2)
    let K := V/(3*m^2)
    (∏ t, |axisDisc g (j t) (l t) (p t)|)*(∏ t, |axisDisc f (i t) (k t) (q t)|) ≤
      (40*Lv^2*S^12*K^4)^n*(40*Lh^2*K^12*S^4)^n := by
  let f : Grid ℝ := fun a b => g b a
  let H := g 0 2^3-g 0 0^3
  let V := g 2 0^3-g 0 0^3
  let h := min (g 0 1^3-g 0 0^3) (g 0 2^3-g 0 1^3)
  let v := min (g 1 0^3-g 0 0^3) (g 2 0^3-g 1 0^3)
  let Lh := h/H+2*Z*h/(3*m^4)
  let Lv := v/V+2*Z*v/(3*m^4)
  let S := H/(3*m^2)
  let K := V/(3*m^2)
  change (∏ t, |axisDisc g (j t) (l t) (p t)|)*(∏ t, |axisDisc f (i t) (k t) (q t)|) ≤ _
  have fsort := transpose_sorted hg
  have cubes : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have sp : 0 ≤ S := div_nonneg (sub_nonneg.mpr (cubes (hg.2.2.1 0 (by decide))).le) (by positivity)
  have kp : 0 ≤ K := div_nonneg (sub_nonneg.mpr (cubes (hg.2.2.2.1 0 (by decide))).le) (by positivity)
  have span {x : Grid ℝ} (hx : SortedRootGrid x) (a b : I) (ab : a < b) :
      0 ≤ (x 0 b^3-x 0 a^3)/(3*m^2) ∧
      (x 0 b^3-x 0 a^3)/(3*m^2) ≤ (x 0 2^3-x 0 0^3)/(3*m^2) := by
    have a0 : x 0 0^3 ≤ x 0 a^3 := cubes.monotone ((hx.2.2.1 0).monotone (Fin.zero_le a))
    have b2 : x 0 b^3 ≤ x 0 2^3 := cubes.monotone ((hx.2.2.1 0).monotone (Fin.le_last b))
    exact ⟨div_nonneg (sub_nonneg.mpr (cubes (hx.2.2.1 0 ab)).le) (by positivity),
      div_le_div_of_nonneg_right (by linarith only [a0,b2]) (by positivity)⟩
  have horizontal (t : Fin n) : |axisDisc g (j t) (l t) (p t)| ≤ 40*Lv^2*S^12*K^4 := by
    have e := cross_axis_bound hg mp lo hi (jl t) (p t)
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (span hg _ _ (jl t)).1 (span hg _ _ (jl t)).2 12) (by positivity))
      (pow_nonneg kp _))
  have vertical (t : Fin n) : |axisDisc f (i t) (k t) (q t)| ≤ 40*Lh^2*K^12*S^4 := by
    have e := cross_axis_bound fsort mp (fun a b => lo b a) (fun a b => hi b a) (ik t) (q t)
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (span fsort _ _ (ik t)).1 (span fsort _ _ (ik t)).2 12) (by positivity))
      (pow_nonneg sp _))
  have a : (∏ t, |axisDisc g (j t) (l t) (p t)|) ≤ (40*Lv^2*S^12*K^4)^n := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => 40*Lv^2*S^12*K^4)
      (fun _ _ => abs_nonneg _) (fun t _ => horizontal t)
  have b : (∏ t, |axisDisc f (i t) (k t) (q t)|) ≤ (40*Lh^2*K^12*S^4)^n := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (g := fun _ : Fin n => 40*Lh^2*K^12*S^4)
      (fun _ _ => abs_nonneg _) (fun t _ => vertical t)
  exact mul_le_mul a b (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

#print axioms coupled_product

end OMA.SemiMagicCubes.WholeSquareHeronCoupling
