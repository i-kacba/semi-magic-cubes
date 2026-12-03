import WholeSquareSecantArea
import PrimitiveRootGrid
import RationalGapDenominator

/-! A primitive height cap in terms of the first row span in common horizontal
step units. The scale bound comes from the same secant determinants as the
real comparison. -/
namespace OMA.SemiMagicCubes.WholeSquareArchimedeanCap

open ResearchClaims PrimitiveRoots WholeSquareSecantArea

def Steps (g : Grid ℤ) (d : ℤ) (u v : Fin 3 → ℤ) : Prop :=
  ∀ i, g i 1 = g i 0+d*u i ∧ g i 2 = g i 1+d*v i

def cross (u v : Fin 3 → ℤ) (i k : Fin 3) : ℤ :=
  u i*v k-u k*v i

private theorem cross_flip (u v : Fin 3 → ℤ) (i k : Fin 3) :
    cross u v i k = -cross u v k i := by
  unfold cross
  ring

private theorem step_decreases {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i<k) (jl : j<l) :
    g k l-g k j < g i l-g i j := by
  have h := mixed_difference_pos (g i j) (g i l) (g k j) (g k l) (hg.2.1 i j)
    (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
    (by linarith only [AxialSearch.rectangle hg i k j l])
  linarith only [h]

private theorem area_scale {g : Grid ℤ} {d : ℤ} {u v : Fin 3 → ℤ}
    (steps : Steps g d u v) (i k : Fin 3) :
    area (g i) (g k) = d^2*cross u v i k := by
  have h (r : Fin 3) : g r 1-g r 0=d*u r ∧ g r 2-g r 1=d*v r := by
    obtain ⟨hu,hv⟩ := steps r
    exact ⟨by linarith only [hu],by linarith only [hv]⟩
  rw [area,(h i).1,(h i).2,(h k).1,(h k).2]
  unfold cross
  ring

private theorem area_comparison {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k : Fin 3} (ik : i<k) :
    0 < area (g i) (g k) ∧
      area (g i) (g k)*(g k 2)^2 <
        (g i 1-g i 0)*(g i 2-g i 1)*((g i 2)^2-(g i 0)^2) := by
  have cub := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  obtain ⟨pos,_,upper⟩ := secant_area (hg.2.2.1 i) (hg.2.2.1 k) (hg.2.1 i 0)
    (hg.2.1 k 0) (sub_pos.mpr (cub (hg.2.2.2.1 0 ik))) (fun j => by
      linarith only [AxialSearch.rectangle hg i k 0 j])
  exact ⟨pos,upper⟩

theorem cross_pos {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : ℤ} {u v : Fin 3 → ℤ} (steps : Steps g d u v) {i k : Fin 3} (ik : i<k) :
    0 < cross u v i k := by
  have pos := (area_comparison hg ik).1
  rw [area_scale steps] at pos
  exact pos_of_mul_pos_right pos (sq_nonneg d)

private def tail (a r w d : ℤ) : ℤ :=
  3*a*((r+w)^2-r^2)+d*((r+w)^3-r^3)

private theorem gap_expand (a r w d : ℤ) :
    (a+d*(r+w))^3-(a+d*r)^3 = d*(3*w*a^2+d*tail a r w d) := by
  unfold tail
  ring

private theorem step_relation {d a b r s u v : ℤ} (hd : d≠0)
    (gap : (a+d*(r+u))^3-(a+d*r)^3=(b+d*(s+v))^3-(b+d*s)^3) :
    d ∣ u*a^2-v*b^2 := by
  rw [gap_expand,gap_expand] at gap
  have eq := mul_left_cancel₀ hd gap
  have rel : 3*(u*a^2-v*b^2) = d*(tail b s v d-tail a r u d) := by
    linear_combination eq
  by_cases h : (3:ℤ) ∣ d
  · obtain ⟨k,hk⟩ := h
    let t := b*((s+v)^2-s^2)-a*((r+u)^2-r^2) +
      k*((s+v)^3-s^3-((r+u)^3-r^3))
    have et : tail b s v d-tail a r u d = 3*t := by
      dsimp [t,tail]
      rw [hk]
      ring
    rw [et] at rel
    exact ⟨t,by linarith only [rel]⟩
  · have cop := (Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr h
    exact cop.symm.dvd_of_dvd_mul_left ⟨_,rel⟩

private theorem cross_dvd_at_base {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : ℤ} (hd : d≠0) {u v : Fin 3 → ℤ} (steps : Steps g d u v) (i k : Fin 3) :
    d ∣ cross u v i k*(g i 0)^2 := by
  have cell (r : Fin 3) : g r 2=g r 0+d*(u r+v r) := by
    rw [(steps r).2,(steps r).1,mul_add,add_assoc]
  have a : d ∣ u i*(g i 0)^2-u k*(g k 0)^2 := by
    apply step_relation (r := 0) (s := 0) hd
    simp only [zero_add,mul_zero,add_zero,← (steps i).1,← (steps k).1]
    linarith only [AxialSearch.rectangle hg i k 0 1]
  have b : d ∣ v i*(g i 0)^2-v k*(g k 0)^2 := by
    apply step_relation (r := u i) (s := u k) hd
    rw [← cell i,← cell k,← (steps i).1,← (steps k).1]
    linarith only [AxialSearch.rectangle hg i k 1 2]
  rw [show cross u v i k*(g i 0)^2 =
    (u i*(g i 0)^2-u k*(g k 0)^2)*v k -
      (v i*(g i 0)^2-v k*(g k 0)^2)*u k by unfold cross; ring]
  exact dvd_sub (a.mul_right _) (b.mul_right _)

private theorem gcd_charge {d T a b : ℤ} (ha : d ∣ T*a) (hb : d ∣ T*b) :
    d ∣ T*(Int.gcd a b : ℤ) := by
  rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc]
  exact dvd_add (ha.mul_right _) (hb.mul_right _)

private theorem primitive_clear {g : Grid ℤ} (prim : Primitive g)
    {d T : ℤ} {u v : Fin 3 → ℤ} (steps : Steps g d u v)
    (atBase : ∀ i, d ∣ T*(g i 0)^2) : d ∣ T := by
  let a := (g 0 0)^2
  let b := (g 1 0)^2
  let c := (g 2 0)^2
  let Q : ℤ := Int.gcd b c
  let R : ℤ := Int.gcd a Q
  have cop : IsCoprime d R := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro p hp pd pr
    have pq := pr.trans (Int.gcd_dvd_right a Q)
    have ha := pr.trans (Int.gcd_dvd_left a Q)
    have hb := pq.trans (Int.gcd_dvd_left b c)
    have hc := pq.trans (Int.gcd_dvd_right b c)
    have bases (i : Fin 3) : (p : ℤ) ∣ g i 0 := by
      apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    apply prim p hp
    intro i j
    have h₀ := bases i
    have h₁ : (p : ℤ) ∣ g i 1 := (steps i).1 ▸ dvd_add h₀ (pd.mul_right _)
    have h₂ : (p : ℤ) ∣ g i 2 := (steps i).2 ▸ dvd_add h₁ (pd.mul_right _)
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  exact cop.dvd_of_dvd_mul_right (gcd_charge (atBase 0) (gcd_charge (atBase 1) (atBase 2)))

/-- Two secant determinants through a common row bound the scale. This works
with any choice of the common row, including when a determinant is signed. -/
theorem scale_dvd_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d : ℤ} (hd : d≠0) {u v : Fin 3 → ℤ} (steps : Steps g d u v)
    {i j k : Fin 3} (rows : ∀ r, r=i ∨ r=j ∨ r=k) :
    d ∣ cross u v i j*cross u v i k := by
  apply primitive_clear prim steps
  have base (a b : Fin 3) : d ∣ cross u v a b*(g b 0)^2 := by
    rw [cross_flip u v a b, neg_mul, dvd_neg]
    exact cross_dvd_at_base hg hd steps b a
  intro r
  rcases rows r with he | he | he
  · rw [he, show cross u v i j*cross u v i k*(g i 0)^2 =
      (cross u v i j*(g i 0)^2)*cross u v i k by ring]
    exact (cross_dvd_at_base hg hd steps i j).mul_right _
  · rw [he, show cross u v i j*cross u v i k*(g j 0)^2 =
      (cross u v i j*(g j 0)^2)*cross u v i k by ring]
    exact (base i j).mul_right _
  · rw [he, show cross u v i j*cross u v i k*(g k 0)^2 =
      (cross u v i k*(g k 0)^2)*cross u v i j by ring]
    exact (base i k).mul_right _

theorem height_cross {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (steps : Steps g d u v) :
    2*g 2 2 < min (cross u v 0 1) (cross u v 1 2)*(u 0+v 0)^3 := by
  let C := cross u v 0 2
  let B := u 0+v 0
  let a := g 0 0
  let b := g 0 2
  let Z := g 2 2
  have hp : 0 < C := cross_pos hg steps (by decide)
  have zp : 0 < Z := hg.2.1 2 2
  have aa : 0 < a := hg.2.1 0 0
  have bb : 0 < b := hg.2.1 0 2
  have ab : a < b := hg.2.2.1 0 (by decide)
  have bz : b < Z := hg.2.2.2.1 2 (by decide)
  have w : b-a=d*B := by
    dsimp [a,b,B]
    linarith only [(steps 0).1,(steps 0).2]
  have bp : 0 < B := pos_of_mul_pos_right (w ▸ sub_pos.mpr ab) hd.le
  have ustep : g 0 1-g 0 0=d*u 0 := by linarith only [(steps 0).1]
  have vstep : g 0 2-g 0 1=d*v 0 := by linarith only [(steps 0).2]
  have area := (area_comparison hg (by decide : (0 : Fin 3)<2)).2
  rw [area_scale steps,ustep,vstep] at area
  change d^2*C*Z^2 < (d*u 0)*(d*v 0)*(b^2-a^2) at area
  have e : b^2-a^2=d*B*(b+a) := by
    calc
      _ = (b-a)*(b+a) := by ring
      _ = _ := by rw [w]
  have sec : C*Z^2 < u 0*v 0*(d*B*(b+a)) := by
    apply (mul_lt_mul_iff_right₀ (pow_pos hd 2)).mp
    rw [e] at area
    nlinarith only [area]
  have four : 4*(u 0*v 0) ≤ B^2 := by
    dsimp [B]
    nlinarith only [sq_nonneg (u 0-v 0)]
  have mult : 4*(C*Z^2) < d*B^3*(2*Z) := calc
    _ < (4*(u 0*v 0))*(d*B*(b+a)) := by
      nlinarith only [mul_lt_mul_of_pos_left sec (by decide : (0 : ℤ)<4)]
    _ ≤ B^2*(d*B*(b+a)) := mul_le_mul_of_nonneg_right four (by positivity)
    _ = d*B^3*(b+a) := by ring
    _ < _ := mul_lt_mul_of_pos_left (by linarith only [ab,bz]) (by positivity)
  have s : 2*C*Z < d*B^3 := by
    apply (mul_lt_mul_iff_right₀ (show 0<2*Z by positivity)).mp
    nlinarith only [mult]
  have dv₁ : d ∣ cross u v 0 1*C := by
    apply scale_dvd_product hg prim hd.ne' steps
    intro r
    fin_cases r <;> decide
  have dv₂ : d ∣ cross u v 1 2*C := by
    have h := scale_dvd_product hg prim hd.ne' steps
      (i := 2) (j := 0) (k := 1) (by intro r; fin_cases r <;> decide)
    rw [cross_flip u v 2 0,cross_flip u v 2 1] at h
    simpa only [neg_mul_neg,mul_comm (cross u v 0 2),C] using h
  have upper {E : ℤ} (ep : 0<E) (dv : d∣E*C) :
      2*Z < E*B^3 := by
    have bound := Int.le_of_dvd (mul_pos ep hp) dv
    have finish := s.trans_le (mul_le_mul_of_nonneg_right bound (by positivity : 0≤B^3))
    apply (mul_lt_mul_iff_right₀ hp).mp
    nlinarith only [finish]
  rcases le_total (cross u v 0 1) (cross u v 1 2) with h | h
  · rw [min_eq_left h]
    exact upper (cross_pos hg steps (by decide)) dv₁
  · rw [min_eq_right h]
    exact upper (cross_pos hg steps (by decide)) dv₂

private theorem step_orders {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (steps : Steps g d u v) :
    (∀ i, 0<u i ∧ 0<v i) ∧ StrictAnti u ∧ StrictAnti v := by
  have pos (i : Fin 3) {f : Fin 3 → ℤ} {j l : Fin 3} (jl : j<l)
      (e : g i l = g i j+d*f i) : 0 < f i := by
    have h := hg.2.2.1 i jl
    rw [e] at h
    exact pos_of_mul_pos_right (by linarith only [h]) hd.le
  have dec {f : Fin 3 → ℤ} {j l : Fin 3} (jl : j<l)
      (e : ∀ i, g i l = g i j+d*f i) : StrictAnti f := by
    intro i k ik
    apply (mul_lt_mul_iff_right₀ hd).mp
    have h := step_decreases hg ik jl
    rw [e i,e k] at h
    nlinarith only [h]
  exact ⟨fun i => ⟨pos i (by decide) (steps i).1,pos i (by decide) (steps i).2⟩,
    dec (by decide) (fun i => (steps i).1),dec (by decide) (fun i => (steps i).2)⟩

/-- The first row has span `d * (u 0 + v 0)`. Bounding the latter factor
alone gives an absolute height cutoff on primitive grids. -/
theorem height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (steps : Steps g d u v) :
    16*g 2 2 < (u 0+v 0)^5 := by
  obtain ⟨pos,du,dv⟩ := step_orders hg hd steps
  have c₁ : cross u v 0 1 ≤ v 0*(u 0-u 1) := by
    unfold cross
    nlinarith only [mul_le_mul_of_nonneg_left (dv (by decide : (0:Fin 3)<1)).le (pos 0).1.le]
  have c₂ : cross u v 1 2 ≤ v 0*(u 1-u 2) := calc
    _ ≤ v 1*(u 1-u 2) := by
      unfold cross
      nlinarith only [mul_le_mul_of_nonneg_left (dv (by decide : (1:Fin 3)<2)).le (pos 1).1.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (dv (by decide : (0:Fin 3)<1)).le
      (sub_nonneg.mpr (du (by decide : (1:Fin 3)<2)).le)
  let E := min (cross u v 0 1) (cross u v 1 2)
  have c : 8*E ≤ (u 0+v 0)^2 := by
    have l : E ≤ cross u v 0 1 := min_le_left _ _
    have r : E ≤ cross u v 1 2 := min_le_right _ _
    nlinarith only [l,r,c₁,c₂,sq_nonneg (u 0-v 0),mul_pos (pos 0).2 (pos 2).1]
  have h := height_cross hg prim hd steps
  have hu := mul_le_mul_of_nonneg_right c
    (show 0 ≤ (u 0+v 0)^3 from pow_nonneg (add_pos (pos 0).1 (pos 0).2).le 3)
  change 2*g 2 2 < E*(u 0+v 0)^3 at h
  nlinarith only [h,hu]

/-- Widths through eight are incompatible with primitive scale divisibility
and the mixed difference divisible by six. -/
theorem span_at_least_nine {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (steps : Steps g d u v) :
    9 ≤ u 0+v 0 := by
  by_contra! hsmall
  obtain ⟨pos,du,dv⟩ := step_orders hg hd steps
  have u01 := du (by decide : (0:Fin 3)<1)
  have u12 := du (by decide : (1:Fin 3)<2)
  have v01 := dv (by decide : (0:Fin 3)<1)
  have v12 := dv (by decide : (1:Fin 3)<2)
  have u2 := (pos 2).1
  have v2 := (pos 2).2
  have c01 := cross_pos hg steps (by decide : (0:Fin 3)<1)
  have c12 := cross_pos hg steps (by decide : (1:Fin 3)<2)
  have dvd := scale_dvd_product hg prim hd.ne' steps
    (i := 1) (j := 0) (k := 2) (by intro r; fin_cases r <;> decide)
  have six {f : Fin 3 → ℤ} {j l : Fin 3}
      (hz : ∀ i, g i l = g i j+d*f i) (one : f 0-f 1=1) : 6 ∣ d := by
    have h := six_dvd_mixed_difference (g 0 j) (g 0 l) (g 1 j) (g 1 l)
      (by linarith only [AxialSearch.rectangle hg 0 1 j l])
    have e : g 0 l+g 1 j-g 0 j-g 1 l=d := by
      rw [hz 0,hz 1]
      linear_combination d*one
    exact e ▸ h
  have finish {n : ℤ} (hn : 0<n) (small : n<6) (h₁ : d∣n) (h₂ : 6∣d) : False :=
    (Int.le_of_dvd hd h₂).not_gt (lt_of_le_of_lt (Int.le_of_dvd hn h₁) small)
  unfold cross at c01 c12
  have cases : u 0=3 ∨ v 0=3 ∨ (u 0=4 ∧ v 0=4) := by omega
  rcases cases with h | h | ⟨hu₀,hv₀⟩
  · have hu₁ : u 1=2 := by omega
    have hu₂ : u 2=1 := by omega
    rw [h,hu₁] at c01
    rw [hu₁,hu₂] at c12
    have six' := six (fun i => (steps i).1) (by omega)
    have vv : (v 0=4 ∧ v 1=3 ∧ v 2=2) ∨ (v 0=5 ∧ v 1=4 ∧ v 2=3) := by omega
    rcases vv with ⟨v₀,v₁,v₂⟩ | ⟨v₀,v₁,v₂⟩ <;>
      norm_num [cross,h,hu₁,hu₂,v₀,v₁,v₂] at dvd
    · exact finish (n := 1) (by decide) (by decide) dvd six'
    · exact finish (n := 4) (by decide) (by decide) dvd six'
  · have hv₁ : v 1=2 := by omega
    have hv₂ : v 2=1 := by omega
    rw [h,hv₁] at c01
    rw [hv₁,hv₂] at c12
    have hu₀ : u 0=5 := by omega
    have hu₁ : u 1=3 := by omega
    have hu₂ : u 2=1 := by omega
    norm_num [cross,h,hv₁,hv₂,hu₀,hu₁,hu₂] at dvd
    exact finish (n := 1) (by decide) (by decide) dvd (six (fun i => (steps i).2) (by omega))
  · rw [hu₀,hv₀] at c01
    have hu₁ : u 1=2 := by omega
    have hv₁ : v 1=3 := by omega
    rw [hu₁,hv₁] at c12
    have hu₂ : u 2=1 := by omega
    have hv₂ : v 2=2 := by omega
    norm_num [cross,hu₀,hu₁,hu₂,hv₀,hv₁,hv₂] at dvd
    exact finish (n := 4) (by decide) (by decide) dvd (six (fun i => (steps i).2) (by omega))

private theorem steps_of_dvd {g : Grid ℤ} {d : ℤ}
    (adj : ∀ i, d∣g i 1-g i 0 ∧ d∣g i 2-g i 1) :
    ∃ u v, Steps g d u v := by
  let u (i : Fin 3) := (g i 1-g i 0)/d
  let v (i : Fin 3) := (g i 2-g i 1)/d
  refine ⟨u,v,fun i => ⟨?_,?_⟩⟩
  · have e := Int.ediv_mul_cancel (adj i).1
    dsimp [u]
    linarith only [e]
  · have e := Int.ediv_mul_cancel (adj i).2
    dsimp [v]
    linarith only [e]

theorem height_of_span {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {B d : ℤ} (hd : 0<d) (adj : ∀ i, d∣g i 1-g i 0 ∧ d∣g i 2-g i 1)
    (small : g 0 2-g 0 0 ≤ d*B) : 16*g 2 2 < B^5 := by
  obtain ⟨u,v,steps⟩ := steps_of_dvd adj
  have sum : g 0 2-g 0 0=d*(u 0+v 0) := by linarith only [(steps 0).1,(steps 0).2]
  rw [sum] at small
  have h := (mul_le_mul_iff_right₀ hd).mp small
  have b := pow_le_pow_left₀ (by have := span_at_least_nine hg prim hd steps; omega) h 5
  nlinarith only [height hg prim hd steps,b]

/-- In both axes, a bound in common step units cuts off the primitive height.
For unbounded-height families both normalized spans must escape every fixed box. -/
theorem dichotomy {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {B d e : ℤ} (hd : 0<d) (he : 0<e)
    (row : ∀ i, d∣g i 1-g i 0 ∧ d∣g i 2-g i 1)
    (col : ∀ j, e∣g 1 j-g 0 j ∧ e∣g 2 j-g 1 j) :
    16*g 2 2 < B^5 ∨ (d*B < g 0 2-g 0 0 ∧ e*B < g 2 0-g 0 0) := by
  by_cases hs : g 0 2-g 0 0 ≤ d*B
  · exact Or.inl (height_of_span hg prim hd row hs)
  by_cases ht : g 2 0-g 0 0 ≤ e*B
  · have prim' : Primitive (fun i j => g j i) := by
      intro p hp h
      exact prim p hp (fun i j => h j i)
    exact Or.inl (height_of_span (AxialSearch.transpose_grid hg) prim' he col ht)
  exact Or.inr ⟨lt_of_not_ge hs,lt_of_not_ge ht⟩

#print axioms cross_pos
#print axioms scale_dvd_product
#print axioms height_cross
#print axioms height
#print axioms span_at_least_nine
#print axioms height_of_span
#print axioms dichotomy

end OMA.SemiMagicCubes.WholeSquareArchimedeanCap
