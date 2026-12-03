import CubeRectangle
import AxialGapSearch

/-! Finite divisor parameters for ordered rectangles of positive integral cubes. -/
namespace OMA.SemiMagicCubes.PerpendicularDivisors

/-- If the two shorter edge increments are bounded by K, the positive mixed
difference m is less than 3K, at any height of the least root. -/
theorem mixed_lt_three_mul {a u w m K : ℤ} (ha : 0 < a) (hu : 0 < u) (hw : 0 < w)
    (hm : 0 < m) (huK : u ≤ K) (hwK : w ≤ K)
    (cub : a^3+(a+u+w+m)^3=(a+u+m)^3+(a+w+m)^3) : m < 3*K := by
  by_contra! large
  have hK : 0 ≤ K := by omega
  have two : 2*u*w ≤ m^2 := calc
    2*u*w ≤ 2*K*K := by gcongr
    _ ≤ (3*K)^2 := by nlinarith [sq_nonneg K]
    _ ≤ m^2 := by gcongr
  have cubebound : 3*u*w*(2*m+u+w) ≤ m^3 := calc
    3*u*w*(2*m+u+w) ≤ 3*K*K*(3*m) := by gcongr; omega
    _ = (3*K)^2*m := by ring
    _ ≤ m^2*m := by gcongr
    _ = m^3 := by ring
  have eq : 3*m*a^2 + 3*a*(m^2-2*u*w) +
      (m^3-3*u*w*(2*m+u+w)) = 0 := by linear_combination -cub
  have pos : 0 < 3*m*a^2 := by positivity
  linarith only [eq, pos, cubebound, mul_nonneg (show 0 ≤ 3*a by omega) (sub_nonneg.mpr two)]

/-- The parameter z is the sum of the least and greatest roots. -/
def divisorTarget (t l : ℤ) := 3*t*(l^2+12*t^2)

/-- A divisor and a span square give the exact cube identity in both directions.
The roots in reading order are a, a+u+6t, a+u+l+6t and a+2u+l+6t. -/
theorem divisor_iff {a u l t : ℤ} (hz : 2*a+2*u+l+6*t ≠ 0) :
    let z := 2*a+2*u+l+6*t
    let L := 2*u+l+6*t
    a^3+(a+L)^3=(a+u+6*t)^3+(a+u+l+6*t)^3 ↔
      z ∣ divisorTarget t l ∧ L^2=l^2+(6*t)^2+6*t*z+2*(divisorTarget t l/z) := by
  dsimp only
  let z := 2*a+2*u+l+6*t
  let L := 2*u+l+6*t
  let q := 2*u*(u+l)+3*t*(2*u+l)-6*t*a-18*t^2
  have key : 3*(z*q-divisorTarget t l) =
      2*(a^3+(a+L)^3-(a+u+6*t)^3-(a+u+l+6*t)^3) := by
    dsimp [z,L,q,divisorTarget]; ring
  have span : L^2=l^2+(6*t)^2+6*t*z+2*q := by dsimp [L,z,q]; ring
  change _ ↔ z ∣ divisorTarget t l ∧ L^2=l^2+(6*t)^2+6*t*z+2*(divisorTarget t l/z)
  constructor
  · intro h
    have hq : divisorTarget t l=z*q := by dsimp only [L] at key; omega
    refine ⟨⟨q,hq⟩,?_⟩
    rw [hq, Int.mul_ediv_cancel_left q (show z ≠ 0 from hz)]
    exact span
  · rintro ⟨dvd,hspan⟩
    have same : divisorTarget t l/z=q := by linarith only [hspan,span]
    have prod := Int.ediv_mul_cancel dvd
    rw [same,mul_comm] at prod
    rw [prod,sub_self,mul_zero] at key
    dsimp only [L] at key
    omega

/-- Every positive ordered rectangle with the two short steps at most K occurs
in the finite divisor search. The last two equalities recover the least root
and the short horizontal increment without dividing until parity has been checked. -/
theorem rectangle_parameters {a b c d K : ℤ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hK : d-b ≤ K) (cub : a^3+d^3=b^3+c^3) :
    ∃ t l z L : ℤ, 0<t ∧ 2*t<K ∧ 0<l ∧ l<K ∧ 0<z ∧ 0<L ∧
      z ∣ divisorTarget t l ∧ L^2=l^2+(6*t)^2+6*t*z+2*(divisorTarget t l/z) ∧
      2*a=z-L ∧ 2*(d-c)=L-l-6*t ∧ c-b=l ∧ b+c-a-d=6*t := by
  obtain ⟨t,ht⟩ := six_dvd_mixed_difference a b c d cub
  have hm := mixed_difference_pos a b c d ha hab (lt_trans hab hbc) cub
  let u := d-c
  let l := c-b
  have hd : a+u+(u+l)+6*t=d := by dsimp [u,l]; omega
  have hb : a+u+6*t=b := by dsimp [u]; omega
  have hc : a+(u+l)+6*t=c := by dsimp [u,l]; omega
  have H : a^3+(a+u+(u+l)+6*t)^3=(a+u+6*t)^3+(a+(u+l)+6*t)^3 := by
    simpa only [hd,hb,hc] using cub
  have bound := mixed_lt_three_mul ha (u := u) (w := u+l) (m := 6*t) (K := K)
    (by dsimp [u]; omega) (by dsimp [u,l]; omega) (by omega)
    (by dsimp [u]; omega) (by dsimp [u,l]; omega) H
  have Hz : 0 < 2*a+2*u+l+6*t := by dsimp [u,l]; omega
  have sum : a+(2*u+l+6*t)=d := by dsimp [u,l]; omega
  have h := (divisor_iff (a := a) (u := u) (l := l) (t := t) Hz.ne').mp
    (by rw [sum,hb,show a+u+l+6*t=c by omega]; exact cub)
  exact ⟨t,l,2*a+2*u+l+6*t,2*u+l+6*t,by omega,by omega,by dsimp [l]; omega,by dsimp [l]; omega,Hz,
    by dsimp [u,l]; omega,h.1,h.2,by omega,by dsimp [u]; omega,rfl,ht⟩

/-- The sum of the extreme roots grows at most quadratically with a common
bound on the two short steps. No upper bound on the starting height is assumed. -/
theorem height_of_short_steps {a b c d K : ℤ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hK : d-b ≤ K) (cub : a^3+d^3=b^3+c^3) :
    3*(a+d) < 2*K^2+12*K := by
  obtain ⟨t,l,z,L,ht,_,hl,_,hz,_,dvd,span,hA,hU,hℓ,hm⟩ :=
    rectangle_parameters ha hab hbc hcd hK cub
  let u := d-c
  let w := d-b
  have hu : 0<u := by dsimp [u]; omega
  have hw : 0<w := by dsimp [w]; omega
  have huK : u ≤ K := by dsimp [u]; omega
  have hwK : w ≤ K := hK
  have diff : l=w-u := by dsimp [w,u]; omega
  have span_eq : L=u+w+6*t := by dsimp [w,u]; omega
  have height : z=a+d := by omega
  have np : 0 < divisorTarget t l := by unfold divisorTarget; positivity
  have qp := Int.ediv_pos_of_pos_of_dvd np hz.le dvd
  rw [diff, span_eq] at span
  rw [diff] at qp
  have upper : 3*t*z < 2*u*w+6*t*(u+w) := by nlinarith only [span,qp]
  have prod : 2*u*w ≤ 2*K*K := by gcongr; omega
  have scal : 2*K^2 ≤ t*(2*K^2) := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) (show 0 ≤ 2*K^2 by positivity)
  have lin : 6*t*(u+w) ≤ 6*t*(K+K) := by gcongr
  have h : t*(3*z) < t*(2*K^2+12*K) := by linarith only [upper,prod,scal,lin]
  rw [← height]
  exact lt_of_mul_lt_mul_left h (by omega)

/-- The finite search checks a divisor, a span square, and two parity conditions.
The remaining inequalities impose positivity, strict ordering, and the step bound. -/
def Admissible (K t l z L : ℤ) : Prop :=
  0<t ∧ 2*t<K ∧ 0<l ∧ l<K ∧ l+6*t<L ∧ L<z ∧ L+l-6*t≤2*K ∧
  2 ∣ z-L ∧ 2 ∣ L-l-6*t ∧ z ∣ divisorTarget t l ∧
  L^2=l^2+(6*t)^2+6*t*z+2*(divisorTarget t l/z)

/-- Bounded perpendicular steps give an exact finite search at unrestricted root height.
Every admissible divisor and span reconstructs an ordered positive rectangle. -/
theorem admissible_iff {K t l z L : ℤ} :
    Admissible K t l z L ↔ ∃ a b c d : ℤ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d-b≤K ∧
      a^3+d^3=b^3+c^3 ∧ b+c-a-d=6*t ∧ c-b=l ∧ a+d=z ∧ d-a=L := by
  constructor
  · rintro ⟨ht,_,hl,_,hs,hz,hK,⟨a,ha⟩,⟨u,hu⟩,dvd,span⟩
    have hL : 2*u+l+6*t=L := by omega
    have hZ : 2*a+2*u+l+6*t=z := by omega
    have nz : 2*a+2*u+l+6*t ≠ 0 := by omega
    have cub := (divisor_iff (a := a) (u := u) (l := l) (t := t) nz).mpr
      (by simpa only [hZ,hL] using And.intro dvd span)
    exact ⟨a,a+u+6*t,a+u+l+6*t,a+(2*u+l+6*t),by omega,by omega,by omega,
      by omega,by omega,cub,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,d,ha,hab,hbc,hcd,hK,cub,hm,hℓ,hs,hd⟩
    obtain ⟨t',l',z',L',ht',htK,hl',hlK,_,_,dvd,span,base,edge,hl,hm'⟩ :=
      rectangle_parameters ha hab hbc hcd hK cub
    have et : t'=t := by omega
    have el : l'=l := by omega
    have eL : L'=L := by omega
    have ez : z'=z := by omega
    rw [et] at ht' htK dvd span
    rw [el] at hl' hlK dvd span
    rw [ez] at dvd span
    rw [eL] at span
    exact ⟨ht',htK,hl',hlK,by omega,by omega,by omega,⟨a,by omega⟩,
      ⟨d-c,by omega⟩,dvd,span⟩

/-- One horizontal and one vertical cube gap bound the sixth power of the
largest root. Both gaps may come from a rectangle disjoint from that cell. -/
theorem max_root_sixth_of_two_gaps {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i<k) (hjl : j<l) :
    (g 2 2)^6 < 2*((g k l^3-g k j^3)^3+(g k l^3-g i l^3)^3) := by
  let X := g 2 l
  let Y := g k 2
  let Z := g 2 2
  let H := g k l^3-g k j^3
  let V := g k l^3-g i l^3
  have hx : 0<X := hg.2.1 2 l
  have hy : 0<Y := hg.2.1 k 2
  have hz : 0<Z := hg.2.1 2 2
  have hX : X^2 < H := by
    dsimp only [X,H]
    linarith only [AxialSearch.square_lt_cube_gap (hg.2.1 2 j) (hg.2.2.1 2 hjl),
      AxialSearch.rectangle hg k 2 j l]
  have hY : Y^2 < V := by
    dsimp only [Y,V]
    linarith only [AxialSearch.square_lt_cube_gap (hg.2.1 i 2) (hg.2.2.2.1 2 hik),
      AxialSearch.rectangle hg i k l 2]
  have hZ : Z^3 < X^3+Y^3 := by
    dsimp only [Z,X,Y]
    linarith only [AxialSearch.rectangle hg k 2 l 2, pow_pos (hg.2.1 k l) 3]
  have hX6 : (X^2)^3 < H^3 := by gcongr
  have hY6 : (Y^2)^3 < V^3 := by gcongr
  change Z^6 < 2*(H^3+V^3)
  calc
    Z^6 = (Z^3)^2 := by ring
    _ < (X^3+Y^3)^2 := by gcongr
    _ ≤ 2*((X^2)^3+(Y^2)^3) := by nlinarith only [sq_nonneg (X^3-Y^3)]
    _ < 2*(H^3+V^3) := by linarith only [hX6,hY6]

/-- Two bounded perpendicular steps at the greatest cell of any subrectangle
control the largest root of the entire grid, even when it lies outside the rectangle. -/
theorem grid_height_of_short_steps {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i<k) (hjl : j<l) {K : ℤ}
    (hhor : g k l-g k j≤K) (hver : g k l-g i l≤K) :
    27*(g 2 2)^6 < 4*(K*(2*K^2+12*K)^2)^3 := by
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  have ha : 0<a := hg.2.1 i j
  have hc : 0<c := hg.2.1 k j
  have hab : a<b := hg.2.2.1 i hjl
  have hac : a<c := hg.2.2.2.1 j hik
  have hcd : c<d := hg.2.2.1 k hjl
  have hbd : b<d := hg.2.2.2.1 l hik
  have hu : d-c≤K := hhor
  have hv : d-b≤K := hver
  have hK : 0<K := by omega
  have cub : a^3+d^3=c^3+b^3 := AxialSearch.rectangle hg i k j l
  have hne : b≠c := fun eq => hik.ne (hg.1 eq).1
  have height : 3*(a+d)<2*K^2+12*K := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact height_of_short_steps ha hab h hcd hv (by linarith only [cub])
    · exact height_of_short_steps ha hac h hbd hu cub
  have hd : 0<d := by omega
  have hdK : 3*d < 2*K^2+12*K := by linarith only [ha,height]
  have gap {x : ℤ} (hx : 0<x) (hxd : x<d) (hstep : d-x≤K) :
      (3*(d^3-x^3))^3 < (K*(2*K^2+12*K)^2)^3 := by
    have small : d^2+d*x+x^2 < 3*d^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hxd) (show 0<2*d+x by omega)]
    have bound : 3*(d^3-x^3) < K*(2*K^2+12*K)^2 := calc
      3*(d^3-x^3) = 3*((d-x)*(d^2+d*x+x^2)) := by ring
      _ ≤ 3*(K*(3*d^2)) := by gcongr
      _ = K*(3*d)^2 := by ring
      _ < K*(2*K^2+12*K)^2 := by gcongr
    exact (Odd.strictMono_pow (by decide : Odd 3)) bound
  have full : (g 2 2)^6 < 2*((d^3-c^3)^3+(d^3-b^3)^3) :=
    max_root_sixth_of_two_gaps hg hik hjl
  linarith only [full, gap hc hcd hu, gap (show 0<b by omega) hbd hv]

/-- The same bound holds for two incident increments at any of the four corners
and for arbitrary distinct row and column indices. -/
theorem grid_height_of_corner {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) {K : ℤ}
    (hv : |g i j-g k j| ≤ K) (hh : |g i j-g i l| ≤ K) :
    27*(g 2 2)^6 < 4*(K*(2*K^2+12*K)^2)^3 := by
  have ordered {r s c e : Fin 3} (hr : r<s) (hc : c<e)
      (h1 : g r e-g r c≤K ∨ g s e-g s c≤K)
      (h2 : g s c-g r c≤K ∨ g s e-g r e≤K) :
      27*(g 2 2)^6 < 4*(K*(2*K^2+12*K)^2)^3 := by
    have eq := AxialSearch.rectangle hg r s c e
    have m := mixed_difference_pos (g r c) (g r e) (g s c) (g s e) (hg.2.1 r c)
      (hg.2.2.1 r hc) (hg.2.2.2.1 c hr) (by linarith only [eq])
    exact grid_height_of_short_steps hg hr hc (by omega) (by omega)
  obtain ⟨_,_⟩ := abs_le.mp hv
  obtain ⟨_,_⟩ := abs_le.mp hh
  rcases lt_or_gt_of_ne hik with hi | hi <;> rcases lt_or_gt_of_ne hjl with hj | hj
  · exact ordered hi hj (Or.inl (by omega)) (Or.inl (by omega))
  · exact ordered hi hj (Or.inl (by omega)) (Or.inr (by omega))
  · exact ordered hi hj (Or.inr (by omega)) (Or.inl (by omega))
  · exact ordered hi hj (Or.inr (by omega)) (Or.inr (by omega))

/-- Integer threshold version of the height bound. -/
theorem corner_excluded_above {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {i k j l : Fin 3} (hik : i≠k) (hjl : j≠l) {K B : ℤ} (hB : 0≤B)
    (cut : 4*(K*(2*K^2+12*K)^2)^3 ≤ 27*B^6) (height : B≤g 2 2) :
    K < |g i j-g k j| ∨ K < |g i j-g i l| := by
  by_contra! small
  have upper := grid_height_of_corner hg hik hjl small.1 small.2
  have lower : 27*B^6 ≤ 27*(g 2 2)^6 := by gcongr
  omega

/-- In particular, covering the published million-root box would give a
corner cutoff of 213. The size hypothesis is explicit for each grid. -/
theorem corner_gt_213_of_height {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    (height : 1000000 ≤ g 2 2) {i k j l : Fin 3} (hik : i≠k) (hjl : j≠l) :
    213 < |g i j-g k j| ∨ 213 < |g i j-g i l| :=
  corner_excluded_above hg hik hjl (B := 990436) (by decide) (by decide) (by omega)

/-- Exact finite-height reduction of the older 10,000-increment claim. -/
theorem perpendicular_bound_iff_finite_height :
    ResearchClaims.PerpendicularIncrementBound ↔
      ∀ g : ResearchClaims.Grid ℤ, ResearchClaims.SortedRootGrid g → g 2 2 < 14557044136 →
        ∀ i k j l : Fin 3, i≠k → j≠l →
          10000 < |g i j-g k j| ∨ 10000 < |g i j-g i l| := by
  constructor
  · intro all g hg _; exact all g hg
  · intro finiteCheck g hg i k j l hik hjl
    rcases lt_or_ge (g 2 2) 14557044136 with h | h
    · exact finiteCheck g hg h i k j l hik hjl
    · exact corner_excluded_above hg hik hjl (by decide) (by decide) h

#print axioms corner_excluded_above
#print axioms corner_gt_213_of_height
#print axioms perpendicular_bound_iff_finite_height
#print axioms max_root_sixth_of_two_gaps
#print axioms grid_height_of_corner
#print axioms grid_height_of_short_steps
#print axioms admissible_iff
#print axioms height_of_short_steps
#print axioms mixed_lt_three_mul
#print axioms divisor_iff
#print axioms rectangle_parameters

end OMA.SemiMagicCubes.PerpendicularDivisors
