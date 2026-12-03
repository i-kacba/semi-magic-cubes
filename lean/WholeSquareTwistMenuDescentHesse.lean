import WholeSquareTwistMenuDescent

/-! A Hesse cubic and its two chords in the equal axis-product case. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentHesse
open ResearchClaims WholeSquareProjectiveUniform WholeSquareTwistCouplingProducts WholeSquareTwistMenuDescent

def pr {K : Type} [CommRing K] (p : I → K) := p 0*p 1*p 2
def sc {K : Type} [CommRing K] (p : I → K) := p 0^3+p 1^3+p 2^3
def T {K : Type} [CommRing K] (g : Grid K) := pr (evenP g)
def S {K : Type} [CommRing K] (g : Grid K) := sc (evenP g)
def col {K : Type} [CommRing K] (g : Grid K) (j : I) := g 0 j*g 1 j*g 2 j
def row {K : Type} [CommRing K] (g : Grid K) (i : I) := g i 0*g i 1*g i 2
def A (g : Grid ℚ) (r : I) := H g r*col g r
def B (g : Grid ℚ) (r : I) := V g (2-r)*row g (2-r)
def swap {K : Type} (q : I → K) (r : I) := q (1-r)
def hesse {K : Type} [CommRing K] (s t : K) (p : I → K) := t*sc p=s*pr p

theorem product_eq {K : Type} [CommRing K] (g : Grid K) : pr (oddP g)=T g := by
  dsimp [pr,evenP,oddP,T]; ring

theorem sums {g : Grid ℚ} (hg : g ∈ normalized) : sc (oddP g)=S g := by
  have add (i j : I) : g i j^3 = g i 0^3+g 0 j^3-g 0 0^3 := by linarith only [hg.1.2.2.2.2 i j]
  dsimp [sc,oddP,S,evenP]; simp only [mul_pow]; rw [add 1 1,add 1 2,add 2 1,add 2 2]; ring

theorem gap_products (g : Grid ℚ) : pr (A g)= -(prodGap g)*T g ∧
    pr (B g)= -(prodGap (tr g))*T g := by
  constructor <;> dsimp [pr,A,B,H,V,prodGap,WholeSquareTwistCouplingBounds.gap,T,evenP,row,col,tr] <;> ring

/-- Synchronized coordinates of the third point on a Hesse chord. -/
def chord {K : Type} [Field K] (p q : I → K) (i : I) :=
  pr p*(p i^3-q i^3)/(p i*q i)

theorem chord_linear {K : Type} [Field K] {p q : I → K} (pn : ∀ i, p i≠0) (qn : ∀ i,q i≠0)
    (ep : pr p=pr q) : ∀ i,
    chord p q i = pr p*((p 0/q 0+p 1/q 1+p 2/q 2)*p i-(q 0/p 0+q 1/p 1+q 2/p 2)*q i) := by
  have e : p 0*p 1*p 2=q 0*q 1*q 2 := ep
  have e2 : p 2=q 0*q 1*q 2/(p 0*p 1) := (eq_div_iff (mul_ne_zero (pn 0) (pn 1))).2 (by linear_combination e)
  intro i; fin_cases i <;> dsimp [chord,pr] <;> rw [e2] <;> field_simp [pn,qn] <;> ring

theorem chords {g : Grid ℚ} (hg : g ∈ normalized) : ∀ r,
    chord (evenP g) (oddP g) r=(-V g 0*row g 0)*A g r ∧
    chord (evenP g) (swap (oddP g)) r=(-H g 2*col g 2)*B g r := by
  have nz (i j : I) := (hg.1.2.1 i j).ne'
  intro r
  have first := signed_edge hg r r
  have second := signed_edge hg r (1-r)
  unfold edge at first second
  dsimp only at first second
  unfold chord swap
  rw [← neg_sub (oddP g r^3) (evenP g r^3),first,← neg_sub (oddP g (1-r)^3) (evenP g r^3),second]
  fin_cases r <;> constructor <;> dsimp [commonCol,commonRow,evenP,oddP,row,col,pr,A,B] <;>
    field_simp [nz]

/-- Polarization of x³+y³+z³=3xyz on the plane x+y+z=0. -/
theorem polar {K : Type} [CommRing K] {m : Grid K} (s : ∀ i, m i 0+m i 1+m i 2=0) :
    2*(col m 0+col m 1+col m 2)=evenP m 0+evenP m 1+evenP m 2+oddP m 0+oddP m 1+oddP m 2 := by
  have e (i : I) : m i 2= -(m i 0+m i 1) := by linear_combination s i
  dsimp [col,evenP,oddP]; rw [e 0,e 1,e 2]; ring

theorem horizontal_sum {g : Grid ℚ} (hg : g ∈ normalized) : sc (A g)= -(prodGap g)*S g := by
  let m (i j : I) := H g j*g i j^3
  have zero (i : I) : m i 0+m i 1+m i 2=0 := by
    have e (j : I) : g i j^3=g i 0^3+g 0 j^3-g 0 0^3 := by linarith only [hg.1.2.2.2.2 i j]
    change H g 0*g i 0^3+H g 1*g i 1^3+H g 2*g i 2^3=0
    rw [e 1,e 2]; dsimp [H,WholeSquareTwistCouplingBounds.gap]; ring
  have ve (j : I) : col m j=(A g j)^3 := by dsimp [col,m,A]; ring
  have pe (r : I) : evenP m r= -(prodGap g)*(evenP g r)^3 := by
    fin_cases r <;> dsimp [evenP,m,H,prodGap,WholeSquareTwistCouplingBounds.gap] <;> ring
  have po (r : I) : oddP m r= -(prodGap g)*(oddP g r)^3 := by
    fin_cases r <;> dsimp [oddP,m,H,prodGap,WholeSquareTwistCouplingBounds.gap] <;> ring
  have h := polar zero; simp only [ve,pe,po] at h
  have e := sums hg; dsimp [S,sc] at e ⊢
  linear_combination (1/2:ℚ)*h - (prodGap g/2)*e

theorem hesse_points {g : Grid ℚ} (hg : g ∈ normalized) :
    hesse (S g) (T g) (evenP g) ∧ hesse (S g) (T g) (oddP g) ∧
    hesse (S g) (T g) (A g) ∧ hesse (S g) (T g) (B g) := by
  have f := gap_products g
  have hs : S (tr g)=S g := by dsimp [S,sc,evenP,tr]; ring
  have vertical : sc (B g)=sc (A (tr g)) := by dsimp [sc,B,A,V,col,row,tr]; ring
  unfold hesse
  exact ⟨mul_comm _ _,by rw [sums hg,product_eq,mul_comm],by rw [f.1,horizontal_sum hg]; ring,
    by rw [f.2,vertical,horizontal_sum (tr_normalized hg),hs]; ring⟩

theorem sync_iff {g : Grid ℚ} (hg : g ∈ normalized) :
    (∃ k : ℚ, pr (A g)=pr (fun i => k*B g i)) ↔ Cube (relative g) := by
  have pos (i j : I) := hg.1.2.1 i j
  have ep (i : I) : 0<evenP g i := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have t : T g≠0 := (mul_pos (mul_pos (ep 0) (ep 1)) (ep 2)).ne'
  have dp : prodGap (tr g)≠0 := by
    have h := cyclic_product (tr g) 0
    intro z; rw [z,neg_zero] at h
    exact (mul_ne_zero (mul_ne_zero (gap_nonzero (tr_normalized hg) _) (gap_nonzero (tr_normalized hg) _))
      (gap_nonzero (tr_normalized hg) _)) h
  have e (k : ℚ) : pr (fun i => k*B g i)=k^3*pr (B g) := by dsimp [pr];ring
  obtain ⟨ha,hb⟩ := gap_products g
  constructor
  · rintro ⟨k,h⟩; rw [ha,e,hb] at h
    refine ⟨k,(div_eq_iff dp).2 ?_⟩
    apply mul_right_cancel₀ t; linear_combination -h
  · rintro ⟨k,h⟩; refine ⟨k,?_⟩; rw [ha,e,hb]; unfold relative at h
    rw [div_eq_iff dp] at h; rw [h];ring

/-- A synchronized chord pair cannot be the positive transversals of a new positive
grid, even after permuting coordinates and separate projective rescalings. -/
theorem mixed_sign {g : Grid ℚ} (hg : g ∈ normalized) :
    A g 0*A g 1<0 ∧ B g 0*B g 1<0 := by
  have pos (i j : I) := hg.1.2.1 i j
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hc : ∀ j, 0<col g j := fun j => mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have hr : ∀ i, 0<row g i := fun i => mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have h0 : 0<H g 0 := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (1:I)<2 by decide)))
  have h1 : H g 1<0 := sub_neg.mpr (mono (hg.1.2.2.1 0 (show (0:I)<2 by decide)))
  have v2 : 0<V g 2 := sub_pos.mpr (mono (hg.1.2.2.2.1 0 (show (0:I)<1 by decide)))
  have v1 : V g 1<0 := sub_neg.mpr (mono (hg.1.2.2.2.1 0 (show (0:I)<2 by decide)))
  exact ⟨mul_neg_of_pos_of_neg (mul_pos h0 (hc _)) (mul_neg_of_neg_of_pos h1 (hc _)),
    mul_neg_of_pos_of_neg (mul_pos v2 (hr _)) (mul_neg_of_neg_of_pos v1 (hr _))⟩

theorem smooth_parameter {g : Grid ℚ} (hg : g ∈ normalized) : 3<S g/T g := by
  let x := evenP g 0
  let y := evenP g 1
  let z := evenP g 2
  have pos (i j : I) := hg.1.2.1 i j
  have ep (i : I) : 0<evenP g i := mul_pos (mul_pos (pos _ _) (pos _ _)) (pos _ _)
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have h0 : 0<H g 0 := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (1:I)<2 by decide)))
  have v0 : 0<V g 0 := sub_pos.mpr (mono (hg.1.2.2.2.1 0 (show (1:I)<2 by decide)))
  have h2 : 0<H g 2 := sub_pos.mpr (mono (hg.1.2.2.1 0 (show (0:I)<1 by decide)))
  have v1 : V g 1<0 := sub_neg.mpr (mono (hg.1.2.2.2.1 0 (show (0:I)<2 by decide)))
  have lo : x^3<oddP g 0^3 := by
    apply sub_pos.mp; change 0<edge g 0 0; rw [signed_edge hg]
    exact mul_pos (mul_pos (pow_pos (pos _ _) _) h0) v0
  have hi : oddP g 0^3<y^3 := by
    apply sub_neg.mp; change edge g 1 0<0; rw [signed_edge hg]
    exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (pos _ _) _) h2) v1
  have xy : x<y := mono.lt_iff_lt.mp (lo.trans hi)
  have s : 0<x+y+z := add_pos (add_pos (ep 0) (ep 1)) (ep 2)
  have m : 0<(x-y)^2+(y-z)^2+(z-x)^2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr xy.ne)) (sq_nonneg _)) (sq_nonneg _)
  apply (lt_div_iff₀ (mul_pos (mul_pos (ep 0) (ep 1)) (ep 2))).2
  change 3*(x*y*z)<x^3+y^3+z^3
  nlinarith only [mul_pos s m]

/-- The height obstruction only uses the external parallelogram law and the
two identifications of the chord outputs. -/
theorem height_sum {M : Type*} [AddCommGroup M] (ht : M → ℝ)
    (law : ∀ u v, ht (u+v)+ht (u-v)=2*(ht u+ht v))
    (neg : ∀ u, ht (-u)=ht u) (p q a b : M)
    (ha : a= -(p+q)) (hb : b= -(p-q)) :
    ht a+ht b=2*(ht p+ht q) := by rw [ha,hb,neg,neg,law]

theorem excludes_positive_rescaling {v : I → ℚ} (s : v 0*v 1<0) (k : ℚ) :
    ¬∀ i, 0<k*v i := by
  intro h
  have e : (k*v 0)*(k*v 1)=k^2*(v 0*v 1) := by ring
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) s.le))
    (e ▸ mul_pos (h 0) (h 1))

#print axioms smooth_parameter
#print axioms height_sum
#print axioms excludes_positive_rescaling
#print axioms product_eq
#print axioms sums
#print axioms gap_products
#print axioms chord_linear
#print axioms chords
#print axioms polar
#print axioms horizontal_sum
#print axioms hesse_points
#print axioms sync_iff
#print axioms mixed_sign

end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentHesse
