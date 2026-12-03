import WholeSquareRarityCuspCount
import WholeSquareSharpAxialGap

/-! Eliminating the height on a fixed pair of consecutive outer steps.
The determinant-method bound on the resulting surface is an external input. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCuspSteps

open ResearchClaims AxialSearch
open WholeSquareRarityCuspCount (stepL stepR)

def leftGap {R : Type*} [CommRing R] (a b X : R) :=
  (X-b)^3-(X-a-b)^3

def rightGap {R : Type*} [CommRing R] (b X : R) :=
  X^3-(X-b)^3

def weight {R : Type*} [CommRing R] (a b : R) := a*b*(a+b)

def contrast {R : Type*} [CommRing R] (a b x y z : R) :=
  a*(z^3-y^3)-b*(y^3-x^3)

def sextic {R : Type*} [CommRing R] (a b x y z : R) :=
  12*(weight a b)^2*(y^3-x^3) -
    a*(2*contrast a b x y z-(a+2*b)*weight a b)^2 - 3*a^3*(weight a b)^2

theorem gap_contrast {R : Type*} [CommRing R] (a b X : R) :
    a*rightGap b X-b*leftGap a b X=weight a b*(3*X-a-2*b) := by
  unfold leftGap rightGap weight
  ring

theorem sextic_identity {R : Type*} [CommRing R] (a b X x y z : R)
    (read : contrast a b x y z=weight a b*(3*X-a-2*b)) :
    sextic a b x y z=12*(weight a b)^2*(y^3-x^3-leftGap a b X) := by
  unfold sextic
  rw [read]
  unfold weight leftGap
  ring

/-- After inverting the nonzero step coefficients, elimination is reversible. -/
theorem sextic_iff {a b X x y z : ℚ} (a0 : a ≠ 0) (w0 : weight a b ≠ 0)
    (read : contrast a b x y z=weight a b*(3*X-a-2*b)) :
    sextic a b x y z=0 ↔
      y^3-x^3=leftGap a b X ∧ z^3-y^3=rightGap b X := by
  constructor
  · intro h
    rw [sextic_identity a b X x y z read] at h
    have H := (mul_eq_zero.mp h).resolve_left (by positivity)
    have l : y^3-x^3=leftGap a b X := sub_eq_zero.mp H
    have he := read.trans (gap_contrast a b X).symm
    rw [contrast,l,sub_left_inj] at he
    exact ⟨l,mul_left_cancel₀ a0 he⟩
  · rintro ⟨l,_⟩
    rw [sextic_identity a b X x y z read,l,sub_self,mul_zero]

private theorem row_gaps {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    g i 1^3-g i 0^3=leftGap (stepL g) (stepR g) (g 2 2) ∧
      g i 2^3-g i 1^3=rightGap (stepR g) (g 2 2) := by
  constructor
  · unfold leftGap stepL stepR
    rw [show g 2 2-(g 2 2-g 2 1)=g 2 1 by omega,
      show g 2 2-(g 2 1-g 2 0)-(g 2 2-g 2 1)=g 2 0 by omega]
    linarith only [rectangle hg i 2 1 0]
  · unfold rightGap stepR
    rw [show g 2 2-(g 2 2-g 2 1)=g 2 1 by omega]
    linarith only [rectangle hg i 2 2 1]

theorem row_height {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    contrast (stepL g) (stepR g) (g i 0) (g i 1) (g i 2) =
      weight (stepL g) (stepR g)*(3*g 2 2-stepL g-2*stepR g) := by
  obtain ⟨l,r⟩ := row_gaps hg i
  unfold contrast
  rw [l,r,gap_contrast]

theorem row_sextic {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    sextic (stepL g) (stepR g) (g i 0) (g i 1) (g i 2)=0 := by
  rw [sextic_identity _ _ _ _ _ _ (row_height hg i)]
  rw [(row_gaps hg i).1,sub_self,mul_zero]

/-- A positive first pair cannot be on a nonconstant affine branch with a
common slope in the two roots and with a different positive outer pair. -/
theorem affine_pair_step {a d p q r s : ℚ} (ap : 0<a) (dp : 0<d)
    (r0 : r≠0) (s0 : s≠0)
    (eq : ∀ t : ℚ,
      (p+r*t+d)^3-(p+r*t)^3=(q+s*t+a)^3-(q+s*t)^3) : d=a := by
  have square (t : ℚ) : 3*d*(2*(p+r*t)+d)^2+d^3 =
      3*a*(2*(q+s*t)+a)^2+a^3 := by
    linear_combination 4 * eq t
  have lp : 2*(p+r*((-d/2-p)/r))+d=0 := by field_simp; ring
  have rp : 2*(q+s*((-a/2-q)/s))+a=0 := by field_simp; ring
  have h := square ((-d/2-p)/r)
  have k := square ((-a/2-q)/s)
  rw [lp] at h
  rw [rp] at k
  apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  linarith only [h,k,mul_nonneg (by positivity : 0≤3*a) (sq_nonneg (2*(q+s*((-d/2-p)/r))+a)),
    mul_nonneg (by positivity : 0≤3*d) (sq_nonneg (2*(p+r*((-a/2-q)/s))+d))]


section Lines

open Polynomial

private noncomputable def affine (p v : ℚ) : Polynomial ℚ := C p + C v * Polynomial.X

private theorem affine_degree (p v : ℚ) : (affine p v).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem affine_cube (p v : ℚ) :
    affine p v ^ 3 = C (p^3) + C (3*p^2*v)*Polynomial.X +
      C (3*p*v^2)*Polynomial.X^2 + C (v^3)*Polynomial.X^3 := by
  simp only [affine, map_mul, map_pow, map_ofNat]
  ring

private theorem left_poly (a b : ℚ) :
    leftGap (C a) (C b) Polynomial.X =
      C (3*a)*Polynomial.X^2 + (C (-3*a*(a+2*b))*Polynomial.X + C (a*(a^2+3*a*b+3*b^2))) := by
  simp only [leftGap, map_mul, map_pow, map_add, map_neg, map_ofNat]
  ring

private theorem right_poly (b : ℚ) :
    rightGap (C b) Polynomial.X =
      C (3*b)*Polynomial.X^2 + (C (-3*b^2)*Polynomial.X + C (b^3)) := by
  simp only [rightGap, map_mul, map_pow, map_neg, map_ofNat]
  ring

private theorem quadratic_degree (p q r : ℚ) (hp : p ≠ 0) :
    (C p*Polynomial.X^2+(C q*Polynomial.X+C r)).natDegree=2 := by
  have lead : (C p*Polynomial.X^2).natDegree=2 := natDegree_C_mul_X_pow _ _ hp
  have rest : (C q*Polynomial.X+C r).natDegree≤1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have lt : (C q*Polynomial.X+C r).natDegree < (C p*Polynomial.X^2).natDegree := by
    rw [lead]
    exact rest.trans_lt (by decide)
  exact (natDegree_add_eq_left_of_natDegree_lt lt).trans lead

private theorem read_height {a b x y z : ℚ} (w0 : weight a b ≠ 0) :
    contrast a b x y z =
      weight a b*(3*((contrast a b x y z+(a+2*b)*weight a b)/(3*weight a b))-a-2*b) := by
  field_simp
  ring

/-- No rational line in the sextic can contain a positive upper-row point
with positive, distinct first root in the outer row. -/
theorem line_exclusion {a b h x y z u v w : ℚ} (ap : 0<a) (bp : 0<b)
    (xp : 0<x) (xy : x<y) (bottom : 0<h-a-b) (apart : x≠h-a-b)
    (read : contrast a b x y z=weight a b*(3*h-a-2*b))
    (direction : u≠0 ∨ v≠0 ∨ w≠0)
    (line : ∀ t : ℚ, sextic a b (x+u*t) (y+v*t) (z+w*t)=0) : False := by
  have w0 : weight a b ≠ 0 := (show 0<weight a b by unfold weight; positivity).ne'
  let H : Polynomial ℚ :=
    (contrast (C a) (C b) (affine x u) (affine y v) (affine z w) + C ((a+2*b)*weight a b)) *
    C ((3*weight a b)⁻¹)
  have heval (t : ℚ) : H.eval t =
      (contrast a b (x+u*t) (y+v*t) (z+w*t)+(a+2*b)*weight a b)/(3*weight a b) := by
    simp [H, contrast, affine, div_eq_mul_inv]
  have hzero : H.eval 0=h := by
    rw [heval]
    simp only [mul_zero,add_zero]
    rw [read,div_eq_iff (by positivity : 3*weight a b ≠ 0)]
    ring
  have gaps (t : ℚ) :
      (y+v*t)^3-(x+u*t)^3=leftGap a b (H.eval t) ∧
      (z+w*t)^3-(y+v*t)^3=rightGap b (H.eval t) :=
    (sextic_iff ap.ne' w0 (by rw [heval]; exact read_height w0)).mp (line t)
  have lpoly : affine y v ^ 3-affine x u ^ 3 =
      (leftGap (C a) (C b) Polynomial.X).comp H := by
    apply eq_of_infinite_eval_eq
    convert Set.infinite_univ (α := ℚ) using 1
    ext t
    simpa [affine, leftGap, eval_comp] using (gaps t).1
  have rpoly : affine z w ^ 3-affine y v ^ 3 =
      (rightGap (C b) Polynomial.X).comp H := by
    apply eq_of_infinite_eval_eq
    convert Set.infinite_univ (α := ℚ) using 1
    ext t
    simpa [affine, rightGap, eval_comp] using (gaps t).2
  have ld : (leftGap (C a) (C b) Polynomial.X).natDegree=2 := by
    rw [left_poly]
    exact quadratic_degree _ _ _ (by positivity)
  have rd : (rightGap (C b) Polynomial.X).natDegree=2 := by
    rw [right_poly]
    exact quadratic_degree _ _ _ (by positivity)
  have dH : H.natDegree≤1 := by
    have d := natDegree_sub_le_of_le
      (natDegree_pow_le_of_le 3 (affine_degree y v))
      (natDegree_pow_le_of_le 3 (affine_degree x u))
    rw [lpoly,natDegree_comp,ld] at d
    omega
  have left3 := congrArg (fun P : Polynomial ℚ => P.coeff 3) lpoly
  have right3 := congrArg (fun P : Polynomial ℚ => P.coeff 3) rpoly
  have lc : ((leftGap (C a) (C b) Polynomial.X).comp H).coeff 3=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,ld]; omega)
  have rc : ((rightGap (C b) Polynomial.X).comp H).coeff 3=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,rd]; omega)
  rw [lc] at left3
  rw [rc] at right3
  have mono := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  have vu : v=u := mono (by
    simp only [affine_cube,coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X] at left3
    norm_num [sub_eq_zero] at left3
    exact left3)
  have wu : w=u := mono (by
    simp only [affine_cube,coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X] at right3
    norm_num [sub_eq_zero] at right3
    simpa only [vu] using right3)
  have u0 : u≠0 := by simpa [vu,wu] using direction
  obtain ⟨k,c,hc⟩ := exists_eq_X_add_C_of_natDegree_le_one dH
  have at_t (t : ℚ) : H.eval t=c+k*t := by rw [hc]; simp [add_comm]
  have ch : c=h := by simpa [at_t] using hzero
  have k0 : k≠0 := by
    intro kzero
    have e := congrArg (fun P : Polynomial ℚ => P.coeff 2) lpoly
    have c0 : ((leftGap (C a) (C b) Polynomial.X).comp H).coeff 2=0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,hc,kzero]; simp)
    rw [vu,c0] at e
    simp only [affine_cube,coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X] at e
    norm_num at e
    nlinarith only [e,mul_pos (sq_pos_of_ne_zero u0) (sub_pos.mpr xy)]
  have eq (t : ℚ) :
      (x+u*t+(y-x))^3-(x+u*t)^3 =
        (h-a-b+k*t+a)^3-(h-a-b+k*t)^3 := by
    have e := (gaps t).1
    rw [vu,at_t,ch] at e
    simp only [leftGap] at e
    linear_combination e
  have d := affine_pair_step ap (sub_pos.mpr xy) u0 k0 eq
  have e := eq 0
  rw [d] at e
  simp only [mul_zero,add_zero] at e
  have f : 3*a*(x-(h-a-b))*(x+(h-a-b)+a)=0 := by linear_combination e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ap.ne') (sub_ne_zero.mpr apart))
    (by positivity)) f

end Lines

theorem row_off_lines {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3} (hi : i≠2)
    {u v w : ℚ} (direction : u≠0 ∨ v≠0 ∨ w≠0) :
    ¬ ∀ t : ℚ, sextic (stepL g : ℚ) (stepR g : ℚ)
      ((g i 0 : ℚ)+u*t) ((g i 1 : ℚ)+v*t) ((g i 2 : ℚ)+w*t)=0 := by
  have ap : 0<(stepL g : ℚ) := by
    exact_mod_cast (sub_pos.mpr (hg.2.2.1 2 (show (0:Fin 3)<1 by decide)) : 0<stepL g)
  have bp : 0<(stepR g : ℚ) := by
    exact_mod_cast (sub_pos.mpr (hg.2.2.1 2 (show (1:Fin 3)<2 by decide)) : 0<stepR g)
  have first : (g 2 0 : ℚ)=(g 2 2 : ℚ)-(stepL g : ℚ)-(stepR g : ℚ) := by
    exact_mod_cast (show g 2 0=g 2 2-stepL g-stepR g by unfold stepL stepR; ring)
  intro line
  refine line_exclusion (h := (g 2 2 : ℚ)) ap bp ?_ ?_ ?_ ?_ ?_ direction line
  · exact_mod_cast hg.2.1 i 0
  · exact_mod_cast hg.2.2.1 i (show (0:Fin 3)<1 by decide)
  · rw [← first]
    exact_mod_cast hg.2.1 2 0
  · rw [← first]
    intro eq
    exact hi (hg.1 (show g i 0=g 2 0 by exact_mod_cast eq)).1
  · have read := row_height hg i
    unfold contrast weight at read ⊢
    exact_mod_cast read

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)


private theorem span_formula {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    let E := stepL g+stepR g
    let X := g 2 2
    g i 2^3-g i 0^3=3*E*X^2-3*E^2*X+E^3 := by
  dsimp only
  have e := rectangle hg i 2 2 0
  rw [show g 2 0=g 2 2-(stepL g+stepR g) by unfold stepL stepR; ring] at e
  linear_combination e

private theorem boundary_square {g : Grid ℤ} (hg : SortedRootGrid g)
    (cap : g 1 2^3 ≤ 3*(stepL g+stepR g)*g 2 2^2) :
    g 0 2^2 < (stepL g+stepR g)^2*g 2 2 := by
  have Epos : 0<stepL g+stepR g := by
    unfold stepL stepR
    linarith only [hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have col : g 0 2+1≤g 1 2 := by
    have h : g 0 2<g 1 2 := hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide)
    omega
  have large : 3*g 0 2^2<g 1 0^3 := by
    nlinarith only [rectangle hg 1 0 2 0, cube_mono.monotone col, hg.2.1 0 2,
      pow_pos (hg.2.1 0 0) 3]
  linarith only [cap,span_formula hg 1,large,pow_pos Epos 3]

/-- The second small row excludes the leading cusp boundary at large height. -/
theorem critical_boundary_cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    (cap : g 1 2^3 ≤ 3*(stepL g+stepR g)*g 2 2^2) :
    g 2 2 < (stepL g+stepR g)^4 := by
  let E := stepL g+stepR g
  let X := g 2 2
  let z := g 0 2
  have Epos : 0<E := by
    unfold E stepL stepR
    linarith only [hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have Xpos : 0<X := hg.2.1 _ _
  have top_span : E*X^2 < z^3 := (WholeSquareRarityCuspCount.span_bound hg).trans
    (sub_lt_self _ (pow_pos (hg.2.1 0 0) 3))
  have zbound : z^2<E^2*X := boundary_square hg cap
  have lo := pow_lt_pow_left₀ top_span (by positivity : 0≤E*X^2) (by decide : 2≠0)
  have hi := pow_lt_pow_left₀ zbound (sq_nonneg z) (by decide : 3≠0)
  have h : E^2*X^3*X < E^2*X^3*E^4 := by linarith only [lo,hi]
  exact lt_of_mul_lt_mul_left h (by positivity)

/-- At the smallest possible leading cusp constant the two-row stratum is empty. -/
theorem six_mul_sq_lt_middle_cube {g : Grid ℤ} (hg : SortedRootGrid g) :
    6*g 2 2^2 < g 1 2^3 := by
  by_contra! cap
  let E := stepL g+stepR g
  let X := g 2 2
  let z := g 0 2
  have hX : 9≤X := WholeSquareSharpAxialGap.nine_le_largest hg
  have Xp : 0<X := hg.2.1 _ _
  have E2 : 2≤E := by
    have l : g 2 0<g 2 1 := hg.2.2.1 2 (by decide)
    have r : g 2 1<g 2 2 := hg.2.2.1 2 (by decide)
    unfold E stepL stepR
    omega
  have span : X^3-(X-E)^3<z^3 := by
    have s : z^3-g 0 0^3=3*E*X^2-3*E^2*X+E^3 := span_formula hg 0
    linarith only [s,pow_pos (hg.2.1 0 0) 3]
  have zCap : z^3<6*X^2 := (cube_mono
    (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide))).trans_le cap
  have e : E=2 := by
    by_contra! h
    have cube_le := cube_mono.monotone (show X-E≤X-3 by omega)
    nlinarith only [span,zCap,cube_le,mul_nonneg Xp.le (show 0≤X-9 by omega)]
  have zlo : 4*X^2<z^3 := by
    rw [e] at span
    nlinarith only [span,mul_nonneg Xp.le (show 0≤X-6 by omega)]
  have zhi : z^2<4*X := by
    have d : g 1 2^3 ≤ 3*E*X^2 := by simpa [e] using cap
    have rr : z^2<E^2*X := boundary_square hg d
    simpa [e] using rr
  have lo := pow_lt_pow_left₀ zlo (by positivity : 0≤4*X^2) (by decide : 2≠0)
  have hi := pow_lt_pow_left₀ zhi (sq_nonneg z) (by decide : 3≠0)
  nlinarith only [lo,hi,mul_nonneg (pow_nonneg Xp.le 3) (show 0≤X-4 by omega)]

abbrev FixedSteps (a b : ℤ) (P : Grid ℤ → Prop) :=
  {g : Grid ℤ // SortedRootGrid g ∧ stepL g=a ∧ stepR g=b ∧ P g}

abbrev Row := Fin 3 → ℤ

def gapNat (r : Row) : ℕ := (r 1^3-r 0^3).toNat

/-- A cover of the first rows gives a count weighted by just one divisor
function. The positive middle row is reconstructed using its first step. -/
theorem count_transfer (a b : ℤ) (P : Grid ℤ → Prop) (rows : Finset Row)
    (cover : ∀ G : FixedSteps a b P, G.val 0 ∈ rows) :
    Nat.card (FixedSteps a b P) ≤ ∑ r ∈ rows, (gapNat r).divisors.card := by
  classical
  have common (G : FixedSteps a b P) :
      G.val 1 1^3-G.val 1 0^3=G.val 0 1^3-G.val 0 0^3 := by
    linarith only [rectangle G.property.1 1 0 1 0]
  have step (G : FixedSteps a b P) : 0<G.val 1 1-G.val 1 0 :=
    sub_pos.mpr (G.property.1.2.2.1 1 (by decide))
  have digit (G : FixedSteps a b P) :
      (G.val 1 1-G.val 1 0).toNat ∈ (gapNat (G.val 0)).divisors := by
    have Gp : 0<G.val 0 1^3-G.val 0 0^3 :=
      sub_pos.mpr (cube_mono (G.property.1.2.2.1 0 (by decide)))
    have div : G.val 1 1-G.val 1 0 ∣ G.val 0 1^3-G.val 0 0^3 := by
      rw [← common G]
      exact ⟨G.val 1 1^2+G.val 1 1*G.val 1 0+G.val 1 0^2, by ring⟩
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by change (G.val 0 1^3-G.val 0 0^3).toNat ≠ 0; omega⟩
    exact_mod_cast (show ((G.val 1 1-G.val 1 0).toNat:ℤ) ∣
        ((G.val 0 1^3-G.val 0 0^3).toNat:ℤ) by
      rwa [Int.toNat_of_nonneg (step G).le,Int.toNat_of_nonneg Gp.le])
  let Label := Σ r : ↥rows, ↥((gapNat r.val).divisors)
  let encode (G : FixedSteps a b P) : Label :=
    ⟨⟨G.val 0,cover G⟩,⟨_,digit G⟩⟩
  have inj : Function.Injective encode := by
    intro G H eq
    have same := congrArg (fun z : Label => z.1.val) eq
    change G.val 0=H.val 0 at same
    have digit_eq := congrArg (fun z : Label => z.2.val) eq
    change (G.val 1 1-G.val 1 0).toNat=(H.val 1 1-H.val 1 0).toNat at digit_eq
    have sameStep : G.val 1 1-G.val 1 0=H.val 1 1-H.val 1 0 := by
      have := step G
      have := step H
      omega
    have sameStart : G.val 1 0=H.val 1 0 := by
      apply (WholeSquareSumsetAmplification.gap_step_injective
        (G.property.1.2.1 1 0) (H.property.1.2.1 1 0) (step G) ?_).2
      rw [show G.val 1 0+(G.val 1 1-G.val 1 0)=G.val 1 1 by omega,sameStep,
        show H.val 1 0+(H.val 1 1-H.val 1 0)=H.val 1 1 by omega,
        common G,common H,same]
    have sameRow : G.val 1=H.val 1 := by
      funext j
      apply cube_mono.injective
      have e := rectangle G.property.1 1 0 j 0
      rw [same,sameStart] at e
      linarith only [e,rectangle H.property.1 1 0 j 0]
    apply Subtype.ext
    apply WholeSquareRarityCuspCount.six_root_inj G.property.1 H.property.1
    · intro i j hi
      fin_cases i
      · exact congrFun same j
      · exact congrFun sameRow j
      · exact (lt_irrefl (2 : Fin 3) hi).elim
    · exact G.property.2.1.trans H.property.2.1.symm
  calc
    Nat.card (FixedSteps a b P) ≤ Nat.card Label :=
      Nat.card_le_card_of_injective encode inj
    _ = _ := by
      change Nat.card (Σ r : ↥rows, ↥((gapNat r.val).divisors)) = _
      rw [Nat.card_sigma]
      simp only [Nat.card_eq_finsetCard]
      exact Finset.sum_coe_sort rows (fun r => (gapNat r).divisors.card)

#print axioms gap_contrast
#print axioms sextic_identity
#print axioms sextic_iff
#print axioms row_height
#print axioms row_sextic
#print axioms affine_pair_step
#print axioms line_exclusion
#print axioms row_off_lines
#print axioms critical_boundary_cutoff
#print axioms six_mul_sq_lt_middle_cube
#print axioms count_transfer

end OMA.SemiMagicCubes.WholeSquareRarityCuspSteps
