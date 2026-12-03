import WholeSquareTensorCurvature

/-! A height cutoff at an exponent above the order-two mixed-minor cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareTensorCurvature

open ResearchClaims WholeSquareMixedMinor

def horizontalSpan {R : Type} [CommRing R] (g : Grid R) : R := g 0 2^3-g 0 0^3
def verticalSpan {R : Type} [CommRing R] (g : Grid R) : R := g 2 0^3-g 0 0^3

private theorem delta_cap (X : Fin 3 → ℤ) (h : StrictMono X) :
    0 ≤ delta X ∧ 4*delta X ≤ (X 2-X 0)^3 := by
  let u := X 1-X 0
  let v := X 2-X 1
  have up : 0 < u := sub_pos.mpr (h (by decide))
  have vp : 0 < v := sub_pos.mpr (h (by decide))
  have uv : X 2-X 0 = u+v := by dsimp [u,v]; ring
  change 0 ≤ u*v*(X 2-X 0) ∧ 4*(u*v*(X 2-X 0)) ≤ _
  rw [uv]
  exact ⟨by positivity,by nlinarith only [mul_nonneg (sq_nonneg (u-v)) (add_nonneg up.le vp.le)]⟩

/-- After canceling the contents, the height of the gap ratios appears
only once, as the product of the two reduced outer spans. -/
theorem normalized_span {g : Grid ℤ} (hg : SortedRootGrid g) {s t a b c d : ℤ}
    (sp : 0 < s) (tp : 0 < t)
    (ea : g 0 1^3-g 0 0^3=s*a) (eb : g 0 2^3-g 0 1^3=s*b)
    (ec : g 1 0^3-g 0 0^3=t*c) (ed : g 2 0^3-g 1 0^3=t*d) :
    1944*(g 0 0)^11 ≤ 5*((a+b)*(c+d))*(horizontalSpan g*verticalSpan g)^2 := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3
  let U := horizontalSpan g
  let V := verticalSpan g
  let P := (a+b)*(c+d)
  let x := g 0 0
  have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => cube (hg.2.2.1 0 h)
  have up : 0 < U := sub_pos.mpr (hb (by decide))
  have vp : 0 < V := sub_pos.mpr (ha (by decide))
  have ueq : U=s*(a+b) := by unfold U horizontalSpan; nlinarith only [ea,eb]
  have veq : V=t*(c+d) := by unfold V verticalSpan; nlinarith only [ec,ed]
  have uv : U*V=s*t*P := by rw [ueq,veq]; dsimp [P]; ring
  have pp : 0 < P := pos_of_mul_pos_right (uv ▸ mul_pos up vp) (by positivity)
  have cap : 16*sixGaps g ≤ (U*V)^3 := calc
    _ = (4*delta A)*(4*delta B) := by unfold sixGaps; dsimp only [A,B]; ring
    _ ≤ V^3*U^3 := mul_le_mul (delta_cap A ha).2 (delta_cap B hb).2
      (mul_nonneg (by decide) (delta_cap B hb).1) (by positivity)
    _ = _ := by ring
  have lo : 3888*s*t*x^11 ≤ 10*(U*V)^3 := by
    have low := mul_le_mul_of_nonneg_left (integer_floor hg sp tp ea eb ec ed).2
      (by decide : (0:ℤ) ≤ 16)
    have high := mul_le_mul_of_nonneg_left cap (by decide : (0:ℤ) ≤ 10)
    dsimp only [x]
    linarith only [low,high]
  have h : (3888*x^11)*(U*V) ≤ (10*P*(U*V)^2)*(U*V) := calc
    _ = (3888*s*t*x^11)*P := by rw [uv]; ring
    _ ≤ (10*(U*V)^3)*P := mul_le_mul_of_nonneg_right lo pp.le
    _ = _ := by ring
  have q := le_of_mul_le_mul_right h (mul_pos up vp)
  change 1944*x^11 ≤ 5*P*(U*V)^2
  linarith only [q]

/-- At fixed reduced ratio sizes and fixed least-root aspect, a
product of cube spans of order at most Z^(27/5) gives a numerical cutoff. -/
theorem power_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {s t a b c d C K L : ℤ}
    (sp : 0 < s) (tp : 0 < t) (lp : 0 < L)
    (ea : g 0 1^3-g 0 0^3=s*a) (eb : g 0 2^3-g 0 1^3=s*b)
    (ec : g 1 0^3-g 0 0^3=t*c) (ed : g 2 0^3-g 1 0^3=t*d)
    (ratio : (a+b)*(c+d) ≤ K) (aspect : g 2 2 ≤ L*g 0 0)
    (area : (horizontalSpan g*verticalSpan g)^5 ≤ C*(g 2 2)^27) :
    1944^5*g 2 2 ≤ (5*K*L^11)^5*C^2 := by
  let Z := g 2 2
  let x := g 0 0
  let P := (a+b)*(c+d)
  let W := horizontalSpan g*verticalSpan g
  have zp : 0 < Z := hg.2.1 2 2
  have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have wp : 0 < W := mul_pos
    (sub_pos.mpr (cube (hg.2.2.1 0 (show (0:Fin 3)<2 by decide))))
    (sub_pos.mpr (cube (hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide))))
  have base : 1944*Z^11 ≤ (5*K*L^11)*W^2 := calc
    _ ≤ 1944*(L*x)^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp.le aspect 11) (by decide)
    _ = L^11*(1944*x^11) := by ring
    _ ≤ L^11*(5*P*W^2) :=
      mul_le_mul_of_nonneg_left (normalized_span hg sp tp ea eb ec ed) (by positivity)
    _ = (5*L^11*W^2)*P := by ring
    _ ≤ (5*L^11*W^2)*K := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = _ := by ring
  have pow := pow_le_pow_left₀ (show 0 ≤ 1944*Z^11 by positivity) base 5
  have size := pow_le_pow_left₀ (pow_nonneg wp.le 5) area 2
  have cpos : 0 ≤ 5*K*L^11 := by
    exact nonneg_of_mul_nonneg_left ((show 0 ≤ 1944*Z^11 by positivity).trans base)
      (pow_pos wp 2)
  apply le_of_mul_le_mul_right _ (pow_pos zp 54)
  calc
    _ = (1944*Z^11)^5 := by dsimp only [Z]; ring
    _ ≤ ((5*K*L^11)*W^2)^5 := pow
    _ = (5*K*L^11)^5*(W^5)^2 := by ring
    _ ≤ (5*K*L^11)^5*(C*Z^27)^2 := mul_le_mul_of_nonneg_left size (by positivity)
    _ = _ := by dsimp only [Z]; ring

/-- One bound on a quotient evaluated at the least root suffices.
The hypotheses use the least root and the axial gaps. -/
theorem cutoff_from_least {g : Grid ℤ} (hg : SortedRootGrid g) {s t a b c d C : ℤ}
    (sp : 0 < s) (tp : 0 < t)
    (ea : g 0 1^3-g 0 0^3=s*a) (eb : g 0 2^3-g 0 1^3=s*b)
    (ec : g 1 0^3-g 0 0^3=t*c) (ed : g 2 0^3-g 1 0^3=t*d)
    (size : ((a+b)*(c+d))^5*(horizontalSpan g*verticalSpan g)^10 ≤ C*(g 0 0)^54) :
    let B := 5^5*C
    1944^5*g 0 0 ≤ B ∧ (g 2 2)^3 ≤ B^3+2*C*B^54 := by
  let U := horizontalSpan g
  let V := verticalSpan g
  let x := g 0 0
  let P := (a+b)*(c+d)
  let W := U*V
  let B := 5^5*C
  have xp : 0 < x := hg.2.1 0 0
  have cube : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have up : 1 ≤ U := sub_pos.mpr (cube (hg.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have vp : 1 ≤ V := sub_pos.mpr (cube (hg.2.2.2.1 0 (show (0:Fin 3)<2 by decide)))
  have wp : 1 ≤ W := one_le_mul_of_one_le_of_one_le up vp
  have ueq : U=s*(a+b) := by unfold U horizontalSpan; nlinarith only [ea,eb]
  have veq : V=t*(c+d) := by unfold V verticalSpan; nlinarith only [ec,ed]
  have area : W=s*t*P := by dsimp only [W,P]; rw [ueq,veq]; ring
  have pp : 1 ≤ P := pos_of_mul_pos_right (area ▸ (show 0<W from lt_of_lt_of_le (by decide) wp))
    (by positivity)
  have base := normalized_span hg sp tp ea eb ec ed
  change 1944*x^11 ≤ 5*P*W^2 at base
  change P^5*W^10 ≤ C*x^54 at size
  have hp := pow_le_pow_left₀ (show 0 ≤ 1944*x^11 by positivity) base 5
  have h : 1944^5*x ≤ B := by
    apply le_of_mul_le_mul_right _ (pow_pos xp 54)
    calc
      _ = (1944*x^11)^5 := by ring
      _ ≤ (5*P*W^2)^5 := hp
      _ = 5^5*(P^5*W^10) := by ring
      _ ≤ 5^5*(C*x^54) := mul_le_mul_of_nonneg_left size (by decide)
      _ = _ := by dsimp [B]; ring
  have xb : x ≤ B := (show x ≤ 1944^5*x by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by decide : (1:ℤ) ≤ 1944^5) xp.le).trans h
  have cp : 0 ≤ C := nonneg_of_mul_nonneg_left ((show 0 ≤ P^5*W^10 by positivity).trans size)
    (pow_pos xp 54)
  have wh : W ≤ C*B^54 := calc
    _ ≤ W^10 := by simpa using pow_le_pow_right₀ wp (show 1 ≤ 10 by decide)
    _ ≤ P^5*W^10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ pp)
    _ ≤ C*x^54 := size
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xb 54) cp
  have uw : U ≤ W := le_mul_of_one_le_right (zero_le_one.trans up) vp
  have vw : V ≤ W := le_mul_of_one_le_left (zero_le_one.trans vp) up
  refine ⟨h,?_⟩
  have rect : (g 2 2)^3=x^3+U+V := by
    dsimp [x,U,V,horizontalSpan,verticalSpan]
    linarith only [AxialSearch.rectangle hg 0 2 0 2]
  rw [rect]
  linarith only [pow_le_pow_left₀ xp.le xb 3,uw.trans wh,vw.trans wh]

#print axioms normalized_span
#print axioms power_cutoff
#print axioms cutoff_from_least

end OMA.SemiMagicCubes.WholeSquareTensorCurvature
