import WholeSquareProjectiveTransversalGrowth

/-! The two consecutive cube rectangles and the two physical roots outside
them. The mixed root-step product has a positive integral quotient at the
actual projective transversal normalization. -/
namespace OMA.SemiMagicCubes.WholeSquarePhysicalTransversalBridge

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareProjectiveTransversalFiniteness
open WholeSquareProjectiveTransversalGrowth

abbrev a (g : Grid ℤ) := g 0 0
abbrev b (g : Grid ℤ) := g 0 1
abbrev c (g : Grid ℤ) := g 1 0
abbrev d (g : Grid ℤ) := g 1 1
abbrev e (g : Grid ℤ) := g 0 2
abbrev f (g : Grid ℤ) := g 1 2
abbrev h (g : Grid ℤ) := g 2 0
abbrev i (g : Grid ℤ) := g 2 1
abbrev Z (g : Grid ℤ) := g 2 2

def verticalStep (g : Grid ℤ) := f g-e g
def horizontalStep (g : Grid ℤ) := i g-h g

/-- The diagonal rectangles share the centre. The two unused corners form
a third cube pair on the outer scale, with the smaller defect `a^3`. -/
theorem physical_cubes {g : Grid ℤ} (hg : SortedRootGrid g) :
    (d g)^3+(a g)^3=(b g)^3+(c g)^3 ∧
    (Z g)^3+(d g)^3=(f g)^3+(i g)^3 ∧
    (Z g)^3+(a g)^3=(e g)^3+(h g)^3 ∧
    (f g)^3-(e g)^3=(c g)^3-(a g)^3 ∧
    (i g)^3-(h g)^3=(b g)^3-(a g)^3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination AxialSearch.rectangle hg 1 0 1 0
  · linear_combination AxialSearch.rectangle hg 2 1 2 1
  · linear_combination AxialSearch.rectangle hg 2 0 2 0
  · linear_combination AxialSearch.rectangle hg 1 0 2 0
  · linear_combination AxialSearch.rectangle hg 2 0 1 0

/-- The exact reduced numerator and denominator of the first rectangle
cancel the common complementary corner. -/
theorem lower_rect_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    ((leftRatio g).num.natAbs:ℤ)*(b g*c g) = ((leftRatio g).den:ℤ)*(a g*d g) := by
  let n := (leftRatio g).num.natAbs
  let r := (leftRatio g).den
  obtain ⟨k,_,p,_⟩ := actual_depths hg
  have cmp : n*score g leftSwap=r*score g 1 := by rw [p,k]; dsimp [n,r]; ac_rfl
  have cmpz : (n:ℤ)*(score g leftSwap:ℤ)=(r:ℤ)*(score g 1:ℤ) := by exact_mod_cast cmp
  apply mul_right_cancel₀ (hg.2.1 2 2).ne'
  calc _ = (n:ℤ)*transProd g leftSwap := by change _ = (n:ℤ)*(b g*c g*Z g); ring
    _ = (transversalContent g:ℤ)*((n:ℤ)*(score g leftSwap:ℤ)) := by
      rw [←score_product hg leftSwap]; ring
    _ = (transversalContent g:ℤ)*((r:ℤ)*(score g 1:ℤ)) := by rw [cmpz]
    _ = (r:ℤ)*transProd g 1 := by rw [←score_product hg 1]; ring
    _ = _ := by change (r:ℤ)*(a g*d g*Z g)=_; ring

private theorem mixed_dvd {g : Grid ℤ} {n r : ℤ} (nr : n*(b g*c g)=r*(a g*d g)) :
    (transversalContent g:ℤ) ∣ n*a g*b g*c g*verticalStep g*horizontalStep g := by
  let G : ℤ := transversalContent g
  let A := n*a g*b g*c g
  have v₀ : G ∣ A*(f g*i g) := by
    have q := dvd_mul_of_dvd_right (content_dvd g rightSwap) (n*b g*c g)
    change G ∣ (n*b g*c g)*(a g*f g*i g) at q
    convert q using 1
    dsimp [A]
    ring
  have v₁ : G ∣ A*(f g*h g) := by
    have q := dvd_mul_of_dvd_right (content_dvd g (leftSwap*rightSwap)) (n*a g*c g)
    change G ∣ (n*a g*c g)*(b g*f g*h g) at q
    convert q using 1
    dsimp [A]
    ring
  have v₂ : G ∣ A*(e g*i g) := by
    have q := dvd_mul_of_dvd_right (content_dvd g (rightSwap*leftSwap)) (n*a g*b g)
    change G ∣ (n*a g*b g)*(e g*c g*i g) at q
    convert q using 1
    dsimp [A]
    ring
  have v₃ : G ∣ A*(e g*h g) := by
    have q := dvd_mul_of_dvd_right (content_dvd g (Equiv.swap 0 2)) (r*(a g)^2)
    change G ∣ (r*(a g)^2)*(e g*d g*h g) at q
    convert q using 1
    dsimp [A]
    linear_combination (a g*e g*h g)*nr
  change G ∣ A*verticalStep g*horizontalStep g
  have eq : A*verticalStep g*horizontalStep g = A*(f g*i g)-A*(f g*h g)-(A*(e g*i g)-A*(e g*h g)) := by
    unfold verticalStep horizontalStep
    ring
  rw [eq]
  exact dvd_sub (dvd_sub v₀ v₁) (dvd_sub v₂ v₃)

/-- The actual mixed step product yields a positive integer after division
by the physical centre and the largest root. -/
theorem mixed_bridge {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ J : ℤ, 0<J ∧
      ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)*b g*c g*verticalStep g*horizontalStep g
        =d g*Z g*J := by
  let n : ℤ := (leftRatio g).num.natAbs
  let k : ℤ := score g 1
  have np : 0<n := by
    have e := (actual_depths hg).1
    have dis : (leftRatio g).num.natAbs ∣ score g 1 := ⟨leftDepth g,e.trans (Nat.mul_comm _ _)⟩
    dsimp [n]
    exact_mod_cast Nat.pos_of_dvd_of_pos dis (score_pos hg 1)
  have kp : 0<k := by dsimp [k]; exact_mod_cast score_pos hg 1
  have vp : 0<verticalStep g := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1))
  have hp : 0<horizontalStep g := sub_pos.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
  obtain ⟨J,hJ⟩ := mixed_dvd (lower_rect_product hg)
  have product := score_product hg 1
  change (transversalContent g:ℤ)*k=a g*d g*Z g at product
  have out : n*k*b g*c g*verticalStep g*horizontalStep g=d g*Z g*J := by
    apply mul_left_cancel₀ (hg.2.1 0 0).ne'
    linear_combination k*hJ+J*product
  have pos : 0<n*k*b g*c g*verticalStep g*horizontalStep g :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos np kp) (hg.2.1 0 1)) (hg.2.1 1 0)) vp) hp
  exact ⟨J,pos_of_mul_pos_right (out ▸ pos) (mul_pos (hg.2.1 1 1) (hg.2.1 2 2)).le,out⟩

def cubeNorm (x y : ℤ) := x^2+x*y+y^2

/-- The same positive quotient satisfies an exact relation retaining both
cube defects. This is the identity behind the two small relative errors. -/
theorem mixed_norm_identity {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ J : ℤ, 0<J ∧
      d g*Z g*J*cubeNorm (f g) (e g)*cubeNorm (i g) (h g)
        = ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)*b g*c g*((b g*c g)^3-(a g*d g)^3) := by
  obtain ⟨de,_,_,ve,he⟩ := physical_cubes hg
  obtain ⟨J,Jp,Jv⟩ := mixed_bridge hg
  let nk : ℤ := ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)
  have vn : verticalStep g*cubeNorm (f g) (e g)=(c g)^3-(a g)^3 := by
    unfold verticalStep cubeNorm
    linear_combination ve
  have hn : horizontalStep g*cubeNorm (i g) (h g)=(b g)^3-(a g)^3 := by
    unfold horizontalStep cubeNorm
    linear_combination he
  refine ⟨J,Jp,?_⟩
  calc _ = (nk*b g*c g)*(verticalStep g*cubeNorm (f g) (e g))*
      (horizontalStep g*cubeNorm (i g) (h g)) := by rw [←Jv]; dsimp [nk]; ring
    _ = _ := by
      rw [vn,hn]
      have delta : ((c g)^3-(a g)^3)*((b g)^3-(a g)^3)=(b g*c g)^3-(a g*d g)^3 := by
        linear_combination (a g)^3*de
      calc _ = (nk*b g*c g)*(((c g)^3-(a g)^3)*((b g)^3-(a g)^3)) := by ring
        _ = _ := by rw [delta]

private theorem chord_step {x y u v : ℤ} (xp : 0<x) (xy : x<y)
    (up : 0<u) (eq : y^3-x^3=v^3-u^3) :
    (y-x)*y^2<v^3 := by
  have p := mul_pos (sub_pos.mpr xy) (add_pos (mul_pos xp (xp.trans xy)) (sq_pos_of_pos xp))
  nlinarith only [p,eq,pow_pos up 3]

/-- Joint archimedean saving from both missing corners, with an absolute
integer quotient and no restriction on the two aspect ratios. -/
theorem mixed_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    d g*Z g*(f g*i g)^2 <
      ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)*(b g*c g)^4 := by
  obtain ⟨_,_,_,ve,he⟩ := physical_cubes hg
  have up : 0<verticalStep g := by unfold verticalStep; exact sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have vp : 0<horizontalStep g := by unfold horizontalStep; exact sub_pos.mpr (hg.2.2.1 2 (by decide))
  have v := chord_step (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide)) (hg.2.1 0 0) ve
  have h := chord_step (hg.2.1 2 0) (hg.2.2.1 2 (show (0:Fin 3)<1 by decide)) (hg.2.1 0 0) he
  change verticalStep g*(f g)^2<(c g)^3 at v
  change horizontalStep g*(i g)^2<(b g)^3 at h
  have vc := mul_pos up (sq_pos_of_pos (hg.2.1 1 2))
  have hc := mul_pos vp (sq_pos_of_pos (hg.2.1 2 1))
  have prod : verticalStep g*horizontalStep g*(f g*i g)^2<(b g*c g)^3 := by
    calc _ = (verticalStep g*(f g)^2)*(horizontalStep g*(i g)^2) := by ring
      _ < (c g)^3*(b g)^3 := mul_lt_mul'' v h vc.le hc.le
      _ = _ := by ring
  let nk : ℤ := ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)
  obtain ⟨J,Jp,Jv⟩ := mixed_bridge hg
  have basic : d g*Z g ≤ nk*b g*c g*verticalStep g*horizontalStep g := by
    rw [Jv]
    exact le_mul_of_one_le_right (mul_pos (hg.2.1 1 1) (hg.2.1 2 2)).le (by omega)
  have co : 0<nk*b g*c g := by
    have positive := (mul_pos (hg.2.1 1 1) (hg.2.1 2 2)).trans_le basic
    exact pos_of_mul_pos_left (pos_of_mul_pos_left positive vp.le) up.le
  calc d g*Z g*(f g*i g)^2 ≤ (nk*b g*c g*verticalStep g*horizontalStep g)*(f g*i g)^2 :=
      mul_le_mul_of_nonneg_right basic (sq_nonneg _)
    _ = (nk*b g*c g)*(verticalStep g*horizontalStep g*(f g*i g)^2) := by ring
    _ < (nk*b g*c g)*(b g*c g)^3 := mul_lt_mul_of_pos_left prod co
    _ = _ := by dsimp [nk]; ring

/-- The upper separation has fifth-power cost in the actual smaller arm.
The lower rectangle enters through its smaller middle root. -/
theorem smaller_arm_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (min (f g) (i g))^5 <
      ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)*(d g)^3*(min (b g) (c g))^4 := by
  let U := min (f g) (i g)
  let L := min (b g) (c g)
  let nk : ℤ := ((leftRatio g).num.natAbs:ℤ)*(score g 1:ℤ)
  have up : 0<U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have lp : 0<L := lt_min (hg.2.1 0 1) (hg.2.1 1 0)
  have dp := hg.2.1 1 1
  have uz : U≤Z g := (min_le_left _ _).trans (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2)).le
  have uprod : U^2≤f g*i g := by
    rw [pow_two]
    exact mul_le_mul (show U ≤ f g from min_le_left _ _) (show U ≤ i g from min_le_right _ _) up.le (hg.2.1 1 2).le
  have four : U^4≤(f g*i g)^2 := by
    simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg U) uprod 2
  have bc : b g*c g≤d g*L := by
    rcases le_total (b g) (c g) with le|le
    · rw [show L=b g from min_eq_left le,mul_comm (b g) (c g)]
      exact mul_le_mul_of_nonneg_right (hg.2.2.1 1 (by decide : (0:Fin 3)<1)).le (hg.2.1 0 1).le
    · rw [show L=c g from min_eq_right le]
      exact mul_le_mul_of_nonneg_right (hg.2.2.2.1 1 (by decide : (0:Fin 3)<1)).le (hg.2.1 1 0).le
  apply (mul_lt_mul_iff_right₀ dp).mp
  calc d g*U^5 = d g*(U*U^4) := by ring
    _ ≤ d g*(Z g*(f g*i g)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul uz four (pow_nonneg up.le 4) (hg.2.1 2 2).le) dp.le
    _ = d g*Z g*(f g*i g)^2 := by ring
    _ < nk*(b g*c g)^4 := mixed_height hg
    _ ≤ nk*(d g*L)^4 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos (hg.2.1 0 1) (hg.2.1 1 0)).le bc 4) (by dsimp [nk]; positivity)
    _ = d g*(nk*(d g)^3*L^4) := by ring

#print axioms physical_cubes
#print axioms lower_rect_product
#print axioms mixed_bridge
#print axioms mixed_norm_identity
#print axioms mixed_height
#print axioms smaller_arm_height
end OMA.SemiMagicCubes.WholeSquarePhysicalTransversalBridge
