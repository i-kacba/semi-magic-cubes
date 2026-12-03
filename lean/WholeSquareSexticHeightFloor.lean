import WholeSquareSexticMatchParts
import WholeSquareHessePhaseResultant
import WholeSquareGapUpperProduct
import WholeSquarePhysicalTransversalBridge

/-! The exact gap product and a lower bound for the full Runge score ratio,
followed by a geometric interval retaining the transversal content. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticHeightFloor

open ResearchClaims WholeSquareSexticWeightedGrid WholeSquareSexticActualAverage
open WholeSquareSexticMatchParts WholeSquareProjectiveTransversalFiniteness
open WholeSquarePhysicalTransversalBridge
open WholeSquareRunge.Joint (residual slopeDet valueDet)

def outerProduct (g : Grid ℤ) := (Z g^3-h g^3)*(Z g^3-e g^3)

def scoreProduct {g : Grid ℤ} (hg : SortedRootGrid g) (P Q : Axis → WholeSquareRunge.Data) :=
  (∏ x : Axis, gap hg x)^6*(∏ x : Axis, score hg x (P x) (Q x))^3

private theorem cube_strict : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)

private theorem raw_line {g : Grid ℤ} (hg : SortedRootGrid g) (x : Axis) :
    gap hg x * scale hg x^3 =
      Sum.elim (fun _ : Fin 3 => Z g^3-h g^3) (fun _ : Fin 3 => Z g^3-e g^3) x := by
  have cl := AxialSearch.rectangle (sortedAxis hg x) (index x) 2 2 0
  let T := lineAt hg x
  have line (j : Fin 3) : atAxis g x (index x) j = T.d*T.a j := T.eq j
  rw [line 2, line 0, mul_pow, mul_pow] at cl
  have eq : gap hg x * scale hg x^3 = atAxis g x 2 2^3-atAxis g x 2 0^3 := by
    change (T.a 2^3-T.a 0^3)*T.d^3 = _
    linear_combination cl
  rw [eq]
  cases x <;> rfl

theorem outer_exact {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ x : Axis, gap hg x)*(totalC hg)^3=(outerProduct g)^3 := by
  calc
    _ = ∏ x : Axis, gap hg x*scale hg x^3 := by
      rw [totalC, Finset.prod_mul_distrib, Finset.prod_pow]
    _ = _ := by
      simp only [raw_line hg, Axis, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fin.prod_univ_three, outerProduct]
      ring

private theorem outer_positive {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < outerProduct g :=
  mul_pos
    (sub_pos.mpr (cube_strict (hg.2.2.1 2 (by decide : (0:Fin 3) < 2))))
    (sub_pos.mpr (cube_strict (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 2))))

theorem outer_floor {g : Grid ℤ} (hg : SortedRootGrid g) : Z g^5 < 5*outerProduct g := by
  have zp := hg.2.1 2 2
  have hz := hg.2.2.1 2 (by decide : (0:Fin 3) < 2)
  have ez := hg.2.2.2.1 2 (by decide : (0:Fin 3) < 2)
  have ih := hg.2.2.1 2 (by decide : (0:Fin 3) < 1)
  have fe := hg.2.2.2.1 2 (by decide : (0:Fin 3) < 1)
  have iz := hg.2.2.1 2 (by decide : (1:Fin 3) < 2)
  have fz := hg.2.2.2.1 2 (by decide : (1:Fin 3) < 2)
  have touch := WholeSquareFarArmSteps.both_incident hg
    (by decide : (1:Fin 3) < 2) (by decide : (1:Fin 3) < 2)
  change Z g ≤ 5*(Z g-i g)*(Z g-f g) at touch
  have cmp : (Z g-i g)*(Z g-f g) ≤ (Z g-h g)*(Z g-e g) :=
    mul_le_mul (by exact sub_le_sub_left ih.le _) (by exact sub_le_sub_left fe.le _)
      (sub_nonneg.mpr fz.le) (sub_nonneg.mpr hz.le)
  have ch := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 2 0) hz).1
  have ce := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 0 2) ez).1
  calc Z g^5 = Z g^4*Z g := by ring
    _ ≤ Z g^4*(5*((Z g-h g)*(Z g-e g))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by linear_combination (norm := (ring_nf; omega)) touch :
        Z g ≤ 5*((Z g-i g)*(Z g-f g))).trans
          (mul_le_mul_of_nonneg_left cmp (by decide))
    _ = 5*(((Z g-h g)*Z g^2)*((Z g-e g)*Z g^2)) := by ring
    _ < _ := mul_lt_mul_of_pos_left
      (mul_lt_mul'' ch ce (by positivity) (by positivity)) (by decide)

theorem content_gap {g : Grid ℤ} (hg : SortedRootGrid g) :
    (transversalContent g:ℤ)^6 < SixGaps.gapProduct g ∧
      16*SixGaps.gapProduct g ≤ outerProduct g^3 := by
  have Gp := WholeSquareProjectiveTransversalFiniteness.content_pos hg.2.1
  have dv : (transversalContent g:ℤ) ∣ (Matrix.of g).det :=
    ⟨_, WholeSquareHessePhaseResultant.det_projective g⟩
  refine ⟨(pow_le_pow_left₀ Gp.le (Int.le_of_dvd (RootDeterminant.det_pos_int hg) dv) 6).trans_lt
    (WholeSquareUniformGap.det_sixth_lt_product hg), ?_⟩
  let x := f g^3-e g^3
  let y := Z g^3-f g^3
  let u := i g^3-h g^3
  let v := Z g^3-i g^3
  have xp : 0 ≤ x := (sub_pos.mpr (cube_strict (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 1)))).le
  have yp : 0 ≤ y := (sub_pos.mpr (cube_strict (hg.2.2.2.1 2 (by decide : (1:Fin 3) < 2)))).le
  have up : 0 ≤ u := (sub_pos.mpr (cube_strict (hg.2.2.1 2 (by decide : (0:Fin 3) < 1)))).le
  have vp : 0 ≤ v := (sub_pos.mpr (cube_strict (hg.2.2.1 2 (by decide : (1:Fin 3) < 2)))).le
  have dx : SixGaps.gapProduct g = (x*(x+y)*y)*(u*(u+v)*v) := by
    rw [WholeSquareGapUpperProduct.delta_eq_far_chords hg]
    change (x*(Z g^3-e g^3)*y)*(u*(Z g^3-h g^3)*v) = _
    dsimp [x,y,u,v]
    ring
  have o : outerProduct g=(u+v)*(x+y) := by unfold outerProduct; dsimp [x,y,u,v]; ring
  rw [dx,o]
  calc 16*((x*(x+y)*y)*(u*(u+v)*v)) = (4*(x*(x+y)*y))*(4*(u*(u+v)*v)) := by ring
    _ ≤ (x+y)^3*(u+v)^3 :=
      mul_le_mul (WholeSquareGapUpperProduct.axis_balance xp yp).2.2
        (WholeSquareGapUpperProduct.axis_balance up vp).2.2 (by positivity) (by positivity)
    _ = ((u+v)*(x+y))^3 := by ring

private theorem content_dvd_transversal {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) : totalC hg ∣ (transversalContent g:ℤ) := by
  have eq : totalC hg=(WholeSquareProjectiveCellFactors.scales g:ℤ) := by
    rw [totalC, Fintype.prod_sum_type, WholeSquareProjectiveCellFactors.scales]
    push_cast
    rfl
  rw [eq]
  exact_mod_cast (show WholeSquareProjectiveCellFactors.scales g ∣ transversalContent g from
    ⟨_, WholeSquareProjectiveCellFactors.exact_content (show g∈WholeSquarePrimitiveFiniteness.candidates
      from ⟨hg,prim⟩)⟩)

theorem content_square_lt {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) :
    (totalC hg)^2 ≤ (transversalContent g:ℤ)^2 ∧
      (transversalContent g:ℤ)^2 < outerProduct g := by
  have cp : 0 < totalC hg := Finset.prod_pos fun x _ => (lineAt hg x).pos
  have Gp := WholeSquareProjectiveTransversalFiniteness.content_pos hg.2.1
  obtain ⟨lo,hi⟩ := content_gap hg
  have dpos := (pow_pos Gp 6).trans lo
  refine ⟨pow_le_pow_left₀ cp.le (Int.le_of_dvd Gp (content_dvd_transversal hg prim)) 2,
    cube_strict.lt_iff_lt.mp ?_⟩
  rw [←pow_mul]
  exact lo.trans_le ((le_mul_of_one_le_left dpos.le (by decide : (1:ℤ) ≤ 16)).trans hi)

private theorem residual_one {d v : ℤ} (dp : 0 < d) : 1 ≤ residual d v := by
  have kd : (Int.gcd (d^3) v:ℤ) ∣ d^3 := Int.gcd_dvd_left _ _
  have he : (Int.gcd (d^3) v:ℤ)*residual d v=d^3 := Int.mul_ediv_cancel' kd
  have hp := pos_of_mul_pos_right (he ▸ pow_pos dp 3)
    (Int.natCast_nonneg (Int.gcd (d^3) v))
  omega

theorem score_lower {g : Grid ℤ} (hg : SortedRootGrid g) (P Q : Axis → WholeSquareRunge.Data) :
    0 < scoreProduct hg P Q ∧ outerProduct g^99 ≤ scoreProduct hg P Q*(totalC hg)^99 := by
  let K := ∏ x : Axis, gap hg x
  let S := ∏ x : Axis, score hg x (P x) (Q x)
  let C := totalC hg
  have cp : 0 < C := Finset.prod_pos fun x _ => (lineAt hg x).pos
  have kp : 0 < K := pos_of_mul_pos_left (outer_exact hg ▸ pow_pos (outer_positive hg) 3)
    (pow_nonneg cp.le 3)
  have gapP (x : Axis) : 0 < gap hg x := by
    apply pos_of_mul_pos_left (b:=scale hg x^3) _ (pow_nonneg (lineAt hg x).pos.le 3)
    rw [raw_line hg x]
    cases x with
    | inl i => exact sub_pos.mpr (cube_strict (hg.2.2.1 2 (by decide : (0:Fin 3) < 2)))
    | inr j => exact sub_pos.mpr (cube_strict (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 2)))
  have ss : K^9 ≤ S := by
    unfold K S
    rw [←Finset.prod_pow]
    apply Finset.prod_le_prod (fun x _ => pow_nonneg (gapP x).le 9)
    intro x _
    have s := residual_one (v:=slopeDet (P x) (Q x)) (lineAt hg x).pos
    have v := residual_one (v:=valueDet (P x) (Q x)) (lineAt hg x).pos
    have s3 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) s 3
    rw [one_pow] at s3
    unfold score
    exact (le_mul_of_one_le_right (pow_nonneg (gapP x).le 9) s3).trans
      (le_mul_of_one_le_right (mul_nonneg (pow_nonneg (gapP x).le 9) (by omega)) v)
  have sp := (pow_pos kp 9).trans_le ss
  refine ⟨mul_pos (pow_pos kp 6) (pow_pos sp 3), ?_⟩
  calc outerProduct g^99 = (outerProduct g^3)^33 := by ring
    _ = (K*C^3)^33 := by rw [outer_exact hg]
    _ = (K^6*(K^9)^3)*C^99 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg kp.le 9) ss 3)
        (pow_nonneg kp.le 6)) (pow_nonneg cp.le 99)

/-- The two signed-minor gcds on all six lines, with their actual weights. -/
def minorGcdProduct {g : Grid ℤ} (hg : SortedRootGrid g) (P Q : Axis → WholeSquareRunge.Data) :=
  ∏ x : Axis, (Int.gcd (scale hg x^3) (slopeDet (P x) (Q x)):ℤ)^3*
    (Int.gcd (scale hg x^3) (valueDet (P x) (Q x)):ℤ)

/-- This identity keeps the joint height on both axes and every content
factor. The only remaining dependence on the two Runge minors is explicit. -/
theorem joint_exact {g : Grid ℤ} (hg : SortedRootGrid g) (P Q : Axis → WholeSquareRunge.Data) :
    scoreProduct hg P Q*(totalC hg)^63*(minorGcdProduct hg P Q)^3=outerProduct g^99 := by
  let K := ∏ x : Axis, gap hg x
  let S := ∏ x : Axis, score hg x (P x) (Q x)
  let D := minorGcdProduct hg P Q
  let C := totalC hg
  have local_eq (x : Axis) :
      score hg x (P x) (Q x)*
        ((Int.gcd (scale hg x^3) (slopeDet (P x) (Q x)):ℤ)^3*
          (Int.gcd (scale hg x^3) (valueDet (P x) (Q x)):ℤ)) =
      gap hg x^9*scale hg x^12 := by
    let d₀ := scale hg x
    let s := slopeDet (P x) (Q x)
    let v := valueDet (P x) (Q x)
    have canc (n : ℤ) : residual d₀ n*(Int.gcd (d₀^3) n:ℤ)=d₀^3 :=
      Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    calc
      _ = gap hg x^9*(residual d₀ s*(Int.gcd (d₀^3) s:ℤ))^3*
          (residual d₀ v*(Int.gcd (d₀^3) v:ℤ)) := by
        unfold score
        change gap hg x^9*residual d₀ s^3*residual d₀ v*
          ((Int.gcd (d₀^3) s:ℤ)^3*(Int.gcd (d₀^3) v:ℤ))=_
        ring
      _ = _ := by rw [canc,canc]; change gap hg x^9*(d₀^3)^3*d₀^3=gap hg x^9*d₀^12; ring
  have h : S*D=K^9*C^12 := by
    unfold S D minorGcdProduct K C totalC
    rw [←Finset.prod_mul_distrib,←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => local_eq x
  calc
    _ = K^6*(S*D)^3*C^63 := by
      change K^6*S^3*C^63*D^3=_
      ring
    _ = (K*C^3)^33 := by rw [h]; ring
    _ = _ := by
      change ((∏ x : Axis, gap hg x)*(totalC hg)^3)^33=_
      rw [outer_exact hg]
      ring

private theorem weight_upper {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    0 < Astar hg prim*remaining hg prim ∧
      Astar hg prim*remaining hg prim ≤ (totalC hg)^2*Z g^2 := by
  let C := totalC hg
  let G := totalG hg
  let D : ℤ := (J hg prim:ℤ)*(L hg prim:ℤ)
  have cp : 0 < C := Finset.prod_pos fun x _ => (lineAt hg x).pos
  have gp : 0 < G := by
    change 0 < (sharedProduct hg:ℤ)
    exact_mod_cast sharedProduct_pos hg
  have gd : G ∣ C := by
    unfold G C totalG totalC sharedProduct
    push_cast
    apply Finset.prod_dvd_prod_of_dvd
    intro x _
    use privateScale hg x
    rw [mul_comm]
    have eq := WholeSquareSexticPrivateCredit.private_scale (sortedAxis hg x)
      (primitiveAxis prim x) (lineAt hg x)
    have ez := congrArg (fun n : ℕ => (n:ℤ)) eq
    rw [Nat.cast_mul, Int.toNat_of_nonneg (lineAt hg x).pos.le] at ez
    exact ez.symm
  have dG : D ∣ G := by
    change (J hg prim:ℤ)*(L hg prim:ℤ) ∣ (sharedProduct hg:ℤ)
    exact_mod_cast jl_dvd hg prim
  have dC := dG.trans gd
  have dp : 0 < D := mul_pos
    (by exact_mod_cast supportedPart_pos _ _) (by exact_mod_cast supportedPart_pos _ _)
  have gp' := Int.ediv_mul_cancel dG
  have cp' := Int.ediv_mul_cancel dC
  have Cq := pos_of_mul_pos_left (cp' ▸ cp) dp.le
  have Gq := pos_of_mul_pos_left (gp' ▸ gp) dp.le
  have D1 : 1 ≤ D := by omega
  have cle : C/D ≤ C := by
    exact (le_mul_of_one_le_right Cq.le D1).trans_eq cp'
  have gle : G/D ≤ G := by
    exact (le_mul_of_one_le_right Gq.le D1).trans_eq gp'
  have Ap : 0 < Astar hg prim := mul_pos Cq Gq
  have Au : Astar hg prim ≤ C^2 := by
    change C/D*(G/D) ≤ C^2
    rw [pow_two]
    exact mul_le_mul cle (gle.trans (Int.le_of_dvd cp gd)) Gq.le cp.le
  let B : ℤ := Jb hg prim
  let T : ℤ := onePowerPart hg prim
  have bp : 0 < B := by
    change 0 < (Jb hg prim:ℤ)
    exact_mod_cast supportedPart_pos _ _
  have tp : 0 < T := by
    change 0 < (onePowerPart hg prim:ℤ)
    exact_mod_cast supportedPart_pos _ _
  have bd : B∣T := by
    change (Jb hg prim:ℤ)∣(onePowerPart hg prim:ℤ)
    exact_mod_cast jb_dvd hg prim
  have eq := Int.ediv_mul_cancel bd
  have tq := pos_of_mul_pos_left (eq ▸ tp) bp.le
  have rp : 0 < remaining hg prim :=
    mul_pos (mul_pos (mul_pos (pow_pos (by exact_mod_cast supportedPart_pos _ _) 4)
      tq) (by exact_mod_cast WholeSquareSexticWeightedGrid.content_pos hg prim))
      (by exact_mod_cast supportedPart_pos _ _)
  have factor : remaining hg prim*B=(ordinaryPart hg prim:ℤ)^4*T*
      (WholeSquareCanonicalFibres.content g:ℤ)*(ordinaryStrip hg prim:ℤ) := by
    change (ordinaryPart hg prim:ℤ)^4*(T/B)*(WholeSquareCanonicalFibres.content g:ℤ)*
      (ordinaryStrip hg prim:ℤ)*B=_
    linear_combination (ordinaryPart hg prim:ℤ)^4*(WholeSquareCanonicalFibres.content g:ℤ)*
      (ordinaryStrip hg prim:ℤ)*eq
  have w := weighted_height hg prim
  change 4*((ordinaryPart hg prim:ℤ)^4*T*(WholeSquareCanonicalFibres.content g:ℤ)*
    (ordinaryStrip hg prim:ℤ)) < 3*Z g^2 at w
  rw [←factor] at w
  have B1 : 1 ≤ B := by omega
  have ru := le_mul_of_one_le_right rp.le B1
  have ru' : remaining hg prim ≤ Z g^2 := by linarith only [w,ru,sq_nonneg (Z g)]
  exact ⟨mul_pos Ap rp, mul_le_mul Au ru' rp.le (sq_nonneg C)⟩

/-- Even with maximal cancellation of the signed-minor gcds, the normalized
score has a floor of degree 391/2 in the largest root. -/
theorem normalized_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (P Q : Axis → WholeSquareRunge.Data) :
    Z g^391*(Astar hg prim*remaining hg prim)^12*(totalC hg)^8 < 
      5^83*(scoreProduct hg P Q)^2 := by
  let Z₀ := Z g
  let C := totalC hg
  let N := Astar hg prim*remaining hg prim
  let F := scoreProduct hg P Q
  let W := outerProduct g
  change Z₀^391*N^12*C^8 < 5^83*F^2
  have zp : 0 < Z₀ := hg.2.1 2 2
  have cp : 0 < C := Finset.prod_pos fun x _ => (lineAt hg x).pos
  have wp : 0 < W := outer_positive hg
  obtain ⟨fp, fs⟩ := score_lower hg P Q
  obtain ⟨np, nw⟩ := weight_upper hg prim
  have cW : C^2 < W := (content_square_lt hg prim).1.trans_lt (content_square_lt hg prim).2
  have h1 : W^198 ≤ F^2*C^198 := by
    calc W^198 = (W^99)^2 := by ring
      _ ≤ (F*C^99)^2 := pow_le_pow_left₀ (pow_nonneg wp.le 99) fs 2
      _ = _ := by ring
  have h2 : N^12 ≤ C^24*Z₀^24 := by
    exact (pow_le_pow_left₀ np.le nw 12).trans_eq (by ring)
  have h3 : C^230 < W^115 := by
    exact (show C^230=(C^2)^115 by ring).trans_lt
      (pow_lt_pow_left₀ cW (sq_nonneg C) (by decide))
  have hh : W^198*(N^12*C^8) < (F^2*Z₀^24)*W^115 := by
    calc
      _ ≤ (F^2*C^198)*((C^24*Z₀^24)*C^8) := by
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (pow_nonneg cp.le 8))
          (by positivity) (by positivity)
      _ = (F^2*Z₀^24)*C^230 := by ring
      _ < _ := mul_lt_mul_of_pos_left h3 (by positivity)
  have hh' : W^83*(N^12*C^8) < F^2*Z₀^24 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos wp 115)).mp
    linear_combination (norm := (ring_nf; omega)) hh
  have far := (pow_lt_pow_left₀ (outer_floor hg) (pow_nonneg zp.le 5) (by decide : 83≠0)).le
  have hf : Z₀^415*(N^12*C^8) < (5^83*F^2)*Z₀^24 := by
    calc _ = (Z₀^5)^83*(N^12*C^8) := by ring
      _ ≤ (5*W)^83*(N^12*C^8) := mul_le_mul_of_nonneg_right far (by positivity)
      _ = 5^83*(W^83*(N^12*C^8)) := by ring
      _ < _ := by
        rw [show (5:ℤ)^83*F^2*Z₀^24=5^83*(F^2*Z₀^24) by ring]
        exact mul_lt_mul_of_pos_left hh' (by positivity)
  apply (mul_lt_mul_iff_right₀ (pow_pos zp 24)).mp
  linear_combination (norm := (ring_nf; omega)) hf

/-- An 83rd-power score cap would itself bound the height, even without the
84th-power lower inequality from the nine crossings. -/
theorem cap_forces_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (P Q : Axis → WholeSquareRunge.Data) {M : ℤ}
    (cap : scoreProduct hg P Q ≤ M*(Astar hg prim*remaining hg prim)^6*(totalC hg)^4*Z g^83) :
    Z g^225 < 5^83*M^2 := by
  let z := Z g
  let C := totalC hg
  let N := Astar hg prim*remaining hg prim
  have zp : 0 < z := hg.2.1 2 2
  have cp : 0 < C := Finset.prod_pos fun x _ => (lineAt hg x).pos
  have np : 0 < N := (weight_upper hg prim).1
  have lo := normalized_floor hg prim P Q
  have hi := pow_le_pow_left₀ (score_lower hg P Q).1.le cap 2
  have comb := lo.trans_le (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (5:ℤ)^83))
  change z^391*N^12*C^8 < 5^83*(M*N^6*C^4*z^83)^2 at comb
  change z^225 < 5^83*M^2
  apply (mul_lt_mul_iff_right₀ (show 0 < N^12*C^8*z^166 by positivity)).mp
  linear_combination (norm := (ring_nf; omega)) comb

/-- The final degree-84 inequality itself follows from the floor, for
arbitrary Runge data. Its scalar conclusion has no remaining height force. -/
theorem degree84_from_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (P Q : Axis → WholeSquareRunge.Data) :
    4096*(Astar hg prim*remaining hg prim)^6*(totalC hg)^4*Z g^84 < 
      3^66*scoreProduct hg P Q := by
  let z := Z g
  let N := Astar hg prim*remaining hg prim
  let C := totalC hg
  let F := scoreProduct hg P Q
  change 4096*N^6*C^4*z^84 < 3^66*F
  have zp : 0 < z := hg.2.1 2 2
  have z2 : (2:ℤ) ≤ z := by
    have a := hg.2.1 0 2
    have b := hg.2.2.2.1 2 (by decide : (0:Fin 3) < 2)
    change 0 < e g at a
    change e g < z at b
    omega
  have fp : 0 < F := (score_lower hg P Q).1
  have lo : z^391*N^12*C^8 < 5^83*F^2 := normalized_floor hg prim P Q
  by_contra! h
  have hi := pow_le_pow_left₀ (show 0 ≤ (3:ℤ)^66*F by positivity) h 2
  have scale : (4096:ℤ)^2*5^83 ≤ 3^132*z^223 :=
    (by decide : (4096:ℤ)^2*5^83 ≤ 3^132*2^223).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) z2 223) (by decide))
  have impossible : ((3:ℤ)^66*F)^2*5^83 < ((3:ℤ)^66*F)^2*5^83 := by
    calc
      _ ≤ (4096*N^6*C^4*z^84)^2*5^83 := mul_le_mul_of_nonneg_right hi (by decide)
      _ = (4096^2*5^83)*(N^12*C^8*z^168) := by ring
      _ ≤ (3^132*z^223)*(N^12*C^8*z^168) :=
        mul_le_mul_of_nonneg_right scale (by positivity)
      _ = 3^132*(z^391*N^12*C^8) := by ring
      _ < 3^132*(5^83*F^2) := mul_lt_mul_of_pos_left lo (by decide)
      _ = _ := by ring
  exact (lt_irrefl _ impossible)

def lowerMiddle (g : Grid ℤ) := min (b g) (c g)
def smallerArm (g : Grid ℤ) := min (f g) (i g)
def largerArm (g : Grid ℤ) := max (f g) (i g)
def identityWeight (g : Grid ℤ) : ℤ :=
  ((WholeSquareProjectiveTransversalGrowth.leftRatio g).num.natAbs:ℤ)*
    (WholeSquareProjectiveTransversalGrowth.score g 1:ℤ)

private theorem arm_product (g : Grid ℤ) : smallerArm g*largerArm g=f g*i g := by
  unfold smallerArm largerArm
  rcases le_total (f g) (i g) with le|le
  · rw [min_eq_left le,max_eq_right le]
  · rw [min_eq_right le,max_eq_left le,mul_comm]

private theorem arm_cubes {g : Grid ℤ} (hg : SortedRootGrid g) :
    smallerArm g^3+largerArm g^3=Z g^3+d g^3 := by
  have eq := (physical_cubes hg).2.1
  unfold smallerArm largerArm
  rcases le_total (f g) (i g) with le|le
  · rw [min_eq_left le,max_eq_right le,eq]
  · rw [min_eq_right le,max_eq_left le,add_comm,eq]

private theorem smaller_lt_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    smallerArm g < Z g :=
  lt_of_le_of_lt (min_le_left _ _) (hg.2.2.2.1 2 (by decide : (1:Fin 3) < 2))

private theorem larger_lt_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    largerArm g < Z g :=
  max_lt (hg.2.2.2.1 2 (by decide : (1:Fin 3) < 2)) (hg.2.2.1 2 (by decide : (1:Fin 3) < 2))

/-- Necessary intervals for the lower middle root and the smaller upper arm.
The physical mixed quotient retains the larger arm's square. -/
theorem arm_interval {g : Grid ℤ} (hg : SortedRootGrid g) :
    a g < lowerMiddle g ∧ lowerMiddle g < d g ∧ d g < smallerArm g ∧ smallerArm g < Z g ∧
      max (2*Z g^2) (d g^3+Z g^2) < smallerArm g^3 ∧
      smallerArm g^2+a g^3 < lowerMiddle g^3 ∧
      Z g^2 < 4*(d g^3-a g^3) ∧
      Z g*smallerArm g^2*largerArm g^2 < identityWeight g*d g^3*lowerMiddle g^4 ∧
      Z g^3*smallerArm g^2 < 4*identityWeight g*d g^3*lowerMiddle g^4 := by
  let U := smallerArm g
  let M := largerArm g
  let L₀ := lowerMiddle g
  let z := Z g
  have zp : 0 < z := hg.2.1 2 2
  have dp : 0 < d g := hg.2.1 1 1
  have up : 0 < U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have mp : 0 < M := (hg.2.1 1 2).trans_le (le_max_left _ _)
  have bp : 0 < b g := hg.2.1 0 1
  have cp : 0 < c g := hg.2.1 1 0
  have zM : M < z := larger_lt_height hg
  have uf : U ≤ f g := min_le_left _ _
  have ui : U ≤ i g := min_le_right _ _
  have bd : b g < d g := hg.2.2.2.1 1 (by decide : (0:Fin 3) < 1)
  have cd : c g < d g := hg.2.2.1 1 (by decide : (0:Fin 3) < 1)
  have bc : b g*c g ≤ d g*L₀ := by
    rcases le_total (b g) (c g) with le|le
    · rw [show L₀=b g from min_eq_left le,mul_comm (b g) (c g)]
      exact mul_le_mul_of_nonneg_right cd.le bp.le
    · rw [show L₀=c g from min_eq_right le]
      exact mul_le_mul_of_nonneg_right bd.le cp.le
  have lowerM : z < 2*M := by
    by_contra! h
    have h₁ := cube_strict.monotone h
    have h₂ := cube_strict.monotone (show U ≤ M from uf.trans (le_max_left _ _))
    have c := arm_cubes hg
    change U^3+M^3=z^3+d g^3 at c
    change (2*M)^3 ≤ z^3 at h₁
    change U^3 ≤ M^3 at h₂
    nlinarith only [c,h₁,h₂,pow_pos mp 3,pow_pos dp 3]
  have mixed : z*U^2*M^2 < identityWeight g*d g^3*L₀^4 := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    calc (z*U^2*M^2)*d g = d g*z*(f g*i g)^2 := by rw [←arm_product]; ring
      _ < identityWeight g*(b g*c g)^4 := mixed_height hg
      _ ≤ identityWeight g*(d g*L₀)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos bp cp).le bc 4)
          (by unfold identityWeight; positivity)
      _ = _ := by ring
  have cubegap : z^2+d g^3 < U^3 := by
    have l := (WholeSquareFarArmSteps.gap_bounds mp zM).1
    have le := mul_le_mul_of_nonneg_right (show 1 ≤ z-M by omega) (sq_nonneg z)
    have eq := arm_cubes hg
    change U^3+M^3=z^3+d g^3 at eq
    nlinarith only [l,le,eq]
  have mids : 2*z^2 < U^3 := by
    have p := WholeSquareGapUpperProduct.middle_floor hg
    have q := WholeSquareGapUpperProduct.middle_floor (AxialSearch.transpose_grid hg)
    change 2*z^2 < (f g)^3 at p
    change 2*z^2 < (i g)^3 at q
    rcases min_choice (f g) (i g) with e|e <;> unfold U smallerArm <;> rw [e] <;> assumption
  have left : f g^2+a g^3 < c g^3 := by
    have l := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 0 2)
      (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 1))).1
    change (f g-e g)*f g^2 < f g^3-e g^3 at l
    have le := mul_le_mul_of_nonneg_right (show 1 ≤ f g-e g by
      have h := hg.2.2.2.1 2 (by decide : (0:Fin 3) < 1)
      change e g < f g at h
      omega) (sq_nonneg (f g))
    linarith only [l,le,(physical_cubes hg).2.2.2.1]
  have right : i g^2+a g^3 < b g^3 := by
    have l := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 2 0)
      (hg.2.2.1 2 (by decide : (0:Fin 3) < 1))).1
    change (i g-h g)*i g^2 < i g^3-h g^3 at l
    have le := mul_le_mul_of_nonneg_right (show 1 ≤ i g-h g by
      have ht := hg.2.2.1 2 (by decide : (0:Fin 3) < 1)
      change h g < i g at ht
      omega) (sq_nonneg (i g))
    linarith only [l,le,(physical_cubes hg).2.2.2.2]
  have small : U^2+a g^3 < L₀^3 := by
    rcases min_choice (b g) (c g) with e|e <;> unfold L₀ lowerMiddle <;> rw [e]
    · exact (add_le_add (pow_le_pow_left₀ up.le ui 2) (le_refl (a g^3))).trans_lt right
    · exact (add_le_add (pow_le_pow_left₀ up.le uf 2) (le_refl (a g^3))).trans_lt left
  have centre : z^2 < 4*(d g^3-a g^3) := by
    have m : M^2+a g^3 < d g^3 := by
      rcases le_total (f g) (i g) with le|le
      · rw [show M=i g from max_eq_right le]
        exact right.trans (cube_strict bd)
      · rw [show M=f g from max_eq_left le]
        exact left.trans (cube_strict cd)
    have z2 := pow_lt_pow_left₀ lowerM zp.le (by decide : 2≠0)
    linarith only [m,z2]
  have both : z^3*U^2 < 4*identityWeight g*d g^3*L₀^4 := by
    have q := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lowerM zp.le (by decide : 2≠0))
      (mul_pos zp (pow_pos up 2))
    linear_combination (norm := (ring_nf; omega)) q+4*mixed
  exact ⟨lt_min (hg.2.2.1 0 (by decide : (0:Fin 3) < 1)) (hg.2.2.2.1 0 (by decide : (0:Fin 3) < 1)),
    (min_le_left _ _).trans_lt bd,
    lt_min (hg.2.2.1 1 (by decide : (1:Fin 3) < 2)) (hg.2.2.2.1 1 (by decide : (1:Fin 3) < 2)),
    smaller_lt_height hg,max_lt mids (by simpa only [add_comm] using cubegap),small,centre,mixed,both⟩

/-- The two small chords and both gaps incident to the largest root remain
visible in the transversal-content constraint. -/
theorem content_interval {g : Grid ℤ} (hg : SortedRootGrid g) :
    (transversalContent g:ℤ)^6 < 
      (b g^3-a g^3)*(c g^3-a g^3)*(Z g^3-smallerArm g^3)*
        (smallerArm g^3-d g^3)*outerProduct g ∧
      4*outerProduct g ≤ (Z g^3-a g^3)^2 ∧
      outerProduct g < Z g^3*(smallerArm g^3-lowerMiddle g^3) := by
  let H := Z g^3-h g^3
  let V := Z g^3-e g^3
  have zp : 0 < Z g := hg.2.1 2 2
  have hp : 0 < H := sub_pos.mpr (cube_strict (hg.2.2.1 2 (by decide : (0:Fin 3) < 2)))
  have vp : 0 < V := sub_pos.mpr (cube_strict (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 2)))
  have vp' : V < Z g^3 := by linarith only [pow_pos (hg.2.1 0 2) 3]
  have hp' : H < Z g^3 := by linarith only [pow_pos (hg.2.1 2 0) 3]
  obtain ⟨_,_,es,v,hv⟩ := physical_cubes hg
  have vs : V=i g^3-b g^3 := by
    change Z g^3-e g^3=i g^3-b g^3
    linear_combination es-hv
  have hs : H=f g^3-c g^3 := by
    change Z g^3-h g^3=f g^3-c g^3
    linear_combination es-v
  have cross : (Z g^3-f g^3)*(Z g^3-i g^3)=
      (Z g^3-smallerArm g^3)*(smallerArm g^3-d g^3) := by
    have x := arm_cubes hg
    rcases le_total (f g) (i g) with le|le
    · simp only [smallerArm,largerArm,min_eq_left le,max_eq_right le] at x ⊢
      linear_combination -(Z g^3-f g^3)*x
    · simp only [smallerArm,largerArm,min_eq_right le,max_eq_left le] at x ⊢
      linear_combination -(Z g^3-i g^3)*x
  refine ⟨(content_gap hg).1.trans_eq ?_,?_,?_⟩
  · rw [WholeSquareGapUpperProduct.delta_eq_far_chords hg]
    change ((f g^3-e g^3)*V*(Z g^3-f g^3))*((i g^3-h g^3)*H*(Z g^3-i g^3)) = _
    rw [v,hv]
    calc
      _ = (b g^3-a g^3)*(c g^3-a g^3)*((Z g^3-f g^3)*(Z g^3-i g^3))*(H*V) := by ring
      _ = _ := by rw [cross]; change _ = _*(H*V); ring
  · change 4*(H*V) ≤ _
    have s : H+V=Z g^3-a g^3 := by
      change (Z g^3-h g^3)+(Z g^3-e g^3)=_
      linear_combination es
    rw [←s]
    nlinarith only [sq_nonneg (H-V)]
  · change H*V < _
    rcases le_total (f g) (i g) with le|le
    · have he : H ≤ smallerArm g^3-lowerMiddle g^3 := by
        rw [hs,smallerArm,min_eq_left le]
        exact sub_le_sub_left (cube_strict.monotone (min_le_right (b g) (c g))) _
      exact (mul_lt_mul_of_pos_left vp' hp).trans_le
        (by rw [mul_comm H]; exact mul_le_mul_of_nonneg_left he (pow_nonneg zp.le 3))
    · have ve : V ≤ smallerArm g^3-lowerMiddle g^3 := by
        rw [vs,smallerArm,min_eq_right le]
        exact sub_le_sub_left (cube_strict.monotone (min_le_left (b g) (c g))) _
      exact (mul_lt_mul_of_pos_right hp' vp).trans_le
        (mul_le_mul_of_nonneg_left ve (pow_nonneg zp.le 3))

/-- Eliminating the outer product gives a content-dependent interval in
the cube of the smaller upper arm. -/
theorem content_arm_interval {g : Grid ℤ} (hg : SortedRootGrid g) :
    2*smallerArm g^3 ≤ Z g^3+d g^3 ∧
      16*(transversalContent g:ℤ)^6 <
        (b g^3-a g^3)*(c g^3-a g^3)*(Z g^3-a g^3)^2*
          ((Z g^3-d g^3)^2-(2*smallerArm g^3-Z g^3-d g^3)^2) := by
  let u := smallerArm g
  let z := Z g
  let X := b g^3-a g^3
  let Y := c g^3-a g^3
  let B := (z^3-u^3)*(u^3-d g^3)
  let P := outerProduct g
  have Xp : 0 < X := sub_pos.mpr (cube_strict (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have Yp : 0 < Y := sub_pos.mpr (cube_strict (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have up : d g < u := lt_min (hg.2.2.1 1 (by decide : (1:Fin 3)<2))
    (hg.2.2.2.1 1 (by decide : (1:Fin 3)<2))
  have Bp : 0 < B := mul_pos
    (sub_pos.mpr (cube_strict (smaller_lt_height hg))) (sub_pos.mpr (cube_strict up))
  obtain ⟨lo,hi,_⟩ := content_interval hg
  have lo' : (transversalContent g:ℤ)^6 < X*Y*B*P := by
    simpa only [X,Y,B,P,z,u,mul_assoc] using lo
  change 4*P ≤ (z^3-a g^3)^2 at hi
  have m : u ≤ largerArm g := (min_le_left _ _).trans (le_max_left _ _)
  have s := arm_cubes hg
  change u^3+largerArm g^3=z^3+d g^3 at s
  have u3 : u^3 ≤ largerArm g^3 := cube_strict.monotone m
  change 2*u^3 ≤ z^3+d g^3 ∧ 16*(transversalContent g:ℤ)^6 <
    X*Y*(z^3-a g^3)^2*((z^3-d g^3)^2-(2*u^3-z^3-d g^3)^2)
  refine ⟨by linarith only [s,u3],?_⟩
  calc
    _ < 16*(X*Y*B*P) := mul_lt_mul_of_pos_left lo' (by decide)
    _ = (4*X*Y*B)*(4*P) := by ring
    _ ≤ (4*X*Y*B)*(z^3-a g^3)^2 := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp [B]; ring

/-- With a macroscopic smaller arm, a bounded identity weight excludes a
centre of order height^(2/3). The statement uses integer powers only. -/
theorem macro_arm_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {N I : ℤ}
    (np : 0 < N) (weight : identityWeight g ≤ N)
    (macroscopic : Z g ≤ 2*smallerArm g) (centre : d g^3 ≤ I*Z g^2) :
    Z g < 16^3*N^3*I^7 := by
  have zp : 0 < Z g := hg.2.1 2 2
  have dp : 0 < d g := hg.2.1 1 1
  obtain ⟨_,ld,_,_,_,_,_,_,m⟩ := arm_interval hg
  have lp : 0 < lowerMiddle g := lt_min (hg.2.1 0 1) (hg.2.1 1 0)
  have l4 := pow_le_pow_left₀ lp.le ld.le 4
  have bound : Z g^5 < 16*N*d g^7 := by
    have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp.le macroscopic 2)
      (pow_nonneg zp.le 3)
    calc Z g^5 = Z g^3*(Z g)^2 := by ring
      _ ≤ Z g^3*(2*smallerArm g)^2 := s
      _ = 4*(Z g^3*smallerArm g^2) := by ring
      _ < 4*(4*identityWeight g*d g^3*lowerMiddle g^4) := mul_lt_mul_of_pos_left m (by decide)
      _ = 16*(identityWeight g*(d g^3*lowerMiddle g^4)) := by ring
      _ ≤ 16*(N*(d g^3*d g^4)) := mul_le_mul_of_nonneg_left
        (mul_le_mul weight (mul_le_mul_of_nonneg_left l4 (pow_nonneg dp.le 3))
          (by positivity) np.le) (by decide)
      _ = _ := by ring
  have p := pow_lt_pow_left₀ bound (pow_nonneg zp.le 5) (by decide : 3≠0)
  have h := pow_le_pow_left₀ (pow_nonneg dp.le 3) centre 7
  have c := p.trans_le (show (16*N*d g^7)^3 ≤ (16^3*N^3*I^7)*Z g^14 by
    calc _ = (16^3*N^3)*(d g^3)^7 := by ring
      _ ≤ (16^3*N^3)*(I*Z g^2)^7 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring)
  apply (mul_lt_mul_iff_right₀ (pow_pos zp 14)).mp
  linear_combination (norm := (ring_nf; omega)) c

#print axioms outer_exact
#print axioms outer_floor
#print axioms content_gap
#print axioms content_square_lt
#print axioms score_lower
#print axioms joint_exact
#print axioms normalized_floor
#print axioms cap_forces_height
#print axioms degree84_from_floor
#print axioms arm_interval
#print axioms content_interval
#print axioms content_arm_interval
#print axioms macro_arm_cutoff

end OMA.SemiMagicCubes.WholeSquareSexticHeightFloor
