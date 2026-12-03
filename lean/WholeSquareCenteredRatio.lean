import WholeSquareCenteredRatioDet

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open ResearchClaims RootDeterminantUpper WholeSquareMixedMinor Set

private theorem delta_positive {A : Fin 3 → ℝ} (ha : StrictMono A) : 0 < delta A :=
  mul_pos (mul_pos (sub_pos.mpr (ha (by decide))) (sub_pos.mpr (ha (by decide))))
    (sub_pos.mpr (ha (by decide)))

theorem normalized_quadratic {g : Grid ℝ} (hg : SortedRootGrid g) (one : g 0 0=1)
    (shallow : g 2 2 ≤ 101/100) :
    |centered g| ≤ 7000000*minor g*(g 2 2-1)^2 := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  let Δ := delta A*delta B
  let Z := g 2 2
  have Zpos : 0 < Z := hg.2.1 2 2
  have Zlo : 1 ≤ Z := by
    have := (cell_bounds hg 2 2).1
    rwa [one] at this
  have cube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3))
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => sub_lt_sub_right (cube (hg.2.2.1 0 h)) _
  have coords (i j : Fin 3) : A i+B j=g i j^3 := by
    dsimp [A,B]
    linarith only [hg.2.2.2.2 i j]
  have dom (u : ℝ) (hu : u ∈ Icc (A 0) (A 2)) (v : ℝ) (hv : v ∈ Icc (B 0) (B 2)) :
      u+v ∈ Icc (1 : ℝ) 8 := by
    have beg : A 0+B 0=1 := by rw [coords,one,one_pow]
    have last : A 2+B 2≤8 := by
      rw [coords]
      exact (cube.monotone (show g 2 2 ≤ 2 by linarith only [shallow])).trans_eq (by norm_num)
    exact ⟨beg ▸ add_le_add hu.1 hv.1,(add_le_add hu.2 hv.2).trans last⟩
  let s := mean A+mean B
  have hs : s ∈ Icc (1 : ℝ) 8 := dom _ (mean_mem ha) _ (mean_mem hb)
  have jet (i j : Fin 3) : |jetGrid s i j| ≤ 2 := by
    unfold jetGrid
    rw [abs_div,abs_of_pos (mul_pos (fct_pos i) (fct_pos j))]
    have b := jet_bound_four (i.val+j.val) (by have hi := i.isLt; have hj := j.isLt; omega) hs
    have prod : (1 : ℝ) ≤ fct i * fct j := by
      simpa only [one_mul] using mul_le_mul (one_le_fct i) (one_le_fct j)
        zero_le_one (fct_pos i).le
    exact (div_le_self (abs_nonneg _) prod).trans b
  have er := det_error (M := 2) (e := 20*(A 2+B 2-(A 0+B 0))^2) (by norm_num) (by positivity)
    (fun i j => (twist_abs (avgGrid A B) i j).trans (avgGrid_bound ha hb dom i j))
    (fun i j => (twist_abs (jetGrid s) i j).trans (jet i j))
    (fun i j => (twist_diff (avgGrid A B) (jetGrid s) i j).trans (avgGrid_error ha hb dom i j))
  rw [twist_jet_zero ((by norm_num : (0 : ℝ)<1).trans_le hs.1),sub_zero,coords,coords,one,one_pow] at er
  have de : Δ=sixGaps g := by
    unfold sixGaps
    dsimp [Δ,A,B,delta]
    ring
  have Δpos : 0 < Δ := mul_pos (delta_positive ha) (delta_positive hb)
  have Kpos := minor_pos_real hg
  have zm : 243*Z^16 ≤ 300 := calc
    _ ≤ 243*(101/100 : ℝ)^16 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Zpos.le shallow 16) (by norm_num)
    _ ≤ _ := by norm_num
  have Δbound : Δ ≤ 60*minor g := by
    have ht := (magnitude_real hg).2
    rw [← de] at ht
    have mult := mul_le_mul_of_nonneg_right zm Kpos.le
    nlinarith only [ht,mult]
  have width : (Z^3-1)^2 ≤ 16*(Z-1)^2 := by
    have p : Z^2+Z+1 ≤ 4 := by
      have z2 := pow_le_pow_left₀ Zpos.le shallow 2
      linarith only [z2,shallow]
    have b : Z^3-1 ≤ 4*(Z-1) := by
      have hh := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr Zlo)
      nlinarith only [hh]
    have nz : 0 ≤ Z^3-1 := sub_nonneg.mpr (by simpa using cube.monotone Zlo)
    have h := pow_le_pow_left₀ nz b 2
    nlinarith only [h]
  have gridEq := centered_evaluation ha hb g (fun i j => by rw [coords,cube_root_eq (hg.2.1 i j)])
  rw [gridEq,abs_mul,abs_of_pos (mul_pos (by norm_num : (0 : ℝ)<5) Δpos)]
  change 5*Δ*|(Matrix.of (twist (avgGrid A B))).det| ≤ 7000000*minor g*(Z-1)^2
  calc
    _ ≤ 5*Δ*(1440*(Z^3-1)^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [er]) (by positivity)
    _ ≤ 5*(60*minor g)*(1440*(16*(Z-1)^2)) := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg Kpos.le (sq_nonneg (Z-1))]

private theorem sorted_scale {g : Grid ℝ} (hg : SortedRootGrid g) {s : ℝ} (hs : 0 < s) :
    SortedRootGrid (fun i j => s*g i j) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j k l eq
    exact hg.1 (mul_left_cancel₀ hs.ne' eq)
  · intro i j
    exact mul_pos hs (hg.2.1 i j)
  · intro i j k ord
    exact mul_lt_mul_of_pos_left (hg.2.2.1 i ord) hs
  · intro j i k ord
    exact mul_lt_mul_of_pos_left (hg.2.2.2.1 j ord) hs
  · intro i j
    dsimp only
    linear_combination s^3*hg.2.2.2.2 i j

private theorem minor_scale (g : Grid ℝ) (s : ℝ) :
    minor (fun i j => s*g i j)=s^2*minor g := by
  unfold minor m
  ring

private theorem centered_scale (g : Grid ℝ) (s : ℝ) :
    centered (fun i j => s*g i j)=s^3*centered g := by
  simp only [centered,sumRoots,minor_scale,Matrix.det_fin_three,Matrix.of_apply]
  have sum : (∑ i : Fin 3, ∑ j : Fin 3, s*g i j) = s*(∑ i : Fin 3, ∑ j : Fin 3, g i j) := by
    simp only [Finset.mul_sum]
  rw [sum]
  ring

/-- Global quadratic estimate, with the linear interval used away from the
shallow range. The first-order term cancels independently of the shape. -/
theorem centered_quadratic_bound {g : Grid ℝ} (hg : SortedRootGrid g) :
    |centered g| ≤ 7000000*minor g*(g 2 2-g 0 0)^2/g 0 0 := by
  let a := g 0 0
  let Z := g 2 2
  let h := Z-a
  have ap : 0 < a := hg.2.1 0 0
  have hp : 0 ≤ h := sub_nonneg.mpr (cell_bounds hg 2 2).1
  have kp := minor_pos_real hg
  by_cases shallow : Z ≤ 101*a/100
  · let t := a⁻¹
    let f : Grid ℝ := fun i j => t*g i j
    have tp : 0 < t := inv_pos.mpr ap
    have p : f 0 0=1 := inv_mul_cancel₀ ap.ne'
    have z : f 2 2≤101/100 := by
      change a⁻¹*Z ≤ _
      rw [mul_comm,← div_eq_mul_inv]
      exact (div_le_iff₀ ap).2 (by linarith only [shallow])
    have b := normalized_quadratic (sorted_scale hg tp) p z
    have jscale : centered f=t^3*centered g := centered_scale g t
    have kscale : minor f=t^2*minor g := minor_scale g t
    have hscale : f 2 2-1=t*h := by
      dsimp [f,h,Z]
      have ht : t*a=1 := p
      nlinarith only [ht]
    rw [jscale,kscale,hscale,abs_mul,abs_of_pos (pow_pos tp 3)] at b
    change |centered g| ≤ 7000000*minor g*h^2/a
    have e : 7000000*(t^2*minor g)*(t*h)^2 =
        t^3*(7000000*minor g*h^2/a) := by
      dsimp [t]
      field_simp [ap.ne']
    rw [e] at b
    by_contra! hbad
    exact b.not_gt (mul_lt_mul_of_pos_left hbad (pow_pos tp 3))
  · have l := centered_linear_bound hg
    apply l.le.trans
    apply (le_div_iff₀ ap).2
    have big : 9*a ≤ 7000000*h := by dsimp [h]; linarith only [ap,not_le.mp shallow]
    nlinarith only [mul_le_mul_of_nonneg_right big (mul_nonneg kp.le hp)]

#print axioms normalized_quadratic
#print axioms centered_quadratic_bound

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
