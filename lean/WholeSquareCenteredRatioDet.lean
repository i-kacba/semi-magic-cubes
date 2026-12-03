import WholeSquareCenteredRatioGrid

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open ResearchClaims RootDeterminantUpper WholeSquareMixedMinor WholeSquareDetRatio

private theorem det_average_rows (A : Fin 3 → ℝ) (ha : StrictMono A) (F : Fin 3 → ℝ → ℝ) :
    (Matrix.of fun i j => F j (A i)).det =
      delta A*(Matrix.of fun i j => average i (F j) A).det := by
  have a01 := sub_ne_zero.mpr (ha (by decide : (0 : Fin 3)<1)).ne'
  have a12 := sub_ne_zero.mpr (ha (by decide : (1 : Fin 3)<2)).ne'
  have a02 := sub_ne_zero.mpr (ha (by decide : (0 : Fin 3)<2)).ne'
  simp only [Matrix.det_fin_three,Matrix.of_apply,delta,average,dd1,dd2,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  field_simp [a01,a12,a02]
  ring

private theorem det_average_both (A B : Fin 3 → ℝ) (ha : StrictMono A) (hb : StrictMono B)
    (f : ℝ → ℝ) :
    (Matrix.of fun i j => f (A i+B j)).det = delta A*delta B*
      (Matrix.of fun i j => average i (fun u => average j (fun v => f (u+v)) B) A).det := by
  have hc : (Matrix.of fun i j => f (A i+B j)).det =
      delta B*(Matrix.of fun i j => average j (fun v => f (A i+v)) B).det := by
    rw [← Matrix.det_transpose (Matrix.of fun i j => f (A i+B j)),
      ← Matrix.det_transpose (Matrix.of fun i j => average j (fun v => f (A i+v)) B)]
    exact det_average_rows B hb (fun i v => f (A i+v))
  rw [hc,det_average_rows A ha (fun j u => average j (fun v => f (u+v)) B)]
  ring

noncomputable def twist (F : Grid ℝ) (i j : Fin 3) : ℝ :=
  if i=0 ∧ j=0 then (-4/5)*F i j else F i j

private theorem average_const (i : Fin 3) (A : Fin 3 → ℝ) (c : ℝ) :
    average i (fun _ => c) A = if i=0 then c else 0 := by
  fin_cases i <;> norm_num [average,dd1,dd2]
  all_goals ring

/-- After centering by the sum of the nine roots, only the upper-left
entry of the symmetric divided-difference matrix changes. -/
theorem centered_evaluation {A B : Fin 3 → ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (g : Grid ℝ) (cells : ∀ i j, g i j = Φ 0 (A i+B j)) :
    centered g = 5*(delta A*delta B)*(Matrix.of (twist (avgGrid A B))).det := by
  let c := sumRoots g/5
  have shift : centered g = 5*(Matrix.of fun i j => g i j+(-c)).det := by
    rw [determinant_translate]
    unfold centered
    dsimp [c]
    ring
  have e00 : avgGrid A B 0 0 = sumRoots g/9 := by
    simp only [avgGrid,average,Matrix.cons_val_zero,sumRoots,Fin.sum_univ_three,cells]
    ring
  have entry (i j : Fin 3) : average i
      (fun u => average j (fun v => Φ 0 (u+v)-c) B) A = twist (avgGrid A B) i j := by
    simp_rw [average_sub,average_const]
    change avgGrid A B i j-(if i=0 then (if j=0 then c else 0) else 0)=_
    by_cases ii : i=0 <;> by_cases jj : j=0 <;> simp [twist,ii,jj]
    rw [e00]
    dsimp [c]
    ring
  rw [shift]
  have F : (fun i j => g i j + (-c)) = fun i j => Φ 0 (A i+B j)-c := by
    funext i j
    rw [cells,sub_eq_add_neg]
  have e : (fun i j => average i (fun u => average j (fun v => Φ 0 (u+v)-c) B) A) =
      twist (avgGrid A B) := funext (fun i => funext (entry i))
  rw [F,det_average_both A B ha hb (fun t => Φ 0 t-c),e]
  ring

theorem twist_jet_zero {s : ℝ} (hs : 0 < s) :
    (Matrix.of (twist (jetGrid s))).det=0 := by
  have base := confluent_pencil hs ((9/5)*Φ 0 s)
  rw [show 9*Φ 0 s-5*((9/5)*Φ 0 s)=0 by ring] at base
  norm_num at base
  simp [Matrix.det_fin_three,twist,jetGrid,fct]
  unfold det3 at base
  linear_combination base/4

private theorem triple_error {a b c A B C M e : ℝ}
    (m : 0 ≤ M) (he : 0 ≤ e)
    (hb : |b|≤M) (hc : |c|≤M)
    (hA : |A|≤M) (hB : |B|≤M)
    (ea : |a-A|≤e) (eb : |b-B|≤e) (ec : |c-C|≤e) :
    |a*b*c-A*B*C| ≤ 3*M^2*e := by
  rw [show a*b*c-A*B*C=(a-A)*b*c+A*(b-B)*c+A*B*(c-C) by ring]
  have p := mul_le_mul (mul_le_mul ea hb (abs_nonneg _) he) hc (abs_nonneg _) (mul_nonneg he m)
  have q := mul_le_mul (mul_le_mul hA eb (abs_nonneg _) m) hc (abs_nonneg _) (mul_nonneg m he)
  have r := mul_le_mul (mul_le_mul hA hB (abs_nonneg _) m) ec (abs_nonneg _) (mul_nonneg m m)
  have t := abs_add_le ((a-A)*b*c+A*(b-B)*c) (A*B*(c-C))
  have u := abs_add_le ((a-A)*b*c) (A*(b-B)*c)
  simp only [abs_mul] at t u
  linarith only [p,q,r,t,u]

theorem det_error {E F : Grid ℝ} {M e : ℝ} (m : 0≤M) (he : 0≤e)
    (Ebound : ∀ i j, |E i j|≤M) (Fbound : ∀ i j, |F i j|≤M)
    (err : ∀ i j, |E i j-F i j|≤e) :
    |(Matrix.of E).det-(Matrix.of F).det| ≤ 18*M^2*e := by
  have b (i j k l r s : Fin 3) := abs_le.mp (triple_error m he
    (Ebound k l) (Ebound r s) (Fbound i j) (Fbound k l)
    (err i j) (err k l) (err r s))
  obtain ⟨l1,u1⟩ := b 0 0 1 1 2 2
  obtain ⟨l2,u2⟩ := b 0 0 1 2 2 1
  obtain ⟨l3,u3⟩ := b 0 1 1 0 2 2
  obtain ⟨l4,u4⟩ := b 0 1 1 2 2 0
  obtain ⟨l5,u5⟩ := b 0 2 1 0 2 1
  obtain ⟨l6,u6⟩ := b 0 2 1 1 2 0
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  apply abs_le.mpr
  constructor <;> linarith only [l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6]

theorem twist_abs (F : Grid ℝ) (i j : Fin 3) : |twist F i j| ≤ |F i j| := by
  unfold twist
  split
  · rw [abs_mul]
    norm_num
    linarith only [abs_nonneg (F i j)]
  · rfl

theorem twist_diff (E F : Grid ℝ) (i j : Fin 3) :
    |twist E i j-twist F i j| ≤ |E i j-F i j| := by
  unfold twist
  split
  · rw [← mul_sub,abs_mul]
    norm_num
    linarith only [abs_nonneg (E i j-F i j)]
  · rfl

#print axioms centered_evaluation
#print axioms twist_jet_zero
#print axioms det_error

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
