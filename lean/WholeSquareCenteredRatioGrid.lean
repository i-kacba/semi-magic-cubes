import WholeSquareCenteredRatioTaylor
import WholeSquareCenteredRatioRange

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open RootDeterminantUpper WholeSquareMixedMinor Set

noncomputable def avgGrid (A B : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  average i (fun u => average j (fun v => Φ 0 (u+v)) B) A

noncomputable def jetGrid (s : ℝ) (i j : Fin 3) : ℝ :=
  Φ (i.val+j.val) s/(fct i*fct j)

private theorem average_div (i : Fin 3) (f : ℝ → ℝ) (A : Fin 3 → ℝ) (d : ℝ) :
    average i (fun u => f u/d) A = average i f A/d := by
  fin_cases i <;> simp [average,dd1,dd2] <;> ring

private theorem nodes_mem {A : Fin 3 → ℝ} (ha : StrictMono A) (i : Fin 3) :
    A i ∈ Icc (A 0) (A 2) :=
  ⟨ha.monotone (Fin.zero_le _),ha.monotone (by omega)⟩

theorem avgGrid_error {A B : Fin 3 → ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (dom : ∀ u ∈ Icc (A 0) (A 2), ∀ v ∈ Icc (B 0) (B 2), u+v ∈ Icc (1 : ℝ) 8)
    (i j : Fin 3) :
    |avgGrid A B i j-jetGrid (mean A+mean B) i j| ≤
      20*(A 2+B 2-(A 0+B 0))^2 := by
  let F (n : ℕ) (u : ℝ) := average j (fun v => Φ n (u+v)) B
  let G (n : ℕ) (u : ℝ) := Φ (n+j.val) (u+mean B)/fct j
  let tA := A 2-A 0
  let tB := B 2-B 0
  have nb : j.val+i.val ≤ 4 := by have hi := i.isLt; have hj := j.isLt; omega
  have der (n u) (hu : u ∈ Icc (A 0) (A 2)) :
      HasDerivAt (fun u => F n u-G n u) (F (n+1) u-G (n+1) u) u := by
    have dF := average_deriv j n B (u := u)
      (fun p => (by norm_num : (0 : ℝ)<1).trans_le (dom u hu _ (nodes_mem hb p)).1)
    have pos := (by norm_num : (0 : ℝ)<1).trans_le (dom u hu _ (mean_mem hb)).1
    have dG := ((hasDerivAt_Φ (n+j.val) pos).comp_add_const u (mean B)).div_const (fct j)
    rw [show n+j.val+1=n+1+j.val by omega] at dG
    exact dF.sub dG
  have diff (u) (hu : u ∈ Icc (A 0) (A 2)) :
      |F i.val u-G i.val u| ≤ 20*tB^2/fct j :=
    phi_average_error j hb i.val u (by omega) (dom u hu)
  have bd := average_bounds i ha (fun n u => F n u-G n u) der
    (fun u hu => abs_le.mp (diff u hu))
  have interior :
      |avgGrid A B i j-average i (G 0) A| ≤ 20*tB^2 := by
    rw [average_sub] at bd
    have hh : |avgGrid A B i j-average i (G 0) A| ≤ (20*tB^2/fct j)/fct i := by
      exact abs_le.mpr (by simpa only [neg_div,avgGrid,F] using bd)
    exact hh.trans ((div_le_self (div_nonneg (by positivity) (fct_pos j).le) (one_le_fct i)).trans
      (div_le_self (by positivity) (one_le_fct j)))
  have out := phi_average_error i ha j.val (mean B) nb (fun u hu => by
    simpa only [add_comm (mean B) u] using dom u hu _ (mean_mem hb))
  have outer : |average i (G 0) A-jetGrid (mean A+mean B) i j| ≤ 20*tA^2 := by
    simp only [G,jetGrid,Nat.zero_add]
    rw [average_div, ← div_div, ← sub_div, abs_div, abs_of_pos (fct_pos j)]
    have hh : |average i (fun u => Φ j.val (u+mean B)) A -
          Φ (i.val+j.val) (mean A+mean B)/fct i| ≤ 20*tA^2/fct i := by
      simpa only [add_comm (mean B) (mean A),add_comm (mean B), Nat.add_comm j.val i.val,tA] using out
    have h := div_le_div_of_nonneg_right hh (fct_pos j).le
    exact h.trans ((div_le_self (div_nonneg (by positivity) (fct_pos i).le) (one_le_fct j)).trans
      (div_le_self (by positivity) (one_le_fct i)))
  have ta : 0 ≤ tA := sub_nonneg.mpr (ha.monotone (by decide : (0 : Fin 3) ≤ 2))
  have tb : 0 ≤ tB := sub_nonneg.mpr (hb.monotone (by decide : (0 : Fin 3) ≤ 2))
  exact (abs_sub_le _ _ _).trans ((add_le_add interior outer).trans (by
    dsimp [tA,tB] at *
    nlinarith only [mul_nonneg ta tb]))

theorem avgGrid_bound {A B : Fin 3 → ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (dom : ∀ u ∈ Icc (A 0) (A 2), ∀ v ∈ Icc (B 0) (B 2), u+v ∈ Icc (1 : ℝ) 8)
    (i j : Fin 3) : |avgGrid A B i j| ≤ 2 := by
  let F (n : ℕ) (u : ℝ) := average j (fun v => Φ n (u+v)) B
  have der (n u) (hu : u ∈ Icc (A 0) (A 2)) : HasDerivAt (F n) (F (n+1) u) u :=
    average_deriv j n B (u := u)
      (fun p => (by norm_num : (0 : ℝ)<1).trans_le (dom u hu _ (nodes_mem hb p)).1)
  have diff (u) (hu : u ∈ Icc (A 0) (A 2)) :
      |F i.val u| ≤ 2/fct j :=
    phi_average_bound j hb i.val u (by have hi := i.isLt; have hj := j.isLt; omega) (dom u hu)
  have bd := average_bounds i ha F der (fun u hu => abs_le.mp (diff u hu))
  have h : |avgGrid A B i j| ≤ (2/fct j)/fct i := by
    exact abs_le.mpr (by simpa only [neg_div,avgGrid,F] using bd)
  exact h.trans ((div_le_self (div_nonneg (by norm_num) (fct_pos j).le) (one_le_fct i)).trans
    (div_le_self (by norm_num) (one_le_fct j)))

#print axioms avgGrid_error
#print axioms avgGrid_bound

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
