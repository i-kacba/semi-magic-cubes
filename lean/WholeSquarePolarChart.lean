import WholeSquarePolarRemainder

/-! The two Newton remainders on the inverse-polar chart. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarChart

open RootDeterminantUpper WholeSquarePolarRemainder WholeSquarePolarSharpness

def inverseLine {R : Type*} [CommRing R] (V d v : R) : Fin 3 → R :=
  ![inverseFirst V d v, inverseMiddle V d v, inverseLast V d v]

noncomputable def axis (h : Fin 3 → ℝ) (j i : Fin 3) : ℝ := h i / h j

noncomputable def qgap (h : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (h i^2+h i*h j+h j^2)/3

noncomputable def lin (X : ℝ) (j i : Fin 3) : ℝ :=
  (firstIndex j-firstIndex i)*X

noncomputable def axisLin (X : ℝ) (j : Fin 3) : ℝ := (3*firstIndex j-1)*X

noncomputable def tailLin (X : ℝ) (j : Fin 3) : ℝ := firstIndex j*X

noncomputable def vand (x : Fin 3 → ℝ) : ℝ :=
  (x 1-x 0)*(x 2-x 0)*(x 2-x 1)

noncomputable def tail (x : Fin 3 → ℝ) (ε : ℝ) : Fin 3 → ℝ :=
  ![x 1,x 2,x 2+ε^2]

private theorem lin_abs {X : ℝ} (h : 0 ≤ X) (i j : Fin 3) : |lin X j i| ≤ X := by
  fin_cases i <;> fin_cases j <;> simp [lin,firstIndex,abs_of_nonneg h,h]

private theorem axisLin_abs {X : ℝ} (h : 0 ≤ X) (j : Fin 3) : |axisLin X j| ≤ 2*X := by
  fin_cases j <;> norm_num [axisLin,firstIndex,abs_of_nonneg h] <;> linarith

private theorem tailLin_abs {X : ℝ} (h : 0 ≤ X) (j : Fin 3) : |tailLin X j| ≤ X := by
  fin_cases j <;> simp [tailLin,firstIndex,abs_of_nonneg h,h]

private theorem first0 : firstIndex 0=1 := rfl
private theorem first1 : firstIndex 1=0 := by simp [firstIndex]
private theorem first2 : firstIndex 2=0 := by
  simp [firstIndex,show (2:Fin 3)≠0 by decide]

private theorem lin_sum (X : ℝ) (j : Fin 3) :
    lin X j 0+lin X j 1+lin X j 2=axisLin X j := by
  unfold lin axisLin
  rw [first0,first1,first2]
  ring

private theorem lin_tail (X : ℝ) (j : Fin 3) :
    lin X j 1=tailLin X j ∧ lin X j 2=tailLin X j := by
  simp only [lin,tailLin,first1,first2,sub_zero,true_and]

theorem normalized_line {V d v : ℝ} (V0 : V≠0) (j : Fin 3) :
    axis (inverseLine V d v) j= node ((d-v)/V) (v/V) j := by
  have eq (b : Fin 3) :
      inverseLine V d v b = 3*V^2*f ((d-v)/V) (v/V) b := by
    fin_cases b <;> norm_num [inverseLine,inverseFirst,inverseMiddle,inverseLast,f] <;>
      field_simp [V0] <;> ring
  funext b
  rw [axis,node,eq b,eq j,mul_div_mul_left _ _ (by positivity : 3*V^2≠0)]

private theorem axis_local {X W ε : ℝ} (X0 : 0 ≤ X) (W0 : 0 ≤ W)
    (budget : X+W ≤ ε) (εh : ε ≤ 1/1000) (j : Fin 3) :
    let H := node X W j
    (∀ i, |H i^3-1-3*lin X j i| ≤ 25*ε^2) ∧
    (∀ i, |H i^3-1| ≤ 7*ε) ∧
    (∀ i k, |qgap H i k-1| ≤ 3*ε ∧
      |qgap H i k-1-(lin X j i+lin X j k)| ≤ 12*ε^2) ∧
    (|vandFactor X W j * qgap H 0 1 * qgap H 0 2 * qgap H 1 2-1-(7/3)*axisLin X j| ≤ 120*ε^2) ∧
    |vandFactor X W j * qgap H 0 1 * qgap H 0 2 * qgap H 1 2-1| ≤ 6*ε := by
  dsimp only
  let H := node X W j
  have ε0 : 0 ≤ ε := by linarith
  have Xε : X ≤ ε := by linarith
  have ep := mul_nonneg ε0 (sub_nonneg.mpr εh)
  obtain ⟨hl,hv⟩ := line_bounds X0 W0 budget εh j
  have hc (i : Fin 3) := cube_error ε0 εh (hl i) ((lin_abs X0 i j).trans Xε)
  have q (i k : Fin 3) := gap_factor ε0 εh (hc i).1 (hc k).1
    ((lin_abs X0 i j).trans Xε) ((lin_abs X0 k j).trans Xε) (hl i) (hl k)
  have vl : |(firstIndex j-1/3)*X| ≤ ε := by
    fin_cases j <;> norm_num [firstIndex,abs_of_nonneg X0] <;> linarith
  have vs : |vandFactor X W j-1| ≤ 3*ε := by
    rw [show vandFactor X W j-1 =
      (vandFactor X W j-1-(firstIndex j-1/3)*X)+(firstIndex j-1/3)*X by ring]
    exact (abs_add_le ..).trans ((add_le_add hv vl).trans (by nlinarith only [ep,ε0]))
  have vv := vandermonde_remainder ε0 εh vs (q 0 1).1 (q 0 2).1 (q 1 2).1
    hv (q 0 1).2 (q 0 2).2 (q 1 2).2
  have sum : (firstIndex j-1/3)*X+(lin X j 0+lin X j 1)+
      (lin X j 0+lin X j 2)+(lin X j 1+lin X j 2)=(7/3)*axisLin X j := by
    unfold lin axisLin
    rw [first0,first1,first2]
    ring
  rw [sum] at vv
  refine ⟨fun i => (hc i).2.2, fun i => (hc i).2.1, q, vv, ?_⟩
  let p := vandFactor X W j * qgap H 0 1 * qgap H 0 2 * qgap H 1 2
  change |p-1| ≤ _
  rw [show p-1=(p-1-(7/3)*axisLin X j)+(7/3)*axisLin X j by ring]
  have ls : |(7/3)*axisLin X j| ≤ (14/3)*ε := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/3)]
    have t := (axisLin_abs X0 j).trans (show 2*X ≤ 2*ε by linarith)
    linarith
  exact (abs_add_le ..).trans ((add_le_add vv ls).trans (by nlinarith only [ep,ε0]))

private theorem tail_mono {A : Fin 3 → ℝ} (oa : StrictMono A) {ε : ℝ}
    (ε0 : 0 < ε) : StrictMono (tail A ε) := by
  intro i j ij
  have a := oa (show (1:Fin 3)<2 by decide)
  have b := sq_pos_of_pos ε0
  fin_cases i <;> fin_cases j <;> norm_num at ij <;> simp [tail] <;> linarith

/-- Assemble the Newton bounds on all nine cells of the normalized grid. -/
theorem chart_bounds {X W Y U ε : ℝ} (X0 : 0 ≤ X) (W0 : 0 ≤ W)
    (Y0 : 0 ≤ Y) (U0 : 0 ≤ U) (ep : 0 < ε) (budget : X+W+Y+U ≤ ε)
    (εh : ε ≤ 1/1000) (i j : Fin 3)
    (oh : StrictMono (node X W j)) (ok : StrictMono (node Y U i)) :
    let H := node X W j
    let K := node Y U i
    let A : Fin 3 → ℝ := fun a => K a^3
    let B : Fin 3 → ℝ := fun b => H b^3-1
    let Fh := vandFactor X W j * qgap H 0 1 * qgap H 0 2 * qgap H 1 2
    let Fv := vandFactor Y U i * qgap K 0 1 * qgap K 0 2 * qgap K 1 2
    |243*(Fh*Fv*(27*(Matrix.of (E A B)).det)) -
      243*(1-(8/3)*(axisLin X j+axisLin Y i))| ≤ 2000000000000*ε^2 ∧
    |qgap H 1 2*qgap K 1 2*((-(9/2))*E (tail A ε) (tail B ε) 1 1) -
      (1-3*(tailLin X j+tailLin Y i))| ≤ 4100000*ε^2 := by
  dsimp only
  let H := node X W j
  let K := node Y U i
  let A : Fin 3 → ℝ := fun a => K a^3
  let B : Fin 3 → ℝ := fun b => H b^3-1
  obtain ⟨hd,h7,hq,hV,hv⟩ := axis_local X0 W0 (show X+W ≤ ε by linarith) εh j
  obtain ⟨kd,k7,kq,kV,kv⟩ := axis_local Y0 U0 (show Y+U ≤ ε by linarith) εh i
  have cmono : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide)
  have oa : StrictMono A := cmono.comp ok
  have ob : StrictMono B := fun a b e => sub_lt_sub_right (cmono (oh e)) _
  have jl : |axisLin X j+axisLin Y i| ≤ 2*ε :=
    (abs_add_le ..).trans ((add_le_add (axisLin_abs X0 j) (axisLin_abs Y0 i)).trans
      (by linarith))
  have dl : |A 0+A 1+A 2+B 0+B 1+B 2-3-3*(axisLin X j+axisLin Y i)| ≤ 150*ε^2 := by
    unfold A B
    rw [←lin_sum X j,←lin_sum Y i]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (hd 0)).1,(abs_le.mp (hd 0)).2,
      (abs_le.mp (hd 1)).1,(abs_le.mp (hd 1)).2,(abs_le.mp (hd 2)).1,(abs_le.mp (hd 2)).2,
      (abs_le.mp (kd 0)).1,(abs_le.mp (kd 0)).2,(abs_le.mp (kd 1)).1,(abs_le.mp (kd 1)).2,
      (abs_le.mp (kd 2)).1,(abs_le.mp (kd 2)).2]
  refine ⟨determinant_product ep.le εh hv kv hV kV jl
    (normalized_newton A B oa ob εh k7 h7 dl), ?_⟩
  have es := mul_nonneg ep.le (sub_nonneg.mpr εh)
  have tight {u l : ℝ} (hu : |u-3*l| ≤ 25*ε^2) (hl : |l| ≤ ε) :
      |u| ≤ 3*ε+25*ε^2 := by
    rw [show u=(u-3*l)+3*l by ring]
    have p : |3*l| ≤ 3*ε := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith
    exact (abs_add_le ..).trans ((add_le_add hu p).trans_eq (by ring))
  have ht (a : Fin 3) : |B a| ≤ 3*ε+25*ε^2 :=
    tight (hd a) ((lin_abs X0 a j).trans (by linarith))
  have kt (a : Fin 3) : |A a-1| ≤ 3*ε+25*ε^2 :=
    tight (kd a) ((lin_abs Y0 a i).trans (by linarith))
  have ah (a : Fin 3) : |tail A ε a-1| ≤ 4*ε := by
    fin_cases a <;> simp [tail]
    · nlinarith only [kt 1,es,ep.le]
    · nlinarith only [kt 2,es,ep.le]
    · rw [show A 2+ε^2-1=(A 2-1)+ε^2 by ring]
      exact (abs_add_le ..).trans ((add_le_add (kt 2) (show |ε^2| ≤ ε^2 by simp)).trans
        (by nlinarith only [es,ep.le]))
  have bh (a : Fin 3) : |tail B ε a| ≤ 4*ε := by
    fin_cases a <;> simp [tail]
    · nlinarith only [ht 1,es,ep.le]
    · nlinarith only [ht 2,es,ep.le]
    · exact (abs_add_le ..).trans ((add_le_add (ht 2) (show |ε^2| ≤ ε^2 by simp)).trans
        (by nlinarith only [es,ep.le]))
  have tl : |tail A ε 0+tail A ε 1+tail B ε 0+tail B ε 1-2-
      6*(tailLin X j+tailLin Y i)| ≤ 100*ε^2 := by
    simp only [tail, Matrix.cons_val_zero, Matrix.cons_val_one, A, B]
    have h1 := lin_tail X j
    have k1 := lin_tail Y i
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp (hd 1)).1,(abs_le.mp (hd 1)).2,
      (abs_le.mp (hd 2)).1,(abs_le.mp (hd 2)).2,(abs_le.mp (kd 1)).1,(abs_le.mp (kd 1)).2,
      (abs_le.mp (kd 2)).1,(abs_le.mp (kd 2)).2,h1.1,h1.2,k1.1,k1.2]
  have tJ : |tailLin X j+tailLin Y i| ≤ ε :=
    (abs_add_le ..).trans ((add_le_add (tailLin_abs X0 j) (tailLin_abs Y0 i)).trans
      (by linarith))
  have hqr : |qgap H 1 2-1-2*tailLin X j| ≤ 12*ε^2 := by
    have t := (hq 1 2).2
    rw [(lin_tail X j).1,(lin_tail X j).2,←two_mul] at t
    exact t
  have kqr : |qgap K 1 2-1-2*tailLin Y i| ≤ 12*ε^2 := by
    have t := (kq 1 2).2
    rw [(lin_tail Y i).1,(lin_tail Y i).2,←two_mul] at t
    exact t
  exact tail_product ep.le εh (hq 1 2).1 (kq 1 2).1 hqr kqr tJ
    (normalized_tail_newton _ _ (tail_mono oa ep) (tail_mono ob ep) εh ah bh tl)

#print axioms normalized_line
#print axioms chart_bounds

end OMA.SemiMagicCubes.WholeSquarePolarChart
