import WholeSquarePolarTaylor

/-! First-order Newton determinant estimate, with an explicit uniform remainder. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarNewton

open Set RootDeterminantUpper WholeSquarePolarTaylor

noncomputable def mean (A : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ![A 0,(A 0+A 1)/2,(A 0+A 1+A 2)/3] k

private theorem mixed_sub (f g : ℝ → ℝ) (A B : Fin 3 → ℝ) (k l : Fin 3) :
    mixedDD (fun s => f s-g s) A B k l = mixedDD f A B k l-mixedDD g A B k l := by
  fin_cases k <;> fin_cases l <;>
    simp [mixedDD,dd,dd1,dd2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring

set_option maxHeartbeats 2400000 in
/-- The polynomial of the smallest sufficient degree gives the affine term exactly. -/
theorem polynomial_entry (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    (k l : Fin 3) :
    mixedDD (poly (k.val+l.val) 0) A B k l =
      (P (k.val+l.val)+P (k.val+l.val+1)*(mean A k+mean B l-1))/(fct k*fct l) := by
  have a01 := sub_ne_zero.mpr (oa (show (0:Fin 3) < 1 by decide)).ne'
  have a02 := sub_ne_zero.mpr (oa (show (0:Fin 3) < 2 by decide)).ne'
  have a12 := sub_ne_zero.mpr (oa (show (1:Fin 3) < 2 by decide)).ne'
  have b01 := sub_ne_zero.mpr (ob (show (0:Fin 3) < 1 by decide)).ne'
  have b02 := sub_ne_zero.mpr (ob (show (0:Fin 3) < 2 by decide)).ne'
  have b12 := sub_ne_zero.mpr (ob (show (1:Fin 3) < 2 by decide)).ne'
  fin_cases k <;> fin_cases l <;>
    norm_num [mixedDD,poly,dd,dd1,dd2,mean,fct,P,Nat.factorial,Finset.sum_range_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;>
    field_simp [a01,a02,a12,b01,b02,b12] <;> ring

noncomputable def base (i j : Fin 3) : ℝ := P (i.val+j.val)/(fct i*fct j)

noncomputable def first (A B : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  P (i.val+j.val+1)*(mean A i+mean B j-1)/(fct i*fct j)

theorem entry_taylor (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    (k l : Fin 3) {ε : ℝ} (εh : ε ≤ 1/2)
    (small : ∀ u ∈ Icc (A 0) (A 2), ∀ v ∈ Icc (B 0) (B 2), |u+v-1| ≤ ε) :
    |E A B k l - (base k l+first A B k l)| ≤ 2048*ε^2 := by
  have h := mixed_residual_bound A B oa ob k l εh small
  rw [show residual (k.val+l.val) 0=(fun s => Φ 0 s-poly (k.val+l.val) 0 s) from rfl,
    mixed_sub,polynomial_entry A B oa ob] at h
  convert h using 2
  unfold base first E RootDeterminantUpper.inner mixedDD
  ring

private theorem entries_abs (A B : Fin 3 → ℝ) {ε : ℝ} (_ε0 : 0 ≤ ε)
    (hA : ∀ i, |A i-1| ≤ ε) (hB : ∀ i, |B i| ≤ ε) (i j : Fin 3) :
    |base i j| ≤ 1 ∧ |first A B i j| ≤ 8*ε := by
  have a : |mean A i-1| ≤ ε := by
    have e0 := abs_le.mp (hA 0)
    have e1 := abs_le.mp (hA 1)
    have e2 := abs_le.mp (hA 2)
    fin_cases i <;> simp [mean] <;> apply abs_le.mpr <;> constructor <;> linarith
  have b : |mean B j| ≤ ε := by
    have e0 := abs_le.mp (hB 0)
    have e1 := abs_le.mp (hB 1)
    have e2 := abs_le.mp (hB 2)
    fin_cases j <;> simp [mean] <;> apply abs_le.mpr <;> constructor <;> linarith
  have ab : |mean A i+mean B j-1| ≤ 2*ε := by
    rw [show mean A i+mean B j-1=(mean A i-1)+mean B j by ring]
    exact (abs_add_le ..).trans (by linarith only [a,b])
  have c : |P (i.val+j.val)| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [P]
  have d : |P (i.val+j.val+1)| ≤ 4 := by fin_cases i <;> fin_cases j <;> norm_num [P]
  have pos : 0 < fct i*fct j := mul_pos (fct_pos _) (fct_pos _)
  have f1 (k : Fin 3) : 1 ≤ fct k := by fin_cases k <;> norm_num [fct]
  have hb : 1 ≤ fct i*fct j := one_le_mul_of_one_le_of_one_le (f1 _) (f1 _)
  constructor
  · rw [base,abs_div,abs_of_pos pos]
    exact (div_le_self (abs_nonneg _) hb).trans c
  · rw [first,abs_div,abs_of_pos pos,abs_mul]
    exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb).trans
      ((mul_le_mul d ab (abs_nonneg _) (by norm_num)).trans_eq (by ring))

private theorem abs_three {a b c A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |a*b*c| ≤ A*B*C := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    hc (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))

private theorem triple_diff {a b c x y z C δ : ℝ}
    (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C) (hx : |x| ≤ C) (hy : |y| ≤ C) (hz : |z| ≤ C)
    (p : |a-x| ≤ δ) (q : |b-y| ≤ δ) (r : |c-z| ≤ δ) :
    |a*b*c-x*y*z| ≤ 3*C^2*δ := by
  rw [show a*b*c-x*y*z=(a-x)*b*c+x*(b-y)*c+x*y*(c-z) by ring]
  calc
    _ ≤ |(a-x)*b*c|+|x*(b-y)*c|+|x*y*(c-z)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ δ*C*C+C*δ*C+C*C*δ :=
      add_le_add (add_le_add (abs_three p hb hc) (abs_three hx q hc)) (abs_three hx hy r)
    _ = _ := by ring

private theorem det_diff (M N : Matrix (Fin 3) (Fin 3) ℝ) {C δ : ℝ}
    (hM : ∀ i j, |M i j| ≤ C) (hN : ∀ i j, |N i j| ≤ C)
    (h : ∀ i j, |M i j-N i j| ≤ δ) :
    |M.det-N.det| ≤ 18*C^2*δ := by
  have t (i j k l m n : Fin 3) := abs_le.mp
    (triple_diff (hM i j) (hM k l) (hM m n) (hN i j) (hN k l) (hN m n) (h i j) (h k l) (h m n))
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  apply abs_le.mpr
  constructor <;> linarith only [(t 0 0 1 1 2 2).1,(t 0 0 1 1 2 2).2,
    (t 0 0 1 2 2 1).1,(t 0 0 1 2 2 1).2,(t 1 1 2 0 0 2).1,(t 1 1 2 0 0 2).2,
    (t 2 2 0 1 1 0).1,(t 2 2 0 1 1 0).2,(t 1 2 0 1 2 0).1,(t 1 2 0 1 2 0).2,
    (t 2 1 1 0 0 2).1,(t 2 1 1 0 0 2).2]

private def linearTriple (a b c x y z : ℝ) := x*b*c+a*y*c+a*b*z

private def linearDet (M N : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let t (i j k l m n : Fin 3) := linearTriple (M i j) (M k l) (M m n) (N i j) (N k l) (N m n)
  t 0 0 1 1 2 2 - t 0 0 1 2 2 1 - t 1 1 2 0 0 2 - t 2 2 0 1 1 0 +
    t 1 2 0 1 2 0 + t 2 1 1 0 0 2

private theorem triple_rem {a b c x y z ε : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hx : |x| ≤ 8*ε) (hy : |y| ≤ 8*ε) (hz : |z| ≤ 8*ε) (eps : 8*ε ≤ 1) :
    |(a+x)*(b+y)*(c+z)-a*b*c-linearTriple a b c x y z| ≤ 256*ε^2 := by
  rw [show (a+x)*(b+y)*(c+z)-a*b*c-linearTriple a b c x y z =
    a*y*z+x*b*z+x*y*c+x*y*z by unfold linearTriple; ring]
  calc
    _ ≤ |a*y*z|+|x*b*z|+|x*y*c|+|x*y*z| :=
      (abs_add_le ..).trans (add_le_add_left
        ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)) _)
    _ ≤ 1*(8*ε)*(8*ε)+(8*ε)*1*(8*ε)+(8*ε)*(8*ε)*1+(8*ε)*(8*ε)*1 :=
      add_le_add (add_le_add (add_le_add (abs_three ha hy hz) (abs_three hx hb hz))
        (abs_three hx hy hc)) (abs_three hx hy (hz.trans eps))
    _ = _ := by ring

private theorem det_rem (M N : Matrix (Fin 3) (Fin 3) ℝ) {ε : ℝ}
    (hM : ∀ i j, |M i j| ≤ 1) (hN : ∀ i j, |N i j| ≤ 8*ε) (eps : 8*ε ≤ 1) :
    |(M+N).det-M.det-linearDet M N| ≤ 1536*ε^2 := by
  have t (i j k l m n : Fin 3) := abs_le.mp
    (triple_rem (hM i j) (hM k l) (hM m n) (hN i j) (hN k l) (hN m n) eps)
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  simp only [Matrix.add_apply,linearDet]
  apply abs_le.mpr
  constructor <;> linarith only [(t 0 0 1 1 2 2).1,(t 0 0 1 1 2 2).2,
    (t 0 0 1 2 2 1).1,(t 0 0 1 2 2 1).2,(t 1 1 2 0 0 2).1,(t 1 1 2 0 0 2).2,
    (t 2 2 0 1 1 0).1,(t 2 2 0 1 1 0).2,(t 1 2 0 1 2 0).1,(t 1 2 0 1 2 0).2,
    (t 2 1 1 0 0 2).1,(t 2 1 1 0 0 2).2]

private theorem base_det : (Matrix.of base).det=1/27 := by
  norm_num [Matrix.det_fin_three,base,P,fct,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

private theorem first_det (A B : Fin 3 → ℝ) :
    linearDet (Matrix.of base) (Matrix.of (first A B))=
      -(5/81)*(A 0+A 1+A 2+B 0+B 1+B 2-3) := by
  norm_num [linearDet,linearTriple,base,first,mean,P,fct,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  ring

/-- Uniform first-order control of the full Newton determinant in cube coordinates.
The bound is insensitive to the spacings between the three nodes on either axis. -/
theorem determinant_taylor (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    {ε : ℝ} (εh : ε ≤ 1/64) (hA : ∀ i, |A i-1| ≤ ε) (hB : ∀ i, |B i| ≤ ε) :
    |(Matrix.of (E A B)).det-1/27+(5/81)*(A 0+A 1+A 2+B 0+B 1+B 2-3)| ≤ 3000000*ε^2 := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hB 0)
  have small : ∀ u ∈ Icc (A 0) (A 2), ∀ v ∈ Icc (B 0) (B 2), |u+v-1| ≤ 2*ε := by
    intro u hu v hv
    have a := (abs_le.mp (hA 0)).1
    have b := (abs_le.mp (hA 2)).2
    have c := (abs_le.mp (hB 0)).1
    have d := (abs_le.mp (hB 2)).2
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,d,hu.1,hu.2,hv.1,hv.2]
  let M := Matrix.of (E A B)
  let C := Matrix.of base
  let L := Matrix.of (first A B)
  have e (i j) : |M i j-(C+L) i j| ≤ 8192*ε^2 := by
    change |E A B i j-(base i j+first A B i j)| ≤ 8192*ε^2
    convert entry_taylor A B oa ob i j (by linarith only [εh]) small using 1 <;> ring
  have cb (i j) : |C i j| ≤ 1 := (entries_abs A B ε0 hA hB i j).1
  have lb (i j) : |L i j| ≤ 8*ε := (entries_abs A B ε0 hA hB i j).2
  have all (i j) : |(C+L) i j| ≤ 4 :=
    (abs_add_le ..).trans ((add_le_add (cb i j) (lb i j)).trans (by linarith only [εh]))
  have allM (i j) : |M i j| ≤ 4 := calc
    _ = |M i j-(C+L) i j+(C+L) i j| := by rw [sub_add_cancel]
    _ ≤ |M i j-(C+L) i j|+(|C i j|+|L i j|) :=
      (abs_add_le ..).trans (add_le_add_right
        (show |(C+L) i j| ≤ |C i j|+|L i j| from abs_add_le (C i j) (L i j)) _)
    _ ≤ 8192*ε^2+(1+8*ε) := add_le_add (e i j) (add_le_add (cb i j) (lb i j))
    _ ≤ _ := by
      have q := mul_nonneg ε0 (sub_nonneg.mpr εh)
      nlinarith only [q,εh]
  have t0 := det_diff M (C+L) allM all e
  have t1 := det_rem C L cb lb (by linarith only [εh])
  have eq : M.det-1/27+(5/81)*(A 0+A 1+A 2+B 0+B 1+B 2-3)=
      (M.det-(C+L).det)+((C+L).det-C.det-linearDet C L) := by
    rw [show C.det=1/27 from base_det,show linearDet C L=_ from first_det A B]
    ring
  change |M.det-1/27+(5/81)*(A 0+A 1+A 2+B 0+B 1+B 2-3)| ≤ _
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add t0 t1).trans (by nlinarith only [sq_nonneg ε]))

#print axioms polynomial_entry
#print axioms entry_taylor
#print axioms determinant_taylor

end OMA.SemiMagicCubes.WholeSquarePolarNewton
