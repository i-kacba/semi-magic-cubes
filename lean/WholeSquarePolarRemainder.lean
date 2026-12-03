import WholeSquarePolarNewton
import WholeSquarePolarSharpness

/-! Calibration of the uniform Newton bounds in the inverse polar coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarRemainder

open RootDeterminantUpper WholeSquarePolarNewton

/-- A choice of crossing at the first, rather than either of the last two, roots. -/
def firstIndex (j : Fin 3) : ℝ := if j=0 then 1 else 0

noncomputable def f (X W : ℝ) (i : Fin 3) : ℝ :=
  ![1-(4*X+3*W)/3+(X+W)^2/3,
    1-(X+3*W)/3+W^2/3,
    1-(X+3*W)/3+(X+W)*W/3] i

noncomputable def node (X W : ℝ) (j i : Fin 3) : ℝ := f X W i/f X W j

noncomputable def vandFactor (X W : ℝ) (j : Fin 3) : ℝ :=
  (1-(X+2*W)/3)*(1-(X+W)/3)/f X W j

private theorem abs_unit {a l ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (h : |a-1-l| ≤ ε^2) (l2 : |l| ≤ (4/3)*ε) :
    |a-1| ≤ 2*ε ∧ 1/2 ≤ a := by
  have b : |a-1| ≤ ε^2+(4/3)*ε := by
    rw [show a-1=a-1-l+l by ring]
    exact (abs_add_le ..).trans (add_le_add h l2)
  have e := mul_nonneg ε0 (sub_nonneg.mpr εh)
  have k : |a-1| ≤ 2*ε := b.trans (by nlinarith only [e,ε0])
  exact ⟨k,by linarith only [(abs_le.mp k).1,εh]⟩

private theorem div_first {a b l ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (bsmall : |b-1| ≤ 2*ε) (lr : |l| ≤ ε)
    (raw : |a-b-l| ≤ (2/3)*ε^2) :
    |a/b-1-l| ≤ 4*ε^2 := by
  have bp : 0 < b := by linarith only [(abs_le.mp bsmall).1,εh]
  rw [show a/b-1-l=(a-b-l-l*(b-1))/b by field_simp [bp.ne']; ring,
    abs_div,abs_of_pos bp,div_le_iff₀ bp]
  have s : |l*(b-1)| ≤ 2*ε^2 := by
    rw [abs_mul]
    exact (mul_le_mul lr bsmall (abs_nonneg _) ε0).trans_eq (by ring)
  have bh : 2/3 ≤ b := by linarith only [(abs_le.mp bsmall).1,εh]
  have H := mul_le_mul_of_nonneg_left bh (show 0 ≤ 4*ε^2 by positivity)
  have negs : |-(l*(b-1))| ≤ 2*ε^2 := by simpa only [abs_neg] using s
  have u : |a-b-l-l*(b-1)| ≤ (2/3)*ε^2+2*ε^2 := by
    simpa only [sub_eq_add_neg,abs_neg] using
      (abs_add_le (a-b-l) (-(l*(b-1)))).trans (add_le_add raw negs)
  linarith only [u,H]

theorem line_bounds {X W ε : ℝ} (X0 : 0 ≤ X) (W0 : 0 ≤ W)
    (budget : X+W ≤ ε) (εh : ε ≤ 1/1000) (j : Fin 3) :
    (∀ i, |node X W j i-1-(firstIndex j-firstIndex i)*X| ≤ 4*ε^2) ∧
    |vandFactor X W j-1-(firstIndex j-1/3)*X| ≤ 4*ε^2 := by
  have ε0 : 0 ≤ ε := by linarith
  have Xε : X ≤ ε := by linarith
  have Wε : W ≤ ε := by linarith
  let l (i : Fin 3) := -(X+3*W)/3-firstIndex i*X
  have fl (i : Fin 3) : 0 ≤ f X W i-1-l i ∧ f X W i-1-l i ≤ ε^2/3 := by
    have a := pow_le_pow_left₀ (add_nonneg X0 W0) budget 2
    have b := pow_le_pow_left₀ W0 Wε 2
    have c := mul_le_mul budget Wε W0 ε0
    have d := mul_nonneg (add_nonneg X0 W0) W0
    fin_cases i <;> simp only [f,l,firstIndex,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two] <;> norm_num <;>
      constructor <;> nlinarith only [a,b,c,d,sq_nonneg (X+W),sq_nonneg W]
  have ll (i : Fin 3) : |l i| ≤ (4/3)*ε := by
    fin_cases i <;> norm_num [l,firstIndex] <;> apply abs_le.mpr <;>
      constructor <;> linarith only [X0,W0,ε0,budget]
  have fsmall : |f X W j-1| ≤ 2*ε := by
    apply (abs_unit ε0 εh _ (ll j)).1
    apply abs_le.mpr
    constructor <;> nlinarith only [(fl j).1,(fl j).2,sq_nonneg ε]
  constructor
  · intro i
    unfold node
    apply div_first ε0 εh fsmall
    · fin_cases j <;> fin_cases i <;> norm_num [firstIndex,abs_neg,abs_of_nonneg X0] <;>
        linarith only [Xε,ε0]
    · apply abs_le.mpr
      have ei : l i-l j=(firstIndex j-firstIndex i)*X := by dsimp [l]; ring
      rw [←ei]
      constructor <;> linarith only [(fl i).1,(fl i).2,(fl j).1,(fl j).2,sq_nonneg ε]
  · unfold vandFactor
    apply div_first ε0 εh fsmall
    · fin_cases j <;> norm_num [firstIndex,abs_of_nonneg X0] <;>
        linarith only [X0,Xε,ε0]
    · have lo : 0 ≤ (X+2*W)*(X+W) := by positivity
      have up : (X+2*W)*(X+W) ≤ 2*ε^2 := by
        have h := mul_le_mul (show X+2*W ≤ 2*ε by linarith) budget (add_nonneg X0 W0)
          (show 0 ≤ 2*ε by positivity)
        linarith only [h]
      have id : (1-(X+2*W)/3)*(1-(X+W)/3)-f X W j-(firstIndex j-1/3)*X =
          (X+2*W)*(X+W)/9-(f X W j-1-l j) := by dsimp [l]; ring
      rw [id]
      apply abs_le.mpr
      constructor <;> linarith only [lo,up,(fl j).1,(fl j).2,sq_nonneg ε]

/-- Cube-coordinate displacements and their first-order expansion. -/
theorem cube_error {h l ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (hh : |h-1-l| ≤ 4*ε^2) (hl : |l| ≤ ε) :
    |h-1| ≤ 2*ε ∧ |h^3-1| ≤ 7*ε ∧ |h^3-1-3*l| ≤ 25*ε^2 := by
  have ε2 := mul_nonneg ε0 (sub_nonneg.mpr εh)
  have e : |h-1| ≤ 2*ε := by
    rw [show h-1=h-1-l+l by ring]
    exact (abs_add_le ..).trans ((add_le_add hh hl).trans (by nlinarith only [ε2,ε0]))
  have q : |h-1|^2 ≤ 4*ε^2 := (pow_le_pow_left₀ (abs_nonneg _) e 2).trans_eq (by ring)
  have r : |3+(h-1)| ≤ 3+2*ε := (abs_add_le ..).trans
    (add_le_add (by norm_num) e)
  have rem : |(h-1)^2*(3+(h-1))| ≤ 13*ε^2 := by
    rw [abs_mul,abs_pow]
    have p := mul_le_mul q r (abs_nonneg _) (show 0 ≤ 4*ε^2 by positivity)
    have k := mul_nonneg (sq_nonneg ε) (show 0 ≤ 1-8*ε by linarith only [εh])
    nlinarith only [p,k]
  have lin : |3*(h-1-l)| ≤ 12*ε^2 := by rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]; linarith
  have fin : |h^3-1-3*l| ≤ 25*ε^2 := by
    rw [show h^3-1-3*l=3*(h-1-l)+(h-1)^2*(3+(h-1)) by ring]
    exact (abs_add_le ..).trans (by linarith only [lin,rem])
  refine ⟨e,?_,fin⟩
  rw [show h^3-1=h^3-1-3*l+3*l by ring]
  have s : |(3:ℝ)*l| ≤ 3*ε := by rw [abs_mul]; norm_num; linarith
  exact (abs_add_le ..).trans ((add_le_add fin s).trans (by nlinarith only [ε2,ε0]))

/-- The sum of the two residuals at the actual center and at the full
determinant, divided by the common primitive step product. -/
theorem combine_remainder {D T E η X Y I J : ℝ}
    (eq : E=D-648*T+405)
    (det : |D-243*(1+(8/3)*((1-3*I)*X+(1-3*J)*Y))| ≤ 2000000000000*η^2)
    (tail : |T-(1-3*(I*X+J*Y))| ≤ 4100000*η^2) :
    |E-648*(X+Y)| ≤ 3000000000000*η^2 := by
  rw [show E-648*(X+Y) =
    (D-243*(1+(8/3)*((1-3*I)*X+(1-3*J)*Y))) +
      (-648)*(T-(1-3*(I*X+J*Y))) by rw [eq]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonpos (by norm_num : (-648:ℝ) ≤ 0)]
  have t := mul_le_mul_of_nonneg_left tail (show 0 ≤ -(-648:ℝ) by norm_num)
  nlinarith only [det,t,sq_nonneg η]

/-- An explicit cutoff once the two normalized analytic estimates have
been instantiated. Above the small-neighborhood threshold the inequality
already follows from the definition of the defect budget. -/
theorem defect_cutoff (E : ℤ) {m d L X Y η : ℝ}
    (m0 : 0 < m) (d1 : 1 ≤ d) (L0 : 0 < L) (hL : L ≤ d^8)
    (hy : 1/m ≤ X+Y) (ye : X+Y ≤ η) (ee : η ≤ 2*d/m)
    (small : η ≤ 1/1000 → |(E:ℝ)/L-648*(X+Y)| ≤ 3000000000000*η^2) :
    m ≤ 20000000000000*d^9 := by
  by_cases hem : η ≤ 1/1000
  · have h := WholeSquarePolarSharpness.cutoff_from_residual E m0 d1 L0 hL hy ye ee
      (by norm_num : (0:ℝ) ≤ 3000000000000) (small hem)
    have d9 : 0 ≤ d^9 := pow_nonneg (zero_le_one.trans d1) _
    linarith only [h,d9]
  · have b : m ≤ 2000*d := by
      have hh : (1:ℝ)/1000 ≤ 2*d/m := (le_of_not_ge hem).trans ee
      have h := (le_div_iff₀ m0).mp hh
      linarith only [h]
    have p : d ≤ d^9 := by simpa using pow_le_pow_right₀ d1 (show (1:ℕ) ≤ 9 by decide)
    have d0 := zero_le_one.trans d1
    linarith only [b,p,d0]

private theorem scaled_abs_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem add_abs {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le ..).trans (add_le_add ha hb)

private theorem unit_mul {a b u v A B C D ε : ℝ}
    (a1 : |a-1| ≤ A*ε) (b1 : |b-1| ≤ B*ε)
    (a2 : |a-1-u| ≤ C*ε^2) (b2 : |b-1-v| ≤ D*ε^2) :
    |a*b-1| ≤ (A+B)*ε+(A*B)*ε^2 ∧
    |a*b-1-(u+v)| ≤ (C+D+A*B)*ε^2 := by
  have prod : |(a-1)*(b-1)| ≤ A*B*ε^2 :=
    (scaled_abs_mul a1 b1).trans_eq (by ring)
  constructor
  · rw [show a*b-1=(a-1)+(b-1)+(a-1)*(b-1) by ring]
    exact (add_abs (add_abs a1 b1) prod).trans_eq (by ring)
  · rw [show a*b-1-(u+v)=(a-1-u)+(b-1-v)+(a-1)*(b-1) by ring]
    exact (add_abs (add_abs a2 b2) prod).trans_eq (by ring)

/-- Multiply the three cube gap factors and the remaining root
Vandermonde factor with constants uniform in the gaps. -/
theorem vandermonde_remainder {a b c d u v z w ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (a1 : |a-1| ≤ 3*ε) (b1 : |b-1| ≤ 3*ε) (c1 : |c-1| ≤ 3*ε) (d1 : |d-1| ≤ 3*ε)
    (a2 : |a-1-u| ≤ 4*ε^2) (b2 : |b-1-v| ≤ 12*ε^2)
    (c2 : |c-1-z| ≤ 12*ε^2) (d2 : |d-1-w| ≤ 12*ε^2) :
    |a*b*c*d-1-(u+v+z+w)| ≤ 120*ε^2 := by
  have e := mul_nonneg ε0 (sub_nonneg.mpr εh)
  obtain ⟨ab1,ab2⟩ := unit_mul a1 b1 a2 b2
  have ab : |a*b-1| ≤ 7*ε := by nlinarith only [ab1,e,ε0]
  have abr : |a*b-1-(u+v)| ≤ 25*ε^2 := by nlinarith only [ab2]
  obtain ⟨abc1,abc2⟩ := unit_mul ab c1 abr c2
  have abc : |a*b*c-1| ≤ 11*ε := by nlinarith only [abc1,e,ε0]
  have abcr : |a*b*c-1-(u+v+z)| ≤ 58*ε^2 := by nlinarith only [abc2]
  obtain ⟨_,abcd⟩ := unit_mul abc d1 abcr d2
  nlinarith only [abcd,sq_nonneg ε]

private theorem mixed_product_remainder {a b u v A B C D ε : ℝ}
    (a0 : |a| ≤ 2) (a1 : |a-1| ≤ A*ε) (a2 : |a-1-u| ≤ B*ε^2)
    (b2 : |b-1-v| ≤ C*ε^2) (bv : |v| ≤ D*ε) :
    |a*b-1-(u+v)| ≤ (2*C+B+A*D)*ε^2 := by
  rw [show a*b-1-(u+v)=a*(b-1-v)+(a-1-u)+(a-1)*v by ring]
  exact (add_abs (add_abs (scaled_abs_mul a0 b2) a2) (scaled_abs_mul a1 bv)).trans_eq (by ring)

/-- Calibration after multiplying the two cube Vandermondes by
the Newton determinant. -/
theorem determinant_product {a b C J K ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (a1 : |a-1| ≤ 6*ε) (b1 : |b-1| ≤ 6*ε)
    (a2 : |a-1-(7/3)*J| ≤ 120*ε^2) (b2 : |b-1-(7/3)*K| ≤ 120*ε^2)
    (j : |J+K| ≤ 2*ε) (c2 : |C-1-(-5*(J+K))| ≤ 4000000000*ε^2) :
    |243*(a*b*C)-243*(1-(8/3)*(J+K))| ≤ 2000000000000*ε^2 := by
  have e := mul_nonneg ε0 (sub_nonneg.mpr εh)
  obtain ⟨h1,h2⟩ := unit_mul a1 b1 a2 b2
  have p1 : |a*b-1| ≤ 13*ε := by nlinarith only [h1,e,ε0]
  have p0 : |a*b| ≤ 2 := by
    rw [show a*b=(a*b-1)+1 by ring]
    exact (add_abs p1 (by norm_num : |(1:ℝ)| ≤ 1)).trans (by linarith only [εh])
  have p2 : |a*b-1-((7/3)*J+(7/3)*K)| ≤ 276*ε^2 := by nlinarith only [h2]
  have c1 : |-5*(J+K)| ≤ 10*ε := by
    rw [abs_mul,abs_of_nonpos (by norm_num : (-5:ℝ) ≤ 0)]
    linarith only [j]
  have prod := mixed_product_remainder p0 p1 p2 c2 c1
  rw [show 243*(a*b*C)-243*(1-(8/3)*(J+K)) =
    243*(a*b*C-1-(((7/3)*J+(7/3)*K)+(-5*(J+K)))) by ring]
  rw [abs_mul,abs_of_pos (by norm_num : 0 < (243:ℝ))]
  linarith only [prod,sq_nonneg ε]

/-- Calibration of the single mixed Newton entry after restoring
the two original tail gaps. -/
theorem tail_product {a b C J K ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (a1 : |a-1| ≤ 3*ε) (b1 : |b-1| ≤ 3*ε)
    (a2 : |a-1-2*J| ≤ 12*ε^2) (b2 : |b-1-2*K| ≤ 12*ε^2)
    (j : |J+K| ≤ ε) (c2 : |C-1-(-5*(J+K))| ≤ 600000*ε^2) :
    |a*b*C-(1-3*(J+K))| ≤ 4100000*ε^2 := by
  have e := mul_nonneg ε0 (sub_nonneg.mpr εh)
  obtain ⟨h1,h2⟩ := unit_mul a1 b1 a2 b2
  have p1 : |a*b-1| ≤ 7*ε := by nlinarith only [h1,e,ε0]
  have p0 : |a*b| ≤ 2 := by
    rw [show a*b=(a*b-1)+1 by ring]
    exact (add_abs p1 (by norm_num : |(1:ℝ)| ≤ 1)).trans (by linarith only [εh])
  have p2 : |a*b-1-(2*J+2*K)| ≤ 33*ε^2 := by nlinarith only [h2]
  have c1 : |-5*(J+K)| ≤ 5*ε := by
    rw [abs_mul,abs_of_nonpos (by norm_num : (-5:ℝ) ≤ 0)]
    linarith only [j]
  have prod := mixed_product_remainder p0 p1 p2 c2 c1
  rw [show a*b*C-(1-3*(J+K))=a*b*C-1-((2*J+2*K)+(-5*(J+K))) by ring]
  nlinarith only [prod,sq_nonneg ε]

/-- The factor left by replacing an ordinary root difference by a cube gap. -/
theorem gap_factor {a b u v ε : ℝ} (ε0 : 0 ≤ ε) (εh : ε ≤ 1/1000)
    (a1 : |a-1| ≤ 2*ε) (b1 : |b-1| ≤ 2*ε)
    (au : |u| ≤ ε) (bv : |v| ≤ ε)
    (a2 : |a-1-u| ≤ 4*ε^2) (b2 : |b-1-v| ≤ 4*ε^2) :
    |(a^2+a*b+b^2)/3-1| ≤ 3*ε ∧
    |(a^2+a*b+b^2)/3-1-(u+v)| ≤ 12*ε^2 := by
  have P {x y : ℝ} (hx : |x| ≤ 2*ε) (hy : |y| ≤ 2*ε) :
      |x*y| ≤ 4*ε^2 := (scaled_abs_mul hx hy).trans_eq (by ring)
  have p := add_abs (add_abs (P a1 a1) (P a1 b1)) (P b1 b1)
  have rem : |((a-1)*(a-1)+(a-1)*(b-1)+(b-1)*(b-1))/3| ≤ 4*ε^2 := by
    rw [abs_div,abs_of_pos (by norm_num : 0 < (3:ℝ))]
    linarith only [p]
  have r : |(a^2+a*b+b^2)/3-1-(u+v)| ≤ 12*ε^2 := by
    rw [show (a^2+a*b+b^2)/3-1-(u+v)=(a-1-u)+(b-1-v)+
      ((a-1)*(a-1)+(a-1)*(b-1)+(b-1)*(b-1))/3 by ring]
    exact (add_abs (add_abs a2 b2) rem).trans_eq (by ring)
  refine ⟨?_,r⟩
  have q := mul_nonneg ε0 (sub_nonneg.mpr εh)
  rw [show (a^2+a*b+b^2)/3-1=(a^2+a*b+b^2)/3-1-(u+v)+(u+v) by ring]
  exact (add_abs r (add_abs au bv)).trans (by nlinarith only [q,ε0])

/-- The full determinant in cube nodes, with its constant normalized to one. -/
theorem normalized_newton (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    {ε J : ℝ} (εh : ε ≤ 1/1000) (hA : ∀ i, |A i-1| ≤ 7*ε) (hB : ∀ i, |B i| ≤ 7*ε)
    (sum : |A 0+A 1+A 2+B 0+B 1+B 2-3-3*J| ≤ 150*ε^2) :
    |27*(Matrix.of (E A B)).det-1-(-5*J)| ≤ 4000000000*ε^2 := by
  have h := determinant_taylor A B oa ob (show 7*ε ≤ 1/64 by linarith) hA hB
  let S := A 0+A 1+A 2+B 0+B 1+B 2-3
  change |(Matrix.of (E A B)).det-1/27+(5/81)*S| ≤ _ at h
  change |S-3*J| ≤ _ at sum
  rw [show 27*(Matrix.of (E A B)).det-1-(-5*J) =
      27*((Matrix.of (E A B)).det-1/27+(5/81)*S)+(-(5/3))*(S-3*J) by ring]
  have a : |(27:ℝ)| ≤ 27 := by norm_num
  have b : |(-(5/3):ℝ)| ≤ 5/3 := by norm_num
  have h' := add_abs (scaled_abs_mul a h) (scaled_abs_mul b sum)
  nlinarith only [h',sq_nonneg ε]

/-- The order-(1,1) entry uses only the first two nodes on each axis. -/
theorem normalized_tail_newton (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    {ε J : ℝ} (εh : ε ≤ 1/1000) (hA : ∀ i, |A i-1| ≤ 4*ε) (hB : ∀ i, |B i| ≤ 4*ε)
    (sum : |A 0+A 1+B 0+B 1-2-6*J| ≤ 100*ε^2) :
    |(-(9/2))*E A B 1 1-1-(-5*J)| ≤ 600000*ε^2 := by
  have small : ∀ u ∈ Set.Icc (A 0) (A 2), ∀ v ∈ Set.Icc (B 0) (B 2),
      |u+v-1| ≤ 8*ε := by
    intro u hu v hv
    apply abs_le.mpr
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,
      (abs_le.mp (hA 0)).1,(abs_le.mp (hA 2)).2,
      (abs_le.mp (hB 0)).1,(abs_le.mp (hB 2)).2]
  have h := entry_taylor A B oa ob 1 1 (by linarith only [εh] : 8*ε ≤ 1/2) small
  norm_num [base,first,mean,P,fct,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  have hh : |E A B 1 1-(-2/9+(5/27)*(A 0+A 1+B 0+B 1-2))| ≤ 2048*(8*ε)^2 := by
    convert h using 1 <;> ring
  rw [show (-(9/2))*E A B 1 1-1-(-5*J) =
      (-(9/2))*(E A B 1 1-(-2/9+(5/27)*(A 0+A 1+B 0+B 1-2)))+
      (-(5/6))*(A 0+A 1+B 0+B 1-2-6*J) by ring]
  have a : |(-(9/2):ℝ)| ≤ 9/2 := by norm_num
  have b : |(-(5/6):ℝ)| ≤ 5/6 := by norm_num
  have h' := add_abs (scaled_abs_mul a hh) (scaled_abs_mul b sum)
  nlinarith only [h',sq_nonneg ε]

/-- The selected crossing gcd divides both the determinant and the
mixed difference terms after their integral normalization. -/
theorem residual_divisor {D T E w P L : ℤ}
    (hd : w∣D) (ht : w∣T) (eq : E=D-324*P*T+405*L) :
    (Int.gcd w (405*L):ℤ) ∣ E := by
  let k : ℤ := Int.gcd w (405*L)
  have kw : k∣w := Int.gcd_dvd_left ..
  rw [eq]
  exact dvd_add (dvd_sub (kw.trans hd) ((kw.trans ht).mul_left _)) (Int.gcd_dvd_right ..)

/-- Once the first-order residual is positive, an integer divisor of
that residual can be kept in the defect cutoff. -/
theorem divisor_cutoff (E ℓ : ℤ) {m d L y η K : ℝ}
    (m0 : 0 < m) (d1 : 1 ≤ d) (L0 : 0 < L) (hL : L ≤ d^8)
    (hy : 1/m ≤ y) (ye : y ≤ η) (ee : η ≤ 2*d/m) (K0 : 0 ≤ K)
    (margin : 4*K*d^2 < m) (dvd : ℓ∣E)
    (rem : |(E:ℝ)/L-648*y| ≤ K*η^2) :
    m*(ℓ:ℝ) ≤ 1298*d^9 := by
  have y0 := (one_div_pos.mpr m0).trans_le hy
  have eta0 := y0.trans_le ye
  have es : K*η^2 ≤ 4*K*d^2/m^2 := by
    calc
      _ ≤ K*(2*d/m)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eta0.le ee 2) K0
      _ = _ := by ring
  have mcan : (1/m)*m^2=m := by field_simp [m0.ne'] <;> ring
  have rsmall : K*η^2 < 1/m := es.trans_lt
    ((div_lt_iff₀ (pow_pos m0 2)).mpr (by simpa only [mcan] using margin))
  have EL : 0 < (E:ℝ)/L := by linarith only [(abs_le.mp rem).1,rsmall,hy,y0]
  have Epos : 0 < E := by exact_mod_cast ((div_pos_iff_of_pos_right L0).mp EL)
  have lower : (ℓ:ℝ) ≤ (E:ℝ) := by exact_mod_cast (Int.le_of_dvd Epos dvd)
  have up : (E:ℝ)/L ≤ 1298*d/m := by
    calc
      _ ≤ 649*y := by linarith only [(abs_le.mp rem).2,rsmall,hy]
      _ ≤ 649*η := mul_le_mul_of_nonneg_left ye (by norm_num)
      _ ≤ 649*(2*d/m) := mul_le_mul_of_nonneg_left ee (by norm_num)
      _ = _ := by ring
  have top : (E:ℝ) ≤ 1298*d^9/m := by
    calc
      _ ≤ (1298*d/m)*L := (div_le_iff₀ L0).mp up
      _ ≤ (1298*d/m)*d^8 := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  rw [mul_comm]
  exact (le_div_iff₀ m0).mp (lower.trans top)

#print axioms line_bounds
#print axioms cube_error
#print axioms combine_remainder
#print axioms defect_cutoff
#print axioms vandermonde_remainder
#print axioms determinant_product
#print axioms tail_product
#print axioms gap_factor
#print axioms normalized_newton
#print axioms normalized_tail_newton
#print axioms residual_divisor
#print axioms divisor_cutoff

end OMA.SemiMagicCubes.WholeSquarePolarRemainder
