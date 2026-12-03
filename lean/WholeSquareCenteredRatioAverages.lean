import RootDeterminantUpper

/-! Symmetric divided differences centered at the mean of three nodes. -/
namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open RootDeterminantUpper Set

noncomputable def mean (A : Fin 3 → ℝ) : ℝ := (A 0+A 1+A 2)/3

noncomputable def average (k : Fin 3) (f : ℝ → ℝ) (A : Fin 3 → ℝ) : ℝ :=
  ![(f (A 0)+f (A 1)+f (A 2))/3,
    (dd1 f (A 0) (A 1)+dd1 f (A 0) (A 2)+dd1 f (A 1) (A 2))/3,
    dd2 f (A 0) (A 1) (A 2)] k

theorem mean_mem {A : Fin 3 → ℝ} (ha : StrictMono A) : mean A ∈ Icc (A 0) (A 2) := by
  have ab := ha (by decide : (0 : Fin 3) < 1)
  have bc := ha (by decide : (1 : Fin 3) < 2)
  constructor <;> unfold mean <;> linarith

theorem one_le_fct (k : Fin 3) : 1 ≤ fct k := by fin_cases k <;> norm_num [fct]

theorem average_sub (k : Fin 3) (A : Fin 3 → ℝ) (f g : ℝ → ℝ) :
    average k (fun t => f t-g t) A = average k f A-average k g A := by
  fin_cases k <;> simp [average,dd1,dd2] <;> ring

/-- Each symmetric divided difference has the same derivative bounds as the
ordinary divided difference of its order. -/
theorem average_bounds (k : Fin 3) {A : Fin 3 → ℝ} (ha : StrictMono A)
    (F : ℕ → ℝ → ℝ) (der : ∀ n t, t ∈ Icc (A 0) (A 2) → HasDerivAt (F n) (F (n+1) t) t)
    {lo hi : ℝ} (bound : ∀ t ∈ Icc (A 0) (A 2), lo ≤ F k.val t ∧ F k.val t ≤ hi) :
    lo/fct k ≤ average k (F 0) A ∧ average k (F 0) A ≤ hi/fct k := by
  have a01 := ha (by decide : (0 : Fin 3) < 1)
  have a12 := ha (by decide : (1 : Fin 3) < 2)
  have a02 := a01.trans a12
  fin_cases k
  · have a := bound (A 0) ⟨le_rfl,a02.le⟩
    have b := bound (A 1) ⟨a01.le,a12.le⟩
    have c := bound (A 2) ⟨a02.le,le_rfl⟩
    simp [average,fct] at *
    constructor <;> linarith
  · have a := dd1_bounds a01 (fun t ht => der 0 t ⟨ht.1,ht.2.trans a12.le⟩)
        (fun t ht => bound t ⟨ht.1,ht.2.trans a12.le⟩)
    have b := dd1_bounds a02 (der 0) bound
    have c := dd1_bounds a12 (fun t ht => der 0 t ⟨a01.le.trans ht.1,ht.2⟩)
        (fun t ht => bound t ⟨a01.le.trans ht.1,ht.2⟩)
    simp [average,fct]
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
  · simpa [average,fct] using dd2_bounds a01 a12 (der 0) (der 1) bound

private noncomputable def polyJet (k : Fin 3) (c d x₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  match n with
  | 0 => ![c+d*(t-x₀), c*(t-x₀)+d*(t-x₀)^2/2,
      c*(t-x₀)^2/2+d*(t-x₀)^3/6] k
  | 1 => ![d, c+d*(t-x₀), c*(t-x₀)+d*(t-x₀)^2/2] k
  | 2 => ![0, d, c+d*(t-x₀)] k
  | 3 => ![0, 0, d] k
  | _ => 0

private theorem poly_der (k : Fin 3) (c d x₀ : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (polyJet k c d x₀ n) (polyJet k c d x₀ (n+1) t) t := by
  have w := (hasDerivAt_id t).sub_const x₀
  have linear := (w.const_mul d).const_add c
  have quad := (w.const_mul c).add (((w.pow 2).const_mul d).div_const 2)
  have cubic := (((w.pow 2).const_mul c).div_const 2).add (((w.pow 3).const_mul d).div_const 6)
  have cons (r : ℝ) := hasDerivAt_const t r
  rcases n with (_|_|_|_|n)
  all_goals
    fin_cases k
    all_goals simp only [polyJet]
    all_goals first
    | exact cons _
    | exact linear.congr_deriv (by simp)
    | exact quad.congr_deriv (by simp [id]; ring)
    | exact cubic.congr_deriv (by simp [id]; ring)

private theorem average_poly (k : Fin 3) {A : Fin 3 → ℝ} (ha : StrictMono A) (c d : ℝ) :
    average k (polyJet k c d (mean A) 0) A = c/fct k := by
  have a01 := sub_ne_zero.mpr (ha (by decide : (0 : Fin 3) < 1)).ne'
  have a12 := sub_ne_zero.mpr (ha (by decide : (1 : Fin 3) < 2)).ne'
  have a02 := sub_ne_zero.mpr (ha (by decide : (0 : Fin 3) < 2)).ne'
  fin_cases k <;>
    simp [average,polyJet,mean,fct,dd1,dd2] <;>
    field_simp [a01,a12,a02] <;> ring

/-- Subtract a polynomial whose top derivative matches the affine part at the
mean. The affine contribution cancels exactly, including the second difference. -/
theorem average_error (k : Fin 3) {A : Fin 3 → ℝ} (ha : StrictMono A)
    (F : ℕ → ℝ → ℝ) (der : ∀ n t, t ∈ Icc (A 0) (A 2) → HasDerivAt (F n) (F (n+1) t) t)
    (c d eps : ℝ)
    (bound : ∀ t ∈ Icc (A 0) (A 2), |F k.val t-(c+d*(t-mean A))| ≤ eps) :
    |average k (F 0) A-c/fct k| ≤ eps/fct k := by
  let G (n : ℕ) (t : ℝ) := F n t-polyJet k c d (mean A) n t
  have dg (n t) (ht : t ∈ Icc (A 0) (A 2)) : HasDerivAt (G n) (G (n+1) t) t :=
    (der n t ht).sub (poly_der k c d (mean A) n t)
  have h (t) (ht : t ∈ Icc (A 0) (A 2)) : -eps ≤ G k.val t ∧ G k.val t ≤ eps := by
    have e : polyJet k c d (mean A) k.val t=c+d*(t-mean A) := by
      fin_cases k <;> rfl
    simpa only [G,e] using (abs_le.mp (bound t ht))
  have b := average_bounds k ha G dg h
  change -eps/fct k ≤ average k (fun t => F 0 t-polyJet k c d (mean A) 0 t) A ∧ _ at b
  simp only [G,average_sub,average_poly k ha,neg_div] at b
  exact abs_le.mpr b

#print axioms average_bounds
#print axioms average_error

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
